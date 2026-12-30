-- SPDX-License-Identifier: LicenseRef-INRIA-CompCert
/-
  Letting Lean's kernel run functions that were not made for it.

  The kernel can compute with ordinary recursive functions, but it gets stuck on well-founded
  recursion: `WellFounded.fix` only unfolds once a proof has been reduced to a constructor, which
  seldom works.  `fixD` is the same function, unfolded a given number of times (10^12) before it
  falls back on `WellFounded.fix`, and proved equal to it (`fix_eq_fixD`).  The command

      evaluable f

  copies `f` and every function below it that uses `WellFounded.fix`, puts `fixD` in its place,
  calls the copy of `g` `g.ev`, and proves `g.ev_eq : g = g.ev`.  Nothing is trusted: the kernel
  checks each copy and each equation, so a mistake here can only make a proof fail.

  Main results: `fix_eq_fixD`; the commands `evaluable` and `public_name`; the tactic `kernel_true`.
-/
import Lean
open Lean Meta Elab Command
namespace Evaluate
universe u v
/-- `WellFounded.fix`, unfolded `n` times first -/
noncomputable def fixN {α : Sort u} {C : α → Sort v} {r : α → α → Prop} (hwf : WellFounded r)
    (F : (x : α) → ((y : α) → r y x → C y) → C x) (n : Nat) : (x : α) → C x :=
  Nat.rec (motive := fun _ => (x : α) → C x) (fun x => WellFounded.fix hwf F x) (fun _ ih x => F x (fun y _ => ih y)) n
theorem fixN_eq {α : Sort u} {C : α → Sort v} {r : α → α → Prop} (hwf : WellFounded r)
    (F : (x : α) → ((y : α) → r y x → C y) → C x) : ∀ (n : Nat) (x : α), fixN hwf F n x = WellFounded.fix hwf F x
  | 0, _ => rfl
  | n + 1, x => by rw [WellFounded.fix_eq]; show F x _ = _; congr 1; funext y _; exact fixN_eq hwf F n y
noncomputable def fixD {α : Sort u} {C : α → Sort v} {r : α → α → Prop} (hwf : WellFounded r)
    (F : (x : α) → ((y : α) → r y x → C y) → C x) (x : α) : C x := fixN hwf F 1000000000000 x
theorem fix_eq_fixD : @WellFounded.fix.{u, v} = @fixD.{u, v} := by
  funext α C r hwf F x; exact (fixN_eq hwf F _ x).symm

structure Copies where
  /-- for a constant that has been looked at: its copy and the equation, or `none` if it needs no copy -/
  memo : Std.HashMap Name (Option (Name × Name)) := {}
  count : Nat := 0
abbrev M := StateT Copies MetaM

/-- the constants in an expression, each with its universe levels -/
def constsOf (e : Expr) : Array Expr := Id.run do
  let mut out := #[]
  let mut seen : Std.HashSet Expr := {}
  let mut todo := #[e]
  while !todo.isEmpty do
    let x := todo.back!
    todo := todo.pop
    if seen.contains x then continue
    seen := seen.insert x
    match x with
    | .const .. => out := out.push x
    | .app f a => todo := (todo.push f).push a
    | .lam _ t b _ | .forallE _ t b _ => todo := (todo.push t).push b
    | .letE _ t v b _ => todo := ((todo.push t).push v).push b
    | .mdata _ b | .proj _ _ b => todo := todo.push b
    | _ => pure ()
  return out

/-- Copy `c` and what it uses, if needed.  A copy that exists already (`c.ev` and `c.ev_eq`, perhaps
    written by hand) is taken as it is. -/
partial def copy (c : Name) : M (Option (Name × Name)) := do
  if let some r := (← get).memo[c]? then return r
  let env ← getEnv
  let base := privateToUserName c
  let done (r : Option (Name × Name)) : M (Option (Name × Name)) := do
    modify fun s => { s with memo := s.memo.insert c r }
    return r
  if env.contains (base ++ `ev_eq) then return ← done (some (base ++ `ev, base ++ `ev_eq))
  let some (.defnInfo d) := env.find? c | return ← done none
  if d.safety != .safe then return ← done none
  for u in d.value.getUsedConstants do discard <| copy u
  let memo := (← get).memo
  let new (e : Expr) : Option (Name × Name) := (memo[e.constName!]?).join
  let occ := (constsOf d.value).filter fun e => (new e).isSome
  if occ.isEmpty then return ← done none
  let us := d.levelParams.map mkLevelParam
  -- the copy
  let value := d.value.replace fun e => if e.isConst then (new e).map fun p => mkConst p.1 e.constLevels! else none
  let ev := base ++ `ev
  let eq := base ++ `ev_eq
  try addDecl (.defnDecl { name := ev, levelParams := d.levelParams, type := d.type, value, hints := d.hints, safety := .safe })
  catch ex => throwError "the copy of {c} has no type:{indentD ex.toMessageData}"
  -- the equation: the value is a function of the constants replaced, applied to equal arguments
  let var (i : Nat) := mkFVar ⟨.num `evaluable i⟩
  let mut fn := d.value.replace fun e => if e.isConst then (occ.findIdx? (· == e)).map var else none
  for i in [0:occ.size] do
    let i := occ.size - 1 - i
    fn := .lam `x (← inferType occ[i]!) (fn.abstract #[var i]) .default
  let mut T := d.type                    -- the type of `fn` applied to the arguments from `i` on
  let mut rest := #[]
  for e in occ.reverse do
    rest := rest.push T
    T := .forallE `x (← inferType e) T .default
  rest := rest.reverse
  let mut f := fn
  let mut g := fn
  let mut proof := mkApp2 (mkConst ``Eq.refl [← getLevel T]) T fn
  for h : i in [0:occ.size] do
    let e := occ[i]
    let some p := new e | unreachable!
    let e' := mkConst p.1 e.constLevels!
    let ty ← inferType e
    proof := mkAppN (mkConst ``congr [← getLevel ty, ← getLevel rest[i]!]) #[ty, rest[i]!, f, g, e, e', proof, mkConst p.2 e.constLevels!]
    f := mkApp f e
    g := mkApp g e'
  let type := mkApp3 (mkConst ``Eq [← getLevel d.type]) d.type (mkConst c us) (mkConst ev us)
  try addDecl (.thmDecl { name := eq, levelParams := d.levelParams, type, value := proof })
  catch ex => throwError "no equation for {c}:{indentD ex.toMessageData}"
  modify fun s => { s with count := s.count + 1 }
  done (some (ev, eq))

/-- a constant by its full name, private ones included -/
def resolve (n : Name) : MetaM Name := do
  if (← getEnv).contains n then return n
  match (← getEnv).constants.fold (fun r c _ => if privateToUserName c == n then some c else r) none with
  | some c => return c
  | none => throwError "unknown constant {n}"

/-- `evaluable f` makes `f.ev`, which Lean's kernel can run, and `f.ev_eq : f = f.ev` (see above) -/
elab "evaluable " cs:ident+ : command => liftTermElabM <| withOptions (Elab.async.set · false) do
  let start : Copies := { memo := ({} : Std.HashMap Name (Option (Name × Name))).insert ``WellFounded.fix (some (``fixD, ``fix_eq_fixD)) }
  let work : M Unit := do
    for c in cs do
      let r ← copy (← resolve c.getId)
      if r.isNone then throwError "{c.getId} doesn't use well-founded recursion"
  discard <| work.run start

/-- `public_name t := s`: another name for a theorem that its file keeps private -/
elab "public_name " n:ident " := " c:ident : command => liftTermElabM do
  let c ← resolve c.getId
  let some ci := (← getEnv).find? c | throwError "unknown constant {c}"
  addDecl (.thmDecl { name := n.getId, levelParams := ci.levelParams, type := ci.type, value := mkConst c (ci.levelParams.map mkLevelParam) })

/-- Proves `b = true` by letting the kernel compute `b`, which may contain variables as long as the
    result doesn't depend on them.  (`decide +kernel` wants a closed term.)  Nothing is checked before
    the kernel sees the proof, so a wrong claim is reported by the kernel. -/
elab "kernel_true" : tactic => Tactic.closeMainGoalUsing `kernel_true fun type _ => do
  let type ← instantiateMVars type
  let some (_, _, r) := type.eq? | throwError "not an equation"
  unless r.isConstOf ``Bool.true do throwError "not of the form `b = true`"
  let us := (← getLCtx).foldl (fun l d => if d.isImplementationDetail then l else l.push d.toExpr) #[]
  let aux ← mkAuxLemma [] (← mkForallFVars us type) (← mkLambdaFVars us (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) r))
  return mkAppN (mkConst aux) us
end Evaluate
