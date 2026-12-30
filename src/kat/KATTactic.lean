-- SPDX-License-Identifier: Apache-2.0
/-
  The tactic `kat`: proves equations and inequalities that hold in every Kleene algebra with tests.

    kat            goal  x = y  or  x ≼ y  (also  x = 0, so Hoare triples), in any `KAT K B`
    kat [h1, h2]   the same from hypotheses; each is an equation  x = 0  (a `Triple`, say)
                   or an inequality of tests  J a ≼ J b

  `ok`, `flt`, `lift`, `raise`, `tryc`, `whileK`, `Triple`, `J` and abbreviations are unfolded; whatever else is
  not a KAT operation counts as an unknown action or test.

  Without hypotheses the tactic is complete (`equiv_iff`): if it fails, the statement is false in
  some algebra of relations, and the message shows a guarded string that tells the sides apart.
  With hypotheses it is sound, but its completeness is not proved here.

  The code below only builds the term and the proof object `kat_eq ... (rfl)`, which the kernel
  checks by running the verified check of KATDecide.lean.  The counterexample is for information.
-/
import KATDecide
import Lean
namespace FailKAT
namespace Dec
open Lean Meta Elab Tactic

/-! ## Statements in the form the tactic uses -/
/-- terms with their own 0 and 1, so that values agree with the goal by computation -/
inductive KE
  | act (n : Nat) | tst (b : Tst Nat) | zero | one | add (a b : KE) | mul (a b : KE) | str (a : KE)
def KE.tm : KE → Tm Nat Nat Empty
  | .act n => .act n | .tst b => .tst b | .zero => .zero | .one => .one
  | .add a b => .add a.tm b.tm | .mul a b => .mul a.tm b.tm | .str a => .str a.tm
section
variable {K B : Type} [TOps B] [KAT K B]
def KE.val (va : Nat → K) (vp : Nat → B) : KE → K
  | .act n => va n | .tst b => KAT.ι (evT vp b) | .zero => 0 | .one => 1
  | .add a b => a.val va vp + b.val va vp | .mul a b => a.val va vp * b.val va vp
  | .str a => star (a.val va vp)
theorem KE.val_tm (va : Nat → K) (vp : Nat → B) : ∀ e : KE, Dec.val va vp e.tm = e.val va vp
  | .act _ | .tst _ => rfl
  | .zero => KAT.ι_ff
  | .one => KAT.ι_tt
  | .add a b => congr (congrArg _ (val_tm va vp a)) (val_tm va vp b)
  | .mul a b => congr (congrArg _ (val_tm va vp a)) (val_tm va vp b)
  | .str a => congrArg star (val_tm va vp a)
def AllZ (va : Nat → K) (vp : Nat → B) : List KE → Prop
  | [] => True
  | h :: hs => h.val va vp = 0 ∧ AllZ va vp hs
theorem AllZ.mem {va : Nat → K} {vp : Nat → B} : ∀ {hs : List KE}, AllZ va vp hs →
    ∀ h ∈ hs.map KE.tm, val va vp h = 0
  | _ :: _, H, h, m => by
      rcases List.mem_cons.1 m with rfl | m
      · rw [KE.val_tm]; exact H.1
      · exact AllZ.mem H.2 h m
/-- the check that the tactic runs -/
def chkLe (acts : List Nat) (hs : List KE) (s t : KE) : Bool :=
  incl s.tm (withHyps acts (hs.map KE.tm) t.tm)
def chkEq (acts : List Nat) (hs : List KE) (s t : KE) : Bool := chkLe acts hs s t && chkLe acts hs t s
theorem kat_le {s t : KE} (acts : List Nat) (hs : List KE) (va : Nat → K) (vp : Nat → B)
    (H : AllZ va vp hs) (h : chkLe acts hs s t = true) : s.val va vp ≼ t.val va vp := by
  rw [← KE.val_tm, ← KE.val_tm]; exact incl_zero_hyps acts _ h va vp H.mem
theorem kat_eq {s t : KE} (acts : List Nat) (hs : List KE) (va : Nat → K) (vp : Nat → B)
    (H : AllZ va vp hs) (h : chkEq acts hs s t = true) : s.val va vp = t.val va vp := by
  unfold chkEq at h; rw [Bool.and_eq_true] at h
  exact le_antisymm (kat_le acts hs va vp H h.1) (kat_le acts hs va vp H h.2)
/-- a program that commutes with a test, as two hypotheses for `kat` -/
theorem comm_zero {p : K} {b : B} (h : J b * p = p * J b) :
    J b * p * J (TOps.neg b) = 0 ∧ J (TOps.neg b) * p * J b = 0 := by
  constructor
  · rw [h, mul_assoc, J_nc, mul_z]
  · rw [mul_assoc, ← h, ← mul_assoc, J_cn, z_mul]
theorem zero_comm {p : K} {b : B} (h1 : J b * p * J (TOps.neg b) = 0)
    (h2 : J (TOps.neg b) * p * J b = 0) : J b * p = p * J b := by
  have e1 : J b * p * (J b + J (TOps.neg b)) = J b * p := by rw [J_em, mul_o]
  have e2 : (J b + J (TOps.neg b)) * (p * J b) = p * J b := by rw [J_em, o_mul]
  rw [mul_add, h1, add_z] at e1
  rw [add_mul, ← mul_assoc (J (TOps.neg b)), h2, add_z, ← mul_assoc] at e2
  rw [← e1, e2]
end

/-! ## From expressions to terms -/
def tstExpr : Tst Nat → Expr
  | .prim n => mkApp2 (mkConst ``Tst.prim) (mkConst ``Nat) (mkNatLit n)
  | .tt => mkApp (mkConst ``Tst.tt) (mkConst ``Nat)
  | .ff => mkApp (mkConst ``Tst.ff) (mkConst ``Nat)
  | .neg a => mkApp2 (mkConst ``Tst.neg) (mkConst ``Nat) (tstExpr a)
  | .and a b => mkApp3 (mkConst ``Tst.and) (mkConst ``Nat) (tstExpr a) (tstExpr b)
  | .or a b => mkApp3 (mkConst ``Tst.or) (mkConst ``Nat) (tstExpr a) (tstExpr b)
def keExpr : KE → Expr
  | .act n => mkApp (mkConst ``KE.act) (mkNatLit n)
  | .tst b => mkApp (mkConst ``KE.tst) (tstExpr b)
  | .zero => mkConst ``KE.zero
  | .one => mkConst ``KE.one
  | .add a b => mkApp2 (mkConst ``KE.add) (keExpr a) (keExpr b)
  | .mul a b => mkApp2 (mkConst ``KE.mul) (keExpr a) (keExpr b)
  | .str a => mkApp (mkConst ``KE.str) (keExpr a)

structure Atoms where
  acts : Array Expr := #[]
  tsts : Array Expr := #[]
abbrev RM := StateRefT Atoms MetaM

def find (l : Array Expr) (e : Expr) : MetaM (Option Nat) := do
  for h : i in [0:l.size] do
    if ← withReducible (isDefEq l[i] e) then return some i
  return none
def actAtom (e : Expr) : RM Nat := do
  let s ← get
  match ← find s.acts e with
  | some i => return i
  | none => set { s with acts := s.acts.push e }; return s.acts.size
def tstAtom (e : Expr) : RM Nat := do
  let s ← get
  match ← find s.tsts e with
  | some i => return i
  | none => set { s with tsts := s.tsts.push e }; return s.tsts.size

partial def reifyT (e : Expr) : RM (Tst Nat) := do
  let e := (← instantiateMVars e).consumeMData
  match e.getAppFn.constName?, e.getAppArgs with
  | some ``TOps.tt, _ => return .tt
  | some ``TOps.ff, _ => return .ff
  | some ``TOps.neg, #[_, _, a] => return .neg (← reifyT a)
  | some ``TOps.and, #[_, _, a, b] => return .and (← reifyT a) (← reifyT b)
  | some ``TOps.or, #[_, _, a, b] => return .or (← reifyT a) (← reifyT b)
  | _, _ => return .prim (← tstAtom e)

/-- definitions of the logic that the tactic sees through, besides abbreviations -/
def transparent : List Name :=
  [``ok, ``flt, ``lift, ``raise, ``tryc, ``whileK, ``J, ``Triple]

partial def reify (e : Expr) : RM KE := do
  let e := (← instantiateMVars e).consumeMData
  match e.getAppFn.constName?, e.getAppArgs with
  | some ``HAdd.hAdd, #[_, _, _, _, a, b] => return .add (← reify a) (← reify b)
  | some ``HMul.hMul, #[_, _, _, _, a, b] => return .mul (← reify a) (← reify b)
  | some ``Add.add, #[_, _, a, b] => return .add (← reify a) (← reify b)
  | some ``Mul.mul, #[_, _, a, b] => return .mul (← reify a) (← reify b)
  | some ``WKA.star, #[_, _, a] => return .str (← reify a)
  | some ``WKA.zero, _ => return .zero
  | some ``WKA.one, _ => return .one
  | some ``OfNat.ofNat, #[_, n, _] =>
    match n with
    | .lit (.natVal 0) => return .zero
    | .lit (.natVal 1) => return .one
    | _ => return .act (← actAtom e)
  | some ``KAT.ι, #[_, _, _, _, b] => return .tst (← reifyT b)
  | some c, _ =>
    if transparent.contains c || (← isReducible c) then
      if let some e' ← delta? e then return ← reify e'.headBeta
    return .act (← actAtom e)
  | none, _ => return .act (← actAtom e)

/-! ## Counterexamples, for messages only -/
/-- shortest guarded string of `s` that is not one of `t` -/
partial def cex (s t : Tm Nat Nat Empty) : Option (List (At Nat × Nat) × At Nat) :=
  let U := univ t
  let As := atoms (prims s t)
  let rec go (fr : List (Node Nat Nat × List (At Nat × Nat))) (seen : List (Node Nat Nat)) :=
    match fr with
    | [] => none
    | (i, w) :: fr =>
      if i ∈ seen then go fr seen else
      match As.find? fun α => o (look α) i.1 && !i.2.any (o (look α)) with
      | some α => some (w.reverse, α)
      | none =>
        let next := As.flatMap fun α => (lf (look α) i.1).map fun x =>
          ((x.2, nxt U (look α) x.1 i.2), (α, x.1) :: w)
        go (fr ++ next) (i :: seen)
  go [(start s t, [])] []
def showCex (at_ : Atoms) (c : List (At Nat × Nat) × At Nat) : MessageData :=
  let sa (α : At Nat) : MessageData := MessageData.sbracket <| MessageData.joinSep
    (α.map fun (p, b) => if b then m!"{at_.tsts[p]!}" else m!"¬ {at_.tsts[p]!}") ", "
  c.1.foldr (fun (α, a) r => m!"{sa α} {at_.acts[a]!} {r}") (sa c.2)

/-! ## The tactic -/
/-- the sides of `x = y` or `x ≼ y`; the flag says which -/
def sides (ty : Expr) : MetaM (Option (Bool × Expr × Expr × Expr)) := do
  let mut ty := (← instantiateMVars ty).consumeMData
  if ty.getAppFn.isConstOf ``Triple then
    if let some ty' ← delta? ty then ty := ty'.headBeta
  match ty.getAppFn.constName?, ty.getAppArgs with
  | some ``Eq, #[K, x, y] => return some (true, K, x, y)
  | some ``le, #[K, _, x, y] => return some (false, K, x, y)
  | _, _ => return none

syntax (name := katTac) "kat" (" [" term,* "]")? : tactic
@[tactic katTac] def evalKat : Tactic := fun stx => withMainContext do
  let hyps : Array Syntax := if stx[1].isNone then #[] else stx[1][1].getSepArgs
  let goal ← getMainGoal
  let some (isEq, K, x, y) ← sides (← goal.getType)
    | throwError "kat: the goal is not an equation or an inequality"
  -- the KAT structure
  let B ← mkFreshExprMVar (mkSort 1)
  let tops ← mkFreshExprMVar (mkApp (mkConst ``TOps) B)
  let inst ← synthInstance (mkAppN (mkConst ``KAT) #[K, B, tops])
  let B ← instantiateMVars B
  let tops ← instantiateMVars tops
  let hyps ← hyps.mapM fun h => elabTerm h none
  let run : RM (KE × KE × List (KE × Expr)) := do
    let s ← reify x
    let t ← reify y
    let mut hs : List (KE × Expr) := []
    for h in hyps do
      let p ← instantiateMVars h
      let some (e, _, a, b) ← sides (← inferType p)
        | throwError "kat: {p} is not an equation or an inequality"
      if e then
        match ← reify b with
        | .zero | .tst .ff => hs := hs ++ [(← reify a, p)]
        | _ => throwError "kat: the hypothesis {p} must have the form x = 0 or J a ≼ J b"
      else
        match ← reify a, ← reify b with
        | .tst a, .tst b =>
          hs := hs ++ [(.mul (.tst a) (.tst (.neg b)), ← mkAppM ``J_of_le #[p])]
        | _, _ => throwError "kat: the hypothesis {p} must have the form x = 0 or J a ≼ J b"
    return (s, t, hs)
  let (r, at_) ← (run.run {} : MetaM _)
  let (s, t, hs) := r
  let acts := List.range at_.acts.size
  let ht := hs.map (·.1)
  let with' (u : KE) := withHyps acts (ht.map KE.tm) u.tm
  -- check first with compiled code, for a readable message
  let fail (a b : Tm Nat Nat Empty) (side : String) : TacticM Unit := do
    match cex a b with
    | some c => throwError "kat: not valid{if hs.isEmpty then m!"" else m!" (as far as the hypotheses go)"}. {side}:{indentD (showCex at_ c)}"
    | none => throwError "kat: not valid"
  unless chkLe acts ht s t do fail s.tm (with' t) "Possible on the left but not on the right"
  if isEq then unless chkLe acts ht t s do fail t.tm (with' s) "Possible on the right but not on the left"
  -- the proof term
  let zero ← mkAppOptM ``WKA.zero #[K, none]
  let ttE := mkApp2 (mkConst ``TOps.tt) B tops
  let nat := mkConst ``Nat
  let fn (ty dflt : Expr) (l : Array Expr) : MetaM Expr := do
    let le ← mkListLit ty l.toList
    withLocalDeclD `n nat fun n => do
      mkLambdaFVars #[n] (← mkAppM ``List.getD #[le, n, dflt])
  let va ← fn K zero at_.acts
  let vp ← fn B ttE at_.tsts
  let actsE ← mkListLit nat (acts.map mkNatLit)
  let hsE ← mkListLit (mkConst ``KE) (ht.map keExpr)
  let H ← hs.foldrM (fun (_, p) r => mkAppOptM ``And.intro #[none, none, p, r]) (mkConst ``True.intro)
  let sE := keExpr s
  let tE := keExpr t
  let ax ← mkFreshExprMVar none
  let pr := mkAppN (mkConst (if isEq then ``kat_eq else ``kat_le)) #[K, B, tops, inst, sE, tE, actsE, hsE, va, vp, H, ax]
  -- the last argument is a computation, left to the kernel
  let .forallE _ bTy _ _ ← inferType (mkAppN (mkConst (if isEq then ``kat_eq else ``kat_le))
      #[K, B, tops, inst, sE, tE, actsE, hsE, va, vp, H]) | throwError "kat: internal error"
  let rflT := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)
  let aux ← mkAuxLemma [] bTy rflT
  ax.mvarId!.assign (mkConst aux)
  goal.assign (← mkExpectedTypeHint (← instantiateMVars pr) (← goal.getType))
end Dec
end FailKAT
