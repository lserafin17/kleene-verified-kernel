-- SPDX-License-Identifier: LicenseRef-INRIA-CompCert
/-
  Proofs carried over to other definitions: `transplant T as T' [c₁ => d₁, ...]` takes the proof of the theorem `T` from the library, puts `dᵢ` in place of the constant `cᵢ`, everywhere, and adds the result as the theorem `T'`, with whatever type it then has.
  Lemmas and definitions on the way that mention one of the constants are copied in the same way, as `T'.of.<name>`.  Nothing has to be trusted: Lean's kernel checks each copy like any other proof, and refuses it if it no longer fits.
  An entry `c @ n => d` says that `d` has one more argument than `c`, behind the first `n`, a proof by computation of `_ = true`.
  This saves a copy of long proofs of CompCert4Lean in this project.  No library is changed.
-/
import Lean
open Lean Meta Elab Command
namespace Transplant
structure Ctx where
  map : NameMap Name
  extra : NameMap Nat
  pre : Name
  /-- only constants with this prefix are looked into -/
  root : Name
structure St where
  uses : NameMap Bool := {}
  done : NameMap Name := {}
abbrev M := ReaderT Ctx (StateRefT St MetaM)
def bare (n : Name) : Name := (privateToUserName? n).getD n
def inside (n : Name) : M Bool := do let r := (← read).root; return r.isPrefixOf (bare n)
/-- does this constant mention one of the replaced ones, however deep? -/
partial def uses (n : Name) : M Bool := do
  if (← read).map.contains n || (← read).extra.contains n then return true
  if let some b := (← get).uses.find? n then return b
  unless ← inside n do return false
  modify fun s => { s with uses := s.uses.insert n false }
  let some c := (← getEnv).find? n | return false
  let vs := match c with
    | .thmInfo i => i.type.getUsedConstants ++ i.value.getUsedConstants
    | .defnInfo i => i.type.getUsedConstants ++ i.value.getUsedConstants
    | _ => #[]
  for m in vs do
    if ← uses m then
      modify fun s => { s with uses := s.uses.insert n true }
      return true
  return false
mutual
partial def subst (e : Expr) : M Expr := do
  -- share the work on equal parts of the term
  let r ← (visit e).run {}
  return r.1
partial def visit (e : Expr) : StateT (Std.HashMap ExprStructEq Expr) M Expr := do
  if let some r := (← get).get? ⟨e⟩ then return r
  let r ← match e with
    | .app .. => do
      let f := e.getAppFn; let args ← e.getAppArgs.mapM visit
      match f with
      | .const n us =>
        if let some k := (← readThe Ctx).extra.find? n then
          if args.size < k then throwError "too few arguments of {n}"
          let g := .const ((← readThe Ctx).map.find? n).get! us
          pure (mkAppN (mkAppN g args[:k].toArray |>.app (mkApp2 (.const ``Eq.refl [1]) (.const ``Bool []) (.const ``true []))) args[k:].toArray)
        else pure ((← visit f).beta args)
      | _ => pure ((← visit f).beta args)
    | .const n us => do return .const (← (name n : M Name)) us
    | .lam n t b i => return .lam n (← visit t) (← visit b) i
    | .forallE n t b i => return .forallE n (← visit t) (← visit b) i
    | .letE n t v b d => return .letE n (← visit t) (← visit v) (← visit b) d
    | .mdata _ b => visit b
    | .proj s i b => return .proj s i (← visit b)
    | e => pure e
  modify (·.insert ⟨e⟩ r)
  return r
/-- the constant that takes the place of `n` -/
partial def name (n : Name) : M Name := do
  if let some m := (← read).map.find? n then return m
  if let some m := (← get).done.find? n then return m
  unless ← uses n do return n
  copy n ((← read).pre ++ `of ++ bare n)
partial def copy (n new : Name) : M Name := do
  let some c := (← getEnv).find? n | throwError "no constant {n}"
  match c with
  | .thmInfo i =>
    let t ← subst i.type; let v ← subst i.value
    trace[debug] "{n}"
    addDecl (.thmDecl { name := new, levelParams := i.levelParams, type := t, value := v })
  | .defnInfo i =>
    let t ← subst i.type; let v ← subst i.value
    addDecl (.defnDecl { name := new, levelParams := i.levelParams, type := t, value := v, hints := i.hints, safety := i.safety })
    if (← getReducibilityStatus n) == .reducible then setReducibleAttribute new
  | _ => throwError "{n} is neither a theorem nor a definition"
  modify fun s => { s with done := s.done.insert n new }
  return new
end
syntax entry := ident (" @ " num)? " => " ident
/-- `transplant ``T root ``R as T' [...]` -/
syntax (name := transplantCmd) "transplant " (&"private ")? ident " under " ident " as " ident " [" entry,* "]" : command
/-- a constant, also a private one of another file -/
def resolve (n : Name) : CommandElabM Name := do
  if (← getEnv).contains n then return n
  let r := (← getEnv).constants.fold (init := none) fun a m _ => if a.isNone && isPrivateName m && privateToUserName m == n then some m else a
  match r with | some m => return m | none => throwError "no constant {n}"
@[command_elab transplantCmd] def elabTransplant : CommandElab := fun stx => do
  let n ← resolve stx[2].getId
  let new := (← getCurrNamespace) ++ stx[6].getId
  let mut map : NameMap Name := {}
  let mut extra : NameMap Nat := {}
  for e in stx[8].getSepArgs do
    let c ← resolve e[0].getId
    let d ← liftCoreM (realizeGlobalConstNoOverload e[3])
    map := map.insert c d
    if e[1].getNumArgs > 0 then extra := extra.insert c e[1][1].toNat
  liftTermElabM do
    let _ ← ((copy n new).run { map, extra, pre := new, root := stx[4].getId }).run {}
end Transplant
