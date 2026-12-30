-- SPDX-License-Identifier: LicenseRef-INRIA-CompCert
/-
  CompCert4Lean's compiler, in a form that Lean's kernel can run.
  This file depends on code under INRIA's non-commercial license (see ../README.md).

  The compiler uses well-founded recursion for its fixpoints, for walking through control-flow graphs
  and for the union-find structure of branch tunneling.  `evaluable` (`Evaluate.lean`) handles all of
  it but the last: there, types mention the functions to be replaced, so three copies are written by
  hand, each with its equation.

  Main result: `transf_clight2_program.ev_eq`: the compiler of `AsmLink.lean`'s theorems is equal to
  `transf_clight2_program.ev`, which the kernel can run.
-/
import Evaluate
import CompCert4Lean.Driver.ClightCompiler
set_option linter.unusedVariables false
evaluable CompCert4Lean.Backend.Tunneling.U.repr
public_name Evaluate.record_conds_step := CompCert4Lean.Backend.Tunneling.recordCondsCore_equation
section
open Evaluate
open CompCert4Lean CompCert4Lean.Lib CompCert4Lean.Lib.Maps CompCert4Lean.Lib.UnionFind CompCert4Lean.Lib.Coqlib
open CompCert4Lean.Foundation.Logic.Support CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Backend CompCert4Lean.Backend.LTL

namespace Evaluate
variable (M : MAP)
/-- the links of a union-find structure after a union, with `r` for finding representatives -/
def linkWith (r : UF.elt M → UF.elt M) (m : M.t (UF.elt M)) (a b : UF.elt M) : M.t (UF.elt M) :=
  match M.elt_eq (r a) (r b) with
  | .left _ => m
  | .right _ => M.set (r a) (r b) m
theorem union_m (uf : UF.t M) (a b : UF.elt M) : (UF.union M uf a b).m = linkWith M (UF.repr.ev M uf) uf.m a b := by
  rw [show UF.repr.ev M uf = UF.repr M uf from by rw [UF.repr.ev_eq]]
  unfold linkWith UF.union
  cases h : M.elt_eq (UF.repr M uf a) (UF.repr M uf b) with
  | left e => simp only [e, dite_true]
  | right e => simp only [e, dite_false]; rfl
theorem uf_ext {M : MAP} : ∀ {x y : UF.t M}, x.m = y.m → x = y
  | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl
/-- `record_cond`, with `rp` for `U.repr` and `un` for `U.union` -/
def cond1 (rp : Tunneling.U.t → node → node) (un : Tunneling.U.t → node → node → Tunneling.U.t)
    (st : ((code × Tunneling.U.t) × Bool)) (pc : node) (b : bblock) : ((code × Tunneling.U.t) × Bool) :=
  match b with
  | .Lcond _ _ s1 s2 :: _ =>
      match peq (rp st.1.2 s1) (rp st.1.2 s2) with
      | .left _ => ((PTree.remove pc st.1.1, un st.1.2 pc s1), true)
      | .right _ => st
  | _ => st
theorem cond1_eq : @Tunneling.record_cond = cond1 Tunneling.U.repr Tunneling.U.union := by
  funext st pc b; obtain ⟨⟨c, u⟩, z⟩ := st; unfold Tunneling.record_cond cond1
  rcases b with _ | ⟨i, t⟩
  · rfl
  cases i <;> first | rfl | skip
  rename_i s1 s2
  dsimp only
  cases peq (Tunneling.U.repr u s1) (Tunneling.U.repr u s2) <;> rfl
/-- `record_conds`, unfolded `n` times first, with `one` for `record_conds_1` -/
noncomputable def condsN (n : Nat) (one : code × Tunneling.U.t → (code × Tunneling.U.t) × Bool) : code × Tunneling.U.t → Tunneling.U.t :=
  Nat.rec (motive := fun _ => code × Tunneling.U.t → Tunneling.U.t) Tunneling.record_conds
    (fun _ ih cu => let r := one cu; if r.2 then ih r.1 else cu.2) n
theorem condsN_eq : ∀ n cu, condsN n Tunneling.record_conds_1 cu = Tunneling.record_conds cu
  | 0, _ => rfl
  | n + 1, cu => by
    rw [show Tunneling.record_conds cu = _ from record_conds_step cu]
    change (let r := Tunneling.record_conds_1 cu; if r.2 then condsN n Tunneling.record_conds_1 r.1 else cu.2) = _
    simp only [condsN_eq n]; rfl
end Evaluate

noncomputable def CompCert4Lean.Lib.UnionFind.UF.union.ev (M : MAP) (uf : UF.t M) (a b : UF.elt M) : UF.t M :=
  { m := linkWith M (UF.repr.ev M uf) uf.m a b, mwf := union_m M uf a b ▸ (UF.union M uf a b).mwf }
theorem CompCert4Lean.Lib.UnionFind.UF.union.ev_eq : @UF.union = @UF.union.ev := by
  funext M uf a b
  exact uf_ext (union_m M uf a b)
evaluable CompCert4Lean.Backend.Tunneling.U.union
noncomputable def CompCert4Lean.Backend.Tunneling.record_cond.ev := cond1 Tunneling.U.repr.ev Tunneling.U.union.ev
theorem CompCert4Lean.Backend.Tunneling.record_cond.ev_eq : @Tunneling.record_cond = @Tunneling.record_cond.ev := by
  rw [cond1_eq, Tunneling.U.repr.ev_eq, Tunneling.U.union.ev_eq]; rfl
evaluable CompCert4Lean.Backend.Tunneling.record_conds_1
noncomputable def CompCert4Lean.Backend.Tunneling.record_conds.ev := condsN 1000000000000 Tunneling.record_conds_1.ev
theorem CompCert4Lean.Backend.Tunneling.record_conds.ev_eq : @Tunneling.record_conds = @Tunneling.record_conds.ev := by
  funext cu; unfold Tunneling.record_conds.ev
  rw [← Tunneling.record_conds_1.ev_eq]; exact (condsN_eq _ cu).symm
end
evaluable CompCert4Lean.Driver.Compiler.transf_clight2_program
#print axioms CompCert4Lean.Driver.Compiler.transf_clight2_program.ev_eq
