-- SPDX-License-Identifier: Apache-2.0
/-
  The compiled kernel leaves the image alone, first part: in Clight.

  The kernel's structure ends with 8,192 words that contain the first program.  `KernelMain.lean` hands the other 131,463 words over at each call of `user`, and the events show these.  That the image is still there
  isn't visible in any event, so no theorem about behaviours says it of the compiled program.

  Here `user` is given another meaning, for which it needs the image: `outerI` is `outer`, but a call of `user` is possible only with a pointer to the beginning of the structure, and if all words of the image are in its last part, unchanged (`KeepsK`).  Otherwise the program is stuck.
  `clight_image`: the Clight program never gets stuck there.  So the compiler's theorem applies to `outerI` as well, and says that the assembly program doesn't either; `asm/OneMemory.lean` goes on from there.

  Main theorems: `guarded` (CompCert's conditions for external functions hold if one more is asked of the memory), `clight_image`.
-/
import KernelMain
open FailKAT
namespace MIR.Cl.KernelMain
open MIR MIR.Calls MIR.Calls.Paging MIR.Calls.Paging.Process MIR.Cl.TrapC
open CompCert4Lean.Foundation.Numbers.Rocq.Coq (zOfInt Z intOfZ intOfZ_injective)
open CompCert4Lean.Lib CompCert4Lean.Common CompCert4Lean.Common.Values
open CompCert4Lean.Lib.Maps
open CompCert4Lean.Common.Memory
open CompCert4Lean.Common.Memtype
open CompCert4Lean.Common.AST (ident cc_default)
open CompCert4Lean.Common.Events
open CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Common.Behaviors (program_behaves program_behavior state_behaves not_wrong)
open CompCert4Lean.Cfrontend CompCert4Lean.Cfrontend.Clight
open CompCert4Lean.Cfrontend.Ctypes hiding fundef program
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

/-! ## A `user` that needs the image -/
/-- the image `img` is where it belongs in the block `b`: behind the 131,463 words that change -/
def Has (img : Nat → Nat) (m : mem) (b : block) : Prop := ∀ i, i < 8192 → Mem.load .Mint64 m b (at8 o0 (131463 + i)) = some (.Vlong (L (img i)))
/-- **What this `user` asks for**: the first argument points to the beginning of the global variable `id`, and the image is in it -/
def KeepsK (img : Nat → Nat) (id : ident) (ge : Senv.t) (m : mem) (vs : List val) : Prop := ∃ b rest, vs = .Vptr b Integers.Ptrofs.zero :: rest ∧ ge.find_symbol id = some b ∧ Has img m b
section
variable {img : Nat → Nat} {id : ident} {ge ge' : Senv.t} {m m' : mem} {vs vs' : List val}
theorem KeepsK.same (e : Senv.equiv ge ge') (K : KeepsK img id ge m vs) : KeepsK img id ge' m vs := let ⟨b, r, a, s, h⟩ := K; ⟨b, r, a, (e.1 id).trans s, h⟩
theorem KeepsK.extends_ (K : KeepsK img id ge m vs) (x : Mem.«extends» m m') (l : Val.lessdef_list vs vs') : KeepsK img id ge m' vs' := by
  obtain ⟨b, r, rfl, s, h⟩ := K
  cases l with
  | lessdef_list_cons _ v _ _ l1 l =>
    cases l1
    refine ⟨b, _, rfl, s, fun i li => ?_⟩
    obtain ⟨v, a, d⟩ := Mem.load_extends _ _ _ _ _ _ x (h i li)
    cases d; exact a
theorem KeepsK.inject {f : meminj} (si : symbols_inject f ge ge') (K : KeepsK img id ge m vs) (x : Mem.inject f m m') (l : Val.inject_list f vs vs') : KeepsK img id ge' m' vs' := by
  obtain ⟨b, r, rfl, s, h⟩ := K
  cases l with
  | inject_list_cons _ v _ _ l1 l =>
    cases l1 with
    | inject_ptr _ _ b' ofs' d hf ho =>
      obtain ⟨d0, s'⟩ := si.2.1 _ _ _ _ hf s
      subst d0 ho
      refine ⟨b', _, congrArg (fun o => val.Vptr b' o :: _) (by decide), s', fun i li => ?_⟩
      obtain ⟨v, a, d⟩ := Mem.load_inject _ _ _ _ _ _ _ _ _ x (h i li) hf
      cases d
      rw [show at8 o0 (131463 + i) = CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.add (at8 o0 (131463 + i)) .Z0 from intOfZ_injective (by rw [zadd]; exact (Int.add_zero _).symm)]
      exact a
end
/-- a condition on what the memory contains can be added to an external function -/
theorem guarded {sem : extcall_sem} {sg : AST.signature} (P : extcall_properties sem sg) (img : Nat → Nat) (id : ident) : extcall_properties (fun ge vs m t v m' => sem ge vs m t v m' ∧ KeepsK img id ge m vs) sg where
  ec_well_typed := fun _ _ _ _ _ _ h => P.ec_well_typed _ _ _ _ _ _ h.1
  ec_symbols_preserved := fun _ _ _ _ _ _ _ q h => ⟨P.ec_symbols_preserved _ _ _ _ _ _ _ q h.1, h.2.same q⟩
  ec_valid_block := fun _ _ _ _ _ _ _ h => P.ec_valid_block _ _ _ _ _ _ _ h.1
  ec_max_perm := fun _ _ _ _ _ _ _ _ _ h => P.ec_max_perm _ _ _ _ _ _ _ _ _ h.1
  ec_readonly := fun _ _ _ _ _ _ _ _ _ _ h => P.ec_readonly _ _ _ _ _ _ _ _ _ _ h.1
  ec_mem_extends := fun _ _ _ _ _ _ _ _ h x l => let ⟨v, m2, a, b⟩ := P.ec_mem_extends _ _ _ _ _ _ _ _ h.1 x l; ⟨v, m2, ⟨a, h.2.extends_ x l⟩, b⟩
  ec_mem_inject := fun _ _ _ _ _ _ _ _ _ _ s h x l => let ⟨f, v, m2, a, b⟩ := P.ec_mem_inject _ _ _ _ _ _ _ _ _ _ s h.1 x l; ⟨f, v, m2, ⟨a, h.2.inject s x l⟩, b⟩
  ec_trace_length := fun _ _ _ _ _ _ h => P.ec_trace_length _ _ _ _ _ _ h.1
  ec_receptive := fun _ _ _ _ _ _ _ h t => let ⟨v, m2, a⟩ := P.ec_receptive _ _ _ _ _ _ _ h.1 t; ⟨v, m2, a, h.2⟩
  ec_determ := fun _ _ _ _ _ _ _ _ _ h g => P.ec_determ _ _ _ _ _ _ _ _ _ h.1 g.1
/-- **The external functions of the kernel, with a `user` that needs the image** at the end of the global variable `id` -/
def outerI (img : Nat → Nat) (id : ident) (U : World) : ExternalCalls.ExternalCalls where
  external := {
    sem := fun nm sg ge vs m t v m' => (outer U).external.sem nm sg ge vs m t v m' ∧ (nm = userName → KeepsK img id ge m vs)
    properties := fun nm sg => by
      have P := (outer U).external.properties nm sg
      by_cases h : nm = userName
      · have := guarded P img id
        simpa only [h, forall_const, true_implies] using this
      · simpa only [h, false_implies, and_true] using P }
  inlineAssembly := (outer U).inlineAssembly
section
variable {img : Nat → Nat} {id : ident} {U : World}
/-- everything it does, `outer` can do -/
theorem outerI_ext {ef ge vs m t v m'} (h : external_call (outerI img id U) ef ge vs m t v m') : external_call (outer U) ef ge vs m t v m' := by
  cases ef with
  | EF_external nm sg => exact h.1
  | EF_builtin nm sg =>
    unfold external_call builtin_or_external_sem at h ⊢
    cases e : Builtins.lookup_builtin_function nm sg <;> simp only [e] at h ⊢ <;> first | exact h.1 | exact h
  | EF_runtime nm sg =>
    unfold external_call builtin_or_external_sem at h ⊢
    cases e : Builtins.lookup_builtin_function nm sg <;> simp only [e] at h ⊢ <;> first | exact h.1 | exact h
  | _ => exact h
/-- ... and the other way round, if it isn't a call of `user` -/
theorem ext_outerI {ef ge vs m t v m'} (h : external_call (outer U) ef ge vs m t v m') (n : ∀ w c r, t ≠ [handover userName 131463 w c r]) : external_call (outerI img id U) ef ge vs m t v m' := by
  have key : ∀ {nm sg}, (outer U).external.sem nm sg ge vs m t v m' → (outerI img id U).external.sem nm sg ge vs m t v m' := fun {nm sg} h => ⟨h, fun e => by
    rcases h with ⟨_, H⟩ | ⟨⟨a, _⟩, _⟩ | ⟨⟨a, _⟩, _⟩ | ⟨⟨a, _⟩, _⟩
    · cases H; exact absurd rfl (n _ _ _)
    · exact absurd (e.symm.trans a) names
    · exact absurd (e.symm.trans a) names_get
    · exact absurd (e.symm.trans a) names_rest⟩
  cases ef with
  | EF_external nm sg => exact key h
  | EF_builtin nm sg =>
    unfold external_call builtin_or_external_sem at h ⊢
    cases e : Builtins.lookup_builtin_function nm sg <;> simp only [e] at h ⊢ <;> first | exact key h | exact h
  | EF_runtime nm sg =>
    unfold external_call builtin_or_external_sem at h ⊢
    cases e : Builtins.lookup_builtin_function nm sg <;> simp only [e] at h ⊢ <;> first | exact key h | exact h
  | _ => exact h
/-- the same for a step of a Clight program -/
theorem outerI_step {ge S t S'} (h : step2 (outerI img id U) ge S t S') : step2 (outer U) ge S t S' := by
  cases h with
  | step_builtin => exact .step_builtin _ _ _ _ _ _ _ _ _ _ _ _ _ ‹_› (outerI_ext ‹_›)
  | step_external_function => exact .step_external_function _ _ _ _ _ _ _ _ _ _ (outerI_ext ‹_›)
  | _ => constructor <;> assumption
theorem step_outerI {ge S t S'} (h : step2 (outer U) ge S t S') (n : ∀ w c r, t ≠ [handover userName 131463 w c r]) : step2 (outerI img id U) ge S t S' := by
  cases h with
  | step_builtin => exact .step_builtin _ _ _ _ _ _ _ _ _ _ _ _ _ ‹_› (ext_outerI ‹_› n)
  | step_external_function => exact .step_external_function _ _ _ _ _ _ _ _ _ _ (ext_outerI ‹_› n)
  | _ => constructor <;> assumption
end

/-! ## The Clight program always has it -/
section
variable {fs : List function} {img : Nat → Nat} {pc : Nat} {X : X86.PMem} {U : World} {b : block}
/-- the program is about to call `user`, with a pointer to the structure, and the image is there -/
def Rdy (img : Nat → Nat) (b : block) (E : state) : Prop := ∃ c K m, E = .Callstate userD [.Vptr b Integers.Ptrofs.zero, .Vlong c] K m ∧ Has img m b
/-- **From the head of the loop to the call of `user`**, as `head_hands` -/
theorem head_image {xi : ExternalCalls.ExternalCalls} (hb : Genv.find_symbol (kge fs img pc).genv_genv (kid fs 1) = some b) (hi : ∀ i, i < 8192 → img i < 2 ^ 64) {s S} (H : Head fs img pc X b s S) (nz : s.c ≠ 0) :
    ∃ k E, Steps xi (kge fs img pc) k S E ∧ Rdy img b E := by
  obtain ⟨le, m, rfl, gc, lc, hr, M, R⟩ := H
  obtain ⟨bu, u1, u2⟩ := k_find (fs := fs) (img := img) (pc := pc) (.tail _ (.tail _ (.head _)))
  have u2 := (Genv.find_funct_ptr_iff _ _ _ _ _).2 u2
  refine ⟨_, _, .step (.step_loop _ _ _ _ _ _ _) (.step (.step_ifthenelse _ _ _ _ _ _ _ _ _ true (.eval_Etempvar _ _ _ gc) ?_) (.step (.step_seq _ _ _ _ _ _ _)
    (.one (call_step hb u1 u2 rfl lc (.eval_Etempvar _ _ _ gc) rfl)))), _, _, m, rfl, fun i li => ?_⟩
  · exact (test_c lc m).trans (by rw [decide_eq_true nz])
  · have e : s.h (.ptr (131463 + i)) = some (.int (img i : Nat)) := by
      rw [(reached_cells R).2.2 _ fun j lj e => by injection e with e; omega]
      have := arr_get (a := 0 + 131463) (n := 8192) (k := i) (f := fun i => (img i : Int)) (h := hempty) li
      rw [Nat.zero_add] at this; exact this
    exact (MR_to M e).2.2.2
/-- two ways to a state that shows something next are the same -/
theorem same_end {xi : ExternalCalls.ExternalCalls} {ge} {k S E} (p : Steps xi ge k S E) (g : ∃ e S', step2 xi ge E [e] S') : ∀ {k' E'}, Steps xi ge k' S E' → (∀ S', ¬ step2 xi ge E' E0 S') → E = E' := by
  induction p with
  | refl s =>
    intro k' E' q _
    cases q with
    | refl => rfl
    | step a _ => obtain ⟨e, S', g⟩ := g; have := (E0_det a g).1; cases this
  | step a _ ih =>
    intro k' E' q n
    cases q with
    | refl => exact absurd a (n _)
    | step a' q => obtain ⟨_, rfl⟩ := E0_det a a'; exact ih g q n
theorem Rdy.loud {E} (R : Rdy img b E) : ∀ S', ¬ step2 (outer U) (kge fs img pc) E E0 S' := fun S' g => by
  obtain ⟨c, K, m, rfl, _⟩ := R
  generalize et : E0 = t at g
  cases g with
  | step_external_function _ _ _ _ _ _ _ _ _ _ h =>
    subst et
    rcases h with ⟨_, H⟩ | ⟨⟨a, _⟩, _⟩ | ⟨⟨a, _⟩, _⟩ | ⟨⟨a, _⟩, _⟩
    · generalize et : E0 = t at H; cases H; cases et
    · exact absurd a names
    · exact absurd a names_get
    · exact absurd a names_rest
/-- **Where the program can be**: on its way to the end, to a call of `user`, or to one of `putc`, `getc` or `rest` -/
def Way (fs : List function) (img : Nat → Nat) (pc : Nat) (X : X86.PMem) (U : World) (b : block) (S : state) : Prop :=
  (∃ k m, Steps (outer U) (kge fs img pc) k S (.Returnstate (.Vint (I 0)) .Kstop m)) ∨ (∃ s k E, Steps (outer U) (kge fs img pc) k S E ∧ Hands fs img pc X U b s E ∧ Rdy img b E) ∨
    ∃ why s1 k E, Steps (outer U) (kge fs img pc) k S E ∧ Puts fs img pc X U b why s1 E
theorem head_way (comp : compile halt progT = some fs) (law : Lawful X img U) (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (hb : Genv.find_symbol (kge fs img pc).genv_genv (kid fs 1) = some b)
    {s k S S'} (st : Steps (outer U) (kge fs img pc) k S S') (H : Head fs img pc X b s S') : Way fs img pc X U b S := by
  by_cases z : s.c = 0
  · obtain ⟨k2, m, st2⟩ := head_ends (xi := outer U) H z; exact .inl ⟨_, m, st.trans st2⟩
  · obtain ⟨k2, E, st2, H2⟩ := head_hands comp law hb H z
    obtain ⟨k3, E', st3, R⟩ := head_image (xi := outer U) hb hi H z
    obtain rfl := same_end st2 H2.goes st3 R.loud
    exact .inr (.inl ⟨s, _, E, st.trans st2, H2, R⟩)
theorem Way.step (comp : compile halt progT = some fs) (law : Lawful X img U) (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (hb : Genv.find_symbol (kge fs img pc).genv_genv (kid fs 1) = some b)
    {S t S'} (o : Way fs img pc X U b S) (st : step2 (outer U) (kge fs img pc) S t S') : Way fs img pc X U b S' := by
  rcases o with ⟨k, m, p⟩ | ⟨s, k, E, p, H, R⟩ | ⟨why, s1, k, E, p, H⟩
  · cases p with
    | refl => cases st
    | step q p => obtain ⟨rfl, rfl⟩ := E0_det q st; exact .inl ⟨_, m, p⟩
  · cases p with
    | step q p => obtain ⟨rfl, rfl⟩ := E0_det q st; exact .inr (.inl ⟨s, _, E, p, H, R⟩)
    | refl =>
      obtain ⟨nz, w, es, H⟩ := H
      obtain ⟨S1, q1, _⟩ := H (.EVlong (L 0)) rfl trivial
      have d := (step2_determ (outer U) _ q1 st).1
      cases d with
      | match_traces_syscall _ _ _ r _ v2 ty =>
        obtain ⟨S2, q2, as, s1, l, u, le, Af⟩ := H r ty.symm v2
        obtain rfl := (step2_determ (outer U) _ q2 st).2 rfl
        rcases Af with ⟨s2, T, tr, k, S3, p, H⟩ | ⟨k, E, p, H⟩
        · exact head_way comp law hi hb p H
        · exact .inr (.inr ⟨_, s1, k, E, p, H⟩)
  · cases p with
    | step q p => obtain ⟨rfl, rfl⟩ := E0_det q st; exact .inr (.inr ⟨why, s1, _, E, p, H⟩)
    | refl =>
      obtain ⟨nm, args, r0, v0, H⟩ := H
      obtain ⟨S1, q1, _⟩ := H r0 rfl v0
      have dt := (step2_determ (outer U) _ q1 st).1
      cases dt with
      | match_traces_syscall _ _ _ r2 _ v2 ty =>
        obtain ⟨S2, q2, e, r1, s2, Sh, T, d, k, S3, p, H⟩ := H r2 ty.symm v2
        obtain rfl := (step2_determ (outer U) _ q2 st).2 rfl
        exact head_way comp law hi hb p H
/-- from all these states it can go on, also if `user` needs the image -/
theorem Way.go (hb : Genv.find_symbol (kge fs img pc).genv_genv (kid fs 1) = some b) {S} (o : Way fs img pc X U b S) :
    (∃ t1 S', step2 (outerI img (kid fs 1) U) (kge fs img pc) S t1 S') ∨ ∃ m, S = .Returnstate (.Vint (I 0)) .Kstop m := by
  have quiet : ∀ {a}, step2 (outer U) (kge fs img pc) S E0 a → ∃ t1 S', step2 (outerI img (kid fs 1) U) (kge fs img pc) S t1 S' := fun q => ⟨_, _, step_outerI q fun _ _ _ e => by cases e⟩
  rcases o with ⟨k, m, p⟩ | ⟨s, k, E, p, H, R⟩ | ⟨why, s1, k, E, p, H⟩
  · cases p with
    | refl => exact .inr ⟨m, rfl⟩
    | step q p => exact .inl (quiet q)
  · cases p with
    | step q p => exact .inl (quiet q)
    | refl =>
      obtain ⟨c, K, m, rfl, h⟩ := R
      obtain ⟨_, _, g⟩ := H.goes
      cases g with
      | step_external_function _ _ _ _ _ _ _ _ _ _ g => exact .inl ⟨_, _, .step_external_function _ _ _ _ _ _ _ _ _ _ ⟨g, fun _ => ⟨b, _, rfl, hb, h⟩⟩⟩
  · cases p with
    | step q p => exact .inl (quiet q)
    | refl =>
      obtain ⟨nm, args, r0, v0, H⟩ := H
      obtain ⟨S1, q1, e, r1, s2, Sh, _⟩ := H r0 rfl v0
      refine .inl ⟨_, _, step_outerI q1 fun w c r e => ?_⟩
      have := Sh.calls
      rw [e] at this
      rw [calls_cons] at this; cases this
/-- **The Clight kernel leaves the image alone**: it never goes wrong, also if every call of `user` needs a pointer to the structure and the whole image in it, unchanged -/
theorem clight_image (comp : compile halt progT = some fs) (law : Lawful X img U) (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (hp : pc + 65536 ≤ 2 ^ 47)
    {beh} (h : program_behaves (semantics2 (outerI img (kid fs 1) U) (progK fs img pc)) beh) : not_wrong beh := by
  obtain ⟨b, hb, hd⟩ := k_find (fs := fs) (img := img) (pc := pc) (.tail _ (.head _))
  obtain ⟨⟨S0, i0⟩, start⟩ := k_start X comp hi hp hb hd
  cases h with
  | program_goes_initially_wrong no => exact absurd i0 (no _)
  | program_runs S _ hs hbeh =>
    obtain ⟨k, S1, s0, st, _, H⟩ := start (xi := outer U) S hs
    have o : Way fs img pc X U b S := head_way comp law hi hb st H
    cases hbeh with
    | state_goes_wrong t S' run no nf =>
      have o : Way fs img pc X U b S' := by
        clear no nf hs st H
        revert o
        induction run with
        | star_refl => exact id
        | star_step _ _ _ _ _ _ q _ _ ih => exact fun o => ih (o.step comp law hi hb (outerI_step q))
      rcases o.go hb with ⟨_, _, q⟩ | ⟨m, rfl⟩
      · exact absurd q (no _ _)
      · exact absurd (.intro _ _) (nf (I 0))
    | _ => trivial
end
#print axioms clight_image
end MIR.Cl.KernelMain
