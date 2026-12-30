-- SPDX-License-Identifier: LicenseRef-INRIA-CompCert
/-
  What compiled code has at each call of `user`, `putc`, `getc` and `rest`, on numbers, for the running kernel without and with CompCert's optimizations.

  `KernelCpu.lean` says that the kernel on numbers always gets to its next call, and `KOut` there says what happens then, whatever rdi and rsp are.  The machine code of these functions relies on more: that rdi is the address where it has the kernel's structure, that there is room on the stack, and that rsp is a multiple of 8.
  Here that is proved for every call (`Handed`, `calls_handed`).  For rdi, `user` is given the meaning of `ImageClight.lean`, with which a call is possible only with a pointer to the beginning of this structure; the compiled kernel never goes wrong with it either.

  `Checks` puts together all that is known of a compiled kernel, so that the theorems have to be stated only once for both; `kernel_checks` and `Opt.kernel_checks` say that it holds.
  This file depends on code under INRIA's non-commercial license (see ../README.md).
-/
import KernelCpu
import ImageClight
open Evaluate MIR.Cl MIR.Cl.KernelMain MIR.Calls.Paging MIR.Calls.Paging.Process
open CompCert4Lean CompCert4Lean.Common CompCert4Lean.Common.AST CompCert4Lean.Common.Events CompCert4Lean.Common.Values CompCert4Lean.Common.Memory CompCert4Lean.Common.Memtype CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Lib.Integers
open CompCert4Lean.Foundation.Numbers.Rocq.Coq (Z zOfInt intOfZ)
open CompCert4Lean.X86.Asm (regset)
open CompCert4Lean.Common.Behaviors (program_behaves not_wrong)
open Prototype (cfg optimizedCfg selectionFor inlineCfg)
open AnyReturn (VSt VStep Any.semantics Fine)
open Machine Lower PlainCalls PlainWorld OutsideNums
set_option maxRecDepth 100000
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace KernelRuns
/-- the name of the global variable with the kernel's structure -/
def heart : AST.ident := kid ((compile halt TrapC.progT).getD []) 1
/-- **All that is known of the compiled kernel `p`**, with `N` bytes of stack -/
structure Checks (cf : Config.CompilerConfig) (N : Nat) (img : Nat → Nat) (p : X86.Asm.program) : Prop where
  compiled : ∃ sel inl ra en, CompiledKernel false cf sel inl ra en img pc p
  fits : ∃ c, StackBound.check c need N p = true
  stills : AnyReturn.stills p = true
  covered : PlainCalls.covered p = true
  ours : allOurs p = true
  sysv : Sysv cf
theorem kernel_checks (img : Nat → Nat) : Checks cfg 496 img (kernelAsm img) := ⟨⟨_, _, _, _, kernel_compiled img⟩, ⟨_, kernel_fits img⟩, kernel_stills img, kernel_covered img, okR_ok (oursR img) (asm_is img), sysv⟩
theorem Opt.kernel_checks (img : Nat → Nat) : Checks optimizedCfg 464 img (Opt.kernelAsm img) := ⟨⟨_, _, _, _, kernel_opt_compiled img⟩, ⟨_, Opt.kernel_fits img⟩, Opt.kernel_stills img, Opt.kernel_covered img, okR_ok (Opt.oursR img) (Opt.asm_is img), sysvOpt⟩
section
variable {cf : Config.CompilerConfig} {N : Nat} {img : Nat → Nat} {p : X86.Asm.program} {X : X86.PMem} {U : World} {sh : Z → val → val} {id : AST.ident}
/-- the kernel does the same whatever the places for its return addresses show -/
theorem Checks.any (K : Checks cf N img p) (F : Fine sh) (law : Lawful X img U) (hi : ∀ i, i < 8192 → img i < 2 ^ 64) {beh} : program_behaves (Any.semantics cf (outer U) need sh N p) beh ↔ program_behaves (X86.Asm.semantics cf (outer U) p) beh := by
  obtain ⟨_, _, _, _, fs, c, t⟩ := K.compiled
  obtain ⟨_, f⟩ := K.fits
  exact AnyReturn.any_iff F t f K.stills (clight_safe c law hi)
theorem Checks.lively (K : Checks cf N img p) (F : Fine sh) (law : Lawful X img U) (hi : ∀ i, i < 8192 → img i < 2 ^ 64) : Lively cf (outer U) need sh N p := fun beh h => by
  obtain ⟨_, _, _, _, C⟩ := K.compiled
  obtain ⟨_, _, ⟨t, _, e, _⟩ | ⟨T, e, _⟩⟩ := kernel_asm C law hi (by decide) ((K.any F law hi).1 h)
  · exact .inl ⟨t, _, e⟩
  · exact .inr ⟨T, e⟩

/-! ## A `user` that needs a pointer to the structure -/
theorem asm_image {ge : AGe} {s t s'} (h : X86.Asm.step cf (outerI img id U) ge s t s') : X86.Asm.step cf (outer U) ge s t s' := by
  cases h with
  | exec_step_internal b ofs f i rs m rs' m' h1 h2 h3 h4 => exact .exec_step_internal b ofs f i rs m rs' m' h1 h2 h3 h4
  | exec_step_builtin b ofs f ef args res rs m vargs t vres rs' m' h1 h2 h3 h4 h5 h6 => exact .exec_step_builtin b ofs f ef args res rs m vargs t vres rs' m' h1 h2 h3 h4 (outerI_ext h5) h6
  | exec_step_external b ef args res rs m t rs' m' h1 h2 h3 h4 h5 => exact .exec_step_external b ef args res rs m t rs' m' h1 h2 h3 (outerI_ext h4) h5
theorem vstep_image {ge : AGe} {x t y} (h : VStep cf (outerI img id U) need sh N ge x t y) : VStep cf (outer U) need sh N ge x t y := by
  cases h with
  | go n m l g sp => exact .go n m l (asm_image g) sp
  | push n r e => exact .push n r e
  | pop n e l sp => exact .pop n e l sp
  | ext a b r g sp => exact .ext a b r (asm_image g) sp
theorem star_image {ge : AGe} {x t y} (h : Smallstep.star (VStep cf (outerI img id U) need sh N) ge x t y) : Smallstep.star (VStep cf (outer U) need sh N) ge x t y := by
  induction h with
  | star_refl => exact .star_refl _
  | star_step _ _ _ _ _ _ a _ e ih => exact .star_step _ _ _ _ _ _ (vstep_image a) ih e
/-- the compiled kernel never goes wrong with it -/
theorem Checks.lively_image (K : Checks cf N img p) (F : Fine sh) (law : Lawful X img U) (hi : ∀ i, i < 8192 → img i < 2 ^ 64) : Lively cf (outerI img heart U) need sh N p := fun beh h => by
  obtain ⟨_, _, _, _, fs, c, t⟩ := K.compiled
  obtain ⟨_, f⟩ := K.fits
  have e : heart = kid fs 1 := by unfold heart; rw [c]; rfl
  have safe : ∀ beh, program_behaves (Cfrontend.Clight.semantics2 (outerI img heart U) (progK fs img pc)) beh → not_wrong beh := fun beh h => clight_image c law hi (by decide) (e ▸ h)
  have nw : not_wrong beh := safe _ (Behaviors.backward_simulation_same_safe_behavior _ _ (AnyReturn.any_correct F t f K.stills) safe beh h)
  cases h with
  | program_goes_initially_wrong => exact nw.elim
  | program_runs s0 _ i b =>
    cases b with
    | state_terminates t _ r => exact .inl ⟨t, r, rfl⟩
    | state_reacts T => exact .inr ⟨T, rfl⟩
    | state_goes_wrong => exact nw.elim
    | state_diverges t s' st fo =>
      have fo' : Smallstep.forever_silent (VStep cf (outer U) need sh N) (Ge p) s' :=
        Smallstep.forever_silent.coinduct _ _ (Smallstep.forever_silent (VStep cf (outerI img heart U) need sh N) (Ge p)) (fun s h => by
          cases h with | forever_silent_intro _ a b => exact ⟨_, vstep_image a, b⟩) _ fo
      exact K.lively F law hi _ (Behaviors.program_behaves.program_runs (L := Any.semantics cf (outer U) need sh N p) s0 _ i (.state_diverges (L := Any.semantics cf (outer U) need sh N p) t s' (star_image st) fo'))

/-! ## What is true at a call -/
/-- **At a call of `ef`** rdi is the address `kv` of the kernel's structure, if `user` is called; and rsp is `8` or more below `top`, at a multiple of 16 from there, with all the room that `ef` may need -/
structure Handed (kv : Word) (top N : Nat) (ef : AST.external_function) (s : Machine.St) : Prop where
  rdi : ef = .EF_external userName userSg → s.g 5 = kv
  low : (top : Int) - N + need ef ≤ (s.g rsp).toNat + 8
  high : (s.g rsp).toNat + 8 ≤ top
  al : ((top : Int) - (s.g rsp).toNat - 8) % 16 = 0
/-- what external functions do, if they are called like that -/
def AtCall (kv : Word) (top N : Nat) (O : Outside) : Outside := fun ef s t s' => O ef s t s' ∧ Handed kv top N ef s
theorem used_al : ∀ L : List AnyReturn.Fr, AnyReturn.used L % 16 = 0
  | [] => rfl
  | e :: L => by have := used_al L; have := (size_ge e.sz).2.2; show (size e.sz + AnyReturn.used L) % 16 = 0; omega
/-- a call that is possible with this `user` is possible with any answer -/
theorem again_image {o : allOurs p = true} {x t0 y0 t y b ef} (pc : x.rs .PC = .Vptr b Ptrofs.zero) (hf : Genv.find_funct_ptr (Ge p) b = some (.External ef)) (g : VStep cf (outerI img id U) need sh N (Ge p) x t0 y0) (h : VStep cf (outer U) need sh N (Ge p) x t y) :
    VStep cf (outerI img id U) need sh N (Ge p) x t y := by
  obtain ⟨_, _, args, v, ha, hc⟩ := ext_inv pc hf g
  have ex : ∃ nm sg, ef = .EF_external nm sg := by rcases ours_is o hf with e | e | e | e <;> exact ⟨_, _, e⟩
  obtain ⟨nm, sg, rfl⟩ := ex
  cases h with
  | go n => cases pc.symm.trans n.1; cases hf.symm.trans n.2.1
  | push n => cases pc.symm.trans n.1; cases hf.symm.trans n.2.1
  | pop n => cases pc.symm.trans n.1; cases hf.symm.trans n.2.1
  | ext h1 h2 rm st sp =>
    cases pc.symm.trans h1; cases hf.symm.trans h2
    refine .ext h1 h2 rm ?_ sp
    cases st with
    | exec_step_internal _ _ _ _ _ _ _ _ h3 h4 => cases h1.symm.trans h3; cases h2.symm.trans h4
    | exec_step_builtin _ _ _ _ _ _ _ _ _ _ _ _ _ h3 h4 => cases h1.symm.trans h3; cases h2.symm.trans h4
    | exec_step_external b' ef' args' v' _ _ _ _ _ h3 h4 ha' hc' e =>
      cases h1.symm.trans h3; cases h2.symm.trans h4
      cases X86.Asm.extcall_arguments_determ_proof _ _ _ _ _ _ ha ha'
      exact .exec_step_external _ _ _ _ _ _ _ _ _ h3 h4 ha' ⟨hc', hc.2⟩ e
/-- **`kernel_meets`, and what is true at the call** -/
theorem image_meets [End] (V : Sysv cf) (o : allOurs p = true) {rd wr : Word → Bool} {C : Values.block → ptrofs → Word} {top : Nat} (Zn : Zone rd wr top N) {own : Word → Bool} (ow : ∀ a, own a = true → rd a = false) {m0 : mem} {adr0 : Values.block → Word} {kv : Word}
    (hk : ∀ b, Genv.find_symbol (Ge p) id = some b → Mem.valid_block m0 b ∧ adr0 b = kv) :
    Meets cf (outerI img id U) need (shows C) N (Ge p) rd wr C top m0 adr0 (AtCall kv top N (KOut own U)) (Plain cf U (shows C) N p) := by
  intro adr e0 x s b ef t0 y0 pc hf g gd R
  obtain ⟨⟨t, s', ou⟩, k⟩ := kernel_meets V o Zn ow adr e0 x s b ef t0 y0 pc hf (vstep_image g) gd R
  have H : Handed kv top N ef s := by
    obtain ⟨et, room, args, v, ha, hc⟩ := ext_inv pc hf g
    have r := R.rsp_
    rw [et, if_pos rfl] at r
    have al := used_al x.L
    have un : 0 ≤ AnyReturn.used x.L := by have := used_nonneg R.inv.pos; rwa [used_fr] at this
    refine ⟨fun e => ?_, by omega, by omega, by omega⟩
    subst e
    have ea := args_two V.user ha
    obtain ⟨b1, rest, ev, hs, _⟩ := hc.2 rfl
    rw [ea] at ev
    have r5 := R.regs .RDI (by decide)
    rw [show x.rs (.IR .RDI) = .Vptr b1 Ptrofs.zero from (List.cons.inj ev).1] at r5
    obtain ⟨v1, v2⟩ := hk b1 hs
    have : s.g 5 = adr b1 + bvp Ptrofs.zero := r5
    rw [this, e0 _ v1, v2, show bvp Ptrofs.zero = 0#64 from bv_zero (n := 64), BitVec.add_zero]
  exact ⟨⟨t, s', ou, H⟩, fun t s' ou => let ⟨y, a, b, c⟩ := k t s' ou.1; ⟨y, again_image (o := o) pc hf g a, b, c⟩⟩

/-! ## The running kernel -/
section
variable {rd wr : Word → Bool} {code : Code} {gate : Word → Option AST.external_function}
theorem CRun.imp {O O' : Outside} (i : ∀ ef s t s', O ef s t s' → O' ef s t s') {x t y} (g : CRun rd wr code gate O x t y) : CRun rd wr code gate O' x t y := by
  induction g with
  | nil => exact .nil
  | snoc _ g ih =>
    refine .snoc ih ?_
    cases g with
    | instr g => exact .instr g
    | world a b => exact .world a (i _ _ _ _ b)
variable {sb : Values.block} {top : Nat} {sym ent : AST.ident → Word} {C : Values.block → ptrofs → Word} {m0 : mem} {adr0 : Values.block → Word} {s : Machine.St} {own : Word → Bool}
theorem Checks.plain (K : Checks cf N img p) (law : Lawful X img U) (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (hm : Genv.init_mem p = some m0) : ∀ t x, Smallstep.star (VStep cf (outer U) need (shows C) N) (Ge p) (first p m0) t x → Plain cf U (shows C) N p x :=
  plain_put hm fun beh h e sh => by
    obtain ⟨_, _, _, _, G⟩ := K.compiled
    obtain ⟨_, _, _, _, k⟩ := kernel_asm_always G law hi (by decide) ((K.any (shows_fine C) law hi).1 h)
    rcases k e sh with k | k | k | ⟨w, c, r, _, k, _⟩
    · exact .inl k
    · exact .inr (.inl k)
    · exact .inr (.inr (.inl k))
    · exact .inr (.inr (.inr ⟨w, c, r, k⟩))
/-- **What the machine has shown is the beginning of a behaviour of the compiled kernel**, and at the end the compiled kernel ends, with 0 in eax: `kernel_on_cpu`, for both kernels at once -/
theorem Checks.on_cpu [End] (K : Checks cf N img p) (A : Ready rd wr p sb top N sym ent C code gate m0 adr0 s) (ow : ∀ a, own a = true → rd a = false) (law : Lawful X img U) (hi : ∀ i, i < 8192 → img i < 2 ^ 64) {t y} (g : CRun rd wr code gate (KOut own U) (s, C sb Ptrofs.zero) t y) :
    (∃ beh, program_behaves (X86.Asm.semantics cf (outer U) p) beh ∧ Seen beh t) ∧ (y.2 = stop → program_behaves (X86.Asm.semantics cf (outer U) p) (.Terminates t (I 0)) ∧ (y.1.g rax).setWidth 32 = 0) := by
  have F := shows_fine C
  obtain ⟨⟨beh, b, q⟩, sp, e⟩ := on_ready A K.covered (K.lively F law hi) (kernel_meets K.sysv K.ours (A.loaded adr0 fun _ _ => rfl).zone ow) (K.plain law hi A.mem0) g
  refine ⟨⟨beh, (K.any F law hi).1 b, seen_of q⟩, fun z => ?_⟩
  obtain ⟨r, b, ax⟩ := e z
  have b := (K.any F law hi).1 b
  obtain ⟨_, _, _, _, G⟩ := K.compiled
  obtain ⟨rfl, _⟩ := kernel_asm_exit G law hi (by decide) b
  exact ⟨b, ax⟩
/-- **It always gets to the next call, or to the end, and every call is as `Handed` says** -/
theorem Checks.calls [End] (K : Checks cf N img p) (A : Ready rd wr p sb top N sym ent C code gate m0 adr0 s) (ow : ∀ a, own a = true → rd a = false) (law : Lawful X img U) (hi : ∀ i, i < 8192 → img i < 2 ^ 64) {kv : Word} (hk : ∀ b, Genv.find_symbol (Ge p) heart = some b → adr0 b = kv)
    {t y} (g : CRun rd wr code gate (AtCall kv top N (KOut own U)) (s, C sb Ptrofs.zero) t y) : Speaks rd wr code gate (AtCall kv top N (KOut own U)) y :=
  (on_ready A K.covered (K.lively_image (shows_fine C) law hi) (image_meets K.sysv K.ours (A.loaded adr0 fun _ _ => rfl).zone ow fun b h => ⟨Genv.find_symbol_not_fresh _ _ p _ b _ A.mem0 h, hk b h⟩) (fun t x h => K.plain law hi A.mem0 t x (star_image h)) g).2.1
end
end
end KernelRuns
#print axioms KernelRuns.Checks.calls
#print axioms KernelRuns.Checks.on_cpu
#print axioms KernelRuns.kernel_checks
#print axioms KernelRuns.Opt.kernel_checks
