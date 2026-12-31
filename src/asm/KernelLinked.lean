-- SPDX-License-Identifier: LicenseRef-INRIA-CompCert
/-
  The running kernel at the addresses of the finished file.

  `KernelCalled.lean` has a long list of hypotheses about addresses (`WaitsAt`), and shows with addresses of its own that they can be met.  Here they are proved for the addresses that the assembler and the linker script have chosen (`Spots`; the numbers are in `KernelSpots.lean`, read off `kernel.elf`):
  every function, instruction, label and stack, with the real length of each instruction.  What is left (`Start`) is only about the state in which the start-up code gets to its last two instructions: that they come next, that a program doesn't run, the direction flag, CR3, the kernel's own page tables, and that the kernel's structure contains zeros and the image.
  Nothing is said about registers, rsp included, or about other memory.

  The machine's code is a list that can be computed (`Spots.whole`): `testing/boot/places.py` compares it with the file, instruction by instruction.  That the bytes there are these instructions is not proved.

  Main theorem: `linked_waits`; for the real numbers see `KernelImage.lean`.
  This file depends on code under INRIA's non-commercial license (see ../README.md).
-/
import KernelCalled
import Linked
open Evaluate MIR.Cl MIR.Cl.KernelMain MIR.Calls.Paging MIR.Calls.Paging.Process
open CompCert4Lean CompCert4Lean.Common CompCert4Lean.Common.Memory CompCert4Lean.Common.Memtype CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Lib.Integers
open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open Machine Lower PlainCalls PlainWorld OutsideNums
open Trap.Entry.UserCode (ULay entry ucode)
open Trap.Entry.Port (PLay Call pcode)
open OneCpu (Proc XCode XOp Go)
open Linked (Place digits)
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace KernelRuns
/-- where the kernel's structure is, and its size with the image -/
def kvA : Nat := KV + 16777184
def kvS : Nat := 1117240
/-- **Where the linker has put everything.**  `T`: the definitions of the compiled program, in their order; `us`: the code of `user`; `ps`: that of `putc`, `getc` and `rest`; `ss`: the last two instructions of the start-up code;
    `int`: the upper end of the stack for interrupts; `ksp`: the word in which `user` keeps rsp; `lo`, `hi`: the stack of compiled code; `main`, `idle`: the two interrupt tables; `atop`, `aroom`: the upper end and the size of a part of the memory with both stacks and `ksp` -/
structure Spots where
  T : List Place
  us : Place
  ps : Place
  ss : Place
  int : Nat
  ksp : Nat
  lo : Nat
  hi : Nat
  atop : Nat
  aroom : Nat
  main : Nat
  idle : Nat
/-- a piece of code of the kernel's own: `n` instructions, where the kernel can execute -/
def Own (t : Place) (n : Nat) : Prop := t.2.length = n ∧ t.2.all (fun n => decide (0 < n)) = true ∧ KV ≤ t.1 ∧ t.top + 16 ≤ KV + 2097152
instance (t n) : Decidable (Own t n) := by unfold Own; infer_instance
/-- **What is asked of the addresses**, by themselves: all of it is computed -/
structure Spots.Fine (S : Spots) (N : Nat) : Prop where
  us : Own S.us 79
  ps : Own S.ps 32
  ss : Own S.ss 2
  int : KV + 2097152 + 96 ≤ S.int ∧ S.int ≤ S.atop ∧ S.int % 16 = 0 ∧ S.atop - S.aroom ≤ S.int - 96
  all : KV + 2097152 + S.aroom ≤ S.atop ∧ S.atop ≤ KV + 4092 * 4096 ∧ S.atop % 16 = 0 ∧ 96 ≤ S.aroom
  own : S.atop - S.aroom ≤ S.lo ∧ S.hi ≤ S.atop ∧ S.lo + N + 16 ≤ S.hi ∧ S.hi % 8 = 0
  ksp : S.atop - S.aroom ≤ S.ksp ∧ S.ksp + 8 ≤ S.atop ∧ S.ksp % 8 = 0
  sep : (S.int ≤ S.lo ∨ S.hi ≤ S.int - 96) ∧ (S.int ≤ S.ksp ∨ S.ksp + 8 ≤ S.int - 96) ∧ (S.ksp + 8 ≤ S.lo ∨ S.hi ≤ S.ksp)
  code : Linked.sepAll (S.us :: S.ps :: S.ss :: S.T.filter fun t => !t.2.isEmpty) = true
  free : Linked.free (S.us :: S.ps :: S.ss :: S.T) (S.ss.at 2) = true
  table : Linked.sepAll S.T = true ∧ Linked.clear S.T S.hi N = true ∧ (S.T.all fun t => decide (KV ≤ t.1) && decide (t.top + 16 ≤ KV + 2 ^ 30)) = true
instance (S : Spots) (N) : Decidable (S.Fine N) :=
  decidable_of_iff (Own S.us 79 ∧ Own S.ps 32 ∧ Own S.ss 2 ∧ (KV + 2097152 + 96 ≤ S.int ∧ S.int ≤ S.atop ∧ S.int % 16 = 0 ∧ S.atop - S.aroom ≤ S.int - 96) ∧ (KV + 2097152 + S.aroom ≤ S.atop ∧ S.atop ≤ KV + 4092 * 4096 ∧ S.atop % 16 = 0 ∧ 96 ≤ S.aroom) ∧
    (S.atop - S.aroom ≤ S.lo ∧ S.hi ≤ S.atop ∧ S.lo + N + 16 ≤ S.hi ∧ S.hi % 8 = 0) ∧ (S.atop - S.aroom ≤ S.ksp ∧ S.ksp + 8 ≤ S.atop ∧ S.ksp % 8 = 0) ∧
    ((S.int ≤ S.lo ∨ S.hi ≤ S.int - 96) ∧ (S.int ≤ S.ksp ∨ S.ksp + 8 ≤ S.int - 96) ∧ (S.ksp + 8 ≤ S.lo ∨ S.hi ≤ S.ksp)) ∧
    Linked.sepAll (S.us :: S.ps :: S.ss :: S.T.filter fun t => !t.2.isEmpty) = true ∧ Linked.free (S.us :: S.ps :: S.ss :: S.T) (S.ss.at 2) = true ∧ Linked.sepAll S.T = true ∧ Linked.clear S.T S.hi N = true ∧ (S.T.all fun t => decide (KV ≤ t.1) && decide (t.top + 16 ≤ KV + 2 ^ 30)) = true)
    ⟨fun ⟨a, b, c, d, e, f, g, h, i, j, k⟩ => ⟨a, b, c, d, e, f, g, h, i, j, k⟩, fun ⟨a, b, c, d, e, f, g, h, i, j, k⟩ => ⟨a, b, c, d, e, f, g, h, i, j, k⟩⟩
theorem Own.at {t : Place} {n : Nat} (h : Own t n) (pc : Nat) : KV ≤ t.at pc ∧ t.at pc + 16 ≤ KV + 2097152 := by
  obtain ⟨_, _, h1, h2⟩ := h
  have := Linked.take_sum t.2 pc
  unfold Place.at; unfold Place.top at h2; omega
/-- the layout of `user`'s code and of the stacks -/
def Spots.u (S : Spots) {N : Nat} (ok : S.Fine N) : ULay where
  int := ⟨kvA, S.int, 96, 0, S.us.at, rfl, by have := ok.int.1; omega, Nat.le_trans ok.int.2.1 ok.all.2.1, ok.us.at, ok.int.2.2.1, by decide, Nat.le_trans (Nat.le_add_left _ _) ok.int.1⟩
  all := ⟨kvA, S.atop, S.aroom, 0, S.us.at, rfl, ok.all.1, ok.all.2.1, ok.us.at, ok.all.2.2.1, by have := ok.all.2.2.2; omega, Nat.le_trans (Nat.le_add_left _ _) ok.all.1⟩
  kv := rfl
  ksp := S.ksp
  lo := S.lo
  hi := S.hi
  main := (S.main, 4095)
  idle := (S.idle, 639)
  wake := S.ps.at 29
  int_in := ⟨ok.int.2.2.2, ok.int.2.1⟩
  own_in := ⟨ok.own.1, ok.own.2.1⟩
  ksp_in := decide_eq_true ok.ksp
  int_own := ok.sep.1
  int_ksp := ok.sep.2.1
  own_ksp := ok.sep.2.2
/-- ... and that of `putc`, `getc` and `rest` -/
def Spots.y (S : Spots) {N : Nat} (ok : S.Fine N) : PLay := ⟨S.ps.at, ok.ps.at⟩
/-- the function with which the program begins -/
def mainB (p : X86.Asm.program) : Values.block := (Genv.find_symbol (Ge p) p.prog_main).getD .xH
/-- **All the code**: `user`, `putc`, `getc` and `rest`, the last two instructions of the start-up code, and compiled code, each piece at its place -/
def Spots.whole (S : Spots) {N : Nat} (ok : S.Fine N) (p : X86.Asm.program) : List (Place × List XOp) :=
  (S.us, ucode.map fun i => (OneCpu.tr (S.u ok) i).getD .cld) :: (S.ps, pcode.map (OneCpu.trp (S.u ok) (S.y ok))) ::
  (S.ss, [.op (.lea .q rsp ⟨none, none, W S.hi⟩), .op (.call (W (Linked.base S.T (mainB p))))]) ::
  Linked.pieces (fun i => (Loads.flat p (mainB p) (Linked.base S.T) (Linked.off S.T) (Linked.adr S.T) (posOfNat (i + 1))).map .op) 0 S.T
/-- the machine's code -/
def Spots.code (S : Spots) {N : Nat} (ok : S.Fine N) (p : X86.Asm.program) : XCode := Linked.codeOf (S.whole ok p)
/-- the program ends behind the `call` -/
def Spots.stop (S : Spots) : End := ⟨W (S.ss.at 2)⟩
/-- the calls of external functions go where these are, and `heart`, which is number `h`, is the kernel's structure; and compiled functions are where the kernel can execute -/
def Spots.gatesOK (S : Spots) (h : Nat) (p : X86.Asm.program) : Bool := (p.prog_defs.zip S.T).all fun x => (decide (posToNat x.1.1 ≠ h) || decide (x.2.1 = kvA)) && match x.1.2 with
  | .Gfun (.External ef) => if ef = userF then decide (x.2.1 = S.us.at entry) else if ef = putF then decide (x.2.1 = S.ps.at (Call.put 0).start) else if ef = getF then decide (x.2.1 = S.ps.at Call.get.start) else decide (x.2.1 = S.ps.at Call.rest.start)
  | .Gfun (.Internal _) => decide (x.2.top + 16 ≤ KV + 2097152)
  | _ => true
/-- **What the start-up code leaves**, just before its last two instructions: these come next, in the kernel; the direction flag is clear, and CR3 names the kernel's own page tables, which are in memory;
    and the kernel's structure contains zeros and, in its last 8192 words, the image of the first program.  Nothing is asked of the registers, rsp included, and of other memory -/
structure Start (S : Spots) (img : Nat → Nat) (b : Proc) : Prop where
  ip : b.ip = W S.ss.1
  prog : b.prog = none
  df : b.df = false
  cr3 : b.cr3.toNat = Trap.Entry.kcr3
  tab : KTab (OneCpu.tabs b.st.mem)
  zeros : ∀ c, c < 131463 → OneCpu.wd b.st.mem (kvA + 8 * c) = 0
  image : ∀ i, i < 8192 → OneCpu.wd b.st.mem (kvA + 8 * (131463 + i)) = img i
  idt : b.idtr = ⟨W S.main, 4095⟩
theorem image_size (img : Nat → Nat) : (intOfZ (AST.init_data_list_size (kernelV img).gvar_init)).toNat = kvS := by
  rw [kernelV_init, size_cons, ints_size, space, iz, imgL_len]; rfl
/-- the name of the kernel's structure is this number -/
theorem heart_nat : posToNat heart = posToNat (kid (L0 ()) 1) := by unfold heart; rw [show compile halt TrapC.progT = some (L0 ()) from clightOf_ok (L0.eq ())]; rfl
theorem shown_image {mm : Word → BitVec 8} {img : Nat → Nat} (hi : ∀ i, i < 8192 → img i < 2 ^ 64) : ∀ (n s a : Nat), s + n ≤ 8192 → (∀ i, s ≤ i → i < s + n → rdN mm 8 (W (a + 8 * (i - s))) = img i) → Linked.Shown mm ((List.range' s n).map fun i => .Init_int64 (L (img i))) a
  | 0, _, _, _, _ => trivial
  | n + 1, s, a, h, k => by
    refine ⟨?_, shown_image hi n (s + 1) (a + 8) (by omega) fun i h1 h2 => ?_⟩
    · have := k s (Nat.le_refl _) (by omega)
      rw [Nat.sub_self, Nat.mul_zero, Nat.add_zero] at this
      rw [this, uL]
      have := hi s (by omega)
      omega
    · have := k i (by omega) (by omega)
      rwa [show a + 8 + 8 * (i - (s + 1)) = a + 8 * (i - s) by omega]
theorem start_shown {S : Spots} {img : Nat → Nat} {b : Proc} (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (H : Start S img b) : Linked.Shown b.st.mem (kernelV img).gvar_init kvA := by
  refine ⟨fun j h => ?_, ?_⟩
  · have h : j < 1051704 := h
    have z := H.zeros (j / 8) (by omega)
    have := rd_byte b.st.mem 8 (W (kvA + 8 * (j / 8))) (j % 8) (by omega)
    rw [show rdN b.st.mem 8 (W (kvA + 8 * (j / 8))) = 0 from z, W_add, show kvA + 8 * (j / 8) + j % 8 = kvA + j by omega, Nat.zero_div, Nat.zero_mod] at this
    exact BitVec.eq_of_toNat_eq this.symm
  · show Linked.Shown b.st.mem ((List.range 8192).map _) (kvA + 1051704)
    rw [List.range_eq_range']
    exact shown_image hi 8192 0 _ (by decide) fun i _ h => by
      have := H.image i (by omega)
      rwa [show kvA + 1051704 + 8 * (i - 0) = kvA + 8 * (131463 + i) by omega]
section
variable {cf : Config.CompilerConfig} {N : Nat} {img : Nat → Nat} {p : X86.Asm.program} {S : Spots} {b : Proc}
/-- **The start-up code at the linker's addresses is where `KernelCalled.lean` begins**: from a state as `Start` says, with the code that `Spots.whole` lists, all hypotheses of `kernel_called` hold; and compiled code writes only to its stack and to the kernel's structure with the image -/
theorem linked_waits_at (ok : S.Fine N) (fa : @Fair S.stop p) (Ck : Checks cf N img p) (ld : Loads.loadable p = true) (F : Linked.fits S.T kvA (kvA + kvS) p = true) (G : S.gatesOK (posToNat (kid (L0 ()) 1)) p = true)
    (V : ∀ id v, (id, AST.globdef.Gvar v) ∈ p.prog_defs → v.gvar_init = (kernelV img).gvar_init) (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (H : Start S img b) :
    ∃ sb sym ent C cc gate m0 a a1, @WaitsAt S.stop (OneCpu.tabs b.st.mem) (S.u ok) (S.y ok) (S.code ok p) p N S.hi (Linked.okA S.hi N kvA (kvA + kvS)) (Linked.okA S.hi N kvA (kvA + kvS)) sb sym ent C cc gate m0 (Linked.adr S.T) a a1 b := by
  letI := S.stop
  have kv := OneCpu.kv_num
  obtain ⟨m0, hm⟩ := Loads.has_memory ld
  obtain ⟨sb, hs⟩ := Loads.main_there ld
  have mb : mainB p = sb := by unfold mainB; rw [hs]; rfl
  obtain ⟨t1, t2, t3⟩ := ok.table
  have o1 := ok.own; have o2 := ok.all; have o3 := ok.int; have o4 := ok.ksp; have o5 := ok.sep; have o6 := ok.ss.at
  have stn : (End.stop).toNat = S.ss.at 2 := W_nat (by have := o6 2; omega)
  have ka : kvA = KV + 16777184 := rfl
  have ks : kvS = 1117240 := rfl
  have fr : Linked.free S.T (End.stop).toNat = true := by
    have := ok.free
    unfold Linked.free at this ⊢
    rw [stn]
    simp only [List.all_cons, Bool.and_eq_true] at this
    exact this.2.2.2
  have P := Linked.plan_of F t1 t2 ld hm hs (by omega) (by omega) fr
  -- what the table says of a definition
  have gt : ∀ {b g}, Genv.find_def (Ge p) b = some g → ∃ id, p.prog_defs[posToNat b - 1]? = some (id, g) ∧ S.gatesOK (posToNat (kid (L0 ()) 1)) p = true ∧ (((id, g), Linked.tb S.T b) ∈ p.prog_defs.zip S.T) := fun {b g} h => by
    obtain ⟨id, e', _, e⟩ := Linked.at_def F h
    exact ⟨id, e, G, List.mem_of_getElem? (i := posToNat b - 1) (List.getElem?_zip_eq_some.2 ⟨e, e'⟩)⟩
  have D : Same (Linked.adr S.T) m0 b.st.mem := Linked.shown_same F ld hm fun c v h => by
    obtain ⟨id, e', q, e⟩ := Linked.at_def F h
    rw [V id v (List.mem_of_getElem? e)]
    unfold Linked.fitD at q
    simp only [Bool.and_eq_true, decide_eq_true_eq] at q
    have sz : (intOfZ (AST.init_data_list_size v.gvar_init)).toNat = kvS := by rw [V id v (List.mem_of_getElem? e)]; exact image_size img
    have q1 := q.1.1.2; have q2 := q.1.2; have q3 := q.2
    unfold Place.top at q3
    rw [q1, sz] at q3
    simp only [List.sum_cons, List.sum_nil] at q3
    have : Linked.base S.T c = kvA := by unfold Linked.base; omega
    rw [this]; exact start_shown hi H
  obtain ⟨Lo, Me, Ga⟩ := Loads.load_in Ck.covered ld hm P fa D
  -- the code
  have ulen : ∀ i ∈ ucode, (OneCpu.tr (S.u ok) i).isSome = true := by
    intro i m
    have : ∀ i ∈ ucode, (OneCpu.tr Trap.Entry.UserCode.ulay0 i).isSome = true := by decide +kernel
    have := this i m
    revert this; cases i with
    | old i => cases i <;> exact id
    | _ => exact id
  have all1 : ∀ {j : Nat} {t}, S.T[j]? = some t → KV ≤ t.1 ∧ t.top + 16 ≤ KV + 2 ^ 30 := fun {j t} h => by
    have := List.all_eq_true.1 t3 t (List.mem_of_getElem? h)
    simpa only [Bool.and_eq_true, decide_eq_true_eq] using this
  have blk : ∀ {j : Nat} {t}, S.T[j]? = some t → Linked.tb S.T (posOfNat (j + 1)) = t := fun {j t} h => by unfold Linked.tb; rw [posToNat_posOfNat (Nat.succ_pos _), Nat.succ_sub_one, h]; rfl
  have W0 : Linked.Whole (S.whole ok p) := by
    have own : ∀ {t : Place} {n} {l : List XOp}, Own t n → l.length = n → l.length ≤ t.2.length ∧ t.2.all (fun n => decide (0 < n)) = true ∧ t.top < 2 ^ 64 := fun {t n l} h e => ⟨by rw [h.1, e]; exact Nat.le_refl _, h.2.1, by have := h.2.2.2; omega⟩
    intro x m
    unfold Spots.whole at m
    rcases List.mem_cons.1 m with rfl | m
    · exact own ok.us (by rw [List.length_map]; exact OneCpu.ucode_len)
    rcases List.mem_cons.1 m with rfl | m
    · exact own ok.ps (by rw [List.length_map]; decide)
    rcases List.mem_cons.1 m with rfl | m
    · exact own ok.ss rfl
    obtain ⟨j, h1, h2⟩ := Linked.pieces_mem _ _ _ m
    have b1 := all1 h1
    rw [h2, Nat.zero_add, List.length_map, mb]
    by_cases ne : Loads.body p (posOfNat (j + 1)) = []
    · have e0 : Loads.flat p sb (Linked.base S.T) (Linked.off S.T) (Linked.adr S.T) (posOfNat (j + 1)) = [] := by unfold Loads.flat; rw [ne]; rfl
      rw [e0]
      refine ⟨Nat.zero_le _, ?_, by omega⟩
      -- data, or nothing
      have F' := F
      unfold Linked.fits at F'
      simp only [Bool.and_eq_true, decide_eq_true_eq] at F'
      obtain ⟨l, _⟩ := List.getElem?_eq_some_iff.1 h1
      have q := List.all_eq_true.1 F'.1.2 _ (List.mem_of_getElem? (i := j) (a := (p.prog_defs[j]'(F'.1.1 ▸ l), x.1)) (List.getElem?_zip_eq_some.2 ⟨List.getElem?_eq_getElem (F'.1.1 ▸ l), h1⟩))
      unfold Linked.fitD at q
      split at q
      · rw [Bool.and_eq_true] at q; exact q.2
      · rw [List.isEmpty_iff.1 q]; rfl
      · next v hv =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at q
        have sz : (intOfZ (AST.init_data_list_size v.gvar_init)).toNat = kvS := by
          rw [V (p.prog_defs[j]'(F'.1.1 ▸ l)).1 v (by rw [← hv]; exact List.getElem_mem _)]; exact image_size img
        rw [q.1.1.2, sz]; rfl
    · obtain ⟨_, h3, h4⟩ := Linked.at_fun F hs ne
      rw [blk h1] at h3 h4
      exact ⟨by rw [Loads.flat_size ((Loads.bodies ld).2 _), h3]; exact Nat.le_refl _, h4, by omega⟩
  have Sp : Linked.sepAll ((S.whole ok p).map (·.1)) = true := by
    unfold Spots.whole
    simp only [List.map_cons, Linked.pieces_places]
    exact ok.code
  have cu : ∀ {x}, x ∈ S.whole ok p → ∀ {j o}, x.2[j]? = some o → S.code ok p (W (x.1.at j)) = some (o, W (x.1.at (j + 1))) := fun m _ _ h => Linked.codeOf_at W0 Sp m h
  have m1 : (S.us, ucode.map fun i => (OneCpu.tr (S.u ok) i).getD .cld) ∈ S.whole ok p := List.mem_cons_self
  have m2 : (S.ps, pcode.map (OneCpu.trp (S.u ok) (S.y ok))) ∈ S.whole ok p := List.mem_cons_of_mem _ List.mem_cons_self
  have m3 : (S.ss, [XOp.op (.lea .q rsp ⟨none, none, W S.hi⟩), .op (.call (W (Linked.base S.T (mainB p))))]) ∈ S.whole ok p := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have C0 : Loads.C p sb (Linked.base S.T) (Linked.off S.T) sb Ptrofs.zero = W (Linked.base S.T sb) := by
    have z0 : (bvp Ptrofs.zero).toNat = 0 := by rw [show bvp Ptrofs.zero = 0#64 from bv_zero (n := 64)]; rfl
    unfold Loads.C Loads.before; rw [z0]; exact congrArg W (congrArg (Linked.base S.T sb + ·) (P.zero sb))
  have fn : ∀ {fb}, Loads.body p fb ≠ [] → S.T[posToNat fb - 1]? = some (Linked.tb S.T fb) := fun ne => (Linked.at_fun F hs ne).1
  refine ⟨sb, _, _, _, _, _, m0, W S.ss.1, W (S.ss.at 1), hs, hm, Lo, Me, Ga, H.ip, ?_, ?_, ?_, H.prog, H.df, H.cr3, H.tab, fun k h1 h2 => ?_, ⟨fun a h => ?_, fun a h => ?_, fun a h => ?_⟩, fun a o n h => ?_, fun q i h => ?_, ⟨fun q i h => ?_, rfl⟩, fun a ef h => ?_, fun a h => ?_, ?_, Nat.le_refl _, o1.2.2.2, fun b h => ?_, ?_, H.idt⟩
  · have := cu m3 (j := 0) rfl
    rwa [show Place.at S.ss 0 = S.ss.1 by unfold Place.at; simp] at this
  · rw [C0, ← mb]; exact cu m3 (j := 1) rfl
  · have a0 := o6 0; have a1 := o6 1
    rw [show Place.at S.ss 0 = S.ss.1 by unfold Place.at; simp] at a0
    rw [W_nat (by omega), W_nat (by omega)]; omega
  · unfold OneCpu.tabs; rw [if_pos (by omega)]
  · have := of_decide_eq_true h; komega
  · have := of_decide_eq_true h; komega
  · cases c : Loads.code p sb (Linked.base S.T) (Linked.off S.T) (Linked.adr S.T) a with
    | none => exact absurd c h
    | some x =>
      obtain ⟨fb, j, a3, l, ne⟩ := Loads.code_at ld P c
      have a1 := all1 (fn ne)
      have : (Linked.tb S.T fb).top + 16 ≤ KV + 2097152 := by
        have q := ne
        unfold Loads.body at q
        split at q
        · next f hf =>
          obtain ⟨id, _, _, m⟩ := gt (Linked.fun_def hf)
          have q := List.all_eq_true.1 G _ m
          simp only [Bool.and_eq_true, decide_eq_true_eq] at q
          exact q.2
        · exact absurd rfl q
      unfold Linked.room at l; unfold Place.top at this a1
      have b1 : (Linked.base S.T fb + j) + 16 ≤ KV + 2097152 := Nat.le_trans (by unfold Linked.base; omega) this
      have b2 : KV ≤ Linked.base S.T fb + j := Nat.le_trans a1.1 (Nat.le_add_right _ _)
      rw [a3, W_nat (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ 16) b1) (by decide))]; exact ⟨b2, b1⟩
  · -- compiled code
    obtain ⟨fb, j, a3, l⟩ := Loads.code_no h
    have ne := Loads.flat_body l
    have e := List.getElem?_eq_getElem l
    have e2 := Loads.code_is P (Loads.bodies ld).2 e
    rw [← a3, h] at e2
    have e2 := Option.some.inj e2
    have t := fn ne
    have p1 := posToNat_positive fb
    have ln : (Linked.tb S.T fb).2 ≠ [] := fun q => by
      have := (Linked.at_fun F hs ne).2.1
      rw [q, ← Loads.flat_size (base := Linked.base S.T) (off := Linked.off S.T) (adr0 := Linked.adr S.T) ((Loads.bodies ld).2 _)] at this
      exact Nat.not_lt_zero _ (this ▸ l)
    have m := Linked.mem_pieces (fun i => (Loads.flat p (mainB p) (Linked.base S.T) (Linked.off S.T) (Linked.adr S.T) (posOfNat (i + 1))).map XOp.op) S.T 0 _ t ln
    have := cu (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m))) (j := j) (o := .op o) (by
      dsimp only
      rw [Nat.zero_add, show posToNat fb - 1 + 1 = posToNat fb by omega, posOfNat_posToNat, mb, List.getElem?_map, e, ← (Prod.mk.inj e2).1]; rfl)
    rw [a3, (Prod.mk.inj e2).2]; exact this
  · have s := ulen i (List.mem_of_getElem? h)
    obtain ⟨o, e⟩ := Option.isSome_iff_exists.1 s
    exact ⟨o, e, cu m1 (j := q) (by dsimp only; rw [List.getElem?_map, h]; show some ((OneCpu.tr (S.u ok) i).getD _) = _; rw [e]; rfl)⟩
  · exact cu m2 (j := q) (by dsimp only; rw [List.getElem?_map, h]; rfl)
  · obtain ⟨b, a1, hf⟩ := Loads.gate_no h
    obtain ⟨id, _, _, m⟩ := gt (Linked.fun_def hf)
    have q := List.all_eq_true.1 G _ m
    simp only [Bool.and_eq_true] at q
    have q := q.2
    rw [a1]
    have e1 : putF ≠ userF := fun e => by injection e with _ e; exact put_user ▸ e
    have e2 : getF ≠ userF := fun e => by injection e with _ e; exact get_user ▸ e
    have e3 : getF ≠ putF := fun e => by injection e with _ e; exact get_put ▸ e
    have e4 : restF ≠ userF := fun e => by injection e with _ e; exact rest_user ▸ e
    have e5 : restF ≠ putF := fun e => by injection e with _ e; exact rest_put ▸ e
    have e6 : restF ≠ getF := fun e => by injection e with _ e; exact rest_get ▸ e
    rcases ours_is Ck.ours hf with rfl | rfl | rfl | rfl
    · rw [if_pos rfl, decide_eq_true_eq] at q
      exact ⟨fun _ => congrArg W q, fun e => absurd e.symm e1, fun e => absurd e.symm e2, fun e => absurd e.symm e4⟩
    · rw [if_neg e1, if_pos rfl, decide_eq_true_eq] at q
      exact ⟨fun e => absurd e e1, fun _ => congrArg W q, fun e => absurd e.symm e3, fun e => absurd e.symm e5⟩
    · rw [if_neg e2, if_neg e3, if_pos rfl, decide_eq_true_eq] at q
      exact ⟨fun e => absurd e e2, fun e => absurd e e3, fun _ => congrArg W q, fun e => absurd e.symm e6⟩
    · rw [if_neg e4, if_neg e5, if_neg e6, decide_eq_true_eq] at q
      exact ⟨fun e => absurd e e4, fun e => absurd e e5, fun e => absurd e e6, fun _ => congrArg W q⟩
  · have h : S.int - 96 ≤ a.toNat ∧ a.toNat < S.int ∨ S.ksp ≤ a.toNat ∧ a.toNat < S.ksp + 8 := of_decide_eq_true h
    exact decide_eq_false (by omega)
  · show S.lo + N ≤ S.hi; omega
  · obtain ⟨g, e⟩ := Linked.sym_at h
    have F' := F
    unfold Linked.fits at F'
    simp only [Bool.and_eq_true, decide_eq_true_eq] at F'
    obtain ⟨l, _⟩ := List.getElem?_eq_some_iff.1 e
    have e' : S.T[posToNat b - 1]? = some (Linked.tb S.T b) := by unfold Linked.tb; rw [List.getElem?_eq_getElem (F'.1.1 ▸ l)]; rfl
    have q := List.all_eq_true.1 G _ (List.mem_of_getElem? (i := posToNat b - 1) (a := ((heart, g), Linked.tb S.T b)) (List.getElem?_zip_eq_some.2 ⟨e, e'⟩))
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at q
    rcases q.1 with q | q
    · exact absurd heart_nat q
    · exact congrArg W q
  · -- nothing is behind the `call`
    cases c : S.code ok p End.stop with
    | none => rfl
    | some x =>
      obtain ⟨y, my, y1, y2⟩ := Linked.codeOf_some W0 (a := End.stop) (l := S.whole ok p) (by show S.code ok p _ ≠ none; rw [c]; nofun)
      rw [stn] at y1 y2
      have fr := ok.free
      have : y.1 ∈ S.us :: S.ps :: S.ss :: S.T := by
        unfold Spots.whole at my
        rcases List.mem_cons.1 my with rfl | my
        · exact List.mem_cons_self
        rcases List.mem_cons.1 my with rfl | my
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        rcases List.mem_cons.1 my with rfl | my
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
        obtain ⟨j, h1, _⟩ := Linked.pieces_mem _ _ _ my
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_of_getElem? h1)))
      have := List.all_eq_true.1 fr _ this
      simp only [Bool.or_eq_true, decide_eq_true_eq] at this
      omega
theorem linked_waits (ok : S.Fine N) (fa : @Fair S.stop p) (Ck : Checks cf N img p) (ld : Loads.loadable p = true) (F : Linked.fits S.T kvA (kvA + kvS) p = true) (G : S.gatesOK (posToNat (kid (L0 ()) 1)) p = true)
    (V : ∀ id v, (id, AST.globdef.Gvar v) ∈ p.prog_defs → v.gvar_init = (kernelV img).gvar_init) (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (H : Start S img b) : @Waits_ S.stop (OneCpu.tabs b.st.mem) (S.u ok) (S.y ok) (S.code ok p) p N b :=
  let ⟨sb, sym, ent, C, cc, gate, m0, a, a1, Q⟩ := linked_waits_at ok fa Ck ld F G V hi H
  ⟨_, _, _, sb, sym, ent, C, cc, gate, m0, _, a, a1, Q⟩
end
end KernelRuns
#print axioms KernelRuns.linked_waits
