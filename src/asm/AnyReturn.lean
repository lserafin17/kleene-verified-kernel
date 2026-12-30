-- SPDX-License-Identifier: LicenseRef-INRIA-CompCert
/-
  Compiled code uses a return address for nothing but returning.

  CompCert's semantics counts instructions, so its return addresses are not the numbers that `call` pushes, and compiled code could load and use them like any other pointer.  `Any.semantics` is CompCert's assembly semantics, but in the place for the return address each frame shows something else,
  whatever a function `sh` says: another number, or nothing defined.  `any_iff`: a compiled program does exactly the same on it.  That isn't true of every assembly program (`Peek.tells` in `PlainCalls.lean`).

    Part 1  the machine                                    Part 5  from Mach to the machine: `ma_step`
    Part 2  which instructions the compiler makes          Part 6  from Linear to Mach: `stacking`
    Part 3  steps inside a function                        Part 7  the whole compiler
    Part 4  rsp stays                                      Part 8  `any_correct`, `any_iff`

  The proof rests on this: CompCert's proof of the pass that lays out frames asks nothing of a return address but that it fits into 64 bits.
  This file depends on code under INRIA's non-commercial license (see ../README.md).  The theorems made by `transplant` are proofs of CompCert4Lean with some definitions exchanged, checked again by Lean's kernel; see `Transplant.lean`.
-/
import StackBound
import Transplant
set_option linter.unusedVariables false
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace AnyReturn
open CompCert4Lean CompCert4Lean.Common CompCert4Lean.Common.AST CompCert4Lean.Common.Events
open CompCert4Lean.Common.Globalenvs CompCert4Lean.Common.Smallstep CompCert4Lean.Common.Memory CompCert4Lean.Common.Values
open CompCert4Lean.Lib.Integers
open CompCert4Lean.Foundation.Numbers.Rocq.Coq (intOfZ Z)
open CompCert4Lean.X86.Asm (instruction regset)
open StackBound (ASt AGe size)

/-! ## Part 1. The machine -/
/-- a frame: its block and its size; `w`, what the place for the return address shows; `p`, where the function returns to -/
structure Fr where
  b : Values.block
  sz : Z
  w : val
  p : val
/-- a state: that of CompCert's semantics, the frames that there are, the last one first, and whether a return address is on the stack above them -/
structure VSt where
  t : Bool
  L : List Fr
  rs : regset
  m : mem
def last : List Fr → val
  | [] => Vnullptr
  | e :: _ => .Vptr e.b Ptrofs.zero
def used : List Fr → Int
  | [] => 0
  | e :: L => size e.sz + used L
/-- whether an instruction finds a return address on the stack above the last frame, and whether it leaves one there -/
def mode : instruction → Option (Bool × Bool)
  | .Pallocframe .. | .Pfreeframe .. => none
  | .Pcall_s .. | .Pcall_r .. => some (false, true)
  | .Pjmp_s .. | .Pjmp_r .. => some (true, true)
  | .Pret => some (true, false)
  | _ => some (false, false)
/-- the next instruction is `i`, at the place `o` of the function `f` -/
def Now (ge : AGe) (rs : regset) (b : Values.block) (o : ptrofs) (f : X86.Asm.function) (i : instruction) : Prop :=
  rs .PC = .Vptr b o ∧ Genv.find_funct_ptr ge b = some (.Internal f) ∧ X86.Asm.find_instr (Ptrofs.unsigned o) f.fn_code = some i
/-- after `sub` and `add` nothing is known of the flags -/
def noflags (rs : regset) : regset := X86.Asm.undef_regs [.CR .ZF, .CR .CF, .CR .PF, .CR .SF, .CR .OF] rs
section
variable (cfg : Config.CompilerConfig) (xi : ExternalCalls.ExternalCalls) (ext : external_function → Int) (sh : Z → val → val) (N : Int)
/-- **CompCert's assembly semantics, but the place for the return address shows something else.**  When a function makes its frame, of size `sz`, and is to return to `p`, then `sh sz p` is written where CompCert has the return address.  Compiled code can read it there.
    When the frame goes, that has to be there still, and the function returns to `p`.  Making and removing a frame spoils the flags.
    Besides, the machine is stuck if a function doesn't begin with its frame, if another frame than the last one is removed or rsp isn't the last frame afterwards, if anything else changes rsp, if a function returns or jumps to another before its frame is gone, and if more than `N` bytes are in use -/
inductive VStep (ge : AGe) : VSt → trace → VSt → Prop
  | go {a b L rs m t rs' m' fb o f i} : Now ge rs fb o f i → mode i = some (a, b) → (a = false → L ≠ []) → X86.Asm.step cfg xi ge (.State rs m) t (.State rs' m') → rs' (.IR .RSP) = rs (.IR .RSP) → VStep ge ⟨a, L, rs, m⟩ t ⟨b, L, rs', m'⟩
  | push {L rs m rs' m' fb o f sz ra link} : Now ge rs fb o f (.Pallocframe sz ra link) → size sz + used L ≤ N →
      X86.Asm.exec_instr ge f (.Pallocframe sz ra link) (X86.Asm.Pregmap.set .RA (sh sz (rs .RA)) rs) m = .Next rs' m' → VStep ge ⟨true, L, rs, m⟩ E0 ⟨false, ⟨m.nextblock, sz, sh sz (rs .RA), rs .RA⟩ :: L, noflags rs', m'⟩
  | pop {b sz w p L rs m rs' m' fb o f ra link} : Now ge rs fb o f (.Pfreeframe sz ra link) →
      X86.Asm.exec_instr ge f (.Pfreeframe sz ra link) rs m = .Next rs' m' → Val.lessdef w (rs' .RA) → rs' (.IR .RSP) = last L → VStep ge ⟨false, ⟨b, sz, w, p⟩ :: L, rs, m⟩ E0 ⟨true, L, noflags (X86.Asm.Pregmap.set .RA p rs'), m'⟩
  | ext {L rs m t rs' m' b ef} : rs .PC = .Vptr b Ptrofs.zero → Genv.find_funct_ptr ge b = some (.External ef) → used L + ext ef ≤ N → X86.Asm.step cfg xi ge (.State rs m) t (.State rs' m') → rs' (.IR .RSP) = rs (.IR .RSP) → VStep ge ⟨true, L, rs, m⟩ t ⟨false, L, rs', m'⟩
def Any.semantics (p : X86.Asm.program) : Smallstep.semantics :=
  Semantics (VStep cfg xi ext sh N) (fun s => ∃ m0, Genv.init_mem p = some m0 ∧ s = ⟨true, [], X86.Asm.initial_regset p, m0⟩) (fun s r => s.t = false ∧ s.L = [] ∧ X86.Asm.final_state (.State s.rs s.m) r) (Genv.globalenv p)
end
/-- what may be shown: anything that fits into 64 bits; but 0 for `main`, which returns to 0 in CompCert's semantics -/
structure Fine (sh : Z → val → val) : Prop where
  ty : ∀ z v, Val.has_type (sh z v) Tptr
  null : ∀ z, sh z Vnullptr = Vnullptr

/-! ## Part 2. Which instructions the compiler makes from which -/
/-- calls, returns, and the making and removing of frames; a label is only there to have the form of `is_label` -/
def special (_ : X86.Asm.label) : instruction → Bool
  | .Pallocframe .. | .Pfreeframe .. | .Pcall_s .. | .Pcall_r .. | .Pjmp_s .. | .Pjmp_r .. | .Pret => true
  | _ => false
theorem quiet_mode {l i} (h : special l i = false) : mode i = some (false, false) := by cases i <;> first | rfl | cases h
transplant CompCert4Lean.X86.Asmgenproof.transl_cond_label under CompCert4Lean as cond_quiet [CompCert4Lean.X86.Asm.is_label => special]
transplant CompCert4Lean.X86.Asmgenproof.transl_op_label under CompCert4Lean as op_quiet [CompCert4Lean.X86.Asm.is_label => special]
transplant CompCert4Lean.X86.Asmgenproof.transl_load_label under CompCert4Lean as load_quiet [CompCert4Lean.X86.Asm.is_label => special]
transplant CompCert4Lean.X86.Asmgenproof.transl_store_label under CompCert4Lean as store_quiet [CompCert4Lean.X86.Asm.is_label => special]
transplant CompCert4Lean.X86.Asmgenproof.loadind_label under CompCert4Lean as loadind_quiet [CompCert4Lean.X86.Asm.is_label => special]
transplant CompCert4Lean.X86.Asmgenproof.storeind_label under CompCert4Lean as storeind_quiet [CompCert4Lean.X86.Asm.is_label => special]
abbrev ACode := List instruction
/-- `c` is `k` with instructions in front of it, none of which is special -/
def Before (k c : ACode) : Prop := ∃ pre : ACode, c = pre ++ k ∧ ∀ i ∈ pre, mode i = some (false, false)
theorem Before.refl (k : ACode) : Before k k := ⟨[], rfl, nofun⟩
theorem Before.cons {k c i} (h : Before k c) (q : mode i = some (false, false)) : Before k (i :: c) := by
  obtain ⟨p, rfl, a⟩ := h
  exact ⟨i :: p, rfl, fun j m => by cases m with | head => exact q | tail _ m => exact a j m⟩
theorem Before.trans {a b c} (h : Before b c) (g : Before a b) : Before a c := by
  obtain ⟨p, rfl, x⟩ := h; obtain ⟨q, rfl, y⟩ := g
  exact ⟨p ++ q, by simp, fun j m => by rcases List.mem_append.1 m with m | m; exact x j m; exact y j m⟩
/-- the code behind the first special instruction -/
def behind : ACode → Option ACode
  | [] => none
  | i :: c => if special .xH i then some c else behind c
theorem behind_short : ∀ {c r}, behind c = some r → r.length < c.length
  | i :: c, r, h => by
    unfold behind at h
    split at h
    · cases h; simp
    · have := behind_short h; simp only [List.length_cons]; omega
theorem behind_long {k r} : ∀ {p : ACode}, behind (p ++ k) = some r → (∃ i ∈ p, special .xH i = true) → k.length ≤ r.length
  | [], _, h => by obtain ⟨_, m, _⟩ := h; cases m
  | i :: p, h, g => by
    simp only [List.cons_append, behind] at h
    split at h
    · cases h; simp
    · next n =>
      obtain ⟨j, m, s⟩ := g
      cases m with
      | head => exact absurd s n
      | tail _ m => exact behind_long h ⟨j, m, s⟩
theorem tail_app {A : Type} {k c : List A} (h : Lib.Coqlib.is_tail k c) : ∃ p, c = p ++ k := by
  induction h with
  | refl => exact ⟨[], rfl⟩
  | cons i _ ih => obtain ⟨p, rfl⟩ := ih; exact ⟨i :: p, rfl⟩
/-- the form in which the carried over lemmas say it -/
theorem before_of {k c : ACode} (f : ACode → Option ACode) (hf : ∀ c, f c = behind c) (h : Lib.Coqlib.is_tail k c ∧ f c = f k) : Before k c := by
  obtain ⟨p, rfl⟩ := tail_app h.1
  have h := h.2
  rw [hf, hf] at h
  refine ⟨p, rfl, fun i m => ?_⟩
  cases s : special .xH i with
  | false => exact quiet_mode s
  | true =>
    exfalso
    cases e : behind (p ++ k) with
    | none =>
      have : ∀ {p : ACode}, i ∈ p → behind (p ++ k) ≠ none := by
        intro p m
        induction p with
        | nil => cases m
        | cons j p ih =>
          simp only [List.cons_append, behind]
          split
          · simp
          · next n => cases m with | head => exact absurd s n | tail _ m => exact ih m
      exact this m e
    | some r =>
      have a := behind_long e ⟨i, m, s⟩
      rw [e] at h
      have := behind_short h.symm
      omega
theorem read_find (f : X86.Asm.label → ACode → Option ACode) (h0 : f .xH [] = none) (h1 : ∀ i c, f .xH (i :: c) = if special .xH i then some c else f .xH c) : ∀ c, f .xH c = behind c
  | [] => h0
  | i :: c => by rw [h1]; unfold behind; rw [read_find f h0 h1 c]
open CompCert4Lean.X86.Asmgen (transl_code transl_instr transf_function)
abbrev MI := Backend.Mach.instruction
/-- the instructions of Mach that stay in their function, but for calls of built-in functions -/
def internal : MI → Bool
  | .Mcall .. | .Mtailcall .. | .Mreturn | .Mbuiltin .. => false
  | _ => true
/-- the first instruction of a longer code -/
theorem Before.head {k c : ACode} {i} (h : Before k (i :: c)) (l : k.length < (i :: c).length) : mode i = some (false, false) ∧ Before k c := by
  obtain ⟨p, e, q⟩ := h
  cases p with
  | nil => have e : i :: c = k := e; subst e; exact absurd l (Nat.lt_irrefl _)
  | cons j p => have e : i :: c = j :: (p ++ k) := e; cases e; exact ⟨q _ List.mem_cons_self, p, rfl, fun i m => q i (List.mem_cons_of_mem _ m)⟩
theorem jcc_before (xc lb k) : Before k (X86.Asmgen.mk_jcc xc lb k) := by
  cases xc with
  | Cond_base c => exact (Before.refl k).cons rfl
  | Cond_or a b => exact ((Before.refl k).cons rfl).cons rfl
  | Cond_and a b => exact (Before.refl k).cons rfl
/-- **What is made from such an instruction has no call and no return, and neither makes nor removes a frame** -/
theorem instr_before {f i ep k c} (q : internal i = true) (h : transl_instr f i ep k = .OK c) : Before k c := by
  cases i with
  | Mgetstack o ty d => exact before_of _ (read_find _ rfl fun _ _ => rfl) ⟨(loadind_quiet _ _ _ _ _ _ h).1, (loadind_quiet _ _ _ _ _ _ h).2 .xH⟩
  | Msetstack s o ty => exact before_of _ (read_find _ rfl fun _ _ => rfl) ⟨(storeind_quiet _ _ _ _ _ _ h).1, (storeind_quiet _ _ _ _ _ _ h).2 .xH⟩
  | Mgetparam o ty d =>
    have L : ∀ {b o ty d k c}, X86.Asmgen.loadind b o ty d k = .OK c → Before k c := fun h => before_of _ (read_find _ rfl fun _ _ => rfl) ⟨(loadind_quiet _ _ _ _ _ _ h).1, (loadind_quiet _ _ _ _ _ _ h).2 .xH⟩
    cases ep with
    | true => exact L h
    | false => obtain ⟨k1, a, b⟩ := StackBound.bind_ok h; exact (L b).trans (L a)
  | Mop o a d => exact before_of _ (read_find _ rfl fun _ _ => rfl) ⟨(op_quiet _ _ _ _ _ h).1, (op_quiet _ _ _ _ _ h).2 .xH⟩
  | Mload ch a l d => exact before_of _ (read_find _ rfl fun _ _ => rfl) ⟨(load_quiet _ _ _ _ _ _ h).1, (load_quiet _ _ _ _ _ _ h).2 .xH⟩
  | Mstore ch a l d => exact before_of _ (read_find _ rfl fun _ _ => rfl) ⟨(store_quiet _ _ _ _ _ _ h).1, (store_quiet _ _ _ _ _ _ h).2 .xH⟩
  | Mlabel l => cases h; exact (Before.refl k).cons rfl
  | Mgoto l => cases h; exact (Before.refl k).cons rfl
  | Mcond co a l => exact (before_of _ (read_find _ rfl fun _ _ => rfl) ⟨(cond_quiet _ _ _ _ h).1, (cond_quiet _ _ _ _ h).2 .xH⟩).trans (jcc_before _ _ _)
  | Mjumptable a t => obtain ⟨r, _, b⟩ := StackBound.bind_ok h; cases b; exact (Before.refl k).cons rfl
  | Mcall | Mtailcall | Mbuiltin | Mreturn => cases q

/-! ## Part 3. Steps inside a function -/
/-- the next instruction is none of the special ones -/
def Quiet (ge : AGe) (s : ASt) : Prop := ∃ rs m b o f i, s = .State rs m ∧ Now ge rs b o f i ∧ mode i = some (false, false)
/-- steps with such instructions, in the form of CompCert's `plus` -/
def plusQ {G S : Type} (step : G → S → trace → S → Prop) (ge : G) (s : S) (t : trace) (s' : S) : Prop :=
  plus (fun ge s t s' => step ge s t s' ∧ ∀ (g : G = AGe) (h : S = ASt), Quiet (g ▸ ge) (h ▸ s)) ge s t s'
section
variable {cfg : Config.CompilerConfig} {xi : ExternalCalls.ExternalCalls} {prog : Backend.Mach.program} {tprog : X86.Asm.program}
open Backend.Asmgenproof0 (exec_straight transl_code_at_pc match_stack agree code_tail)
open X86.Asmgenproof (match_prog match_states)
theorem straight_len {ge fn c rs m c' rs' m'} (h : exec_straight ge fn c rs m c' rs' m') : (show ACode from c').length < (show ACode from c).length := by
  induction h with
  | exec_straight_one => exact Nat.lt_succ_self _
  | exec_straight_step _ _ _ _ _ _ _ _ _ _ _ _ ih => exact Nat.lt_succ_of_lt ih
theorem quiet_step {ge : AGe} {fn : X86.Asm.function} {i rs m rs' m' b o c} (pc : rs .PC = .Vptr b o) (hf : Genv.find_funct_ptr ge b = some (.Internal fn)) (ht : code_tail (Ptrofs.unsigned o) fn.fn_code (i :: c)) (q : mode i = some (false, false))
    (h : X86.Asm.exec_instr ge fn i rs m = .Next rs' m') : X86.Asm.step cfg xi ge (.State rs m) E0 (.State rs' m') ∧ ∀ (g : AGe = AGe) (e : ASt = ASt), Quiet (g ▸ ge) (e ▸ .State rs m) :=
  have n := Backend.Asmgenproof0.find_instr_tail fn.fn_code i c _ ht
  ⟨.exec_step_internal b o fn i _ _ _ _ pc hf n h, fun _ _ => ⟨rs, m, b, o, fn, i, rfl, ⟨pc, hf, n⟩, q⟩⟩
theorem quiet_straight {ge : AGe} {fn c rs m c' rs' m'} (h : exec_straight ge fn c rs m c' rs' m') (l : Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.le (Lib.Coqlib.list_length_z fn.fn_code) Ptrofs.max_unsigned) :
    ∀ {b o}, rs .PC = .Vptr b o → Genv.find_funct_ptr ge b = some (.Internal fn) → code_tail (Ptrofs.unsigned o) fn.fn_code c → Before c' c → plusQ (X86.Asm.step cfg xi) ge (.State rs m) E0 (.State rs' m') := by
  induction h with
  | exec_straight_one i c rs1 m1 rs2 m2 hs hp => exact fun pc hf ht B => plus_one _ _ _ _ _ _ _ (quiet_step pc hf ht (B.head (Nat.lt_succ_self _)).1 hs)
  | exec_straight_step i c rs1 m1 rs2 m2 c' rs3 m3 hs hp h ih =>
    intro b o pc hf ht B
    obtain ⟨q, B⟩ := B.head (Nat.lt_succ_of_lt (straight_len h))
    have pc2 : rs2 .PC = .Vptr b (Ptrofs.add o Ptrofs.one) := hp.trans (by rw [show rs1 _ = _ from pc]; rfl)
    exact plus_left' _ _ _ _ _ E0 _ E0 _ _ (quiet_step pc hf ht q hs) (ih pc2 hf (Backend.Asmgenproof0.code_tail_next_int _ _ _ _ l ht) B) rfl
/-- `exec_straight_steps` of CompCert's proof, with more in the result -/
theorem straight_quiet : ∀ (cfg : Config.CompilerConfig) (xi : ExternalCalls.ExternalCalls) (prog : Backend.Mach.program) (tprog : X86.Asm.program), match_prog prog tprog →
    ∀ (s : List Backend.Mach.stackframe) (fb : Values.block) (f : Backend.Mach.function) (rs1 : regset) (i : MI), internal i = true → ∀ (c : Backend.Mach.code) (ep : Bool) (tf : X86.Asm.function) (tc : X86.Asm.code) (m1' m2 m2' : mem) (sp : val) (ms2 : Backend.Mach.regset),
      match_stack (Genv.globalenv prog) s → Mem.extends m2 m2' → Genv.find_funct_ptr (Genv.globalenv prog) fb = some (.Internal f) → transl_code_at_pc (Genv.globalenv prog) (rs1 .PC) fb f (i :: c) ep tf tc →
      (∀ (k c' : X86.Asm.code), transl_instr f i ep k = .OK c' → ∃ rs2, exec_straight (Genv.globalenv tprog) tf c' rs1 m1' k rs2 m2' ∧ agree ms2 sp rs2 ∧ (X86.Asmgen.it1_is_parent ep i = true → rs2 (.IR .RAX) = Backend.Mach.parent_sp s)) →
      ∃ st', plusQ (X86.Asm.step cfg xi) (Genv.globalenv tprog) (.State rs1 m1') E0 st' ∧ match_states prog (.State s fb sp c ms2 m2) st' := by
  intro cfg xi prog tprog M s fb f rs1 i q c ep tf tc m1' m2 m2' sp ms2 hs hx hf at_ h
  generalize pc : rs1 .PC = v at at_
  cases at_ with
  | intro _ o _ _ _ _ _ hf' ht hc htl =>
    have hc0 := hc
    change CompCert4Lean.Common.Errors.bind (transl_code f c (X86.Asmgen.it1_is_parent ep i)) (transl_instr f i ep) = .OK tc at hc
    obtain ⟨k, hk, hi⟩ := CompCert4Lean.Common.Errors.bind_inversion _ _ _ _ _ hc
    obtain ⟨rs2, e, ag, ax⟩ := h k tc hi
    have l := X86.Asmgenproof.transf_function_no_overflow f tf ht
    have hf2 := X86.Asmgenproof.functions_transl prog tprog M fb f tf hf' ht
    refine ⟨.State rs2 m2', quiet_straight e l pc hf2 htl (instr_before q hi), .match_states_intro _ _ _ _ _ _ _ _ _ _ tf k hs hf' hx ?_ ag ax⟩
    exact X86.Asmgenproof.exec_straight_at prog tprog M fb f (i :: c) ep tf tc c _ k rs1 m1' rs2 m2' (pc ▸ .intro fb o f (i :: c) ep tf tc hf' ht hc0 htl) hk e
end
transplant CompCert4Lean.X86.Asmgenproof.simulation_label_case under CompCert4Lean.X86.Asmgenproof as sim_label [CompCert4Lean.Common.Smallstep.plus => plusQ, CompCert4Lean.X86.Asmgenproof.exec_straight_steps @ 10 => straight_quiet]
transplant CompCert4Lean.X86.Asmgenproof.simulation_getstack_case under CompCert4Lean.X86.Asmgenproof as sim_getstack [CompCert4Lean.Common.Smallstep.plus => plusQ, CompCert4Lean.X86.Asmgenproof.exec_straight_steps @ 10 => straight_quiet]
transplant CompCert4Lean.X86.Asmgenproof.simulation_setstack_case under CompCert4Lean.X86.Asmgenproof as sim_setstack [CompCert4Lean.Common.Smallstep.plus => plusQ, CompCert4Lean.X86.Asmgenproof.exec_straight_steps @ 10 => straight_quiet]
transplant CompCert4Lean.X86.Asmgenproof.simulation_getparam_case under CompCert4Lean.X86.Asmgenproof as sim_getparam [CompCert4Lean.Common.Smallstep.plus => plusQ, CompCert4Lean.X86.Asmgenproof.exec_straight_steps @ 10 => straight_quiet]
transplant CompCert4Lean.X86.Asmgenproof.simulation_op_case under CompCert4Lean.X86.Asmgenproof as sim_op [CompCert4Lean.Common.Smallstep.plus => plusQ, CompCert4Lean.X86.Asmgenproof.exec_straight_steps @ 10 => straight_quiet]
transplant CompCert4Lean.X86.Asmgenproof.simulation_load_case under CompCert4Lean.X86.Asmgenproof as sim_load [CompCert4Lean.Common.Smallstep.plus => plusQ, CompCert4Lean.X86.Asmgenproof.exec_straight_steps @ 10 => straight_quiet]
transplant CompCert4Lean.X86.Asmgenproof.simulation_store_case under CompCert4Lean.X86.Asmgenproof as sim_store [CompCert4Lean.Common.Smallstep.plus => plusQ, CompCert4Lean.X86.Asmgenproof.exec_straight_steps @ 10 => straight_quiet]
transplant CompCert4Lean.X86.Asmgenproof.simulation_cond_false_case under CompCert4Lean.X86.Asmgenproof as sim_cond_false [CompCert4Lean.Common.Smallstep.plus => plusQ, CompCert4Lean.X86.Asmgenproof.exec_straight_steps @ 10 => straight_quiet]
/-- one step, in the form of `plus` -/
def one {G S : Type} (step : G → S → trace → S → Prop) (ge : G) (s : S) (t : trace) (s' : S) : Prop := step ge s t s'
theorem one_one (G S : Type) (step : G → S → trace → S → Prop) (ge : G) (s : S) (t : trace) (s' : S) (h : step ge s t s') : one step ge s t s' := h
transplant CompCert4Lean.X86.Asmgenproof.simulation_goto_case under CompCert4Lean.X86.Asmgenproof as sim_goto [CompCert4Lean.Common.Smallstep.plus => one, CompCert4Lean.Common.Smallstep.plus_one => one_one]
transplant CompCert4Lean.X86.Asmgenproof.simulation_jumptable_case under CompCert4Lean.X86.Asmgenproof as sim_jumptable [CompCert4Lean.Common.Smallstep.plus => one, CompCert4Lean.Common.Smallstep.plus_one => one_one]
transplant CompCert4Lean.X86.Asmgenproof.simulation_builtin_case under CompCert4Lean.X86.Asmgenproof as sim_builtin [CompCert4Lean.Common.Smallstep.plus => one, CompCert4Lean.Common.Smallstep.plus_one => one_one]
transplant CompCert4Lean.X86.Asmgenproof.simulation_call_case under CompCert4Lean.X86.Asmgenproof as sim_call [CompCert4Lean.Common.Smallstep.plus => one, CompCert4Lean.Common.Smallstep.plus_one => one_one]
transplant CompCert4Lean.X86.Asmgenproof.simulation_external_case under CompCert4Lean.X86.Asmgenproof as sim_external [CompCert4Lean.Common.Smallstep.plus => one, CompCert4Lean.Common.Smallstep.plus_one => one_one]
transplant CompCert4Lean.X86.Asmgenproof.simulation_return_case under CompCert4Lean.X86.Asmgenproof as sim_return [CompCert4Lean.Common.Smallstep.plus => one]
transplant CompCert4Lean.X86.Asmgenproof.simulation_args_lessdef under CompCert4Lean.X86.Asmgenproof as args_lessdef [CompCert4Lean.Common.Smallstep.plus => one]
section
variable {cfg : Config.CompilerConfig} {xi : ExternalCalls.ExternalCalls} {prog : Backend.Mach.program} {tprog : X86.Asm.program}
open Backend.Asmgenproof0 (exec_straight transl_code_at_pc match_stack agree code_tail)
open X86.Asmgenproof (match_prog match_states)
open X86.Asmgenproof1 (eval_extcond)
/-- a conditional jump that is taken -/
theorem jump_quiet {ge : AGe} {fn : X86.Asm.function} {xc lb k rs m b o rs3} (l : Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.le (Lib.Coqlib.list_length_z fn.fn_code) Ptrofs.max_unsigned) (hf : Genv.find_funct_ptr ge b = some (.Internal fn))
    (pc : rs .PC = .Vptr b o) (ht : code_tail (Ptrofs.unsigned o) fn.fn_code (X86.Asmgen.mk_jcc xc lb k)) (e : eval_extcond xc rs = some true)
    (g : X86.Asm.goto_label fn lb rs m = .Next rs3 m) (g' : ∃ rs3', X86.Asm.goto_label fn lb (X86.Asm.nextinstr rs) m = .Next rs3' m ∧ rs3' = rs3) : plusQ (X86.Asm.step cfg xi) ge (.State rs m) E0 (.State rs3 m) := by
  cases xc with
  | Cond_base c =>
    refine plus_one _ _ _ _ _ _ _ (quiet_step pc hf ht rfl ?_)
    dsimp only [X86.Asm.exec_instr]; rw [show X86.Asm.eval_testcond c rs = some true from e]; exact g
  | Cond_and c1 c2 =>
    refine plus_one _ _ _ _ _ _ _ (quiet_step pc hf ht rfl ?_)
    dsimp only [X86.Asm.exec_instr]
    dsimp only [eval_extcond] at e
    cases e1 : X86.Asm.eval_testcond c1 rs with
    | none => rw [e1] at e; cases e
    | some x => cases e2 : X86.Asm.eval_testcond c2 rs with
      | none => rw [e1, e2] at e; cases e
      | some y => rw [e1, e2] at e; cases x <;> cases y <;> first | (cases e; done) | exact g
  | Cond_or c1 c2 =>
    dsimp only [eval_extcond] at e
    cases e1 : X86.Asm.eval_testcond c1 rs with
    | none => rw [e1] at e; cases e
    | some x => cases e2 : X86.Asm.eval_testcond c2 rs with
      | none => rw [e1, e2] at e; cases e
      | some y =>
        rw [e1, e2] at e
        cases x with
        | true =>
          refine plus_one _ _ _ _ _ _ _ (quiet_step pc hf ht rfl ?_)
          dsimp only [X86.Asm.exec_instr]; rw [e1]; exact g
        | false =>
          cases y with
          | false => cases e
          | true =>
            obtain ⟨_, g', rfl⟩ := g'
            have pc2 : X86.Asm.nextinstr rs .PC = .Vptr b (Ptrofs.add o Ptrofs.one) := by show Val.offset_ptr (rs .PC) _ = _; rw [pc]; rfl
            refine plus_two _ _ _ _ _ E0 (.State (X86.Asm.nextinstr rs) m) E0 _ _ (quiet_step pc hf ht rfl ?_) (quiet_step pc2 hf (Backend.Asmgenproof0.code_tail_next_int _ _ _ _ l ht) rfl ?_) rfl
            · dsimp only [X86.Asm.exec_instr]; rw [e1]
            · dsimp only [X86.Asm.exec_instr]; rw [X86.Asmgenproof1.eval_testcond_nextinstr, e2]; exact g'
theorem goto_next {fn : X86.Asm.function} {lb rs m rs' b o} (pc : rs .PC = .Vptr b o) (g : X86.Asm.goto_label fn lb rs m = .Next rs' m) : X86.Asm.goto_label fn lb (X86.Asm.nextinstr rs) m = .Next rs' m := by
  unfold X86.Asm.goto_label at g ⊢
  have pc2 : X86.Asm.Pregmap.get .PC (X86.Asm.nextinstr rs) = .Vptr b (Ptrofs.add o Ptrofs.one) := by show Val.offset_ptr (rs .PC) _ = _; rw [pc]; rfl
  rw [show X86.Asm.Pregmap.get .PC rs = .Vptr b o from pc] at g
  rw [pc2]
  dsimp only at g ⊢
  split at g
  · cases g
  · next p e =>
    cases g
    refine congrArg (X86.Asm.outcome.Next · m) (funext fun r => ?_)
    cases r <;> rfl
theorem sim_cond_true (M : match_prog prog tprog) {st fb sp f co a lb c c' rs m} (e : X86.Op.eval_condition co (a.map rs) m = some true) (hf : Genv.find_funct_ptr (Genv.globalenv prog) fb = some (.Internal f)) (hl : Backend.Mach.find_label lb f.fn_code = some c')
    {s} (h : match_states prog (.State st fb sp (.Mcond co a lb :: c) rs m) s) : ∃ s', plusQ (X86.Asm.step cfg xi) (Genv.globalenv tprog) s E0 s' ∧ match_states prog (.State st fb sp c' (Backend.Mach.undef_regs (X86.Machregs.destroyed_by_cond co) rs) m) s' := by
  cases h with
  | match_states_intro _ _ _ _ ep _ _ mm r f' tf tc hs hf' hx at_ ag ax =>
    cases hf.symm.trans hf'
    have et := X86.Op.eval_condition_lessdef co _ _ true m mm (args_lessdef rs sp r ag a) hx e
    generalize pc : r .PC = v at at_
    cases at_ with
    | intro _ o _ _ _ _ _ _ ht hc htl =>
      change CompCert4Lean.Common.Errors.bind (transl_code f c (X86.Asmgen.it1_is_parent ep (.Mcond co a lb))) (transl_instr f (.Mcond co a lb) ep) = .OK tc at hc
      obtain ⟨k, hk, hi⟩ := CompCert4Lean.Common.Errors.bind_inversion _ _ _ _ _ hc
      obtain ⟨r2, ex, hc2, ho⟩ := X86.Asmgenproof1.transl_cond_correct (Genv.globalenv tprog) tf co a _ tc r mm hi
      rw [et] at hc2
      have l := X86.Asmgenproof.transf_function_no_overflow f tf ht
      have hf2 := X86.Asmgenproof.functions_transl prog tprog M fb f tf hf ht
      obtain ⟨o', pc', htl'⟩ := Backend.Asmgenproof0.exec_straight_steps_2 _ _ _ _ _ _ _ _ ex l fb o pc hf2 htl
      obtain ⟨tc', r3, g, at3, ot⟩ := X86.Asmgenproof.find_label_goto_label prog f tf lb r2 mm c' fb o' hf ht pc' hl
      have B : Before (X86.Asmgen.mk_jcc (X86.Asmgen.testcond_for_condition co) lb k) tc := before_of _ (read_find _ rfl fun _ _ => rfl) ⟨(cond_quiet _ _ _ _ hi).1, (cond_quiet _ _ _ _ hi).2 .xH⟩
      refine ⟨.State r3 mm, ?_, .match_states_intro _ _ _ _ _ _ _ _ _ _ tf tc' hs hf hx at3 ?_ nofun⟩
      · exact plus_star_trans _ _ _ _ _ E0 _ E0 _ _ (quiet_straight ex l pc hf2 htl B) (plus_star _ _ _ _ _ _ _ (jump_quiet l hf2 pc' htl' hc2.1 g ⟨_, goto_next pc' g, rfl⟩)) rfl
      · refine Backend.Asmgenproof0.agree_undef_regs rs sp _ r r3 ag fun q d _ => ?_
        rw [ot q (by rintro rfl; cases d)]; exact ho q d
end

/-! ## Part 4. rsp stays -/
def notsp : X86.Asm.ireg → Bool | .RSP => false | _ => true
/-- where a built-in function puts its result -/
def spares : builtin_res X86.Asm.preg → Bool
  | .BR (.IR .RSP) => false
  | .BR _ | .BR_none => true
  | .BR_splitlong a b => spares a && spares b
/-- the instruction doesn't write to rsp; the two for frames are looked at elsewhere -/
def still : instruction → Bool
  | .Pmov_rr d _ | .Pmovl_ri d _ | .Pmovq_ri d _ | .Pmov_rs d _ | .Pmovl_rm d _ | .Pmovq_rm d _ | .Pmovzb_rr d _ | .Pmovzb_rm d _ | .Pmovsb_rr d _ | .Pmovsb_rm d _ | .Pmovzw_rr d _ | .Pmovzw_rm d _ | .Pmovsw_rr d _ | .Pmovsw_rm d _
  | .Pmovzl_rr d _ | .Pmovsl_rr d _ | .Pmovls_rr d | .Pcvttsd2si_rf d _ | .Pcvttss2si_rf d _ | .Pcvttsd2sl_rf d _ | .Pcvttss2sl_rf d _ | .Pleal d _ | .Pleaq d _ | .Pnegl d | .Pnegq d | .Paddl_ri d _ | .Paddq_ri d _ | .Psubl_rr d _ | .Psubq_rr d _
  | .Pimull_rr d _ | .Pimulq_rr d _ | .Pimull_ri d _ | .Pimulq_ri d _ | .Pandl_rr d _ | .Pandq_rr d _ | .Pandl_ri d _ | .Pandq_ri d _ | .Porl_rr d _ | .Porq_rr d _ | .Porl_ri d _ | .Porq_ri d _ | .Pxorl_r d | .Pxorq_r d | .Pxorl_rr d _ | .Pxorq_rr d _
  | .Pxorl_ri d _ | .Pxorq_ri d _ | .Pnotl d | .Pnotq d | .Psall_rcl d | .Psalq_rcl d | .Psall_ri d _ | .Psalq_ri d _ | .Pshrl_rcl d | .Pshrq_rcl d | .Pshrl_ri d _ | .Pshrq_ri d _ | .Psarl_rcl d | .Psarq_rcl d | .Psarl_ri d _ | .Psarq_ri d _ | .Pshld_ri d _ _
  | .Prorl_ri d _ | .Prorq_ri d _ | .Pcmov _ d _ | .Psetcc _ d | .Pmov_rm_a d _ => notsp d
  | .Pbuiltin _ _ r => spares r
  | _ => true
abbrev spOf (rs : regset) : val := rs (.IR .RSP)
theorem sp_set {rs : regset} {r v} (h : r ≠ .IR .RSP) : spOf (X86.Asm.Pregmap.set r v rs) = spOf rs := by
  show X86.Asm.Pregmap.set r v rs (.IR .RSP) = _
  unfold X86.Asm.Pregmap.set
  split
  · exact absurd (Eq.symm ‹_›) h
  · rfl
theorem sp_reg {rs : regset} {d v} (h : notsp d = true) : spOf (X86.Asm.Pregmap.set (.IR d) v rs) = spOf rs := sp_set fun e => by cases e; cases h
theorem sp_next (rs : regset) : spOf (X86.Asm.nextinstr rs) = spOf rs := rfl
theorem sp_nf (rs : regset) : spOf (X86.Asm.nextinstr_nf rs) = spOf rs := rfl
theorem sp_goto {f l rs m rs' m'} (h : X86.Asm.goto_label f l rs m = .Next rs' m') : spOf rs' = spOf rs := by
  unfold X86.Asm.goto_label at h
  split at h
  · cases h
  · split at h
    · cases h; rfl
    · cases h
theorem sp_ints (x y : val) (rs : regset) (m : mem) : spOf (X86.Asm.compare_ints x y rs m) = spOf rs := rfl
theorem sp_longs (x y : val) (rs : regset) (m : mem) : spOf (X86.Asm.compare_longs x y rs m) = spOf rs := rfl
theorem sp_floats (x y : val) (rs : regset) : spOf (X86.Asm.compare_floats x y rs) = spOf rs := by cases x <;> cases y <;> rfl
theorem sp_floats32 (x y : val) (rs : regset) : spOf (X86.Asm.compare_floats32 x y rs) = spOf rs := by cases x <;> cases y <;> rfl
theorem sp_load {ge ch m a rs d rs' m'} (h : X86.Asm.exec_load ge ch m a rs d = .Next rs' m') (n : d ≠ .IR .RSP) : spOf rs' = spOf rs := by
  unfold X86.Asm.exec_load at h
  split at h
  · cases h; exact (sp_nf _).trans (sp_set n)
  · cases h
theorem sp_store {ge ch m a rs r l rs' m'} (h : X86.Asm.exec_store ge ch m a rs r l = .Next rs' m') (n : ∀ rs : regset, spOf (X86.Asm.undef_regs l rs) = spOf rs) : spOf rs' = spOf rs := by
  unfold X86.Asm.exec_store at h
  split at h
  · cases h; exact (sp_nf _).trans (n _)
  · cases h
theorem notsp_ne {d} (h : notsp d = true) : X86.Asm.preg.IR d ≠ .IR .RSP := fun e => by cases e; cases h
theorem still_sp {ge f i rs m rs' m'} (h : X86.Asm.exec_instr ge f i rs m = .Next rs' m') (s : still i = true) (q : mode i ≠ none) : spOf rs' = spOf rs := by
  cases i <;> simp only [X86.Asm.exec_instr] at h
  all_goals first
    | (cases h; done)
    | exact absurd rfl q
    | exact sp_goto h
    | exact sp_load h (notsp_ne s)
    | exact sp_load h nofun
    | exact sp_store h (fun _ => rfl)
    | (cases h; first
        | rfl
        | exact sp_reg s
        | exact sp_longs _ _ _ _
        | exact sp_floats _ _ _
        | exact sp_floats32 _ _ _)
    | (repeat' first | exact sp_goto h | exact (sp_goto h).trans rfl | split at h) <;> first
      | (cases h; done)
      | (cases h; first | rfl | exact sp_reg s)
theorem sp_res : ∀ {r : builtin_res X86.Asm.preg} {v rs}, spares r = true → spOf (X86.Asm.set_res r v rs) = spOf rs
  | .BR r, v, rs, h => sp_set fun e => by subst e; cases h
  | .BR_none, _, _, _ => rfl
  | .BR_splitlong a b, v, rs, h => by
    rw [show spares (.BR_splitlong a b) = (spares a && spares b) from rfl, Bool.and_eq_true] at h
    exact (sp_res h.2).trans (sp_res h.1)
theorem step_sp {cfg xi} {ge : AGe} {rs m t rs' m' b o f i} (h : X86.Asm.step cfg xi ge (.State rs m) t (.State rs' m')) (n : Now ge rs b o f i) (s : still i = true) (q : mode i ≠ none) : spOf rs' = spOf rs := by
  obtain ⟨n1, n2, n3⟩ := n
  cases h with
  | exec_step_internal b' o' f' i' _ _ _ _ h1 h2 h3 h4 => cases n1.symm.trans h1; cases n2.symm.trans h2; cases n3.symm.trans h3; exact still_sp h4 s q
  | exec_step_builtin b' o' f' ef args res _ _ vargs _ v _ _ h1 h2 h3 h4 h5 h6 =>
    cases n1.symm.trans h1; cases n2.symm.trans h2; cases n3.symm.trans h3; subst h6
    refine (sp_nf _).trans ((sp_res s).trans ?_)
    exact Backend.Asmgenproof0.undef_regs_other _ _ _ fun r m => by obtain ⟨x, _, rfl⟩ := List.mem_map.1 m; exact (Backend.Asmgenproof0.preg_of_not_SP x).symm
  | exec_step_external b' ef args res _ _ _ rs' m2 h1 h2 => cases n1.symm.trans h1; cases n2.symm.trans h2
/-- the computed check: no instruction of the program but the two for frames writes to rsp -/
def stills (p : X86.Asm.program) : Bool := p.prog_defs.all fun d => match d.2 with | .Gfun (.Internal f) => (StackBound.body f).all still | _ => true
theorem stills_at {p b f} (h : stills p = true) (hf : Genv.find_funct_ptr (Genv.globalenv p) b = some (.Internal f)) : ∀ i ∈ StackBound.body f, still i = true := by
  obtain ⟨id, m⟩ := Genv.find_funct_ptr_inversion _ _ _ _ _ hf
  exact List.all_eq_true.1 (List.all_eq_true.1 h _ m)

/-! ## Part 5. From Mach to the machine

Mach, the language before assembly, has the return addresses in a list, and writes the one on top into each new frame.  `Shown` relates three lists: `s`, in which each return address is what the machine shows; `s'`, the same with the real ones; and the frames of the machine. -/
section
abbrev MSt := Backend.Mach.state
abbrev MFr := Backend.Mach.stackframe
abbrev MGe := StackBound.MGe
open Backend.Mach (parent_sp parent_ra)
inductive Shown (ge : MGe) : List MFr → List MFr → List Fr → Prop
  | nil : Shown ge [] [] []
  | cons {s s' L fb f stk w p c} : Shown ge s s' L → Genv.find_funct_ptr ge fb = some (.Internal f) →
      Shown ge (.Stackframe fb (.Vptr stk Ptrofs.zero) w c :: s) (.Stackframe fb (.Vptr stk Ptrofs.zero) p c :: s') (⟨stk, f.fn_stacksize, parent_ra s, parent_ra s'⟩ :: L)
theorem Shown.sp {ge s s' L} (h : Shown ge s s' L) : parent_sp s = parent_sp s' := by cases h <;> rfl
theorem Shown.last {ge s s' L} (h : Shown ge s s' L) : parent_sp s' = last L := by cases h <;> rfl
theorem Shown.used {ge s s' L} (h : Shown ge s s' L) : used L = StackBound.usedS ge s := by
  induction h with
  | nil => rfl
  | cons h f ih => unfold AnyReturn.used StackBound.usedS; rw [ih, StackBound.frame_eq f]; exact Int.add_comm _ _
open X86.Asmgenproof (match_prog match_states)
variable {cfg : Config.CompilerConfig} {xi : ExternalCalls.ExternalCalls} {ext : external_function → Int} {sh : Z → val → val} {N : Int} {c : ident → Int} {prog : Backend.Mach.program} {tprog : X86.Asm.program}
/-- **A state of Mach that shows other return addresses, and one of the machine.**  With the real return addresses put back, they are related as in CompCert's proof -/
inductive MA (prog : Backend.Mach.program) : MSt → VSt → Prop
  | state {s s' L fb f stk c ms m rs mm} : Shown (Genv.globalenv prog) s s' L → Genv.find_funct_ptr (Genv.globalenv prog) fb = some (.Internal f) → match_states prog (.State s' fb (.Vptr stk Ptrofs.zero) c ms m) (.State rs mm) →
      MA prog (.State s fb (.Vptr stk Ptrofs.zero) c ms m) ⟨false, ⟨stk, f.fn_stacksize, parent_ra s, parent_ra s'⟩ :: L, rs, mm⟩
  | call {s s' L fb ms m rs mm} : Shown (Genv.globalenv prog) s s' L → match_states prog (.Callstate s' fb ms m) (.State rs mm) → MA prog (.Callstate s fb ms m) ⟨true, L, rs, mm⟩
  | ret {s s' L ms m rs mm} : Shown (Genv.globalenv prog) s s' L → match_states prog (.Returnstate s' ms m) (.State rs mm) → MA prog (.Returnstate s ms m) ⟨false, L, rs, mm⟩
abbrev MStep (cfg : Config.CompilerConfig) (xi : ExternalCalls.ExternalCalls) (prog : Backend.Mach.program) := StackBound.MStep cfg xi prog
/-- an instruction that stays in its function doesn't care about the return addresses, neither about those that a call would store -/
theorem other_stack {r1 r2 : Backend.Mach.function → Backend.Mach.code → ptrofs → Prop} {ge : MGe} {s s' fb sp i k ms m t S'} (h : Backend.Mach.step cfg xi r1 ge (.State s fb sp (i :: k) ms m) t S') (q : internal i = true ∨ ∃ ef a r, i = .Mbuiltin ef a r) (e : parent_sp s = parent_sp s') :
    ∃ k' ms' m', S' = .State s fb sp k' ms' m' ∧ Backend.Mach.step cfg xi r2 ge (.State s' fb sp (i :: k) ms m) t (.State s' fb sp k' ms' m') := by
  cases h with
  | exec_Mlabel => exact ⟨_, _, _, rfl, .exec_Mlabel _ _ _ _ _ _ _⟩
  | exec_Mgetstack _ _ _ _ _ _ _ _ _ _ h => exact ⟨_, _, _, rfl, .exec_Mgetstack _ _ _ _ _ _ _ _ _ _ h⟩
  | exec_Msetstack _ _ _ _ _ _ _ _ _ _ _ h h' => exact ⟨_, _, _, rfl, .exec_Msetstack _ _ _ _ _ _ _ _ _ _ _ h h'⟩
  | exec_Mgetparam _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 => exact ⟨_, _, _, rfl, .exec_Mgetparam _ _ _ _ _ _ _ _ _ _ _ _ h1 (e ▸ h2) (e ▸ h3) h4⟩
  | exec_Mop _ _ _ _ _ _ _ _ _ _ _ h h' => exact ⟨_, _, _, rfl, .exec_Mop _ _ _ _ _ _ _ _ _ _ _ h h'⟩
  | exec_Mload _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 => exact ⟨_, _, _, rfl, .exec_Mload _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3⟩
  | exec_Mstore _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 => exact ⟨_, _, _, rfl, .exec_Mstore _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3⟩
  | exec_Mbuiltin _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 => exact ⟨_, _, _, rfl, .exec_Mbuiltin _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3⟩
  | exec_Mgoto _ _ _ _ _ _ _ _ _ h1 h2 => exact ⟨_, _, _, rfl, .exec_Mgoto _ _ _ _ _ _ _ _ _ h1 h2⟩
  | exec_Mcond_true _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 => exact ⟨_, _, _, rfl, .exec_Mcond_true _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4⟩
  | exec_Mcond_false _ _ _ _ _ _ _ _ _ _ h1 h2 => exact ⟨_, _, _, rfl, .exec_Mcond_false _ _ _ _ _ _ _ _ _ _ h1 h2⟩
  | exec_Mjumptable _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 => exact ⟨_, _, _, rfl, .exec_Mjumptable _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5⟩
  | exec_Mcall | exec_Mtailcall | exec_Mreturn => rcases q with q | ⟨_, _, _, q⟩ <;> cases q
/-- one step whose instruction is known -/
theorem quiet_one (M : match_prog prog tprog) {s fb sp i k ms m f a t a'} (h0 : match_states prog (.State s fb sp (i :: k) ms m) a) (hf : Genv.find_funct_ptr (Genv.globalenv prog) fb = some (.Internal f))
    (g : ∀ p k tc, transl_instr f i p k = .OK tc → ∃ x q, tc = x :: q ∧ mode x = some (false, false)) (h : one (X86.Asm.step cfg xi) (Genv.globalenv tprog) a t a') : plusQ (X86.Asm.step cfg xi) (Genv.globalenv tprog) a t a' := by
  obtain ⟨p, k', tc, tf, r, mm, o, rfl, h1, h2, h3, h4, _, _⟩ := StackBound.next_instr M h0 hf
  obtain ⟨x, q, rfl, md⟩ := g _ _ _ h3
  exact plus_one _ _ _ _ _ _ _ ⟨h, fun _ _ => ⟨r, mm, fb, o, tf, x, rfl, ⟨h1, h2, h4 _ _ rfl⟩, md⟩⟩
/-- **Steps inside a function**: CompCert's simulation, and no instruction on the way is one of the special ones -/
theorem sim_inside (M : match_prog prog tprog) {s fb sp i k ms m t S' a} (h : MStep cfg xi prog (.State s fb sp (i :: k) ms m) t S') (q : internal i = true ∨ ∃ ef a r, i = .Mbuiltin ef a r) (h0 : match_states prog (.State s fb sp (i :: k) ms m) a) :
    ∃ a', plusQ (X86.Asm.step cfg xi) (Genv.globalenv tprog) a t a' ∧ match_states prog S' a' := by
  have hf : ∃ f, Genv.find_funct_ptr (Genv.globalenv prog) fb = some (.Internal f) := by cases h0; exact ⟨_, ‹_›⟩
  obtain ⟨f, hf⟩ := hf
  cases h with
  | exec_Mlabel => exact sim_label cfg xi prog tprog M _ _ _ _ _ _ _ _ h0
  | exec_Mgetstack _ _ _ _ _ _ _ _ _ _ h => exact sim_getstack cfg xi prog tprog M _ _ _ _ _ _ _ _ _ _ h _ h0
  | exec_Msetstack _ _ _ _ _ _ _ _ _ _ _ h h' => subst h'; exact sim_setstack cfg xi prog tprog M _ _ _ _ _ _ _ _ _ _ h _ h0
  | exec_Mgetparam _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 => subst h4; exact sim_getparam cfg xi prog tprog M _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 _ h0
  | exec_Mop _ _ _ _ _ _ _ _ _ _ _ h h' => subst h'; exact sim_op X86.Asmgenproof1.transl_op_correct cfg xi prog tprog M _ _ _ _ _ _ _ _ _ _ h _ h0
  | exec_Mload _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 => subst h3; exact sim_load X86.Asmgenproof1.transl_load_correct cfg xi prog tprog M _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 _ h0
  | exec_Mstore _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 => subst h3; exact sim_store X86.Asmgenproof1.transl_store_correct cfg xi prog tprog M _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 _ h0
  | exec_Mbuiltin _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 =>
    subst h3
    obtain ⟨a', x, y⟩ := sim_builtin cfg xi prog tprog M _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 _ h0
    exact ⟨a', quiet_one M h0 hf (fun _ _ _ e => by cases e; exact ⟨_, _, rfl, rfl⟩) x, y⟩
  | exec_Mgoto _ _ _ _ _ _ _ _ _ h1 h2 =>
    obtain ⟨a', x, y⟩ := sim_goto cfg xi prog tprog M _ _ _ _ _ _ _ _ _ h1 h2 _ h0
    exact ⟨a', quiet_one M h0 hf (fun _ _ _ e => by cases e; exact ⟨_, _, rfl, rfl⟩) x, y⟩
  | exec_Mcond_true _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 => subst h4; exact sim_cond_true M h1 h2 h3 h0
  | exec_Mcond_false _ _ _ _ _ _ _ _ _ _ h1 h2 => subst h2; exact sim_cond_false X86.Asmgenproof1.transl_cond_correct cfg xi prog tprog M _ _ _ _ _ _ _ _ _ h1 _ h0
  | exec_Mjumptable _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 =>
    subst h5
    obtain ⟨a', x, y⟩ := sim_jumptable cfg xi prog tprog M _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 _ h0
    exact ⟨a', quiet_one M h0 hf (fun _ _ _ e => by obtain ⟨_, _, e⟩ := StackBound.bind_ok e; cases e; exact ⟨_, _, rfl, rfl⟩) x, y⟩
  | exec_Mcall | exec_Mtailcall | exec_Mreturn => rcases q with q | ⟨_, _, _, q⟩ <;> cases q
theorem now_mem {ge rs b o f i} (n : Now ge rs b o f i) : i ∈ StackBound.body f := StackBound.find_mem n.2.2
/-- steps inside a function, on the machine -/
theorem quiet_v (T : stills tprog = true) {L : List Fr} (nl : L ≠ []) {a t a'} (h : plusQ (X86.Asm.step cfg xi) (Genv.globalenv tprog) a t a') :
    ∀ {rs m rs' m'}, a = .State rs m → a' = .State rs' m' → plus (VStep cfg xi ext sh N) (Genv.globalenv tprog) ⟨false, L, rs, m⟩ t ⟨false, L, rs', m'⟩ := by
  have go : ∀ {rs m t rs' m'}, X86.Asm.step cfg xi (Genv.globalenv tprog) (.State rs m) t (.State rs' m') → Quiet (Genv.globalenv tprog) (.State rs m) → VStep cfg xi ext sh N (Genv.globalenv tprog) ⟨false, L, rs, m⟩ t ⟨false, L, rs', m'⟩ := by
    rintro rs m t rs' m' h ⟨_, _, b, o, f, i, e, n, q⟩
    cases e
    exact .go n q (fun _ => nl) h (step_sp h n (stills_at T n.2.1 i (now_mem n)) (by rw [q]; nofun))
  intro rs m rs' m' e e'
  cases h with
  | plus_left t1 s2 t2 _ _ a b tr =>
    subst e e'
    obtain ⟨r2, m2⟩ := s2
    refine .plus_left _ t1 ⟨false, L, r2, m2⟩ t2 _ _ (go a.1 (a.2 rfl rfl)) ?_ tr
    clear a tr
    generalize e : X86.Asm.state.State r2 m2 = s at b
    generalize e' : X86.Asm.state.State rs' m' = s' at b
    induction b generalizing r2 m2 with
    | star_refl => cases e; cases e'; exact .star_refl _
    | star_step _ t1 s3 t2 _ _ a _ tr ih =>
      subst e e'
      obtain ⟨r3, m3⟩ := s3
      exact .star_step _ t1 ⟨false, L, r3, m3⟩ t2 _ _ (go a.1 (a.2 rfl rfl)) (ih _ _ rfl rfl) tr
theorem flags_other {rs : regset} {r} (h : ∀ x, r ≠ .CR x) : noflags rs r = rs r := by
  cases r <;> first | rfl | exact absurd rfl (h _)
theorem agree_flags {ms sp rs} (h : Backend.Asmgenproof0.agree ms sp rs) : Backend.Asmgenproof0.agree ms sp (noflags rs) :=
  Backend.Asmgenproof0.agree_undef_nondata_regs ms sp _ rs h fun r m => by simp only [List.mem_cons, List.not_mem_nil, or_false] at m; rcases m with rfl | rfl | rfl | rfl | rfl <;> rfl
/-- **A new frame** -/
theorem v_entry (M : match_prog prog tprog) {s s' L fb ms m rs mm f m1 m2 m3 stk} (S : Shown (Genv.globalenv prog) s s' L) (h0 : match_states prog (.Callstate s' fb ms m) (.State rs mm)) (hf : Genv.find_funct_ptr (Genv.globalenv prog) fb = some (.Internal f))
    (w : parent_ra s = sh f.fn_stacksize (parent_ra s')) (ha : Mem.alloc m .Z0 f.fn_stacksize = (m1, stk)) (h1 : Backend.Mach.store_stack m1 (.Vptr stk Ptrofs.zero) Tptr f.fn_link_ofs (parent_sp s) = some m2)
    (h2 : Backend.Mach.store_stack m2 (.Vptr stk Ptrofs.zero) Tptr f.fn_retaddr_ofs (parent_ra s) = some m3) (room : size f.fn_stacksize + used L ≤ N) :
    ∃ x, VStep cfg xi ext sh N (Genv.globalenv tprog) ⟨true, L, rs, mm⟩ E0 x ∧ MA prog (.State s fb (.Vptr stk Ptrofs.zero) f.fn_code (Backend.Mach.undef_regs X86.Machregs.destroyed_at_function_entry ms) m3) x := by
  cases h0 with
  | match_states_call _ _ _ _ _ _ hs hx ag pc ra =>
    obtain ⟨tf, h3, e⟩ := X86.Asmgenproof.functions_translated prog tprog M fb _ hf
    obtain ⟨g, e1, rfl⟩ : ∃ g, transf_function f = .OK g ∧ tf = .Internal g := by
      unfold X86.Asmgen.transf_fundef transf_partial_fundef at e
      dsimp only at e
      cases q : transf_function f with
      | Error m => rw [q] at e; cases e
      | OK g => rw [q] at e; cases e; exact ⟨g, rfl, rfl⟩
    obtain ⟨k, hk, eb⟩ := StackBound.transf_body e1
    have pc : rs .PC = .Vptr fb Ptrofs.zero := pc
    have ra : rs .RA = parent_ra s' := ra
    have sp : rs (.IR .RSP) = parent_sp s := (ag.agree_sp : rs (.IR .RSP) = _).trans S.sp.symm
    obtain ⟨mm1, a1, x1⟩ := Mem.alloc_extends m mm .Z0 f.fn_stacksize stk m1 .Z0 f.fn_stacksize hx ha (Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.le_refl _) (Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.le_refl _)
    obtain ⟨mm2, a2, x2⟩ := Mem.storev_extends (chunk_of_type Tptr) m1 mm1 _ _ m2 _ _ x1 h1 (.lessdef_refl _) (.lessdef_refl _)
    obtain ⟨mm3, a3, x3⟩ := Mem.storev_extends (chunk_of_type Tptr) m2 mm2 _ _ m3 _ _ x2 h2 (.lessdef_refl _) (.lessdef_refl _)
    have nb : stk = mm.nextblock := (congrArg Prod.snd a1).symm
    have n : Now (Genv.globalenv tprog) rs fb Ptrofs.zero g (.Pallocframe f.fn_stacksize f.fn_retaddr_ofs f.fn_link_ofs) := ⟨pc, h3, by rw [show g.fn_code = _ from eb]; rfl⟩
    let rs1 := X86.Asm.Pregmap.set .RA (sh f.fn_stacksize (rs .RA)) rs
    have st : X86.Asm.exec_instr (Genv.globalenv tprog) g (.Pallocframe f.fn_stacksize f.fn_retaddr_ofs f.fn_link_ofs) rs1 mm = .Next (X86.Asm.nextinstr (X86.Asm.Pregmap.set (.IR .RAX) (rs (.IR .RSP)) (X86.Asm.Pregmap.set (.IR .RSP) (.Vptr stk Ptrofs.zero) rs1))) mm3 := by
      dsimp only [X86.Asm.exec_instr]
      rw [show X86.Asm.Pregmap.get (.IR .RSP) rs1 = parent_sp s from sp, show X86.Asm.Pregmap.get .RA rs1 = parent_ra s from (by rw [w, ← ra]; rfl)]
      rw [a1]
      dsimp only
      rw [show Mem.storev Mptr mm1 (Val.offset_ptr (.Vptr stk Ptrofs.zero) f.fn_link_ofs) (parent_sp s) = some mm2 from a2]
      dsimp only
      rw [show Mem.storev Mptr mm2 (Val.offset_ptr (.Vptr stk Ptrofs.zero) f.fn_retaddr_ofs) (parent_ra s) = some mm3 from a3]
      dsimp only
      rw [sp]
    refine ⟨_, .push n room st, ?_⟩
    rw [ra, ← w, ← nb]
    refine .state S hf (.match_states_intro _ _ _ _ true _ _ _ _ f g k hs hf x3 ?_ ?_ fun _ => ?_)
    · rw [show noflags _ .PC = .Vptr fb (Ptrofs.add Ptrofs.zero Ptrofs.one) from (by show Val.offset_ptr (rs .PC) Ptrofs.one = _; rw [pc]; rfl)]
      refine .intro fb _ f f.fn_code true g k hf e1 hk (Backend.Asmgenproof0.code_tail_next_int g.fn_code Ptrofs.zero (.Pallocframe f.fn_stacksize f.fn_retaddr_ofs f.fn_link_ofs) k (X86.Asmgenproof.transf_function_no_overflow f g e1) ?_)
      rw [show g.fn_code = _ from eb]; exact .base _
    · refine agree_flags (Backend.Asmgenproof0.agree_nextinstr _ _ _ (Backend.Asmgenproof0.agree_undef_regs ms _ _ (X86.Asm.Pregmap.set (.IR .RSP) (.Vptr stk Ptrofs.zero) rs1) _ ?_ fun r d nr => ?_))
      · exact Backend.Asmgenproof0.agree_change_sp ms _ rs1 _ (Backend.Asmgenproof0.agree_set_other _ _ _ .RA _ ag rfl) nofun
      · change r ≠ .IR .RAX ∧ r ≠ .ST0 at nr
        simp [X86.Asm.Pregmap.set, nr.1]
    · exact sp.trans S.sp
/-- **A frame goes**: the first instruction of a return or of a call at the end -/
theorem v_free (M : match_prog prog tprog) {s s' L fb ms m r f k i stk so m' s2} (S : Shown (Genv.globalenv prog) s s' L) (h0 : match_states prog (.State s' fb (.Vptr stk so) (i :: k) ms m) (.State r s2)) (hf : Genv.find_funct_ptr (Genv.globalenv prog) fb = some (.Internal f))
    (g : ∀ p k tc, transl_instr f i p k = .OK tc → ∃ q, tc = .Pfreeframe f.fn_stacksize f.fn_retaddr_ofs f.fn_link_ofs :: q)
    (h1 : Backend.Mach.load_stack m (.Vptr stk so) Tptr f.fn_link_ofs = some (parent_sp s)) (h2 : Backend.Mach.load_stack m (.Vptr stk so) Tptr f.fn_retaddr_ofs = some (parent_ra s)) (h3 : Mem.free m stk .Z0 f.fn_stacksize = some m') :
    ∃ r' mm' o tf p k' q, VStep cfg xi ext sh N (Genv.globalenv tprog) ⟨false, ⟨stk, f.fn_stacksize, parent_ra s, parent_ra s'⟩ :: L, r, s2⟩ E0 ⟨true, L, r', mm'⟩ ∧ Mem.extends m' mm' ∧ Backend.Asmgenproof0.agree ms (parent_sp s') r' ∧ r' .RA = parent_ra s' ∧ Backend.Asmgenproof0.match_stack (Genv.globalenv prog) s' ∧
      r' .PC = .Vptr fb o ∧ Genv.find_funct_ptr (Genv.globalenv tprog) fb = some (.Internal tf) ∧ transl_instr f i p k' = .OK (.Pfreeframe f.fn_stacksize f.fn_retaddr_ofs f.fn_link_ofs :: q) ∧ ∀ x q', q = x :: q' → X86.Asm.find_instr (Ptrofs.unsigned o) tf.fn_code = some x := by
  cases h0 with
  | match_states_intro _ _ _ _ ep _ _ _ _ f' tf tc hs hf' hx at_ ag ax =>
    cases hf.symm.trans hf'
    generalize pc : r .PC = v at at_
    cases at_ with
    | intro _ o _ _ _ _ _ _ ht hc htl =>
      obtain ⟨p, k', hk, hi⟩ := StackBound.transl_cons hc
      obtain ⟨q, rfl⟩ := g _ _ _ hi
      obtain ⟨v1, l1, d1⟩ := Mem.loadv_extends (chunk_of_type Tptr) m s2 _ _ _ hx h1 (.lessdef_refl _)
      obtain ⟨v2, l2, d2⟩ := Mem.loadv_extends (chunk_of_type Tptr) m s2 _ _ _ hx h2 (.lessdef_refl _)
      obtain ⟨mm', f2, x2⟩ := Mem.free_parallel_extends m s2 stk .Z0 f.fn_stacksize m' hx h3
      have e1 : v1 = parent_sp s' := Backend.Asmgenproof0.lessdef_parent_sp _ s' v1 hs (S.sp ▸ d1)
      subst e1
      have l := X86.Asmgenproof.transf_function_no_overflow f tf ht
      have hf2 := X86.Asmgenproof.functions_transl prog tprog M fb f tf hf ht
      have sp : r (.IR .RSP) = .Vptr stk so := ag.agree_sp
      have st : X86.Asm.exec_instr (Genv.globalenv tprog) tf (.Pfreeframe f.fn_stacksize f.fn_retaddr_ofs f.fn_link_ofs) r s2 = .Next (X86.Asm.nextinstr (X86.Asm.Pregmap.set (.IR .RSP) (parent_sp s') (X86.Asm.Pregmap.set .RA v2 r))) mm' := by
        dsimp only [X86.Asm.exec_instr]
        rw [show X86.Asm.Pregmap.get (.IR .RSP) r = .Vptr stk so from sp]
        rw [show Mem.loadv Mptr s2 (Val.offset_ptr (.Vptr stk so) f.fn_retaddr_ofs) = some v2 from l2]
        dsimp only
        rw [show Mem.loadv Mptr s2 (Val.offset_ptr (.Vptr stk so) f.fn_link_ofs) = some (parent_sp s') from l1]
        dsimp only
        rw [show Mem.free s2 stk _ f.fn_stacksize = some mm' from f2]
      have n := Backend.Asmgenproof0.code_tail_next_int _ _ _ _ l htl
      refine ⟨_, mm', Ptrofs.add o Ptrofs.one, tf, ep, k', q, .pop ⟨pc, hf2, Backend.Asmgenproof0.find_instr_tail _ _ _ _ htl⟩ st d2 S.last, x2, ?_, rfl, hs, ?_, hf2, hi, ?_⟩
      · refine agree_flags (Backend.Asmgenproof0.agree_set_other _ _ _ .RA _ (Backend.Asmgenproof0.agree_nextinstr _ _ _ ?_) rfl)
        exact Backend.Asmgenproof0.agree_change_sp ms _ _ _ (Backend.Asmgenproof0.agree_set_other _ _ _ .RA _ ag rfl) (Backend.Asmgenproof0.parent_sp_def _ s' hs)
      · show Val.offset_ptr (r .PC) Ptrofs.one = _; rw [pc]; rfl
      · rintro x q' rfl; exact Backend.Asmgenproof0.find_instr_tail _ _ _ _ n

/-! What the check of `StackBound.lean` says about the callers in Mach stays true from step to step; the return addresses don't occur in it. -/
def Room (c : ident → Int) (N : Int) (ge : MGe) : MSt → Prop
  | .State s b _ l _ _ => StackBound.StackOk c N ge s ∧ StackBound.Runs c N ge b l (StackBound.usedS ge s)
  | .Callstate s b _ _ => StackBound.StackOk c N ge s ∧ ∃ id, Genv.find_symbol ge id = some b ∧ StackBound.usedS ge s + c id ≤ N
  | .Returnstate s _ _ => StackBound.StackOk c N ge s
theorem room_step (M : match_prog prog tprog) (K : StackBound.check c ext N tprog = true) {S t S'} (h : MStep cfg xi prog S t S') (I : Room c N (Genv.globalenv prog) S) : Room c N (Genv.globalenv prog) S' := by
  cases h with
  | exec_Mlabel | exec_Mgetstack | exec_Mgetparam | exec_Mop | exec_Mload | exec_Mcond_false | exec_Msetstack | exec_Mstore | exec_Mbuiltin => exact ⟨I.1, I.2.tail⟩
  | exec_Mgoto _ _ _ _ _ _ _ _ _ hf hj => exact ⟨I.1, I.2.jump hf hj⟩
  | exec_Mcond_true _ _ _ _ _ _ _ _ _ _ _ _ _ hf hj => exact ⟨I.1, I.2.jump hf hj⟩
  | exec_Mjumptable _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hf hj => exact ⟨I.1, I.2.jump hf hj⟩
  | exec_Mcall st fb sp sig ros k rs m f f' ra hc hf hr =>
    refine ⟨⟨I.1, I.2.tail⟩, ?_⟩
    obtain ⟨a, ok, le⟩ := I.2.head M K hf
    cases ros with
    | inl r => exact ok.elim
    | inr j =>
      refine ⟨j, hc, ?_⟩
      have ok : size f.fn_stacksize + c j ≤ a := ok
      show StackBound.usedS _ st + StackBound.frame _ fb + c j ≤ N
      rw [StackBound.frame_eq hf]; omega
  | exec_Mtailcall st fb stk so sig ros k rs m f f' m' hc hf h1 h2 h3 =>
    obtain ⟨a, ok, le⟩ := I.2.head M K hf
    refine ⟨I.1, ?_⟩
    cases ros with
    | inl r => exact ok.elim
    | inr j => exact ⟨j, hc, by have ok : c j ≤ a := ok; omega⟩
  | exec_Mreturn => exact I.1
  | exec_function_internal st fb rs m f m1 m2 m3 stk rs' hf => obtain ⟨J, id, hs, le⟩ := I; exact ⟨J, id, f, hs, hf, fun _ h => h, le⟩
  | exec_function_external => exact I.1
  | exec_return => exact ⟨I.1, I.2⟩
/-- **One step of Mach on the machine.**  If it makes a frame, then the return address on top has to be the one that the machine shows -/
theorem ma_step (M : match_prog prog tprog) (K : StackBound.check c ext N tprog = true) (T : stills tprog = true) {S t S' x} (h : MStep cfg xi prog S t S') (m : MA prog S x) (I : Room c N (Genv.globalenv prog) S)
    (w : ∀ s fb ms m f, S = .Callstate s fb ms m → Genv.find_funct_ptr (Genv.globalenv prog) fb = some (.Internal f) → parent_ra s = sh f.fn_stacksize (x.rs .RA)) :
    (∃ x', plus (VStep cfg xi ext sh N) (Genv.globalenv tprog) x t x' ∧ MA prog S' x') ∨ ((∃ s ms m, S = .Returnstate s ms m) ∧ (∃ s fb sp c ms m, S' = .State s fb sp c ms m) ∧ t = E0 ∧ MA prog S' x) := by
  have inside : ∀ {s fb sp i k ms m}, S = .State s fb sp (i :: k) ms m → (internal i = true ∨ ∃ ef a r, i = .Mbuiltin ef a r) → ∃ x', plus (VStep cfg xi ext sh N) (Genv.globalenv tprog) x t x' ∧ MA prog S' x' := by
    rintro s fb sp i k ms m rfl q
    cases m with
    | state Sh hf h0 =>
      obtain ⟨k', ms', m', rfl, h2⟩ := other_stack h q Sh.sp
      obtain ⟨⟨r2, m2⟩, p, h1⟩ := sim_inside M h2 q h0
      exact ⟨_, quiet_v T (List.cons_ne_nil _ _) p rfl rfl, .state Sh hf h1⟩
  have h' := h
  cases h with
  | exec_Mlabel | exec_Mgetstack | exec_Mgetparam | exec_Mop | exec_Mload | exec_Mcond_false | exec_Msetstack | exec_Mstore | exec_Mgoto | exec_Mcond_true | exec_Mjumptable => exact .inl (inside rfl (.inl rfl))
  | exec_Mbuiltin => exact .inl (inside rfl (.inr ⟨_, _, _, rfl⟩))
  | exec_Mcall st fb sp sig ros k ms m f f' ra hc hf hr =>
    cases m with
    | state Sh hf' h0 =>
      cases hf.symm.trans hf'
      obtain ⟨⟨r2, m2⟩, p, h1⟩ := sim_call cfg xi prog tprog M _ _ _ _ _ _ _ _ _ _ _ hc hf hr _ h0
      obtain ⟨p1, k', tc, tf, r, mm, o, e, a1, a2, a3, a4, ag, _⟩ := StackBound.next_instr M h0 hf
      cases e
      have : ∃ y q, tc = y :: q ∧ mode y = some (false, true) := by
        cases ros with
        | inl r' => obtain ⟨_, _, e⟩ := StackBound.bind_ok a3; cases e; exact ⟨_, _, rfl, rfl⟩
        | inr j => cases a3; exact ⟨_, _, rfl, rfl⟩
      obtain ⟨y, q, rfl, md⟩ := this
      refine .inl ⟨_, plus_one _ _ _ _ _ _ _ (.go ⟨a1, a2, a4 _ _ rfl⟩ md (fun _ => nofun) p ?_), .call (.cons Sh hf) h1⟩
      exact step_sp p ⟨a1, a2, a4 _ _ rfl⟩ (stills_at T a2 y (StackBound.find_mem (a4 _ _ rfl))) (by rw [md]; nofun)
  | exec_Mreturn st fb stk so k ms m f m' hf h1 h2 h3 =>
    cases m with
    | state Sh hf' h0 =>
      cases hf.symm.trans hf'
      obtain ⟨r', mm', o, tf, p, k', q, v, x', ag, ra, hs, pc, h4, h5, h6⟩ := v_free (cfg := cfg) (xi := xi) (ext := ext) (sh := sh) (N := N) M Sh h0 hf (fun _ _ _ e => by cases e; exact ⟨_, rfl⟩) h1 h2 h3
      cases h5
      have n : Now (Genv.globalenv tprog) r' fb o tf .Pret := ⟨pc, h4, h6 _ _ rfl⟩
      refine .inl ⟨_, plus_two _ _ _ _ _ E0 _ E0 _ _ v (.go n rfl nofun (.exec_step_internal fb o tf _ r' mm' _ mm' n.1 n.2.1 n.2.2 rfl) rfl) rfl, .ret Sh ?_⟩
      exact .match_states_return _ _ _ _ _ hs x' (Backend.Asmgenproof0.agree_set_other _ _ _ .PC _ ag rfl) ra
  | exec_Mtailcall st fb stk so sig ros k ms m f f' m' hc hf h1 h2 h3 =>
    cases m with
    | state Sh hf' h0 =>
      cases hf.symm.trans hf'
      obtain ⟨a, ok, _⟩ := I.2.head M K hf
      cases ros with
      | inl r => exact ok.elim
      | inr j =>
        obtain ⟨r', mm', o, tf, p, k', q, v, x', ag, ra, hs, pc, h4, h5, h6⟩ := v_free (cfg := cfg) (xi := xi) (ext := ext) (sh := sh) (N := N) M Sh h0 hf (fun _ _ _ e => by cases e; exact ⟨_, rfl⟩) h1 h2 h3
        cases h5
        have n : Now (Genv.globalenv tprog) r' fb o tf (.Pjmp_s j sig) := ⟨pc, h4, h6 _ _ rfl⟩
        refine .inl ⟨_, plus_two _ _ _ _ _ E0 _ E0 _ _ v (.go n rfl nofun (.exec_step_internal fb o tf _ r' mm' _ mm' n.1 n.2.1 n.2.2 rfl) rfl) rfl, .call Sh ?_⟩
        refine .match_states_call _ _ _ _ _ _ hs x' (Backend.Asmgenproof0.agree_set_other _ _ _ .PC _ ag rfl) ?_ ra
        show Genv.symbol_address (Genv.globalenv tprog) j Ptrofs.zero = _
        have hc : Genv.find_symbol (Genv.globalenv prog) j = some f' := hc
        unfold Genv.symbol_address; rw [X86.Asmgenproof.symbols_preserved prog tprog M, hc]
  | exec_function_internal st fb ms m f m1 m2 m3 stk rs' hf ha h1 h2 hr =>
    subst hr
    cases m with
    | call Sh h0 =>
      have w := w _ _ _ _ _ rfl hf
      have ra := by cases h0 with | match_states_call _ _ _ _ _ _ _ _ _ _ ra => exact ra
      obtain ⟨_, id, i1, le⟩ := I
      have := (StackBound.fun_ok M K i1 hf).2.1
      obtain ⟨x', v, y⟩ := v_entry (cfg := cfg) (xi := xi) (ext := ext) (N := N) M Sh h0 hf (w.trans (congrArg _ ra)) ha h1 h2 (by rw [Sh.used]; omega)
      exact .inl ⟨x', plus_one _ _ _ _ _ _ _ v, y⟩
  | exec_function_external st fb ms m t rs' ef args v m' hf ha hc hr =>
    subst hr
    cases m with
    | call Sh h0 =>
      rename_i s' L r mm
      obtain ⟨⟨r2, m2⟩, p, h1⟩ := sim_external cfg xi prog tprog M _ _ _ _ _ _ _ _ _ hf (Sh.sp ▸ ha) hc _ h0
      obtain ⟨tf, h2, e2⟩ := X86.Asmgenproof.functions_translated prog tprog M fb _ hf
      cases e2
      obtain ⟨_, id, i1, le⟩ := I
      have := of_decide_eq_true (StackBound.check_def K (StackBound.in_defs ((X86.Asmgenproof.symbols_preserved prog tprog M id).trans i1) h2))
      refine .inl ⟨_, plus_one _ _ _ _ _ _ _ (.ext (b := fb) (ef := ef) ?_ h2 (by rw [Sh.used]; omega) p ?_), .ret Sh h1⟩
      · cases h0; assumption
      · cases h0 with | match_states_call _ _ _ _ _ _ _ _ ag _ _ => cases h1 with | match_states_return _ _ _ _ _ _ _ ag' _ => exact (ag'.agree_sp : r2 (.IR .RSP) = _).trans (ag.agree_sp : r (.IR .RSP) = _).symm
  | exec_return s f sp ra k ms m =>
    cases m with
    | ret Sh h0 =>
      cases Sh with
      | cons Sh hf => exact .inr ⟨⟨_, _, _, rfl⟩, ⟨_, _, _, _, _, _, rfl⟩, rfl, .state Sh hf (sim_return prog _ _ _ _ _ _ _ _ h0)⟩
end

/-! ## Part 6. From Linear to Mach

CompCert's proof of the pass that lays out frames relates a call in Linear to one in Mach, and asks nothing of the return address but its type.  So it can be exchanged between the call and the moment in which the new frame is made.  For that one has to know that no frame is made in the middle of the steps that CompCert's theorem gives, about which it says nothing.  `startsE` and `plusE` say it, and the proof is carried over. -/
section
open Backend.Mach (parent_sp parent_ra)
/-- a function has just been called -/
def Called (S : Type) (s : S) : Prop := ∃ (h : S = MSt) (a : List MFr) (b : Values.block) (r : Backend.Mach.regset) (m : mem), cast h s = Backend.Mach.state.Callstate a b r m
theorem called_not {a b sp k r m} : ¬ Called MSt (.State a b sp k r m) := by rintro ⟨h, _, _, _, _, e⟩; cases h; cases e
theorem called_is {a b r m} : Called MSt (.Callstate a b r m) := ⟨rfl, a, b, r, m, rfl⟩
/-- `star` on which no function is called -/
def starE {G S : Type} (step : G → S → trace → S → Prop) (ge : G) (s : S) (t : trace) (s' : S) : Prop := star (fun ge s t s' => step ge s t s' ∧ ¬ Called S s ∧ ¬ Called S s') ge s t s'
/-- `plus` on which a function has been called only at the start and at the end -/
def plusE {G S : Type} (step : G → S → trace → S → Prop) (ge : G) (s : S) (t : trace) (s' : S) : Prop :=
  (Called S s ∧ ∃ t1 s1 t2, step ge s t1 s1 ∧ starE step ge s1 t2 s' ∧ t = Eapp t1 t2) ∨ (¬ Called S s ∧ ∃ t1 s1 t2, starE step ge s t1 s1 ∧ step ge s1 t2 s' ∧ t = Eapp t1 t2)
theorem plusE_one (G S : Type) (step : G → S → trace → S → Prop) (ge : G) (s1 : S) (t : trace) (s2 : S) (h : step ge s1 t s2) : plusE step ge s1 t s2 := by
  by_cases c : Called S s1
  · exact .inl ⟨c, t, s2, E0, h, .star_refl _, (List.append_nil t).symm⟩
  · exact .inr ⟨c, E0, s1, t, .star_refl _, h, rfl⟩
theorem plusE_right (G S : Type) (step : G → S → trace → S → Prop) (ge : G) (s1 : S) (t1 : trace) (s2 : S) (t2 : trace) (s3 : S) (t : trace) (h : starE step ge s1 t1 s2) (g : step ge s2 t2 s3) (e : t = Eapp t1 t2) : plusE step ge s1 t s3 := by
  by_cases c : Called S s1
  · cases h with
    | star_refl => exact .inl ⟨c, t2, s3, E0, g, .star_refl _, e.trans (List.append_nil t2).symm⟩
    | star_step _ _ _ _ _ _ a => exact absurd c a.2.1
  · exact .inr ⟨c, t1, s2, t2, h, g, e⟩
/-- the last step of some steps -/
theorem last_step {G S : Type} {step : G → S → trace → S → Prop} {ge : G} {s t s'} (h : star step ge s t s') : (s = s' ∧ t = E0) ∨ ∃ t1 s1 t2, star step ge s t1 s1 ∧ step ge s1 t2 s' ∧ t = Eapp t1 t2 := by
  induction h with
  | star_refl => exact .inl ⟨rfl, rfl⟩
  | star_step s1 t1 s2 t2 s3 t a b e ih =>
    subst e
    rcases ih with ⟨rfl, rfl⟩ | ⟨t3, s4, t4, x, y, rfl⟩
    · exact .inr ⟨E0, s1, t1, .star_refl _, a, List.append_nil t1⟩
    · exact .inr ⟨Eapp t1 t3, s4, t4, .star_step _ t1 _ t3 _ _ a x rfl, y, (List.append_assoc t1 t3 t4).symm⟩
theorem plusE_left {G S : Type} {step : G → S → trace → S → Prop} {ge : G} (s1 : S) (t1 : trace) {s2 : S} {t2 : trace} {s3 : S} {t : trace} (h : step ge s1 t1 s2) (g : starE step ge s2 t2 s3) (e : t = Eapp t1 t2) : plusE step ge s1 t s3 := by
  by_cases c : Called S s1
  · exact .inl ⟨c, t1, s2, t2, h, g, e⟩
  · rcases last_step g with ⟨rfl, rfl⟩ | ⟨t3, s4, t4, x, y, rfl⟩
    · exact .inr ⟨c, E0, s1, t1, .star_refl _, h, e.trans (List.append_nil t1)⟩
    · have n2 : ¬ Called S s2 := by cases x with | star_refl => exact y.2.1 | star_step _ _ _ _ _ _ a => exact a.2.1
      exact .inr ⟨c, Eapp t1 t3, s4, t4, .star_step _ t1 _ t3 _ _ ⟨h, c, n2⟩ x rfl, y.1, e.trans (List.append_assoc t1 t3 t4).symm⟩
/-- a stack whose return address can't be loaded from memory: a run from here never leaves its function -/
def dead (s : List MFr) : List MFr := [.Stackframe .xH (parent_sp s) (.Vint Lib.Integers.Int.zero) []]
theorem not_int {m sp o v} (h : Backend.Mach.load_stack m sp Tptr o = some v) : v ≠ .Vint Lib.Integers.Int.zero := by
  rintro rfl
  unfold Backend.Mach.load_stack at h
  cases e : Val.offset_ptr sp o <;> rw [e] at h <;> try (cases h; done)
  exact absurd (Mem.load_type _ _ _ _ _ h) id
theorem stays {cfg xi} {ge : MGe} {ra : Backend.Mach.function → Backend.Mach.code → ptrofs → Prop} {A t B} (h : star (Backend.Mach.step cfg xi fun _ _ _ => False) ge A t B) : ∀ {s fb sp k ms m}, A = .State (dead s) fb sp k ms m →
    ∃ fb' sp' k' ms' m', B = .State (dead s) fb' sp' k' ms' m' ∧ starE (Backend.Mach.step cfg xi ra) ge (.State s fb sp k ms m) t (.State s fb' sp' k' ms' m') := by
  induction h with
  | star_refl => rintro s fb sp k ms m rfl; exact ⟨_, _, _, _, _, rfl, .star_refl _⟩
  | star_step s1 t1 s2 t2 s3 t a b e ih =>
    rintro s fb sp k ms m rfl
    have : ∃ i k1, k = i :: k1 ∧ (internal i = true ∨ ∃ ef a r, i = .Mbuiltin ef a r) := by
      cases a with
      | exec_Mcall _ _ _ _ _ _ _ _ _ _ _ _ _ h => exact h.elim
      | exec_Mreturn _ _ _ _ _ _ _ _ _ _ _ h => exact absurd rfl (not_int h)
      | exec_Mtailcall _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => exact absurd rfl (not_int h)
      | exec_Mbuiltin => exact ⟨_, _, rfl, .inr ⟨_, _, _, rfl⟩⟩
      | _ => exact ⟨_, _, rfl, .inl rfl⟩
    obtain ⟨i, k1, rfl, q⟩ := this
    obtain ⟨k', ms', m', rfl, a'⟩ := other_stack (r2 := ra) (s' := s) a q rfl
    obtain ⟨fb', sp', k2, ms2, m2, rfl, c⟩ := ih rfl
    exact ⟨_, _, _, _, _, rfl, .star_step _ t1 _ t2 _ _ ⟨a', called_not, called_not⟩ c e⟩
end
transplant CompCert4Lean.Backend.Stackingproof.function_epilogue_correctStatement under CompCert4Lean.Backend.Stackingproof as EpilogueS [CompCert4Lean.Common.Smallstep.star => starE]
transplant CompCert4Lean.Backend.Stackingproof.function_prologue_correctStatement under CompCert4Lean.Backend.Stackingproof as PrologueS [CompCert4Lean.Common.Smallstep.star => starE]
theorem epilogue : EpilogueS := by
  intro cfg xi ra tprog f h1 h2 h3 h4 h5 tf ht m' j sp' ls ls0 pa r P m rs sp m1 k cs fb a b c d e
  obtain ⟨rs1, m1', x1, x2, x3, x4, x5, x6, x7⟩ := Backend.Stackingproof.function_epilogue_correct cfg xi (fun _ _ _ => False) tprog f h1 h2 h3 h4 h5 tf ht m' j sp' ls ls0 pa r P m rs sp m1 k (dead cs) fb a b c d e
  obtain ⟨_, _, _, _, _, q, x4⟩ := stays (ra := ra) x4 rfl
  cases q
  exact ⟨rs1, m1', x1, x2, x3, x4, x5, x6, x7⟩
theorem prologue : PrologueS := by
  intro cfg xi ra prog tprog f h1 h2 h3 h4 h5 tf ht j ls ls0 ls1 rs rs1 m1 m1' m2 sp pa r cs fb k P a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
  obtain ⟨j', rs', m2', sp', m3', m4', m5', x1, x2, x3, x4, x5, x6, x7, x8, x9⟩ := Backend.Stackingproof.function_prologue_correct cfg xi (fun _ _ _ => False) prog tprog f h1 h2 h3 h4 h5 tf ht j ls ls0 ls1 rs rs1 m1 m1' m2 sp pa r (dead cs) fb k P a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
  obtain ⟨_, _, _, _, _, q, x4⟩ := stays (ra := ra) x4 rfl
  cases q
  exact ⟨j', rs', m2', sp', m3', m4', m5', x1, x2, x3, x4, x5, x6, x7, x8, x9⟩
transplant CompCert4Lean.Backend.Stackingproof.transf_step_correct under CompCert4Lean.Backend.Stackingproof as stacking [CompCert4Lean.Common.Smallstep.star => starE, CompCert4Lean.Common.Smallstep.plus => plusE, CompCert4Lean.Common.Smallstep.plus_one => plusE_one, CompCert4Lean.Common.Smallstep.plus_right => plusE_right, CompCert4Lean.Common.Smallstep.plus_left => plusE_left, CompCert4Lean.Backend.Stackingproof.function_epilogue_correct => epilogue, CompCert4Lean.Backend.Stackingproof.function_prologue_correct => prologue]

/-! ## Part 7. The whole compiler -/
section
open Backend.Mach (parent_sp parent_ra)
open X86.Asmgenproof (match_states)
variable {cfg : Config.CompilerConfig} {xi : ExternalCalls.ExternalCalls} {ext : external_function → Int} {sh : Z → val → val} {N : Int} {c : ident → Int} {lp : Backend.Linear.program} {mp : Backend.Mach.program} {tp : X86.Asm.program}
abbrev RA0 := Backend.Asmgenproof0.return_address_offset
abbrev B1 (cfg : Config.CompilerConfig) := Backend.Bounds.function_bounds_bound_local_pos_proof cfg
abbrev B2 (cfg : Config.CompilerConfig) := Backend.Bounds.function_bounds_bound_outgoing_pos_proof cfg
abbrev B3 (cfg : Config.CompilerConfig) := Backend.Bounds.function_bounds_bound_stack_data_pos_proof cfg
abbrev B4 (cfg : Config.CompilerConfig) := Backend.Bounds.function_bounds_used_callee_save_norepet_proof cfg
abbrev B5 (cfg : Config.CompilerConfig) := Backend.Bounds.function_bounds_used_callee_save_prop_proof cfg
abbrev LM (cfg : Config.CompilerConfig) (lp : Backend.Linear.program) (mp : Backend.Mach.program) := Backend.Stackingproof.match_states cfg RA0 lp mp (B1 cfg) (B2 cfg) (B3 cfg) (B4 cfg) (B5 cfg)
/-- a state of Linear and one of the machine, with one of Mach between them -/
def Rel (cfg : Config.CompilerConfig) (c : ident → Int) (N : Int) (lp : Backend.Linear.program) (mp : Backend.Mach.program) (s : Backend.Linear.state) (x : VSt) : Prop :=
  Backend.Lineartyping.wt_state cfg s ∧ ∃ S, LM cfg lp mp s S ∧ MA mp S x ∧ Room c N (Genv.globalenv mp) S
/-- **Before a function makes its frame, its return address can be exchanged** -/
theorem exchange (F : Fine sh) {s S x} (l : LM cfg lp mp s S) (m : MA mp S x) (R : Room c N (Genv.globalenv mp) S) :
    ∃ S', LM cfg lp mp s S' ∧ MA mp S' x ∧ Room c N (Genv.globalenv mp) S' ∧ (Called MSt S' ↔ Called MSt S) ∧ ∀ st fb ms m f, S' = .Callstate st fb ms m → Genv.find_funct_ptr (Genv.globalenv mp) fb = some (.Internal f) → parent_ra st = sh f.fn_stacksize (x.rs .RA) := by
  by_cases q : ∃ st fb ms m f, S = .Callstate st fb ms m ∧ Genv.find_funct_ptr (Genv.globalenv mp) fb = some (.Internal f)
  · obtain ⟨st, fb, ms, m1, f, rfl, hf⟩ := q
    cases m with
    | call Sh h0 =>
      rename_i s' L rs mm
      have ra : rs .RA = parent_ra s' := by cases h0 with | match_states_call _ _ _ _ _ _ _ _ _ _ ra => exact ra
      cases Sh with
      | nil => exact ⟨_, l, .call .nil h0, R, Iff.rfl, fun _ _ _ _ g e _ => by cases e; show Vnullptr = sh _ (rs .RA); rw [ra]; exact (F.null _).symm⟩
      | @cons s s' L b g stk w p k Sh hg =>
        refine ⟨.Callstate (.Stackframe b (.Vptr stk Ptrofs.zero) (sh f.fn_stacksize (rs .RA)) k :: s) fb ms m1, ?_, .call (.cons Sh hg) h0, R, ⟨fun _ => called_is, fun _ => called_is⟩, fun _ _ _ _ g e hg => by cases e; cases hf.symm.trans hg; rfl⟩
        cases l with
        | match_states_call cs fd ls m2 _ _ _ _ j tf hs h1 h2 h3 h4 =>
          refine .match_states_call _ _ _ _ _ _ _ _ j tf ?_ h1 h2 h3 ?_
          · cases hs with
            | match_stacks_cons f sp ls k cs _ _ _ _ _ _ tr a1 a2 a3 a4 a5 a6 a7 a8 a9 => exact .match_stacks_cons f sp ls k cs _ _ _ _ _ _ tr a1 a2 a3 a4 a5 (F.ty _ _) a7 a8 a9
          · cases hs with
            | match_stacks_cons => exact h4
  · refine ⟨S, l, m, R, Iff.rfl, fun st fb ms m f e hf => (q ⟨st, fb, ms, m, f, e, hf⟩).elim⟩
/-- steps on which no function is called -/
theorem walk (M : X86.Asmgenproof.match_prog mp tp) (K : StackBound.check c ext N tp = true) (T : stills tp = true) {S t S'} (h : starE (Backend.Mach.step cfg xi RA0) (Genv.globalenv mp) S t S') : ∀ {x}, MA mp S x → Room c N (Genv.globalenv mp) S →
    ∃ x', MA mp S' x' ∧ Room c N (Genv.globalenv mp) S' ∧ ((S = S' ∧ x = x' ∧ t = E0) ∨ plus (VStep cfg xi ext sh N) (Genv.globalenv tp) x t x' ∨ ((∃ s ms m, S = .Returnstate s ms m) ∧ (∃ s fb sp c ms m, S' = .State s fb sp c ms m) ∧ x = x' ∧ t = E0)) := by
  induction h with
  | star_refl => exact fun m R => ⟨_, m, R, .inl ⟨rfl, rfl, rfl⟩⟩
  | star_step s1 t1 s2 t2 s3 t a b e ih =>
    intro x m R
    subst e
    have w : ∀ (s : List MFr) fb ms m f, s1 = .Callstate s fb ms m → Genv.find_funct_ptr (Genv.globalenv mp) fb = some (.Internal f) → parent_ra s = sh f.fn_stacksize (x.rs .RA) := fun s fb ms m f e _ => absurd (e ▸ called_is) a.2.1
    have R2 := room_step M K a.1 R
    rcases ma_step (sh := sh) M K T a.1 m R w with ⟨x2, p, m2⟩ | ⟨⟨q1, q2, q3, r1⟩, ⟨_, _, _, _, _, _, r2⟩, rfl, m2⟩
    · obtain ⟨x3, m3, R3, d⟩ := ih m2 R2
      refine ⟨x3, m3, R3, .inr (.inl ?_)⟩
      rcases d with ⟨_, rfl, rfl⟩ | p' | ⟨_, _, rfl, rfl⟩
      · exact plus_star_trans _ _ _ _ _ _ _ E0 _ _ p (.star_refl _) rfl
      · exact plus_star_trans _ _ _ _ _ _ _ _ _ _ p (plus_star _ _ _ _ _ _ _ p') rfl
      · exact plus_star_trans _ _ _ _ _ _ _ E0 _ _ p (.star_refl _) rfl
    · obtain ⟨x3, m3, R3, d⟩ := ih m2 R2
      refine ⟨x3, m3, R3, ?_⟩
      rcases d with ⟨rfl, rfl, rfl⟩ | p' | ⟨⟨_, _, _, r3⟩, _⟩
      · exact .inr (.inr ⟨⟨_, _, _, r1⟩, ⟨_, _, _, _, _, _, r2⟩, rfl, rfl⟩)
      · exact .inr (.inl p')
      · rw [r2] at r3; cases r3
def lmeasure : Backend.Linear.state → Nat | .Returnstate .. => 1 | _ => 0
/-- **One step of Linear on the machine** -/
theorem lin_step (F : Fine sh) (Ml : Backend.Stackingproof.match_prog cfg lp mp) (M : X86.Asmgenproof.match_prog mp tp) (K : StackBound.check c ext N tp = true) (T : stills tp = true) {s1 t s2 x}
    (h : Backend.Linear.step cfg xi (Genv.globalenv lp) s1 t s2) (r : Rel cfg c N lp mp s1 x) :
    (∃ x', plus (VStep cfg xi ext sh N) (Genv.globalenv tp) x t x' ∧ Rel cfg c N lp mp s2 x') ∨ (lmeasure s2 < lmeasure s1 ∧ t = E0 ∧ Rel cfg c N lp mp s2 x) := by
  obtain ⟨wt, S0, l0, m0, R0⟩ := r
  obtain ⟨S, l, m, R, _, w⟩ := exchange F l0 m0 R0
  have wt2 := Backend.Lineartyping.step_type_preservation cfg xi lp (Backend.Stackingproof.wt_prog cfg lp mp Ml) s1 t s2 h wt
  obtain ⟨S', p, l'⟩ := stacking cfg xi RA0 X86.Asmgenproof.return_address_exists lp mp (B1 cfg) (B2 cfg) (B3 cfg) (B4 cfg) (B5 cfg) Ml s1 t s2 h wt S l
  rcases p with ⟨cl, t1, S1, t2, a, b, e⟩ | ⟨nc, t1, S1, t2, a, b, e⟩
  · subst e
    rcases ma_step (sh := sh) M K T a m R w with ⟨x1, p, m1⟩ | ⟨⟨_, _, _, r1⟩, _⟩
    · obtain ⟨x2, m2, R2, d⟩ := walk (sh := sh) M K T b m1 (room_step M K a R)
      refine .inl ⟨x2, ?_, wt2, S', l', m2, R2⟩
      rcases d with ⟨_, rfl, rfl⟩ | p' | ⟨_, _, rfl, rfl⟩
      · exact plus_star_trans _ _ _ _ _ _ _ E0 _ _ p (.star_refl _) rfl
      · exact plus_star_trans _ _ _ _ _ _ _ _ _ _ p (plus_star _ _ _ _ _ _ _ p') rfl
      · exact plus_star_trans _ _ _ _ _ _ _ E0 _ _ p (.star_refl _) rfl
    · subst r1
      obtain ⟨h, _, _, _, _, q⟩ := cl
      cases h; cases q
  · subst e
    obtain ⟨x1, m1, R1, d⟩ := walk (sh := sh) M K T a m R
    have R2 := room_step M K b R1
    have w1 : ∀ (s : List MFr) fb ms m f, S1 = .Callstate s fb ms m → Genv.find_funct_ptr (Genv.globalenv mp) fb = some (.Internal f) → parent_ra s = sh f.fn_stacksize (x1.rs .RA) := fun s fb ms m f e _ => by
      refine absurd (e ▸ called_is : Called MSt S1) ?_
      rcases last_step a with ⟨rfl, _⟩ | ⟨_, _, _, _, y, _⟩
      · exact nc
      · exact y.2.2
    rcases ma_step (sh := sh) M K T b m1 R1 w1 with ⟨x2, p, m2⟩ | ⟨⟨q1, q2, q3, r1⟩, ⟨q4, q5, q6, q7, q8, q9, r2⟩, rfl, m2⟩
    · refine .inl ⟨x2, ?_, wt2, S', l', m2, R2⟩
      rcases d with ⟨_, rfl, rfl⟩ | p' | ⟨_, _, rfl, rfl⟩
      · exact p
      · exact plus_star_trans _ _ _ _ _ _ _ _ _ _ p' (plus_star _ _ _ _ _ _ _ p) rfl
      · exact p
    · rcases d with ⟨rfl, rfl, rfl⟩ | p' | ⟨_, ⟨_, _, _, _, _, _, r3⟩, _⟩
      · refine .inr ⟨?_, rfl, wt2, S', l', m2, R2⟩
        subst r1 r2
        cases l; cases l'; exact Nat.zero_lt_one
      · exact .inl ⟨x1, plus_star_trans _ _ _ _ _ _ _ E0 _ _ p' (.star_refl _) rfl, wt2, S', l', m2, R2⟩
      · rw [r1] at r3; cases r3
/-- **From Linear to the machine** -/
theorem linear_any (F : Fine sh) (Ml : Backend.Stackingproof.match_prog cfg lp mp) (M : X86.Asmgenproof.match_prog mp tp) (K : StackBound.check c ext N tp = true) (T : stills tp = true) :
    forward_simulation (Backend.Linear.semantics cfg xi lp) (Any.semantics cfg xi ext sh N tp) := by
  refine forward_simulation_star _ _ (fun id => ?_) (Rel cfg c N lp mp) ?_ ?_ lmeasure ?_
  · exact ((X86.Asmgenproof.senv_preserved mp tp M).2.1 id).trans ((Backend.Stackingproof.senv_preserved cfg lp mp Ml).2.1 id)
  · intro s i
    obtain ⟨S, j, l⟩ := Backend.Stackingproof.transf_initial_states cfg RA0 lp mp (B1 cfg) (B2 cfg) (B3 cfg) (B4 cfg) (B5 cfg) Ml s i
    obtain ⟨a, ja, m⟩ := X86.Asmgenproof.transf_initial_states mp tp M S j
    cases ja with
    | initial_state_intro m0 hm =>
      refine ⟨⟨true, [], X86.Asm.initial_regset tp, m0⟩, ⟨m0, hm, rfl⟩, Backend.Lineartyping.wt_initial_state cfg lp (Backend.Stackingproof.wt_prog cfg lp mp Ml) s i, S, l, ?_⟩
      cases j with
      | initial_state_intro fb m1 hm' hs =>
        have e : tp.prog_main = mp.prog_main := M.2.1
        obtain ⟨p, q⟩ := StackBound.check_main K
        exact ⟨.call .nil m, trivial, _, hs, by rw [e] at q; show 0 + c mp.prog_main ≤ N; omega⟩
  · rintro s x r ⟨_, S, l, m, _⟩ f
    have f := Backend.Stackingproof.transf_final_states cfg RA0 lp mp (B1 cfg) (B2 cfg) (B3 cfg) (B4 cfg) (B5 cfg) s S r l f
    cases f with
    | final_state_intro ms m1 r1 r h1 h2 =>
      cases m with
      | ret Sh h0 => cases Sh; exact ⟨rfl, rfl, X86.Asmgenproof.transf_final_states mp _ _ r h0 (.final_state_intro ms m1 r1 r h1 h2)⟩
  · exact fun s t s' h x r => lin_step F Ml M K T h r
open Backend Cfrontend Driver.Compiler in
set_option maxRecDepth 4096 in
/-- all passes but the last two, composed as in CompCert4Lean's `match_clight2_prog_forward` -/
theorem to_linear {complete : Bool} {sel : Backend.Selection.SelectionOracle} {inl : Backend.Inlining.InliningConfig} {ra : Backend.Allocation.RegallocOracle} {en : Backend.Linearize.EnumerationService} {p : Cfrontend.Clight.program}
    (C : Driver.Compiler.transf_clight2_program complete cfg sel inl ra en p = .OK tp) : ∃ lp mp, forward_simulation (Cfrontend.Clight.semantics2 xi p) (Backend.Linear.semantics cfg xi lp) ∧ Backend.Stackingproof.match_prog cfg lp mp ∧ X86.Asmgenproof.match_prog mp tp := by
  obtain ⟨p3, m3, p4, m4, p5, m5, p6, m6, p7, m7, p8, m8, p9, m9, p10, m10, p11, m11, p12, m12, p13, m13, p14, m14, p15, m15, p16, m16, p17, m17, p18, m18, p19, m19, p20, m20, p21, m21, rfl⟩ :=
    Driver.Compiler.transf_clight2_program_match complete cfg sel inl ra en p tp C
  refine ⟨p19, p20, ?_, m20, m21⟩
  refine compose_forward_simulations _ _ _ (Cshmgenproof.transl_program_correct xi _ _ m3) ?_
  refine compose_forward_simulations _ _ _ (Cminorgenproof.transl_program_correct xi _ _ m4) ?_
  refine compose_forward_simulations _ _ _ (Selectionproof.transf_program_correct cfg sel xi _ _ m5) ?_
  refine compose_forward_simulations _ _ _ (RTLgenproof.transf_program_correct xi _ _ m6) ?_
  refine compose_forward_simulations _ _ _ (match_if_simulation _ (RTL.semantics xi) _ _ _ _ m7 (Tailcallproof.transf_program_correct cfg xi)) ?_
  refine compose_forward_simulations _ _ _ (Inliningproof.transf_program_correct xi inl _ _ m8) ?_
  refine compose_forward_simulations _ _ _ (Renumberproof.transf_program_correct xi _ _ m9) ?_
  refine compose_forward_simulations _ _ _ (match_if_simulation _ (RTL.semantics xi) _ _ _ _ m10 (Constpropproof.transf_program_correct complete cfg xi)) ?_
  refine compose_forward_simulations _ _ _ (match_if_simulation _ (RTL.semantics xi) _ _ _ _ m11 (Renumberproof.transf_program_correct xi)) ?_
  refine compose_forward_simulations _ _ _ (match_if_simulation _ (RTL.semantics xi) _ _ _ _ m12 (CSEproof.transf_program_correct cfg xi)) ?_
  refine compose_forward_simulations _ _ _ (match_if_simulation _ (RTL.semantics xi) _ _ _ _ m13 (fun a b => Deadcodeproof.transf_program_correct cfg a b xi)) ?_
  refine compose_forward_simulations _ _ _ (Unusedglobproof.transf_program_correct xi _ _ m14) ?_
  refine compose_forward_simulations _ _ _ (Allocproof.transf_program_correct complete cfg ra xi _ _ m15) ?_
  refine compose_forward_simulations _ _ _ (Tunnelingproof.transf_program_correct cfg xi _ _ m16) ?_
  refine compose_forward_simulations _ _ _ (Linearizeproof.transf_program_correct cfg xi complete en _ _ m17) ?_
  refine compose_forward_simulations _ _ _ (CleanupLabelsproof.transf_program_correct cfg xi _ _ m18) ?_
  exact match_if_simulation _ (Linear.semantics cfg xi) _ _ _ _ m19 (Debugvarproof.transf_program_correct complete cfg xi)
end

/-! ## Part 8. What the place for the return address shows makes no difference -/
section
open Cfrontend Behaviors
variable {complete : Bool} {cfg : Config.CompilerConfig} {sel : Backend.Selection.SelectionOracle} {inl : Backend.Inlining.InliningConfig} {ra : Backend.Allocation.RegallocOracle} {en : Backend.Linearize.EnumerationService}
  {p : Clight.program} {tp : X86.Asm.program} {xi : ExternalCalls.ExternalCalls} {ext : external_function → Int} {sh : Z → val → val} {N : Int} {c : ident → Int}
theorem Now.same {ge rs b o f i b' o' f' i'} (h : Now ge rs b o f i) (g : Now ge rs b' o' f' i') : b = b' ∧ o = o' ∧ f = f' ∧ i = i' := by
  obtain ⟨h1, h2, h3⟩ := h; obtain ⟨g1, g2, g3⟩ := g
  cases h1.symm.trans g1; cases h2.symm.trans g2; cases h3.symm.trans g3; exact ⟨rfl, rfl, rfl, rfl⟩
/-- the machine is as deterministic as CompCert's -/
theorem any_determinate (tp : X86.Asm.program) : determinate (Any.semantics cfg xi ext sh N tp) := by
  have D := X86.Asm.semantics_determinate_proof cfg xi tp
  constructor
  · intro s t1 s1 t2 s2 h1 h2
    cases h1 with
    | go n m _ h _ =>
      cases h2 with
      | go n' m' _ h' _ =>
        obtain ⟨rfl, rfl, rfl, rfl⟩ := n.same n'
        cases m.symm.trans m'
        obtain ⟨a, b⟩ := D.sd_determ _ _ _ _ _ h h'
        exact ⟨a, fun e => by cases b e; rfl⟩
      | push n' => obtain ⟨_, _, _, rfl⟩ := n.same n'; cases m
      | pop n' => obtain ⟨_, _, _, rfl⟩ := n.same n'; cases m
      | ext h1 h2 => cases n.1.symm.trans h1; cases n.2.1.symm.trans h2
    | push n _ h =>
      cases h2 with
      | go n' m' => obtain ⟨_, _, _, rfl⟩ := n.same n'; cases m'
      | push n' _ h' => obtain ⟨rfl, rfl, rfl, e⟩ := n.same n'; cases e; cases h.symm.trans h'; exact ⟨.match_traces_E0, fun _ => rfl⟩
      | ext h1 h2 => cases n.1.symm.trans h1; cases n.2.1.symm.trans h2
    | pop n h =>
      cases h2 with
      | go n' m' => obtain ⟨_, _, _, rfl⟩ := n.same n'; cases m'
      | pop n' h' => obtain ⟨rfl, rfl, rfl, e⟩ := n.same n'; cases e; cases h.symm.trans h'; exact ⟨.match_traces_E0, fun _ => rfl⟩
    | ext h1 h2 _ h =>
      cases h2 with
      | go n' => cases h1.symm.trans n'.1; cases h2.symm.trans n'.2.1
      | push n' => cases h1.symm.trans n'.1; cases h2.symm.trans n'.2.1
      | ext h1' h2' _ h' =>
        obtain ⟨a, b⟩ := D.sd_determ _ _ _ _ _ h h'
        exact ⟨a, fun e => by cases b e; rfl⟩
  · intro s t s' h
    cases h with
    | go _ _ _ h => exact D.sd_traces _ _ _ h
    | ext _ _ _ h => exact D.sd_traces _ _ _ h
    | push | pop => exact Nat.zero_le _
  · rintro s1 s2 ⟨m, h, rfl⟩ ⟨m', h', rfl⟩; cases h.symm.trans h'; rfl
  · rintro ⟨t0, L, rs, m⟩ r ⟨_, _, f⟩ t s' h
    have pc : rs .PC = Vnullptr := by cases f; assumption
    cases h with
    | go n => cases pc.symm.trans n.1
    | push n => cases pc.symm.trans n.1
    | pop n => cases pc.symm.trans n.1
    | ext h => cases pc.symm.trans h
  · exact fun s r1 r2 h1 h2 => D.sd_final_determ _ r1 r2 h1.2.2 h2.2.2
theorem any_forward (F : Fine sh) (C : Driver.Compiler.transf_clight2_program complete cfg sel inl ra en p = .OK tp) (K : StackBound.check c ext N tp = true) (T : stills tp = true) :
    forward_simulation (Clight.semantics2 xi p) (Any.semantics cfg xi ext sh N tp) := by
  obtain ⟨lp, mp, f, a, b⟩ := to_linear (xi := xi) C
  exact compose_forward_simulations _ _ _ f (linear_any F a b K T)
/-- **The compiler is correct for the machine on which the place for the return address shows something else** -/
theorem any_correct (F : Fine sh) (C : Driver.Compiler.transf_clight2_program complete cfg sel inl ra en p = .OK tp) (K : StackBound.check c ext N tp = true) (T : stills tp = true) :
    backward_simulation (Clight.semantics2 xi p) (Any.semantics cfg xi ext sh N tp) :=
  forward_to_backward_simulation _ _ (any_forward F C K T) (Clight.semantics2_receptive xi p) (any_determinate tp)
/-- **Compiled code uses a return address for nothing but returning.**  If the Clight program never goes wrong, then the compiled program does exactly the same, whatever its frames show in place of the return addresses -/
theorem any_iff (F : Fine sh) (C : Driver.Compiler.transf_clight2_program complete cfg sel inl ra en p = .OK tp) (K : StackBound.check c ext N tp = true) (T : stills tp = true) (S : ∀ beh, program_behaves (Clight.semantics2 xi p) beh → not_wrong beh) {beh} :
    program_behaves (Any.semantics cfg xi ext sh N tp) beh ↔ program_behaves (X86.Asm.semantics cfg xi tp) beh := by
  have up : ∀ {L : Smallstep.semantics} {b}, forward_simulation (Clight.semantics2 xi p) L → program_behaves (Clight.semantics2 xi p) b → program_behaves L b := fun f h => by
    obtain ⟨b', hb, e⟩ := forward_simulation_behavior_improves _ _ f _ h
    rcases e with rfl | ⟨t, rfl, _⟩
    · exact hb
    · exact (S _ h).elim
  obtain ⟨mp, f, M⟩ := StackBound.to_mach (xi := xi) C
  have fa := compose_forward_simulations _ _ _ f (X86.Asmgenproof.transf_program_correct cfg xi mp tp M)
  have ba := forward_to_backward_simulation _ _ fa (Clight.semantics2_receptive xi p) (X86.Asm.semantics_determinate_proof cfg xi tp)
  exact ⟨fun h => up fa (backward_simulation_same_safe_behavior _ _ (any_correct F C K T) S beh h), fun h => up (any_forward F C K T) (backward_simulation_same_safe_behavior _ _ ba S beh h)⟩
end
end AnyReturn
#print axioms AnyReturn.any_correct
#print axioms AnyReturn.any_iff
