-- SPDX-License-Identifier: LicenseRef-INRIA-CompCert
/-
  The running kernel on a processor with numbers, for ever, without and with CompCert's optimizations, for every image of the first program.

  The state of the machine is 16 registers of 64 bits, the flags and one memory of bytes.  It runs the instructions that the printer writes, one by one, with plain `call` and `ret`.
  Where `user`, `putc` or `getc` is called, `KOut` says what happens, on numbers too: which registers and which bytes are read, what is shown, and what may have changed at the return.

  Main theorems: `kernel_meets` (`KOut` agrees with the semantics of these three functions in `KernelMain.lean`), `kernel_on_cpu` (what the machine has shown at any moment is something that the compiled kernel shows, and so all that `KernelAsm.lean` proves about it holds;
  the machine is never stuck and always gets to the next call; and it ends only with 0 in eax), `cpu_talks` and `cpu_always` (two of these theorems, on this machine), `kernel_loads` (the kernel can be loaded so that the hypotheses hold), and the same in the namespace `Opt`.
  This file depends on code under INRIA's non-commercial license (see ../README.md).
-/
import KernelAny
import OutsideNums
import Loads
open Evaluate MIR.Cl MIR.Cl.KernelMain MIR.Calls.Paging MIR.Calls.Paging.Process
open CompCert4Lean CompCert4Lean.Common CompCert4Lean.Common.AST CompCert4Lean.Common.Events CompCert4Lean.Common.Values CompCert4Lean.Common.Memory CompCert4Lean.Common.Memtype CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Lib.Integers
open CompCert4Lean.Foundation.Numbers.Rocq.Coq (Z zOfInt intOfZ)
open CompCert4Lean.X86.Asm (regset undef_caller_save_regs set_pair loc_external_result)
open CompCert4Lean.Common.Behaviors (program_behaves behavior_prefix behavior_app)
open Prototype (cfg optimizedCfg)
open AnyReturn (VSt VStep Fr)
open Machine Lower PlainCalls PlainWorld OutsideNums
set_option maxRecDepth 100000
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace KernelRuns
/-- the number of words in the kernel's structure -/
def words : Nat := 131479
/-! ## What `user`, `putc`, `getc` and `rest` do, on numbers -/
/-- **What happens at a call of an external function of the kernel.**
    `user`: rdi is the address of the kernel's structure, 131479 words, and rsi has the value for CR3.  The event shows both.  At the return the words are those that the world `U` leaves for some `k`, and rax has the reason; no other byte has changed, but for the 96 bytes of the stack that `user` may use, and those of its own (`own`: the stack for interrupts and the word where it keeps rsp).
    `putc` shows rdi, `getc` returns any number `k`, and `rest` shows only that it was called; these leave memory alone, but for their part of the stack.  All four keep rbx, rbp, r12 to r15 and return with `ret` -/
inductive KOut (own : Word → Bool) (U : World) : Outside
  | user {s s' : Machine.St} {k : int64} : Returns own 96 s (wrs s.mem (s.g 5) (U (wordsOf words (got s.mem (s.g 5))) (w64 (s.g 4)) (.EVlong k)).1 words) s' → s'.g rax = bl (U (wordsOf words (got s.mem (s.g 5))) (w64 (s.g 4)) (.EVlong k)).2 →
      KOut own U (.EF_external userName userSg) s [handover userName words (got s.mem (s.g 5)) (w64 (s.g 4)) (.EVlong k)] s'
  | putc {s s' : Machine.St} {k : int} : Returns own 416 s s.mem s' → KOut own U (.EF_external putName putSg) s [.Event_syscall putName [.EVlong (w64 (s.g 5))] (.EVint k)] s'
  | getc {s s' : Machine.St} {k : int64} : Returns own 416 s s.mem s' → s'.g rax = bl k → KOut own U (.EF_external getName getSg) s [.Event_syscall getName [] (.EVlong k)] s'
  | rest {s s' : Machine.St} {k : int} : Returns own 416 s s.mem s' → KOut own U (.EF_external restName restSg) s [.Event_syscall restName [] (.EVint k)] s'

theorem KOut.which {own U ef s t s'} (h : KOut own U ef s t s') :
    (ef = .EF_external userName userSg ∧ ∃ k, t = [handover userName words (got s.mem (s.g 5)) (w64 (s.g 4)) (.EVlong k)] ∧ Returns own 96 s (wrs s.mem (s.g 5) (U (wordsOf words (got s.mem (s.g 5))) (w64 (s.g 4)) (.EVlong k)).1 words) s' ∧ s'.g rax = bl (U (wordsOf words (got s.mem (s.g 5))) (w64 (s.g 4)) (.EVlong k)).2) ∨
    (ef = .EF_external putName putSg ∧ ∃ k, t = [.Event_syscall putName [.EVlong (w64 (s.g 5))] (.EVint k)] ∧ Returns own 416 s s.mem s') ∨
    (ef = .EF_external getName getSg ∧ ∃ k, t = [.Event_syscall getName [] (.EVlong k)] ∧ Returns own 416 s s.mem s' ∧ s'.g rax = bl k) ∨
    (ef = .EF_external restName restSg ∧ ∃ k, t = [.Event_syscall restName [] (.EVint k)] ∧ Returns own 416 s s.mem s') := by
  cases h with
  | user a b => exact .inl ⟨rfl, _, rfl, a, b⟩
  | putc a => exact .inr (.inl ⟨rfl, _, rfl, a⟩)
  | getc a b => exact .inr (.inr (.inl ⟨rfl, _, rfl, a, b⟩))
  | rest a => exact .inr (.inr (.inr ⟨rfl, _, rfl, a⟩))

/-! ## They do what their semantics says -/
/-- the calling convention -/
structure Sysv (cfg : Config.CompilerConfig) : Prop where
  keep : ∀ (rs : regset) (r : X86.Asm.ireg), reg r ∈ kept → undef_caller_save_regs cfg rs (.IR r) = rs (.IR r)
  lose : ∀ (rs : regset) (r : X86.Asm.ireg), reg r ∉ kept → r ≠ .RSP → undef_caller_save_regs cfg rs (.IR r) = .Vundef
  sp : ∀ rs : regset, undef_caller_save_regs cfg rs (.IR .RSP) = rs (.IR .RSP)
  fl : ∀ (rs : regset) c, undef_caller_save_regs cfg rs (.CR c) = .Vundef
  user : X86.Conventions1.loc_arguments cfg userSg = [.One (.R .DI), .One (.R .SI)]
  putc : X86.Conventions1.loc_arguments cfg putSg = [.One (.R .DI)]
  getc : X86.Conventions1.loc_arguments cfg getSg = []
  rest : X86.Conventions1.loc_arguments cfg restSg = []
theorem sysv : Sysv cfg := ⟨fun rs r h => by cases r <;> first | rfl | exact absurd h (by decide), fun rs r h n => by cases r <;> first | rfl | exact absurd h (by decide) | exact absurd rfl n, fun _ => rfl, fun rs c => by cases c <;> rfl, rfl, rfl, rfl, rfl⟩
theorem sysvOpt : Sysv optimizedCfg := ⟨fun rs r h => by cases r <;> first | rfl | exact absurd h (by decide), fun rs r h n => by cases r <;> first | rfl | exact absurd h (by decide) | exact absurd rfl n, fun _ => rfl, fun rs c => by cases c <;> rfl, rfl, rfl, rfl, rfl⟩
/-- what CompCert's semantics has in the registers after a call -/
def back (cf : Config.CompilerConfig) (rs : regset) (v : val) : regset := X86.Asm.Pregmap.set .PC (X86.Asm.Pregmap.get .RA rs) (X86.Asm.Pregmap.set (.IR .RAX) v (undef_caller_save_regs cf rs))
theorem back_ax {cf rs v} : back cf rs v (.IR .RAX) = v := rfl
theorem back_ir {cf rs v r} (h : r ≠ X86.Asm.ireg.RAX) : back cf rs v (.IR r) = undef_caller_save_regs cf rs (.IR r) := by cases r <;> first | rfl | exact absurd rfl h
theorem back_cr {cf rs v c} : back cf rs v (.CR c) = undef_caller_save_regs cf rs (.CR c) := rfl
section
variable {rd wr : Word → Bool} {adr : Values.block → Word} {top N : Nat} {L : List Fr} {rs : regset} {m m' : mem} {s s' : Machine.St} {C : Values.block → ptrofs → Word} {t : Bool} {cf : Config.CompilerConfig} {own : Word → Bool}
theorem back_regs [End] (V : Sysv cf) (R : Num rd wr C top N adr ⟨t, L, rs, m⟩ s) {e mm} (K : Returns own e s mm s') {v} (ax : Holds adr v (s'.g rax)) : (∀ r, r ≠ .RSP → Holds adr (back cf rs v (.IR r)) (s'.g (reg r))) ∧ back cf rs v (.IR .RSP) = rs (.IR .RSP) ∧ ∀ c, back cf rs v (.CR c) = .Vundef := by
  refine ⟨fun r n => ?_, (back_ir (by decide)).trans (V.sp rs), fun c => back_cr.trans (V.fl rs c)⟩
  by_cases a : r = .RAX
  · subst a; exact ax
  · rw [back_ir a]
    by_cases k : reg r ∈ kept
    · rw [V.keep rs r k, K.regs _ k]; exact R.regs r n
    · rw [V.lose rs r k n]; exact trivial
/-- `user` -/
theorem user_num {nm n U ge} (M : Map rd wr adr m) (S : Same adr m s.mem) {v1 v2 t0 v0 m0} (h1 : Holds adr v1 (s.g 5)) (h2 : Holds adr v2 (s.g 4)) (h : UserSem nm n U ge [v1, v2] m t0 v0 m0) (k : int64) :
    ∃ m', UserSem nm n U ge [v1, v2] m [handover nm n (got s.mem (s.g 5)) (w64 (s.g 4)) (.EVlong k)] (.Vlong (U (wordsOf n (got s.mem (s.g 5))) (w64 (s.g 4)) (.EVlong k)).2) m' ∧ m'.nextblock = m.nextblock ∧ (∀ b o p, Mem.perm m' b o .Cur p → Mem.perm m b o .Cur p) ∧
      Map rd wr adr m' ∧ Same adr m' (wrs s.mem (s.g 5) (U (wordsOf n (got s.mem (s.g 5))) (w64 (s.g 4)) (.EVlong k)).1 n) ∧ ∀ a, wr a = false → wrs s.mem (s.g 5) (U (wordsOf n (got s.mem (s.g 5))) (w64 (s.g 4)) (.EVlong k)).1 n a = s.mem a := by
  cases h with
  | intro b ofs c _ w r _ long valid get put =>
    have e1 : s.g 5 = adr b + bvp ofs := h1
    have e2 : w64 (s.g 4) = c := by rw [show s.g 4 = bl c from h2]; exact w64_bl c
    have ew : wordsOf n (got s.mem (s.g 5)) = wordsOf n w := wordsOf_congr (by rw [e1]; exact words_got M S get)
    have eh : handover nm n (got s.mem (s.g 5)) (w64 (s.g 4)) (.EVlong k) = handover nm n w c (.EVlong k) := by unfold handover; rw [ew, e2]
    rw [eh, ew, e2]
    obtain ⟨m', p⟩ := puts_some (w := (U (wordsOf n w) c (.EVlong k)).1) fun i l => (get i l).2
    obtain ⟨M', S', ro⟩ := puts_num M S p
    rw [← e1] at S' ro
    refine ⟨m', .intro b ofs c m w _ m' rfl trivial get p, ?_, fun _ _ _ => puts_perm p, M', S', ro⟩
    clear get put M' S' ro eh ew long valid
    have : ∀ {n m m'} {w : Nat → int64}, puts b (Ptrofs.unsigned ofs) w n m = some m' → m'.nextblock = m.nextblock := by
      intro n; induction n with
      | zero => intro m m' w h; cases h; rfl
      | succ n ih => intro m m' w h; obtain ⟨m1, h1, h2⟩ := bind_some h; exact (Mem.nextblock_store _ _ _ _ _ _ h2).trans (ih h1)
    exact this p
end
/-- the external functions of the program are these four -/
def ours : external_function → Bool | .EF_external nm sg => (decide (nm = userName) && decide (sg = userSg)) || (decide (nm = putName) && decide (sg = putSg)) || (decide (nm = getName) && decide (sg = getSg)) || (decide (nm = restName) && decide (sg = restSg)) | _ => false
def allOurs (p : X86.Asm.program) : Bool := p.prog_defs.all fun d => match d.2 with | .Gfun (.External ef) => ours ef | _ => true
theorem ours_is {p b ef} (h : allOurs p = true) (hf : Genv.find_funct_ptr (Ge p) b = some (.External ef)) : ef = .EF_external userName userSg ∨ ef = .EF_external putName putSg ∨ ef = .EF_external getName getSg ∨ ef = .EF_external restName restSg := by
  obtain ⟨id, m⟩ := Genv.find_funct_ptr_inversion _ _ _ _ _ hf
  have := List.all_eq_true.1 h _ m
  dsimp only at this
  unfold ours at this
  split at this
  · next nm sg =>
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at this
    rcases this with ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr (.inl rfl))
    · exact .inr (.inr (.inr rfl))
  · cases this
/-- what `putc` shows is a number.  (CompCert also allows the address of a global variable.) -/
def Plain (cf : Config.CompilerConfig) (U : World) (sh : Z → val → val) (N : Nat) (p : X86.Asm.program) (x : VSt) : Prop :=
  ∀ vs r y, VStep cf (outer U) need sh N (Ge p) x [.Event_syscall putName vs r] y → ∃ k, vs = [.EVlong k]
theorem user_put : (userSg = putSg) = False := eq_false fun e => absurd (congrArg AST.signature.sig_res e) (by decide)
theorem user_get : (userSg = getSg) = False := eq_false fun e => absurd (congrArg AST.signature.sig_args e) (by decide)
theorem put_get : (putSg = getSg) = False := eq_false fun e => absurd (congrArg AST.signature.sig_res e) (by decide)
theorem put_user : (putSg = userSg) = False := eq_false fun e => absurd (congrArg AST.signature.sig_res e) (by decide)
theorem get_user : (getSg = userSg) = False := eq_false fun e => absurd (congrArg AST.signature.sig_args e) (by decide)
theorem get_put : (getSg = putSg) = False := eq_false fun e => absurd (congrArg AST.signature.sig_res e) (by decide)
theorem user_rest : (userSg = restSg) = False := eq_false fun e => absurd (congrArg AST.signature.sig_args e) (by decide)
theorem put_rest : (putSg = restSg) = False := eq_false fun e => absurd (congrArg AST.signature.sig_args e) (by decide)
theorem get_rest : (getSg = restSg) = False := eq_false fun e => absurd (congrArg AST.signature.sig_res e) (by decide)
theorem rest_user : (restSg = userSg) = False := eq_false fun e => absurd (congrArg AST.signature.sig_args e) (by decide)
theorem rest_put : (restSg = putSg) = False := eq_false fun e => absurd (congrArg AST.signature.sig_args e) (by decide)
theorem rest_get : (restSg = getSg) = False := eq_false fun e => absurd (congrArg AST.signature.sig_res e) (by decide)
theorem sem_user {U ge vs m t v m'} : external_call (outer U) (.EF_external userName userSg) ge vs m t v m' ↔ UserSem userName words U ge vs m t v m' := by
  show ((_ ∧ _) ∧ _ ∨ (_ ∧ _) ∧ _ ∨ (_ ∧ _) ∧ _ ∨ (_ ∧ _) ∧ _) ↔ _
  simp only [user_put, user_get, user_rest, and_false, false_and, or_false, true_and]; rfl
theorem sem_put {U ge vs m t v m'} : external_call (outer U) (.EF_external putName putSg) ge vs m t v m' ↔ IOSem putName putSg ge vs m t v m' := by
  show ((_ ∧ _) ∧ _ ∨ (_ ∧ _) ∧ _ ∨ (_ ∧ _) ∧ _ ∨ (_ ∧ _) ∧ _) ↔ _
  simp only [put_user, put_get, put_rest, and_false, false_and, or_false, false_or, true_and]
theorem sem_get {U ge vs m t v m'} : external_call (outer U) (.EF_external getName getSg) ge vs m t v m' ↔ IOSem getName getSg ge vs m t v m' := by
  show ((_ ∧ _) ∧ _ ∨ (_ ∧ _) ∧ _ ∨ (_ ∧ _) ∧ _ ∨ (_ ∧ _) ∧ _) ↔ _
  simp only [get_user, get_put, get_rest, and_false, false_and, or_false, false_or, true_and]
theorem sem_rest {U ge vs m t v m'} : external_call (outer U) (.EF_external restName restSg) ge vs m t v m' ↔ IOSem restName restSg ge vs m t v m' := by
  show ((_ ∧ _) ∧ _ ∨ (_ ∧ _) ∧ _ ∨ (_ ∧ _) ∧ _ ∨ (_ ∧ _) ∧ _) ↔ _
  simp only [rest_user, rest_put, rest_get, and_false, false_and, false_or, true_and]
/-- a call of an external function, taken apart -/
theorem ext_inv {cf xi ext sh N ge x t y b ef} (pc : x.rs .PC = .Vptr b Ptrofs.zero) (hf : Genv.find_funct_ptr ge b = some (.External ef)) (g : VStep cf xi ext sh N ge x t y) :
    x.t = true ∧ AnyReturn.used x.L + ext ef ≤ N ∧ ∃ args v, X86.Asm.extcall_arguments cf x.rs x.m (ef_sig ef) args ∧ external_call xi ef (Genv.to_senv ge) args x.m t v y.m := by
  cases g with
  | go n => cases pc.symm.trans n.1; cases hf.symm.trans n.2.1
  | push n => cases pc.symm.trans n.1; cases hf.symm.trans n.2.1
  | pop n => cases pc.symm.trans n.1; cases hf.symm.trans n.2.1
  | ext h1 h2 rm st =>
    cases pc.symm.trans h1; cases hf.symm.trans h2
    cases st with
    | exec_step_internal _ _ _ _ _ _ _ _ h3 h4 => cases h1.symm.trans h3; cases h2.symm.trans h4
    | exec_step_builtin _ _ _ _ _ _ _ _ _ _ _ _ _ h3 h4 => cases h1.symm.trans h3; cases h2.symm.trans h4
    | exec_step_external b' ef' args v _ _ _ _ _ h3 h4 ha hc e => cases h1.symm.trans h3; cases h2.symm.trans h4; exact ⟨rfl, rm, args, v, ha, hc⟩
theorem ext_do {cf xi ext sh N ge L rs m t m' b ef} (pc : rs .PC = .Vptr b Ptrofs.zero) (hf : Genv.find_funct_ptr ge b = some (.External ef)) (V : Sysv cf) (room : AnyReturn.used L + ext ef ≤ N) {args v} (ha : X86.Asm.extcall_arguments cf rs m (ef_sig ef) args)
    (hc : external_call xi ef (Genv.to_senv ge) args m t v m') (one : loc_external_result (ef_sig ef) = .One (.IR .RAX)) : VStep cf xi ext sh N ge ⟨true, L, rs, m⟩ t ⟨false, L, back cf rs v, m'⟩ :=
  .ext pc hf room (.exec_step_external b ef args v rs m t _ m' pc hf ha hc (by rw [one]; rfl)) ((back_ir (by decide)).trans (V.sp rs))
open Lib.Coqlib (list_forall2) in
theorem args_two {cf : Config.CompilerConfig} {rs m sg args} (e : X86.Conventions1.loc_arguments cf sg = [.One (.R .DI), .One (.R .SI)]) (h : X86.Asm.extcall_arguments cf rs m sg args) : args = [rs (.IR .RDI), rs (.IR .RSI)] := by
  unfold X86.Asm.extcall_arguments at h
  rw [e] at h
  cases h; rename_i a h; cases h; rename_i b h; cases h; cases a; rename_i a; cases b; rename_i b; cases a; cases b; rfl
theorem args_one {cf : Config.CompilerConfig} {rs m sg args} (e : X86.Conventions1.loc_arguments cf sg = [.One (.R .DI)]) (h : X86.Asm.extcall_arguments cf rs m sg args) : args = [rs (.IR .RDI)] := by
  unfold X86.Asm.extcall_arguments at h
  rw [e] at h
  cases h; rename_i a h; cases h; cases a; rename_i a; cases a; rfl
theorem args_none {cf : Config.CompilerConfig} {rs m sg args} (e : X86.Conventions1.loc_arguments cf sg = []) (h : X86.Asm.extcall_arguments cf rs m sg args) : args = [] := by
  unfold X86.Asm.extcall_arguments at h
  rw [e] at h
  cases h; rfl
theorem need_user : need (.EF_external userName userSg) = (96 : Nat) := if_pos rfl
theorem need_put : need (.EF_external putName putSg) = (416 : Nat) := if_neg (by decide +kernel)
theorem need_get : need (.EF_external getName getSg) = (416 : Nat) := if_neg (by decide +kernel)
theorem need_rest : need (.EF_external restName restSg) = (416 : Nat) := if_neg (by decide +kernel)
theorem put_put {vs r nm vs' r'} (h : [Events.event.Event_syscall nm vs r] = [.Event_syscall nm vs' r']) : vs = vs' ∧ r = r' := by cases h; exact ⟨rfl, rfl⟩
/-- **`KOut` agrees with the semantics of `user`, `putc`, `getc` and `rest`** -/
theorem kernel_meets [End] {cf : Config.CompilerConfig} (V : Sysv cf) {U : World} {p : X86.Asm.program} (o : allOurs p = true) {rd wr : Word → Bool} {C : Values.block → ptrofs → Word} {top N : Nat} (Zn : Zone rd wr top N) {own : Word → Bool} (ow : ∀ a, own a = true → rd a = false) {m0 : mem} {adr0 : Values.block → Word} :
    Meets cf (outer U) need (shows C) N (Ge p) rd wr C top m0 adr0 (KOut own U) (Plain cf U (shows C) N p) := by
  rintro adr _ ⟨t, L, rs, m⟩ s b ef t0 ⟨_, _, _, m0⟩ pc hf g gd R
  obtain ⟨et, room, args, v0, ha, hc⟩ := ext_inv pc hf g
  cases (show t = true from et)
  have M := outside_map Zn R
  have S := R.same
  have r5 : Holds adr (rs (.IR .RDI)) (s.g 5) := R.regs .RDI (by decide)
  have r4 : Holds adr (rs (.IR .RSI)) (s.g 4) := R.regs .RSI (by decide)
  have bw : ∀ a, beyond top L a = true → (fun a => wr a && !beyond top L a) a = false := fun a g => by dsimp only; rw [g]; simp
  rcases ours_is o hf with rfl | rfl | rfl | rfl
  · -- `user`
    have ha' := args_two V.user ha
    subst ha'
    rw [need_user] at room
    have hc := sem_user.1 hc
    constructor
    · obtain ⟨s', K, ax⟩ := can_return own 96 s (wrs s.mem (s.g 5) (U (wordsOf words (got s.mem (s.g 5))) (w64 (s.g 4)) (.EVlong Int64.zero)).1 words) (bl (U (wordsOf words (got s.mem (s.g 5))) (w64 (s.g 4)) (.EVlong Int64.zero)).2)
      exact ⟨_, s', .user K ax⟩
    · intro t s' ou
      rcases ou.which with ⟨_, k, rfl, K, ax⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩
      · obtain ⟨m', u, nb, kp, M', S', ro⟩ := user_num M S r5 r4 hc k
        obtain ⟨b1, b2, b3⟩ := back_regs V R K (v := .Vlong (U (wordsOf words (got s.mem (s.g 5))) (w64 (s.g 4)) (.EVlong k)).2) ax
        exact ⟨_, ext_do pc hf V (by rw [need_user]; exact room) ha (sem_user.2 u) rfl, nb, back_num Zn R (e := 96) (by decide) room M' S' kp (fun a g => ro a (bw a g)) ow K b1 b2 b3⟩
      · injection e with _ e; exact absurd e (user_put ▸ id)
      · injection e with _ e; exact absurd e (user_get ▸ id)
      · injection e with _ e; exact absurd e (user_rest ▸ id)
  · -- `putc`
    have ha' := args_one V.putc ha
    subst ha'
    rw [need_put] at room
    have hc := sem_put.1 hc
    generalize ev : rs (.IR .RDI) = v at hc ha r5
    generalize em : m0 = m0' at hc g
    cases hc with
    | intro args r get ty valid =>
    obtain ⟨k0, rfl⟩ := gd _ _ _ g
    have dv : v = .Vlong k0 := by
      cases get; rename_i hd _
      have hd : eventval_match _ (.EVlong k0) .Tlong (rs (.IR .RDI)) := hd
      rw [ev] at hd; cases hd; rfl
    constructor
    · obtain ⟨s', K, ax⟩ := can_return own 416 s s.mem 0
      exact ⟨_, s', .putc (k := Int.zero) K⟩
    · intro t s' ou
      rcases ou.which with ⟨e, _⟩ | ⟨_, k, rfl, K⟩ | ⟨e, _⟩ | ⟨e, _⟩
      · injection e with _ e; exact absurd e (put_user ▸ id)
      · have e : w64 (s.g 5) = k0 := by rw [dv] at r5; rw [show s.g 5 = bl k0 from r5]; exact w64_bl k0
        obtain ⟨b1, b2, b3⟩ := back_regs V R K (v := resV putSg.sig_res (.EVint k)) trivial
        rw [e]
        exact ⟨_, ext_do pc hf V (by rw [need_put]; exact room) ha (sem_put.2 (.intro _ _ _ (.EVint k) get rfl trivial)) rfl, rfl, back_num Zn R (e := 416) (by decide) room M S (fun _ _ _ => id) (fun _ _ => rfl) ow K b1 b2 b3⟩
      · injection e with _ e; exact absurd e (put_get ▸ id)
      · injection e with _ e; exact absurd e (put_rest ▸ id)
  · -- `getc`
    have ha' := args_none V.getc ha
    subst ha'
    rw [need_get] at room
    constructor
    · obtain ⟨s', K, ax⟩ := can_return own 416 s s.mem (bl Int64.zero)
      exact ⟨_, s', .getc K ax⟩
    · intro t s' ou
      rcases ou.which with ⟨e, _⟩ | ⟨e, _⟩ | ⟨_, k, rfl, K, ax⟩ | ⟨e, _⟩
      · injection e with _ e; exact absurd e (get_user ▸ id)
      · injection e with _ e; exact absurd e (get_put ▸ id)
      · obtain ⟨b1, b2, b3⟩ := back_regs V R K (v := .Vlong k) ax
        exact ⟨_, ext_do pc hf V (by rw [need_get]; exact room) ha (sem_get.2 (.intro [] m [] (.EVlong k) .evl_match_nil rfl trivial)) rfl, rfl, back_num Zn R (e := 416) (by decide) room M S (fun _ _ _ => id) (fun _ _ => rfl) ow K b1 b2 b3⟩
      · injection e with _ e; exact absurd e (get_rest ▸ id)
  · -- `rest`
    have ha' := args_none V.rest ha
    subst ha'
    rw [need_rest] at room
    constructor
    · obtain ⟨s', K, _⟩ := can_return own 416 s s.mem 0
      exact ⟨_, s', .rest (k := Int.zero) K⟩
    · intro t s' ou
      rcases ou.which with ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨_, k, rfl, K⟩
      · injection e with _ e; exact absurd e (rest_user ▸ id)
      · injection e with _ e; exact absurd e (rest_put ▸ id)
      · injection e with _ e; exact absurd e (rest_get ▸ id)
      · obtain ⟨b1, b2, b3⟩ := back_regs V R K (v := resV restSg.sig_res (.EVint k)) trivial
        exact ⟨_, ext_do pc hf V (by rw [need_rest]; exact room) ha (sem_rest.2 (.intro [] m [] (.EVint k) .evl_match_nil rfl trivial)) rfl, rfl, back_num Zn R (e := 416) (by decide) room M S (fun _ _ _ => id) (fun _ _ => rfl) ow K b1 b2 b3⟩
/-! ## The kernel -/
theorem seen_of {t beh} (h : behavior_prefix t beh) : Seen beh t := by
  obtain ⟨b, rfl⟩ := h
  cases b with
  | Terminates t1 r => exact ⟨t1, rfl⟩
  | Diverges t1 => exact ⟨t1, rfl⟩
  | Goes_wrong t1 => exact ⟨t1, rfl⟩
  | Reacts T => exact ⟨List.length (α := event) t, ((inf_take t T (Nat.le_refl _)).trans (List.take_length (l := t))).symm⟩
theorem shows_of {t : List event} {beh e} (h : Seen beh t) (m : e ∈ t) : Shows beh e := by
  cases beh with
  | Reacts T => obtain ⟨n, rfl⟩ := h; obtain ⟨i, _, e⟩ := List.mem_map.1 m; exact ⟨i, e⟩
  | _ => obtain ⟨t2, e⟩ := h; dsimp only [Shows]; rw [e]; exact List.mem_append_left _ m
variable {img : Nat → Nat} {X : X86.PMem} {U : World}
/-- `putc` is only called with numbers -/
theorem plain_put {cf : Config.CompilerConfig} {sh : Z → val → val} {N : Nat} {p : X86.Asm.program} {m0} (hm : Genv.init_mem p = some m0)
    (al : ∀ beh, program_behaves (AnyReturn.Any.semantics cf (outer U) need sh N p) beh → ∀ e, Shows beh e → (∃ k r, e = putE k r ∧ k < 256) ∨ (∃ r, e = getE r) ∨ (∃ r, e = restE r) ∨ ∃ w c r, e = handover userName words w c r) :
    ∀ t x, Smallstep.star (VStep cf (outer U) need sh N) (Ge p) (first p m0) t x → Plain cf U sh N p x := by
  intro t x g vs r y st
  obtain ⟨beh, b⟩ := Behaviors.state_behaves_exists (AnyReturn.Any.semantics cf (outer U) need sh N p) y
  have q := part_of hm (star_then g (Smallstep.star_one _ _ _ _ _ _ _ st)) b
  rcases al _ q _ (shows_of (seen_of ⟨beh, rfl⟩) (List.mem_append_right _ List.mem_cons_self)) with ⟨k, r', e, _⟩ | ⟨r', e⟩ | ⟨r', e⟩ | ⟨w, c, r', e⟩
  · injection e with _ e; exact ⟨_, e⟩
  · injection e with e; exact absurd e (by decide +kernel)
  · injection e with e; exact absurd e (by decide +kernel)
  · injection e with e; exact absurd e (by decide +kernel)
theorem oursR (img : Nat → Nat) : okR allOurs (X86.Asmgen.transf_program (L9 img)) = true := by kernel_true
theorem Opt.oursR (img : Nat → Nat) : okR allOurs (X86.Asmgen.transf_program (L9 img)) = true := by kernel_true
/-- the same event shows the same words -/
theorem handover_eq {nm} {n : Nat} {w w' : Nat → int64} {c c' r r'} (e : handover nm n w c r = handover nm n w' c' r') : c = c' ∧ ∀ i, i < n → w i = w' i := by
  injection e with _ e _
  injection e with e1 e2
  injection e1 with e1
  exact ⟨e1, wordsOf_inj (List.map_inj_right (fun a b h => by injection h) |>.1 e2)⟩
theorem machOf_eq {w w' : Nat → int64} {c c' r r'} (e : handover userName words w c r = handover userName words w' c' r') : machOf X img w c = machOf X img w' c' := by
  obtain ⟨rfl, k⟩ := handover_eq e
  have : shown img w = shown img w' := MIR.Calls.arr_congr fun i l => congrArg (fun x => (u64n x : Int)) (k i l)
  unfold machOf; rw [this]
theorem always_of {beh t} (h : ∃ s0 q, Trap.Boots 0 X (Trap.image 0 img) pc s0 ∧ Trap.Running 0 s0 q ∧
      ∀ e, Shows beh e → (∃ k r, e = putE k r ∧ k < 256) ∨ (∃ r, e = getE r) ∨ (∃ r, e = restE r) ∨ ∃ w c r l, e = handover userName 131479 w c r ∧ u64n c ≠ 0 ∧ Trap.Life 0 s0 l (machOf X img w c) ∧ Trap.Reached 0 X (Trap.image 0 img) (machOf X img w c) ∧
      (Trap.Stays 0 q s0 (machOf X img w c) → ∀ va, pc / 4096 ≤ va / 4096 → va / 4096 < pc / 4096 + 16 → Trap.sees 0 (machOf X img w c) q va .exec = some (img ((va / 4096 - pc / 4096) * 512 + va % 4096 / 8)))) (q : Seen beh t) :
    ∃ s0 q, Trap.Boots 0 X (Trap.image 0 img) pc s0 ∧ Trap.Running 0 s0 q ∧ ∀ w c r, handover userName words w c r ∈ (show List event from t) → Trap.Reached 0 X (Trap.image 0 img) (machOf X img w c) ∧
      (Trap.Stays 0 q s0 (machOf X img w c) → ∀ va, pc / 4096 ≤ va / 4096 → va / 4096 < pc / 4096 + 16 → Trap.sees 0 (machOf X img w c) q va .exec = some (img ((va / 4096 - pc / 4096) * 512 + va % 4096 / 8))) := by
  obtain ⟨s0, p, B, R, k⟩ := h
  refine ⟨s0, p, B, R, fun w c r m => ?_⟩
  rcases k _ (shows_of q m) with ⟨_, _, e, _⟩ | ⟨_, e⟩ | ⟨_, e⟩ | ⟨w', c', r', l, e, _, _, a, b⟩
  · injection e with e; exact absurd e (by decide +kernel)
  · injection e with e; exact absurd e (by decide +kernel)
  · injection e with e; exact absurd e (by decide +kernel)
  · have e := machOf_eq (X := X) (img := img) e
    exact e ▸ ⟨a, b⟩
theorem loadableR (img : Nat → Nat) : okR Loads.loadable (X86.Asmgen.transf_program (L9 img)) = true := by kernel_true
theorem Opt.loadableR (img : Nat → Nat) : okR Loads.loadable (X86.Asmgen.transf_program (L9 img)) = true := by kernel_true
/-- **The kernel can be loaded**, whatever its image is: what `kernel_on_cpu` asks for (`Ready`) can be had, with memory in which the processor may not write where instructions are -/
theorem kernel_loads (img : Nat → Nat) : ∃ (e : End) (rd wr : Word → Bool) (sb : Values.block) (sym ent : AST.ident → Word) (C : Values.block → ptrofs → Word) (code : Code) (gate : Word → Option AST.external_function) (m0 : mem) (adr0 : Values.block → Word) (s : Machine.St),
    Ready rd wr (kernelAsm img) sb (2 ^ 59) 496 sym ent C code gate m0 adr0 s ∧ (∀ a x, code a = some x → wr a = false) ∧ ∀ a : Word, rd a = decide (a.toNat < 2 ^ 60) := by
  have k := okR_ok (loadableR img) (asm_is img)
  obtain ⟨m0, hm⟩ := Loads.has_memory k
  obtain ⟨rd, wr, sb, sym, ent, C, code, gate, adr0, s, r, ro⟩ := Loads.can_load (e := ⟨0⟩) rfl (kernel_covered img) k hm (N := 496) (by decide)
  exact ⟨⟨0⟩, rd, wr, sb, sym, ent, C, code, gate, m0, adr0, s, r, ro⟩
theorem Opt.kernel_loads (img : Nat → Nat) : ∃ (e : End) (rd wr : Word → Bool) (sb : Values.block) (sym ent : AST.ident → Word) (C : Values.block → ptrofs → Word) (code : Code) (gate : Word → Option AST.external_function) (m0 : mem) (adr0 : Values.block → Word) (s : Machine.St),
    Ready rd wr (Opt.kernelAsm img) sb (2 ^ 59) 464 sym ent C code gate m0 adr0 s ∧ (∀ a x, code a = some x → wr a = false) ∧ ∀ a : Word, rd a = decide (a.toNat < 2 ^ 60) := by
  have k := okR_ok (Opt.loadableR img) (Opt.asm_is img)
  obtain ⟨m0, hm⟩ := Loads.has_memory k
  obtain ⟨rd, wr, sb, sym, ent, C, code, gate, adr0, s, r, ro⟩ := Loads.can_load (e := ⟨0⟩) rfl (Opt.kernel_covered img) k hm (N := 464) (by decide)
  exact ⟨⟨0⟩, rd, wr, sb, sym, ent, C, code, gate, m0, adr0, s, r, ro⟩
section
variable [End] {rd wr : Word → Bool} {sb : Values.block} {top : Nat} {sym ent : AST.ident → Word} {C : Values.block → ptrofs → Word} {code : Code} {gate : Word → Option AST.external_function} {m0 : mem} {adr0 : Values.block → Word} {s : Machine.St} {own : Word → Bool}
/-- **The running kernel on the processor.**  It is loaded, whatever its image is, and has 496 bytes of stack; the bytes that belong to `user` alone (`own`) are not among those that compiled code may read.  Programs in user mode do whatever the processor allows (`Lawful`).  Then at any time, after any number of instructions, interrupts, system calls and characters:
    what the machine has shown is the beginning of a behaviour of the compiled kernel, so that all theorems of `KernelAsm.lean` hold for it (`cpu_talks` and `cpu_always` are two); it isn't stuck, and whatever happens it gets to the next call of `user`, `putc` or `getc`, or to the end; and at the end, at the address `stop` that was on the stack at the start, eax is 0 -/
theorem kernel_on_cpu (A : Ready rd wr (kernelAsm img) sb top 496 sym ent C code gate m0 adr0 s) (ow : ∀ a, own a = true → rd a = false) (law : Lawful X img U) (hi : ∀ i, i < 8192 → img i < 2 ^ 64) {t y} (g : CRun rd wr code gate (KOut own U) (s, C sb Ptrofs.zero) t y) :
    (∃ beh, program_behaves (X86.Asm.semantics cfg (outer U) (kernelAsm img)) beh ∧ Seen beh t) ∧ Speaks rd wr code gate (KOut own U) y ∧ (y.2 = stop → program_behaves (X86.Asm.semantics cfg (outer U) (kernelAsm img)) (.Terminates t (I 0)) ∧ (y.1.g rax).setWidth 32 = 0) := by
  have F := shows_fine C
  obtain ⟨⟨beh, b, q⟩, sp, e⟩ := on_ready A (kernel_covered img) (kernel_lively F law hi) (kernel_meets sysv (okR_ok (oursR img) (asm_is img)) (A.loaded adr0 fun _ _ => rfl).zone ow) (plain_put A.mem0 fun beh h e sh => by
    obtain ⟨_, _, _, _, k⟩ := kernel_asm_always (kernel_compiled img) law hi (by decide) ((kernel_any F law hi).1 h)
    rcases k e sh with k | k | k | ⟨w, c, r, _, k, _⟩
    · exact .inl k
    · exact .inr (.inl k)
    · exact .inr (.inr (.inl k))
    · exact .inr (.inr (.inr ⟨w, c, r, k⟩))) g
  refine ⟨⟨beh, (kernel_any F law hi).1 b, seen_of q⟩, sp, fun z => ?_⟩
  obtain ⟨r, b, ax⟩ := e z
  have b := (kernel_any F law hi).1 b
  obtain ⟨rfl, _⟩ := kernel_asm_exit (kernel_compiled img) law hi (by decide) b
  exact ⟨b, ax⟩
/-- **Input and output on the processor**: at every moment, what the machine has written and what it has read is, in one order, what programs have asked for with system calls 7 and 8; only the last one may still be due, if the last call was one of `user` -/
theorem cpu_talks (A : Ready rd wr (kernelAsm img) sb top 496 sym ent C code gate m0 adr0 s) (ow : ∀ a, own a = true → rd a = false) (law : Lawful X img U) (hi : ∀ i, i < 8192 → img i < 2 ^ 64) {t y} (g : CRun rd wr code gate (KOut own U) (s, C sb Ptrofs.zero) t y) :
    ∃ s0, Trap.Boots 0 X (Trap.image 0 img) pc s0 ∧ ∃ s l, Trap.Talk 0 s0 s l ∧ (l.map Prod.snd = ios t ∨ ∃ t' w c r e, t = t' ++ [handover userName words w c r] ∧ l.map Prod.snd = ios t ++ [e]) := by
  obtain ⟨⟨beh, b, q⟩, _⟩ := kernel_on_cpu A ow law hi g
  obtain ⟨s0, B, k⟩ := kernel_asm_talks (kernel_compiled img) law hi (by decide) b
  exact ⟨s0, B, k t q⟩
/-- **What programs can rely on, on the processor**: whenever `user` is called, the words at rdi are a state of the running system of `Trap.lean`, so that all theorems there apply to it; and as long as the first process `q` hasn't ended (`Stays`), it still finds the image where it was put, and can execute it -/
theorem cpu_always (A : Ready rd wr (kernelAsm img) sb top 496 sym ent C code gate m0 adr0 s) (ow : ∀ a, own a = true → rd a = false) (law : Lawful X img U) (hi : ∀ i, i < 8192 → img i < 2 ^ 64) {t y} (g : CRun rd wr code gate (KOut own U) (s, C sb Ptrofs.zero) t y) :
    ∃ s0 q, Trap.Boots 0 X (Trap.image 0 img) pc s0 ∧ Trap.Running 0 s0 q ∧ ∀ w c r, handover userName words w c r ∈ (show List event from t) → Trap.Reached 0 X (Trap.image 0 img) (machOf X img w c) ∧
      (Trap.Stays 0 q s0 (machOf X img w c) → ∀ va, pc / 4096 ≤ va / 4096 → va / 4096 < pc / 4096 + 16 → Trap.sees 0 (machOf X img w c) q va .exec = some (img ((va / 4096 - pc / 4096) * 512 + va % 4096 / 8))) := by
  obtain ⟨⟨beh, b, q⟩, _⟩ := kernel_on_cpu A ow law hi g
  exact always_of (kernel_asm_always (kernel_compiled img) law hi (by decide) b) q
/-! ### The same with CompCert's optimizations -/
theorem Opt.kernel_on_cpu (A : Ready rd wr (Opt.kernelAsm img) sb top 464 sym ent C code gate m0 adr0 s) (ow : ∀ a, own a = true → rd a = false) (law : Lawful X img U) (hi : ∀ i, i < 8192 → img i < 2 ^ 64) {t y} (g : CRun rd wr code gate (KOut own U) (s, C sb Ptrofs.zero) t y) :
    (∃ beh, program_behaves (X86.Asm.semantics optimizedCfg (outer U) (Opt.kernelAsm img)) beh ∧ Seen beh t) ∧ Speaks rd wr code gate (KOut own U) y ∧ (y.2 = stop → program_behaves (X86.Asm.semantics optimizedCfg (outer U) (Opt.kernelAsm img)) (.Terminates t (I 0)) ∧ (y.1.g rax).setWidth 32 = 0) := by
  have F := shows_fine C
  obtain ⟨⟨beh, b, q⟩, sp, e⟩ := on_ready A (Opt.kernel_covered img) (Opt.kernel_lively F law hi) (kernel_meets sysvOpt (okR_ok (Opt.oursR img) (Opt.asm_is img)) (A.loaded adr0 fun _ _ => rfl).zone ow) (plain_put A.mem0 fun beh h e sh => by
    obtain ⟨_, _, _, _, k⟩ := kernel_asm_always (kernel_opt_compiled img) law hi (by decide) ((Opt.kernel_any F law hi).1 h)
    rcases k e sh with k | k | k | ⟨w, c, r, _, k, _⟩
    · exact .inl k
    · exact .inr (.inl k)
    · exact .inr (.inr (.inl k))
    · exact .inr (.inr (.inr ⟨w, c, r, k⟩))) g
  refine ⟨⟨beh, (Opt.kernel_any F law hi).1 b, seen_of q⟩, sp, fun z => ?_⟩
  obtain ⟨r, b, ax⟩ := e z
  have b := (Opt.kernel_any F law hi).1 b
  obtain ⟨rfl, _⟩ := kernel_asm_exit (kernel_opt_compiled img) law hi (by decide) b
  exact ⟨b, ax⟩
theorem Opt.cpu_talks (A : Ready rd wr (Opt.kernelAsm img) sb top 464 sym ent C code gate m0 adr0 s) (ow : ∀ a, own a = true → rd a = false) (law : Lawful X img U) (hi : ∀ i, i < 8192 → img i < 2 ^ 64) {t y} (g : CRun rd wr code gate (KOut own U) (s, C sb Ptrofs.zero) t y) :
    ∃ s0, Trap.Boots 0 X (Trap.image 0 img) pc s0 ∧ ∃ s l, Trap.Talk 0 s0 s l ∧ (l.map Prod.snd = ios t ∨ ∃ t' w c r e, t = t' ++ [handover userName words w c r] ∧ l.map Prod.snd = ios t ++ [e]) := by
  obtain ⟨⟨beh, b, q⟩, _⟩ := Opt.kernel_on_cpu A ow law hi g
  obtain ⟨s0, B, k⟩ := kernel_asm_talks (kernel_opt_compiled img) law hi (by decide) b
  exact ⟨s0, B, k t q⟩
theorem Opt.cpu_always (A : Ready rd wr (Opt.kernelAsm img) sb top 464 sym ent C code gate m0 adr0 s) (ow : ∀ a, own a = true → rd a = false) (law : Lawful X img U) (hi : ∀ i, i < 8192 → img i < 2 ^ 64) {t y} (g : CRun rd wr code gate (KOut own U) (s, C sb Ptrofs.zero) t y) :
    ∃ s0 q, Trap.Boots 0 X (Trap.image 0 img) pc s0 ∧ Trap.Running 0 s0 q ∧ ∀ w c r, handover userName words w c r ∈ (show List event from t) → Trap.Reached 0 X (Trap.image 0 img) (machOf X img w c) ∧
      (Trap.Stays 0 q s0 (machOf X img w c) → ∀ va, pc / 4096 ≤ va / 4096 → va / 4096 < pc / 4096 + 16 → Trap.sees 0 (machOf X img w c) q va .exec = some (img ((va / 4096 - pc / 4096) * 512 + va % 4096 / 8))) := by
  obtain ⟨⟨beh, b, q⟩, _⟩ := Opt.kernel_on_cpu A ow law hi g
  exact always_of (kernel_asm_always (kernel_opt_compiled img) law hi (by decide) b) q
end
end KernelRuns
#print axioms KernelRuns.kernel_meets
#print axioms KernelRuns.kernel_loads
#print axioms KernelRuns.Opt.kernel_loads
#print axioms KernelRuns.kernel_on_cpu
#print axioms KernelRuns.cpu_talks
#print axioms KernelRuns.cpu_always
#print axioms KernelRuns.Opt.cpu_always
#print axioms KernelRuns.Opt.kernel_on_cpu
#print axioms KernelRuns.Opt.cpu_talks
