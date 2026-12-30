-- SPDX-License-Identifier: LicenseRef-INRIA-CompCert
/-
  A bound for the stack of compiled programs.
  This file depends on code under INRIA's non-commercial license (see ../README.md).

  CompCert's assembly semantics gives every function a new block of memory for its frame, so its stack is
  unlimited.  `Bounded.semantics … ext N` is the same semantics on a machine with a stack of `N` bytes: a
  state also says how many bytes are in use, and a step that would need more than `N` is not possible, so the
  program is stuck there.  A call of an external function `ef` that shows an event needs `ext ef` bytes more.

  `check c ext N p` is computed on the assembly program `p`: with `c id` bytes for a call of `id`, each function
  has enough for its own frame and for every function that it calls.  This excludes recursion and calls
  through registers.

  Main theorems, for every Clight program that compiles to a `p` that passes the check:
  `bounded_correct` (the program with the bounded stack does what the Clight program does: a backward
  simulation as in CompCert's own theorem), `bounded_iff` (if the Clight program never goes wrong, the bounded
  stack makes no difference at all), `never_exceeds` (at no moment are more than `N` bytes in use).
-/
import CompCert4Lean.Driver.ClightCompiler
import CompCert4Lean.Common.Behaviors
set_option linter.unusedVariables false
namespace StackBound
open CompCert4Lean CompCert4Lean.Common CompCert4Lean.Common.AST CompCert4Lean.Common.Events
open CompCert4Lean.Common.Globalenvs CompCert4Lean.Common.Smallstep CompCert4Lean.Common.Memory CompCert4Lean.Common.Values
open CompCert4Lean.Lib.Integers
open CompCert4Lean.Foundation.Numbers.Rocq.Coq (intOfZ posToNat PArith.BinPos.Pos.posToNat_succ)
abbrev ASt := X86.Asm.state
abbrev AGe := X86.Asm.genv

/-! ## The machine with a bounded stack -/
/-- the bytes that a frame of size `z` takes on the real stack: CompCert expands `Pallocframe z` to a subtraction from rsp that keeps it a multiple of 16; the return address, 8 bytes that the call has pushed, is part of `z` -/
def size (z : Foundation.Numbers.Rocq.Coq.Z) : Int := (intOfZ z + 15) / 16 * 16
/-- what an instruction does to the number of bytes in use: the pseudo-instructions `Pallocframe` and `Pfreeframe` make and remove a frame.  Nothing else that the compiler emits moves rsp for good. -/
def adj : X86.Asm.instruction → Int
  | .Pallocframe sz _ _ => size sz
  | .Pfreeframe sz _ _ => - size sz
  | _ => 0
/-- the same for the instruction that is next in a state -/
def grow (ge : AGe) : ASt → Int
  | .State rs _ => match rs .PC with
    | .Vptr b ofs => match Genv.find_funct_ptr ge b with
      | some (.Internal f) => match X86.Asm.find_instr (Ptrofs.unsigned ofs) f.fn_code with
        | some i => adj i
        | none => 0
      | _ => 0
    | _ => 0
/-- what an external function needs, if it is called next -/
def needs (ext : external_function → Int) (ge : AGe) : ASt → Int
  | .State rs _ => match rs .PC with
    | .Vptr b _ => match Genv.find_funct_ptr ge b with
      | some (.External ef) => ext ef
      | _ => 0
    | _ => 0
/-- **A step with a stack of `N` bytes**, of which `s.2` are in use -/
structure Step (cfg : Config.CompilerConfig) (xi : ExternalCalls.ExternalCalls) (ext : external_function → Int) (N : Int) (ge : AGe) (s : ASt × Int) (t : trace) (s' : ASt × Int) : Prop where
  step : X86.Asm.step cfg xi ge s.1 t s'.1
  used : s'.2 = s.2 + grow ge s.1
  fits : s'.2 ≤ N
  room : t ≠ E0 → s.2 + needs ext ge s.1 ≤ N
/-- **The assembly semantics with a stack of `N` bytes.**  A program that needs more is stuck: its behaviour is `Goes_wrong`. -/
def Bounded.semantics (cfg : Config.CompilerConfig) (xi : ExternalCalls.ExternalCalls) (ext : external_function → Int) (N : Int) (p : X86.Asm.program) : Smallstep.semantics :=
  Semantics (Step cfg xi ext N) (fun s => X86.Asm.initial_state p s.1 ∧ s.2 = 0) (fun s r => X86.Asm.final_state s.1 r) (Genv.globalenv p)

/-! ## The check -/
/-- one instruction of a function that has `c id = a` bytes, `sz` of them for its own frame -/
def okI (c : ident → Int) (a sz : Int) : X86.Asm.instruction → Bool
  | .Pcall_s j _ => decide (sz + c j ≤ a)
  | .Pjmp_s j _ => decide (c j ≤ a)
  | .Pcall_r _ _ | .Pjmp_r _ _ => false
  | .Pfreeframe s _ _ => decide (0 ≤ size s)
  | _ => true
def okF (c : ident → Int) (a : Int) (f : X86.Asm.function) : Bool :=
  match f.fn_code with
  | .Pallocframe sz _ _ :: l => decide (0 ≤ size sz) && decide (size sz ≤ a) && l.all (okI c a (size sz))
  | _ => false
def okD (c : ident → Int) (ext : external_function → Int) : ident × globdef X86.Asm.fundef Unit → Bool
  | (id, .Gfun (.Internal f)) => okF c (c id) f
  | (id, .Gfun (.External ef)) => decide (ext ef ≤ c id)
  | (_, .Gvar _) => true
/-- **The check**: `c id` bytes are enough for a call of `id`, and `N` for `main` -/
def check (c : ident → Int) (ext : external_function → Int) (N : Int) (p : X86.Asm.program) : Bool :=
  decide (0 ≤ N) && decide (c p.prog_main ≤ N) && p.prog_defs.all (okD c ext)

/-! ## Memory only gets more blocks, and one more in a step only by `Pallocframe` or an external call -/
def nb (m : mem) : Nat := posToNat m.nextblock
def anb : ASt → Nat | .State _ m => nb m
def isAlloc : X86.Asm.instruction → Bool | .Pallocframe .. => true | _ => false
theorem nb_store {chunk m a v m'} (h : Mem.storev chunk m a v = some m') : nb m' = nb m := by
  cases a <;> simp only [Mem.storev] at h <;> first | cases h | skip
  exact congrArg posToNat (Mem.nextblock_store _ _ _ _ _ _ h)
theorem load_next {ge chunk m a rs rd rs' m'} (h : X86.Asm.exec_load ge chunk m a rs rd = .Next rs' m') : nb m' = nb m := by
  unfold X86.Asm.exec_load at h; split at h <;> cases h; rfl
theorem store_next {ge chunk m a rs r l rs' m'} (h : X86.Asm.exec_store ge chunk m a rs r l = .Next rs' m') : nb m' = nb m := by
  unfold X86.Asm.exec_store at h
  split at h
  · next e => cases h; exact nb_store e
  · cases h
theorem goto_next {f l rs m rs' m'} (h : X86.Asm.goto_label f l rs m = .Next rs' m') : nb m' = nb m := by
  unfold X86.Asm.goto_label at h; split at h <;> try cases h
  split at h <;> cases h; rfl
theorem alloc_next {ge f sz a b rs m rs' m'} (h : X86.Asm.exec_instr ge f (.Pallocframe sz a b) rs m = .Next rs' m') : nb m' = nb m + 1 := by
  simp only [X86.Asm.exec_instr] at h
  split at h
  · cases h
  · next e1 =>
    split at h
    · cases h
    · next e2 =>
      cases h
      rw [nb_store e2, nb_store e1]
      exact (congrArg posToNat (Mem.nextblock_alloc m .Z0 sz (Mem.alloc m .Z0 sz).1 (Mem.alloc m .Z0 sz).2 rfl)).trans (PArith.BinPos.Pos.posToNat_succ _)
theorem exec_next {ge f i rs m rs' m'} (h : X86.Asm.exec_instr ge f i rs m = .Next rs' m') (n : isAlloc i = false) : nb m' = nb m := by
  cases i <;> simp only [X86.Asm.exec_instr] at h <;> first
    | (cases h; rfl; done)
    | (cases h; done)
    | exact load_next h
    | exact store_next h
    | exact goto_next h
    | (cases n; done)
    | (repeat' split at h) <;> first
      | (cases h; rfl; done)
      | (cases h; done)
      | exact goto_next h
      | (cases h; exact congrArg posToNat (Mem.nextblock_free _ _ _ _ _ (by assumption)))
/-- a function's instructions -/
abbrev body (f : X86.Asm.function) : List X86.Asm.instruction := f.fn_code
theorem find_mem {i} : ∀ {l : List X86.Asm.instruction} {pos}, X86.Asm.find_instr pos l = some i → i ∈ l
  | [], _, h => by cases h
  | j :: l, pos, h => by
    simp only [X86.Asm.find_instr] at h
    split at h
    · cases h; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (find_mem h)
section
variable {cfg : Config.CompilerConfig} {xi : ExternalCalls.ExternalCalls} {ext : external_function → Int} {N : Int} {ge : AGe}
theorem ext_nb {ef sge vs m t v m'} (h : external_call xi ef sge vs m t v m') : nb m ≤ nb m' := external_call_nextblock _ _ _ _ _ _ _ _ h
theorem step_nb {s t s'} (h : X86.Asm.step cfg xi ge s t s') : anb s ≤ anb s' := by
  cases h with
  | exec_step_internal b ofs f i rs m rs' m' h1 h2 h3 h4 =>
    cases e : isAlloc i
    · exact Nat.le_of_eq (exec_next h4 e).symm
    · cases i <;> cases e
      exact Nat.le_trans (Nat.le_succ _) (Nat.le_of_eq (alloc_next h4).symm)
  | exec_step_builtin b ofs f ef args res rs m vargs t vres rs' m' h1 h2 h3 h4 h5 h6 => exact ext_nb h5
  | exec_step_external b ef args res rs m t rs' m' h1 h2 h3 h4 h5 => exact ext_nb h4
theorem grow_at {rs m b ofs f i} (h1 : rs .PC = .Vptr b ofs) (h2 : Genv.find_funct_ptr ge b = some (.Internal f)) (h3 : X86.Asm.find_instr (Ptrofs.unsigned ofs) f.fn_code = some i) :
    grow ge (.State rs m) = adj i := by unfold grow; simp only [h1, h2, h3]
/-- no frame has a negative size -/
def Frees (ge : AGe) : Prop := ∀ b f, Genv.find_funct_ptr ge b = some (.Internal f) → ∀ sz a a', X86.Asm.instruction.Pfreeframe sz a a' ∈ body f → 0 ≤ size sz
/-- a step after which there are no more blocks than before needs no more stack -/
theorem step_grow (F : Frees ge) {s t s'} (h : X86.Asm.step cfg xi ge s t s') (n : anb s' ≤ anb s) : grow ge s ≤ 0 := by
  cases h with
  | exec_step_internal b ofs f i rs m rs' m' h1 h2 h3 h4 =>
    rw [grow_at h1 h2 h3]
    cases i with
    | Pallocframe sz a b => have := alloc_next h4; unfold anb at n; dsimp only at n; omega
    | Pfreeframe sz a a' => have := F b f h2 sz a a' (find_mem h3); show - size sz ≤ 0; omega
    | _ => exact Int.le_refl _
  | exec_step_builtin b ofs f ef args res rs m vargs t vres rs' m' h1 h2 h3 h4 h5 h6 => rw [grow_at h1 h2 h3]; exact Int.le_refl _
  | exec_step_external b ef args res rs m t rs' m' h1 h2 h3 h4 h5 => unfold grow; have h1 : rs .PC = _ := h1; simp only [h1, h2]; exact Int.le_refl _
theorem star_nb {s t s'} (h : star (X86.Asm.step cfg xi) ge s t s') : anb s ≤ anb s' := by
  induction h with
  | star_refl => exact Nat.le_refl _
  | star_step _ _ _ _ _ _ a _ _ ih => exact Nat.le_trans (step_nb a) ih
theorem app_nil {t1 t2 : trace} (h : E0 = Eapp t1 t2) : t1 = E0 ∧ t2 = E0 := List.append_eq_nil_iff.1 h.symm
/-- **A silent run that allocates nothing never needs more stack than at its start** -/
theorem quiet (F : Frees ge) {s t s'} (h : star (X86.Asm.step cfg xi) ge s t s') : t = E0 → anb s' ≤ anb s → ∀ d, d ≤ N → ∃ d', d' ≤ d ∧ star (Step cfg xi ext N) ge (s, d) E0 (s', d') := by
  induction h with
  | star_refl => exact fun _ _ d _ => ⟨d, Int.le_refl _, .star_refl _⟩
  | star_step s1 t1 s2 t2 s3 t a b e ih =>
    intro z n d l
    subst z
    obtain ⟨rfl, rfl⟩ := app_nil e
    have g := step_grow F a (Nat.le_trans (star_nb b) n)
    obtain ⟨d', l', q⟩ := ih rfl (Nat.le_trans n (step_nb a)) (d + grow ge s1) (by omega)
    exact ⟨d', by omega, .star_step _ E0 (s2, d + grow ge s1) E0 _ _ ⟨a, rfl, by dsimp only; omega, fun h => absurd rfl h⟩ q rfl⟩
/-- ... and so for a run that is not empty -/
theorem quiet_plus (F : Frees ge) {s s'} (h : plus (X86.Asm.step cfg xi) ge s E0 s') (n : anb s' ≤ anb s) (d) (l : d ≤ N) : ∃ d', d' ≤ d ∧ plus (Step cfg xi ext N) ge (s, d) E0 (s', d') := by
  cases h with
  | plus_left t1 s2 t2 _ _ a b e =>
    obtain ⟨rfl, rfl⟩ := app_nil e
    have g := step_grow F a (Nat.le_trans (star_nb b) n)
    obtain ⟨d', l', q⟩ := quiet (ext := ext) (N := N) F b rfl (Nat.le_trans n (step_nb a)) (d + grow ge s) (by omega)
    exact ⟨d', by omega, .plus_left _ E0 (s2, d + grow ge s) E0 _ _ ⟨a, rfl, by dsimp only; omega, fun h => absurd rfl h⟩ q rfl⟩
/-- **The first step decides**: a silent run that allocates nothing after its first step -/
theorem first_plus (F : Frees ge) {s s'} (h : plus (X86.Asm.step cfg xi) ge s E0 s') (n : ∀ s2, X86.Asm.step cfg xi ge s E0 s2 → anb s' ≤ anb s2) (d) (l : d + grow ge s ≤ N) :
    ∃ d', d' ≤ d + grow ge s ∧ plus (Step cfg xi ext N) ge (s, d) E0 (s', d') := by
  cases h with
  | plus_left t1 s2 t2 _ _ a b e =>
    obtain ⟨rfl, rfl⟩ := app_nil e
    obtain ⟨d', l', q⟩ := quiet (ext := ext) (N := N) F b rfl (n _ a) (d + grow ge s) l
    exact ⟨d', l', .plus_left _ E0 (s2, d + grow ge s) E0 _ _ ⟨a, rfl, l, fun h => absurd rfl h⟩ q rfl⟩
/-- the same for a call of an external function, which shows all that the run shows -/
theorem call_plus (F : Frees ge) {s t s'} (h : plus (X86.Asm.step cfg xi) ge s t s') (g : grow ge s = 0) (n : ∀ t1 s2 t2, X86.Asm.step cfg xi ge s t1 s2 → t = Eapp t1 t2 → t2 = E0 ∧ anb s' ≤ anb s2) (d) (l : d ≤ N)
    (r : t ≠ E0 → d + needs ext ge s ≤ N) : ∃ d', d' ≤ d ∧ plus (Step cfg xi ext N) ge (s, d) t (s', d') := by
  cases h with
  | plus_left t1 s2 t2 _ _ a b e =>
    obtain ⟨rfl, n⟩ := n t1 s2 t2 a e
    have e : t = t1 := e.trans (List.append_nil t1)
    subst e
    obtain ⟨d', l', q⟩ := quiet (ext := ext) (N := N) F b rfl n d l
    exact ⟨d', l', .plus_left _ t (s2, d) E0 _ _ ⟨a, by dsimp only; rw [g, Int.add_zero], l, r⟩ q (List.append_nil t).symm⟩
end

/-! ## Mach, the language before assembly, has an explicit call stack -/
section
abbrev MCode := List Backend.Mach.instruction
abbrev mbody (f : Backend.Mach.function) : MCode := f.fn_code
abbrev MGe := Genv.t Backend.Mach.fundef Unit
open CompCert4Lean.X86.Asmgen (transl_code transl_instr transf_function)
open CompCert4Lean.X86.Asmgenproof (match_prog match_states symbols_preserved senv_preserved functions_translated functions_transl step_simulation)
theorem transl_cons {f i} {c : MCode} {p tc} (h : transl_code f (i :: c) p = .OK tc) : ∃ q k, transl_code f c q = .OK k ∧ transl_instr f i p k = .OK tc := by
  change CompCert4Lean.Common.Errors.bind (transl_code f c (X86.Asmgen.it1_is_parent p i)) (transl_instr f i p) = .OK tc at h
  cases e : transl_code f c (X86.Asmgen.it1_is_parent p i) with
  | Error m => simp [e, CompCert4Lean.Common.Errors.bind] at h
  | OK k => exact ⟨_, k, e, by simpa only [e, CompCert4Lean.Common.Errors.bind] using h⟩
/-- the body of a translated function -/
theorem transf_body {f tf} (h : transf_function f = .OK tf) : ∃ k, transl_code f (mbody f) true = .OK k ∧ body tf = .Pallocframe f.fn_stacksize f.fn_retaddr_ofs f.fn_link_ofs :: k := by
  have h1 : X86.Asmgen.transl_function f = .OK tf := by
    unfold transf_function at h
    cases e : X86.Asmgen.transl_function f with
    | Error m => rw [e] at h; cases h
    | OK g =>
      rw [e] at h
      change (match Lib.Coqlib.zlt Ptrofs.max_unsigned (Lib.Coqlib.list_length_z g.fn_code) with | .left _ => _ | .right _ => _) = Errors.res.OK tf at h
      split at h <;> cases h
      rfl
  unfold X86.Asmgen.transl_function at h1
  rw [Backend.Asmgenproof0.transl_code'_transl_code] at h1
  cases e : transl_code f f.fn_code true with
  | Error m => rw [e] at h1; cases h1
  | OK k => rw [e] at h1; cases h1; exact ⟨k, rfl, rfl⟩
/-- an instruction of Mach, and what its translation begins with or contains -/
def Has (i : Backend.Mach.instruction) (l : List X86.Asm.instruction) : Prop :=
  match i with
  | .Mcall _ (.inl _) => ∃ r sg, .Pcall_r r sg ∈ l
  | .Mcall _ (.inr j) => ∃ sg, .Pcall_s j sg ∈ l
  | .Mtailcall _ (.inl _) => ∃ r sg, .Pjmp_r r sg ∈ l
  | .Mtailcall _ (.inr j) => ∃ sg, .Pjmp_s j sg ∈ l
  | _ => True
theorem bind_ok {A B : Type} {x : Errors.res A} {g : A → Errors.res B} {b} (h : X86.Asmgen.bindRes x g = .OK b) : ∃ a, x = .OK a ∧ g a = .OK b := by
  cases x with
  | OK a => exact ⟨a, rfl, h⟩
  | Error m => cases h
theorem transl_has {f i p k l} (h : transl_instr f i p k = .OK l) : Has i l := by
  cases i with
  | Mcall sg r => cases r with
    | inl r => obtain ⟨r', _, h⟩ := bind_ok h; cases h; exact ⟨_, _, List.mem_cons_self⟩
    | inr j => cases h; exact ⟨_, List.mem_cons_self⟩
  | Mtailcall sg r => cases r with
    | inl r => obtain ⟨r', _, h⟩ := bind_ok h; cases h; exact ⟨_, _, List.mem_cons_of_mem _ List.mem_cons_self⟩
    | inr j => cases h; exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self⟩
  | _ => trivial
theorem tail_mem {A : Type} {k l : List A} (h : Lib.Coqlib.is_tail k l) : ∀ i ∈ k, i ∈ l := by
  induction h with
  | refl => exact fun _ h => h
  | cons _ _ ih => exact fun i h => List.mem_cons_of_mem _ (ih i h)
theorem transl_tail {f i p} {k l : List X86.Asm.instruction} (h : transl_instr f i p k = .OK l) : ∀ x ∈ k, x ∈ l := by
  have := X86.Asmgenproof.transl_instr_label f i p k l h
  cases i with
  | Mlabel lb => cases h; exact fun _ h => List.mem_cons_of_mem _ h
  | _ => exact tail_mem this.1
theorem transl_body {f} : ∀ {l : MCode} {p tc}, transl_code f l p = .OK tc → ∀ i ∈ l, Has i tc
  | [], _, _, _, _, h => by cases h
  | j :: l, p, tc, h, i, hi => by
    obtain ⟨q, k, hk, hj⟩ := transl_cons h
    cases hi with
    | head => exact transl_has hj
    | tail _ hi =>
      have T := transl_tail hj
      have H := transl_body hk i hi
      unfold Has at H ⊢
      split at H <;> first
        | exact let ⟨r, sg, h⟩ := H; ⟨r, sg, T _ h⟩
        | exact let ⟨sg, h⟩ := H; ⟨sg, T _ h⟩
        | trivial
theorem label_mem {lb} : ∀ {l l' : MCode}, Backend.Mach.find_label lb l = some l' → ∀ i ∈ l', i ∈ l
  | [], _, h => by cases h
  | j :: l, l', h => by
    simp only [Backend.Mach.find_label] at h
    split at h
    · cases h; exact fun _ h => List.mem_cons_of_mem _ h
    · exact fun i hi => List.mem_cons_of_mem _ (label_mem h i hi)

/-! ## What the check says about Mach -/
variable {cfg : Config.CompilerConfig} {xi : ExternalCalls.ExternalCalls} {ext : external_function → Int} {N : Int} {c : ident → Int} {prog : Backend.Mach.program} {tprog : X86.Asm.program}
theorem in_defs {F V : Type} {p : AST.program F V} {id b f} (h1 : Genv.find_symbol (Genv.globalenv p) id = some b) (h2 : Genv.find_funct_ptr (Genv.globalenv p) b = some f) : (id, .Gfun f) ∈ p.prog_defs :=
  AST.in_prog_defmap _ _ _ _ _ ((Genv.find_def_symbol _ _ _ _ _).2 ⟨b, h1, (Genv.find_funct_ptr_iff _ _ _ _ _).1 h2⟩)
theorem check_def (K : check c ext N tprog = true) {d} (h : d ∈ tprog.prog_defs) : okD c ext d = true := by
  unfold check at K; rw [Bool.and_eq_true] at K; exact List.all_eq_true.1 K.2 _ h
theorem check_main (K : check c ext N tprog = true) : 0 ≤ N ∧ c tprog.prog_main ≤ N := by
  unfold check at K; simp only [Bool.and_eq_true, decide_eq_true_eq] at K; exact K.1
theorem check_frees (K : check c ext N tprog = true) : Frees (Genv.globalenv tprog) := fun b f h sz a a' m => by
  obtain ⟨id, h⟩ := Genv.find_funct_ptr_inversion _ _ _ _ _ h
  have := check_def K h
  unfold okD okF at this
  dsimp only at this
  split at this
  · next e =>
    unfold body at m
    rw [e] at m
    simp only [Bool.and_eq_true] at this
    cases m with
    | tail _ m => exact of_decide_eq_true (List.all_eq_true.1 this.2 _ m)
  · cases this
/-- what one instruction of Mach may need, in a function with `a` bytes, `sz` of them for its own frame -/
def OkI (c : ident → Int) (a sz : Int) : Backend.Mach.instruction → Prop
  | .Mcall _ (.inr j) => sz + c j ≤ a
  | .Mtailcall _ (.inr j) => c j ≤ a
  | .Mcall _ (.inl _) | .Mtailcall _ (.inl _) => False
  | _ => True
theorem fun_ok (M : match_prog prog tprog) (K : check c ext N tprog = true) {id b f} (h1 : Genv.find_symbol (Genv.globalenv prog) id = some b) (h2 : Genv.find_funct_ptr (Genv.globalenv prog) b = some (.Internal f)) :
    0 ≤ size f.fn_stacksize ∧ size f.fn_stacksize ≤ c id ∧ ∀ i ∈ mbody f, OkI c (c id) (size f.fn_stacksize) i := by
  obtain ⟨tf, h3, e⟩ := functions_translated prog tprog M b _ h2
  obtain ⟨g, e1, e2⟩ : ∃ g, transf_function f = .OK g ∧ tf = .Internal g := by
    unfold X86.Asmgen.transf_fundef transf_partial_fundef at e
    dsimp only at e
    cases q : transf_function f with
    | Error m => rw [q] at e; cases e
    | OK g => rw [q] at e; cases e; exact ⟨g, rfl, rfl⟩
  subst e2
  have k := check_def K (in_defs ((symbols_preserved prog tprog M id).trans h1) h3)
  obtain ⟨l, tl, eb⟩ := transf_body e1
  unfold okD okF at k
  unfold body at eb
  dsimp only at k
  rw [eb] at k
  simp only [Bool.and_eq_true, decide_eq_true_eq] at k
  refine ⟨k.1.1, k.1.2, fun i hi => ?_⟩
  have H := transl_body tl i hi
  have k := List.all_eq_true.1 k.2
  unfold Has at H
  split at H
  · obtain ⟨r, sg, H⟩ := H; exact absurd (k _ H) (by simp [okI])
  · obtain ⟨sg, H⟩ := H; have := k _ H; simpa [okI, OkI] using this
  · obtain ⟨r, sg, H⟩ := H; exact absurd (k _ H) (by simp [okI])
  · obtain ⟨sg, H⟩ := H; have := k _ H; simpa [okI, OkI] using this
  · next n1 n2 n3 n4 => unfold OkI; split <;> first | trivial | (exact absurd rfl (n1 _ _)) | (exact absurd rfl (n2 _ _)) | (exact absurd rfl (n3 _ _)) | (exact absurd rfl (n4 _ _))

/-! ## The invariant: the call stack of Mach needs no more than the check has counted -/
/-- the frame of the function at `b` -/
def frame (ge : MGe) (b : Values.block) : Int := match Genv.find_funct_ptr ge b with | some (.Internal f) => size f.fn_stacksize | _ => 0
/-- all frames of the callers -/
def usedS (ge : MGe) : List Backend.Mach.stackframe → Int
  | [] => 0
  | .Stackframe b _ _ _ :: s => usedS ge s + frame ge b
/-- the function `f`, called `id`, runs with the code `l` still to come, on top of `u` bytes -/
def Runs (c : ident → Int) (N : Int) (ge : MGe) (b : Values.block) (l : MCode) (u : Int) : Prop :=
  ∃ id f, Genv.find_symbol ge id = some b ∧ Genv.find_funct_ptr ge b = some (.Internal f) ∧ (∀ i ∈ l, i ∈ mbody f) ∧ u + c id ≤ N
def StackOk (c : ident → Int) (N : Int) (ge : MGe) : List Backend.Mach.stackframe → Prop
  | [] => True
  | .Stackframe b _ _ l :: s => StackOk c N ge s ∧ Runs c N ge b l (usedS ge s)
/-- **The invariant** for a state of Mach, when at most `d` bytes are in use -/
def Inv (c : ident → Int) (N : Int) (ge : MGe) (d : Int) : Backend.Mach.state → Prop
  | .State s b _ l _ _ => StackOk c N ge s ∧ Runs c N ge b l (usedS ge s) ∧ d ≤ usedS ge s + frame ge b
  | .Callstate s b _ _ => StackOk c N ge s ∧ (∃ id, Genv.find_symbol ge id = some b ∧ usedS ge s + c id ≤ N) ∧ d ≤ usedS ge s ∧ d ≤ N
  | .Returnstate s _ _ => StackOk c N ge s ∧ d ≤ usedS ge s ∧ d ≤ N
theorem Inv.mono {ge d d' S} (I : Inv c N ge d S) (h : d' ≤ d) : Inv c N ge d' S := by
  cases S with
  | State => exact ⟨I.1, I.2.1, Int.le_trans h I.2.2⟩
  | Callstate => exact ⟨I.1, I.2.1, Int.le_trans h I.2.2.1, Int.le_trans h I.2.2.2⟩
  | Returnstate => exact ⟨I.1, Int.le_trans h I.2.1, Int.le_trans h I.2.2⟩
theorem frame_eq {ge b f} (h : Genv.find_funct_ptr ge b = some (.Internal f)) : frame ge b = size f.fn_stacksize := by unfold frame; simp only [h]
theorem Inv.fits (M : match_prog prog tprog) (K : check c ext N tprog = true) {d S} (I : Inv c N (Genv.globalenv prog) d S) : d ≤ N := by
  cases S with
  | State =>
    obtain ⟨_, ⟨id, f, h1, h2, _, h3⟩, h4⟩ := I
    have := (fun_ok M K h1 h2).2.1
    rw [frame_eq h2] at h4; omega
  | Callstate => exact I.2.2.2
  | Returnstate => exact I.2.2
/-- the next instruction needs no more than the check has counted -/
theorem Runs.head (M : match_prog prog tprog) (K : check c ext N tprog = true) {b i l u f} (R : Runs c N (Genv.globalenv prog) b (i :: l) u) (h : Genv.find_funct_ptr (Genv.globalenv prog) b = some (.Internal f)) :
    ∃ a, OkI c a (size f.fn_stacksize) i ∧ u + a ≤ N := by
  obtain ⟨id, f', h1, h2, h3, h4⟩ := R
  cases h.symm.trans h2
  exact ⟨c id, (fun_ok M K h1 h2).2.2 i (h3 i List.mem_cons_self), h4⟩
theorem Runs.tail {ge b i l u} (R : Runs c N ge b (i :: l) u) : Runs c N ge b l u :=
  let ⟨id, f, h1, h2, h3, h4⟩ := R; ⟨id, f, h1, h2, fun i h => h3 i (List.mem_cons_of_mem _ h), h4⟩
theorem Runs.jump {ge b l u f lb l'} (R : Runs c N ge b l u) (h : Genv.find_funct_ptr ge b = some (.Internal f)) (j : Backend.Mach.find_label lb f.fn_code = some l') : Runs c N ge b l' u := by
  obtain ⟨id, f', h1, h2, _, h4⟩ := R
  cases h.symm.trans h2
  exact ⟨id, f, h1, h2, label_mem j, h4⟩

/-! ## The simulation -/
def mnb : Backend.Mach.state → Nat | .State _ _ _ _ _ m | .Callstate _ _ _ m | .Returnstate _ _ m => nb m
theorem ext_eq {m m' : mem} (h : Mem.extends m m') : nb m' = nb m := (congrArg posToNat h.mext_next).symm
theorem match_nb {S s} (m : match_states prog S s) : anb s = mnb S := by cases m <;> exact ext_eq (by assumption)
abbrev MStep (cfg : Config.CompilerConfig) (xi : ExternalCalls.ExternalCalls) (prog : Backend.Mach.program) := Backend.Mach.step cfg xi Backend.Asmgenproof0.return_address_offset (Genv.globalenv prog)
/-- what is to be proved of a step of Mach -/
def Sim (cfg : Config.CompilerConfig) (xi : ExternalCalls.ExternalCalls) (ext : external_function → Int) (N : Int) (c : ident → Int) (prog : Backend.Mach.program) (tprog : X86.Asm.program) (S : Backend.Mach.state) (t : trace) (S' : Backend.Mach.state) (s : ASt) (d : Int) : Prop :=
  (∃ s', plus (Step cfg xi ext N) (Genv.globalenv tprog) (s, d) t s' ∧ match_states prog S' s'.1 ∧ Inv c N (Genv.globalenv prog) s'.2 S') ∨
  (X86.Asmgenproof.measure S' < X86.Asmgenproof.measure S ∧ t = E0 ∧ match_states prog S' s ∧ Inv c N (Genv.globalenv prog) d S')
/-- steps that allocate nothing and free nothing -/
theorem sim_quiet (M : match_prog prog tprog) (K : check c ext N tprog = true) {S S' s d} (h : MStep cfg xi prog S E0 S') (m : match_states prog S s) (e : mnb S' = mnb S) (l : d ≤ N) (I : Inv c N (Genv.globalenv prog) d S') : Sim cfg xi ext N c prog tprog S E0 S' s d := by
  rcases step_simulation cfg xi prog tprog M S E0 S' h s m with ⟨s', p, m'⟩ | ⟨a, b, m'⟩
  · obtain ⟨d', l', q⟩ := quiet_plus (ext := ext) (N := N) (check_frees K) p (by rw [match_nb m', match_nb m, e]; exact Nat.le_refl _) d l
    exact .inl ⟨(s', d'), q, m', I.mono l'⟩
  · exact .inr ⟨a, b, m', I⟩
/-- the instruction that comes next in the translation -/
theorem next_instr (M : match_prog prog tprog) {S b sp i l rs m f s} (m' : match_states prog (.State S b sp (i :: l) rs m) s) (h : Genv.find_funct_ptr (Genv.globalenv prog) b = some (.Internal f)) :
    ∃ p k tc g r mm ofs, s = .State r mm ∧ r .PC = .Vptr b ofs ∧ Genv.find_funct_ptr (Genv.globalenv tprog) b = some (.Internal g) ∧ transl_instr f i p k = .OK tc ∧ (∀ x q, tc = x :: q → X86.Asm.find_instr (Ptrofs.unsigned ofs) g.fn_code = some x) ∧
      Backend.Asmgenproof0.agree rs sp r ∧ Mem.extends m mm := by
  cases m' with
  | match_states_intro _ _ _ _ p _ _ mm r f' g tc _ h' x a ag _ =>
    cases h.symm.trans h'
    generalize e : r .PC = v at a
    cases a with
    | intro _ ofs _ _ _ _ _ _ htr hc ht =>
      obtain ⟨q, k, _, hi⟩ := transl_cons hc
      exact ⟨p, k, tc, g, r, mm, ofs, rfl, e, functions_transl prog tprog M b f g h htr, hi, fun x q z => Backend.Asmgenproof0.find_instr_tail _ x q _ (z ▸ ht), ag, x⟩
/-- a step that frees the frame first -/
theorem sim_free (M : match_prog prog tprog) (K : check c ext N tprog = true) {S b sp i l rs m f S' s d} (h : MStep cfg xi prog (.State S b sp (i :: l) rs m) E0 S') (m' : match_states prog (.State S b sp (i :: l) rs m) s)
    (hf : Genv.find_funct_ptr (Genv.globalenv prog) b = some (.Internal f)) (e : mnb S' = nb m) (z : X86.Asmgenproof.measure (.State S b sp (i :: l) rs m) = 0)
    (g : ∀ p k tc, transl_instr f i p k = .OK tc → ∃ a a' q, tc = .Pfreeframe f.fn_stacksize a a' :: q) (l' : d ≤ N) (nn : 0 ≤ size f.fn_stacksize)
    (I : Inv c N (Genv.globalenv prog) (d - size f.fn_stacksize) S') : Sim cfg xi ext N c prog tprog (.State S b sp (i :: l) rs m) E0 S' s d := by
  rcases step_simulation cfg xi prog tprog M _ E0 S' h s m' with ⟨s', p, m1⟩ | ⟨a, _⟩
  · obtain ⟨p1, k, tc, tf, r, mm, ofs, rfl, h1, h2, h3, h4, _, _⟩ := next_instr M m' hf
    obtain ⟨a, a', q, rfl⟩ := g _ _ _ h3
    have gr : grow (Genv.globalenv tprog) (.State r mm) = - size f.fn_stacksize := grow_at h1 h2 (h4 _ _ rfl)
    obtain ⟨d', l1, q⟩ := first_plus (ext := ext) (N := N) (check_frees K) p (fun s2 a => by
      have := step_nb a
      rw [match_nb m'] at this
      rw [match_nb m1, e]; exact this) d (by rw [gr]; omega)
    exact .inl ⟨(s', d'), q, m1, I.mono (by rw [gr] at l1; dsimp only; omega)⟩
  · rw [z] at a; cases a
theorem match_len {ge : Senv.t} {t t' : trace} (h : match_traces ge t t') : t.length = t'.length := by cases h <;> rfl
/-- a call of an external function shows everything in its first step -/
theorem call_trace {ge : Senv.t} {t t1 t2 : trace} (h : match_traces ge t1 t) (e : t = Eapp t1 t2) : t2 = E0 ∧ t1 = t := by
  have l := match_len h
  subst e
  have : t2 = [] := List.length_eq_zero_iff.1 (by
    have l : t1.length = (List.append t1 t2).length := l
    have q : (List.append t1 t2).length = t1.length + t2.length := List.length_append
    omega)
  subst this
  exact ⟨rfl, (List.append_nil t1).symm⟩
/-- the result of an external call in both languages: the memories have equally many blocks -/
theorem call_nb (M : match_prog prog tprog) {ef vs vs' m mm t t1 t2 v v1 m' m1} (h : external_call xi ef (Genv.to_senv (Genv.globalenv prog)) vs m t v m') (x : Mem.extends m mm) (le : Val.lessdef_list vs vs')
    (h1 : external_call xi ef (Genv.to_senv (Genv.globalenv tprog)) vs' mm t1 v1 m1) (e : t = Eapp t1 t2) : t2 = E0 ∧ nb m1 = nb m' := by
  obtain ⟨v2, m2, h2, _, x2, _⟩ := external_call_mem_extends_proof xi ef _ _ _ _ _ _ _ _ h x le
  have h2 := external_call_symbols_preserved_proof xi ef _ _ _ _ _ _ _ (senv_preserved prog tprog M) h2
  obtain ⟨a, b⟩ := external_call_determ_proof xi _ _ _ _ _ _ _ _ _ _ h1 h2
  obtain ⟨z, e⟩ := call_trace a e
  obtain ⟨_, rfl⟩ := b e
  exact ⟨z, ext_eq x2⟩
theorem sim_ext (M : match_prog prog tprog) (K : check c ext N tprog = true) {st b rs m S' t s d ef args v m'} (h : MStep cfg xi prog (.Callstate st b rs m) t S') (m0 : match_states prog (.Callstate st b rs m) s)
    (hf : Genv.find_funct_ptr (Genv.globalenv prog) b = some (.External ef)) (ha : Backend.Mach.extcall_arguments cfg rs m (Backend.Mach.parent_sp st) (ef_sig ef) args) (hc : external_call xi ef (Genv.to_senv (Genv.globalenv prog)) args m t v m')
    (e : mnb S' = nb m') (l : d ≤ N) (r : d + ext ef ≤ N) (I : Inv c N (Genv.globalenv prog) d S') : Sim cfg xi ext N c prog tprog (.Callstate st b rs m) t S' s d := by
  rcases step_simulation cfg xi prog tprog M _ t S' h s m0 with ⟨s', p, m1⟩ | ⟨a, _⟩
  · cases m0 with
    | match_states_call _ _ _ _ mm r0 _ x ag hpc _ =>
      obtain ⟨tf, h2, e2⟩ := functions_translated prog tprog M b _ hf
      cases e2
      have hp : r0 .PC = .Vptr b Ptrofs.zero := hpc
      have g0 : grow (Genv.globalenv tprog) (.State r0 mm) = 0 := by unfold grow; simp only [hp, h2]
      have n0 : needs ext (Genv.globalenv tprog) (.State r0 mm) = ext ef := by unfold needs; simp only [hp, h2]
      obtain ⟨d', l1, q⟩ := call_plus (ext := ext) (N := N) (check_frees K) p g0 (fun t1 s2 t2 a z => by
        cases a with
        | exec_step_internal b' ofs f i _ _ _ _ k1 k2 => cases hp.symm.trans k1; cases h2.symm.trans k2
        | exec_step_builtin b' ofs f ef args res _ _ vargs _ vres _ _ k1 k2 => cases hp.symm.trans k1; cases h2.symm.trans k2
        | exec_step_external b' ef' args' res _ _ _ rs' m2 k1 k2 k3 k4 k5 =>
          cases hp.symm.trans k1; cases h2.symm.trans k2
          obtain ⟨vs', a1, a2⟩ := Backend.Asmgenproof0.extcall_arguments_match cfg _ _ _ _ _ _ _ ag x ha
          cases X86.Asm.extcall_arguments_determ_proof _ _ _ _ _ _ k3 a1
          obtain ⟨z, w⟩ := call_nb M hc x a2 k4 z
          exact ⟨z, by rw [match_nb m1, e]; exact Nat.le_of_eq w.symm⟩) d l (fun _ => by rw [n0]; exact r)
      exact .inl ⟨(s', d'), q, m1, I.mono l1⟩
  · cases a
theorem sim_builtin (M : match_prog prog tprog) (K : check c ext N tprog = true) {st b sp l rs m f S' t s d ef args res vs v m'} (h : MStep cfg xi prog (.State st b sp (.Mbuiltin ef args res :: l) rs m) t S') (m0 : match_states prog (.State st b sp (.Mbuiltin ef args res :: l) rs m) s)
    (hf : Genv.find_funct_ptr (Genv.globalenv prog) b = some (.Internal f)) (ha : eval_builtin_args (Genv.to_senv (Genv.globalenv prog)) rs sp m args vs) (hc : external_call xi ef (Genv.to_senv (Genv.globalenv prog)) vs m t v m')
    (e : mnb S' = nb m') (l0 : d ≤ N) (I : Inv c N (Genv.globalenv prog) d S') : Sim cfg xi ext N c prog tprog (.State st b sp (.Mbuiltin ef args res :: l) rs m) t S' s d := by
  rcases step_simulation cfg xi prog tprog M _ t S' h s m0 with ⟨s', p, m1⟩ | ⟨a, _⟩
  · obtain ⟨p1, k, tc, tf, r, mm, ofs, rfl, h1, h2, h3, h4, ag, x⟩ := next_instr M m0 hf
    cases h3
    have h4 := h4 _ _ rfl
    have g0 : grow (Genv.globalenv tprog) (.State r mm) = 0 := grow_at h1 h2 h4
    have n0 : needs ext (Genv.globalenv tprog) (.State r mm) = 0 := by unfold needs; simp only [h1, h2]
    obtain ⟨d', l1, q⟩ := call_plus (ext := ext) (N := N) (check_frees K) p g0 (fun t1 s2 t2 a z => by
      cases a with
      | exec_step_internal b' ofs f i _ _ _ _ k1 k2 k3 k4 => cases h1.symm.trans k1; cases h2.symm.trans k2; cases h4.symm.trans k3; cases k4
      | exec_step_external b' ef' args' res _ _ _ rs' m2 k1 k2 k3 k4 k5 => cases h1.symm.trans k1; cases h2.symm.trans k2
      | exec_step_builtin b' ofs f ef' args' res' _ _ vargs _ vres _ _ k1 k2 k3 k4 k5 k6 =>
        cases h1.symm.trans k1; cases h2.symm.trans k2; cases h4.symm.trans k3
        obtain ⟨vs', a1, a2⟩ := Backend.Asmgenproof0.builtin_args_match _ _ _ _ _ _ ag x _ _ ha
        have a1 := eval_builtin_args_preserved _ _ _ _ _ _ _ _ _ _ (symbols_preserved prog tprog M) _ _ a1
        have k4 : eval_builtin_args (Genv.to_senv (Genv.globalenv tprog)) r (r (.IR .RSP)) mm _ vargs := k4
        rw [show r (.IR .RSP) = sp from ag.agree_sp] at k4
        cases eval_builtin_args_determ _ _ _ _ _ _ _ k4 _ a1
        obtain ⟨z, w⟩ := call_nb M hc x a2 k5 z
        exact ⟨z, by rw [match_nb m1, e]; exact Nat.le_of_eq w.symm⟩) d l0 (fun _ => by rw [n0]; omega)
    exact .inl ⟨(s', d'), q, m1, I.mono l1⟩
  · cases a
theorem sim_alloc (M : match_prog prog tprog) (K : check c ext N tprog = true) {st b rs m S' s d f} (h : MStep cfg xi prog (.Callstate st b rs m) E0 S') (m0 : match_states prog (.Callstate st b rs m) s)
    (hf : Genv.find_funct_ptr (Genv.globalenv prog) b = some (.Internal f)) (e : mnb S' = nb m + 1) (l : d + size f.fn_stacksize ≤ N) (I : Inv c N (Genv.globalenv prog) (d + size f.fn_stacksize) S') :
    Sim cfg xi ext N c prog tprog (.Callstate st b rs m) E0 S' s d := by
  rcases step_simulation cfg xi prog tprog M _ E0 S' h s m0 with ⟨s', p, m1⟩ | ⟨a, _⟩
  · have mn := match_nb m0
    cases m0 with
    | match_states_call _ _ _ _ mm r0 _ x ag hpc _ =>
      obtain ⟨tf, h2, e2⟩ := functions_translated prog tprog M b _ hf
      obtain ⟨g, e1, rfl⟩ : ∃ g, transf_function f = .OK g ∧ tf = .Internal g := by
        unfold X86.Asmgen.transf_fundef transf_partial_fundef at e2
        dsimp only at e2
        cases q : transf_function f with
        | Error m => rw [q] at e2; cases e2
        | OK g => rw [q] at e2; cases e2; exact ⟨g, rfl, rfl⟩
      have hp : r0 .PC = .Vptr b Ptrofs.zero := hpc
      obtain ⟨k, _, eb⟩ := transf_body e1
      have hi : X86.Asm.find_instr (Ptrofs.unsigned Ptrofs.zero) g.fn_code = some (.Pallocframe f.fn_stacksize f.fn_retaddr_ofs f.fn_link_ofs) := by
        rw [show g.fn_code = _ from eb]; rfl
      have gr : grow (Genv.globalenv tprog) (.State r0 mm) = size f.fn_stacksize := grow_at hp h2 hi
      obtain ⟨d', l1, q⟩ := first_plus (ext := ext) (N := N) (check_frees K) p (fun s2 a => by
        rw [match_nb m1, e]
        have mn : nb mm = nb m := mn
        cases a with
        | exec_step_internal b' ofs f' i _ _ _ m2 k1 k2 k3 k4 =>
          cases hp.symm.trans k1; cases h2.symm.trans k2; cases hi.symm.trans k3
          have := alloc_next k4
          show _ ≤ nb m2
          omega
        | exec_step_builtin b' ofs f ef args res _ _ vargs _ vres _ _ k1 k2 k3 => cases hp.symm.trans k1; cases h2.symm.trans k2; cases hi.symm.trans k3
        | exec_step_external b' ef' args' res _ _ _ rs' m2 k1 k2 => cases hp.symm.trans k1; cases h2.symm.trans k2) d (by rw [gr]; exact l)
      exact .inl ⟨(s', d'), q, m1, I.mono (by rw [gr] at l1; exact l1)⟩
  · cases a
theorem stack_nb {m sp ty ofs v m'} (h : Backend.Mach.store_stack m sp ty ofs v = some m') : nb m' = nb m := nb_store h
/-- **Every step of Mach** is matched by steps of the assembly program that stay within the stack -/
theorem sim_step (M : match_prog prog tprog) (K : check c ext N tprog = true) {S t S' s d} (h : MStep cfg xi prog S t S') (m0 : match_states prog S s) (I : Inv c N (Genv.globalenv prog) d S) : Sim cfg xi ext N c prog tprog S t S' s d := by
  have l := I.fits M K
  have h0 := h
  cases h with
  | exec_Mlabel | exec_Mgetstack | exec_Mgetparam | exec_Mop | exec_Mload | exec_Mcond_false => exact sim_quiet M K h0 m0 rfl l ⟨I.1, I.2.1.tail, I.2.2⟩
  | exec_Msetstack _ _ _ _ _ _ _ _ _ _ _ hs => exact sim_quiet M K h0 m0 (stack_nb hs) l ⟨I.1, I.2.1.tail, I.2.2⟩
  | exec_Mstore _ _ _ _ _ _ _ _ _ _ _ _ _ _ hs => exact sim_quiet M K h0 m0 (nb_store hs) l ⟨I.1, I.2.1.tail, I.2.2⟩
  | exec_Mgoto _ _ _ _ _ _ _ _ _ hf hj => exact sim_quiet M K h0 m0 rfl l ⟨I.1, I.2.1.jump hf hj, I.2.2⟩
  | exec_Mcond_true _ _ _ _ _ _ _ _ _ _ _ _ _ hf hj => exact sim_quiet M K h0 m0 rfl l ⟨I.1, I.2.1.jump hf hj, I.2.2⟩
  | exec_Mjumptable _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hf hj => exact sim_quiet M K h0 m0 rfl l ⟨I.1, I.2.1.jump hf hj, I.2.2⟩
  | exec_Mcall st fb sp sig ros k rs m f f' ra hc hf hr =>
    refine sim_quiet M K h0 m0 rfl l ⟨⟨I.1, I.2.1.tail⟩, ?_, I.2.2, l⟩
    obtain ⟨a, ok, le⟩ := I.2.1.head M K hf
    cases ros with
    | inl r => exact ok.elim
    | inr j =>
      refine ⟨j, hc, ?_⟩
      have ok : size f.fn_stacksize + c j ≤ a := ok
      show usedS _ st + frame _ fb + c j ≤ N
      rw [frame_eq hf]; omega
  | exec_Mtailcall st fb stk so sig ros k rs m f f' m' hc hf h1 h2 h3 =>
    obtain ⟨a, ok, le⟩ := I.2.1.head M K hf
    obtain ⟨id, _, i1, i2, _, _⟩ := I.2.1
    cases hf.symm.trans i2
    have nn := (fun_ok M K i1 hf).1
    have J := I.2.2
    rw [frame_eq hf] at J
    refine sim_free M K h0 m0 hf (congrArg posToNat (Mem.nextblock_free _ _ _ _ _ h3)) rfl (fun p q tc e => ?_) l nn ⟨I.1, ?_, by omega, by omega⟩
    · cases ros with
      | inl r => obtain ⟨r', _, e⟩ := bind_ok e; cases e; exact ⟨_, _, _, rfl⟩
      | inr j => cases e; exact ⟨_, _, _, rfl⟩
    · cases ros with
      | inl r => exact ok.elim
      | inr j => exact ⟨j, hc, by have ok : c j ≤ a := ok; omega⟩
  | exec_Mreturn st fb stk so k rs m f m' hf h1 h2 h3 =>
    obtain ⟨id, _, i1, i2, _, _⟩ := I.2.1
    cases hf.symm.trans i2
    have nn := (fun_ok M K i1 hf).1
    have J := I.2.2
    rw [frame_eq hf] at J
    refine sim_free M K h0 m0 hf (congrArg posToNat (Mem.nextblock_free _ _ _ _ _ h3)) rfl (fun p q tc e => ?_) l nn ⟨I.1, by omega, by omega⟩
    cases e; exact ⟨_, _, _, rfl⟩
  | exec_Mbuiltin st b sp rs m ef args res k vs t v rs' m' ha hc hr =>
    obtain ⟨id, f, _, hf, _⟩ := I.2.1
    exact sim_builtin M K h0 m0 hf ha hc rfl l ⟨I.1, I.2.1.tail, I.2.2⟩
  | exec_function_internal st fb rs m f m1 m2 m3 stk rs' hf ha h1 h2 hr =>
    obtain ⟨J, ⟨id, hs, le⟩, u, _⟩ := I
    have o := (fun_ok M K hs hf).2.1
    refine sim_alloc M K h0 m0 hf ?_ (by omega) ⟨J, ⟨id, f, hs, hf, fun _ h => h, le⟩, by rw [frame_eq hf]; omega⟩
    show nb m3 = _
    rw [stack_nb h2, stack_nb h1]
    exact (congrArg posToNat (Mem.nextblock_alloc _ _ _ _ _ ha)).trans (PArith.BinPos.Pos.posToNat_succ _)
  | exec_function_external st fb rs m t rs' ef args v m' hf ha hc hr =>
    obtain ⟨J, ⟨id, hs, le⟩, u, _⟩ := I
    obtain ⟨tf, h2, e2⟩ := functions_translated prog tprog M fb _ hf
    cases e2
    have := of_decide_eq_true (check_def K (in_defs ((symbols_preserved prog tprog M id).trans hs) h2))
    exact sim_ext M K h0 m0 hf ha hc rfl l (by omega) ⟨J, u, l⟩
  | exec_return st f sp ra k rs m => exact sim_quiet M K h0 m0 rfl l ⟨I.1.1, I.1.2, I.2.1⟩
/-- **From Mach to assembly with a bounded stack**: a program that passes the check never needs more than `N` bytes -/
theorem mach_bounded (M : match_prog prog tprog) (K : check c ext N tprog = true) :
    forward_simulation (Backend.Mach.semantics cfg xi Backend.Asmgenproof0.return_address_offset prog) (Bounded.semantics cfg xi ext N tprog) := by
  refine forward_simulation_star _ _ (senv_preserved prog tprog M).2.1 (fun S s => match_states prog S s.1 ∧ Inv c N (Genv.globalenv prog) s.2 S) ?_ ?_ X86.Asmgenproof.measure ?_
  · intro S i
    obtain ⟨s, j, m⟩ := X86.Asmgenproof.transf_initial_states prog tprog M S i
    refine ⟨(s, 0), ⟨j, rfl⟩, m, ?_⟩
    obtain ⟨p, q⟩ := check_main K
    have e : tprog.prog_main = prog.prog_main := M.2.1
    cases i with
    | initial_state_intro fb m0 hm hs => exact ⟨trivial, ⟨_, hs, by rw [e] at q; show 0 + c prog.prog_main ≤ N; omega⟩, Int.le_refl _, p⟩
  · exact fun S s r m f => X86.Asmgenproof.transf_final_states prog S s.1 r m.1 f
  · rintro S t S' h ⟨s, d⟩ ⟨m, I⟩
    rcases sim_step (ext := ext) M K h m I with ⟨s', p, m, I⟩ | ⟨a, e, m, I⟩
    · exact .inl ⟨s', p, m, I⟩
    · exact .inr ⟨a, e, m, I⟩
end

/-! ## The whole compiler -/
section
open Driver.Compiler Cfrontend Backend X86
variable {complete : Bool} {cfg : Config.CompilerConfig} {sel : Backend.Selection.SelectionOracle}
  {inl : Backend.Inlining.InliningConfig} {ra : Backend.Allocation.RegallocOracle} {en : Backend.Linearize.EnumerationService}
  {p : Cfrontend.Clight.program} {tp : X86.Asm.program} {xi : ExternalCalls.ExternalCalls} {ext : external_function → Int} {N : Int} {c : ident → Int}
set_option maxRecDepth 4096 in
/-- all passes but the last, composed as in CompCert4Lean's `match_clight2_prog_forward` -/
theorem to_mach (C : transf_clight2_program complete cfg sel inl ra en p = .OK tp) :
    ∃ mp, forward_simulation (Clight.semantics2 xi p) (Mach.semantics cfg xi Asmgenproof0.return_address_offset mp) ∧ Asmgenproof.match_prog mp tp := by
  obtain ⟨p3, m3, p4, m4, p5, m5, p6, m6, p7, m7, p8, m8, p9, m9, p10, m10, p11, m11, p12, m12, p13, m13, p14, m14, p15, m15, p16, m16, p17, m17, p18, m18, p19, m19, p20, m20, p21, m21, rfl⟩ :=
    transf_clight2_program_match complete cfg sel inl ra en p tp C
  refine ⟨p20, ?_, m21⟩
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
  refine compose_forward_simulations _ _ _ (match_if_simulation _ (Linear.semantics cfg xi) _ _ _ _ m19 (Debugvarproof.transf_program_correct complete cfg xi)) ?_
  exact Stackingproof.transf_program_correct cfg xi Asmgenproof0.return_address_offset Asmgenproof.return_address_exists _ _
    (Bounds.function_bounds_bound_local_pos_proof cfg) (Bounds.function_bounds_bound_outgoing_pos_proof cfg) (Bounds.function_bounds_bound_stack_data_pos_proof cfg)
    (Bounds.function_bounds_used_callee_save_norepet_proof cfg) (Bounds.function_bounds_used_callee_save_prop_proof cfg) m20
/-- the bounded machine is as deterministic as the unbounded one -/
theorem bounded_determinate (tp : X86.Asm.program) : determinate (Bounded.semantics cfg xi ext N tp) := by
  have D := X86.Asm.semantics_determinate_proof cfg xi tp
  constructor
  · intro s t1 s1 t2 s2 h1 h2
    obtain ⟨a, b⟩ := D.sd_determ s.1 t1 s1.1 t2 s2.1 h1.step h2.step
    exact ⟨a, fun e => Prod.ext (b e) (h1.used.trans h2.used.symm)⟩
  · exact fun s t s' h => D.sd_traces s.1 t s'.1 h.step
  · exact fun s1 s2 h1 h2 => Prod.ext (D.sd_initial_determ _ _ h1.1 h2.1) (h1.2.trans h2.2.symm)
  · exact fun s r h t s' a => D.sd_final_nostep s.1 r h t s'.1 a.step
  · exact fun s r1 r2 h1 h2 => D.sd_final_determ s.1 r1 r2 h1 h2
/-- **The compiler is correct for a machine with `N` bytes of stack**, if the assembly program passes the check: whatever it does there, the Clight program can do.  In particular it doesn't run out of stack, unless the Clight
    program goes wrong. -/
theorem bounded_correct (C : transf_clight2_program complete cfg sel inl ra en p = .OK tp) (K : check c ext N tp = true) : backward_simulation (Clight.semantics2 xi p) (Bounded.semantics cfg xi ext N tp) := by
  obtain ⟨mp, F, M⟩ := to_mach (xi := xi) C
  exact forward_to_backward_simulation _ _ (compose_forward_simulations _ _ _ F (mach_bounded M K)) (Clight.semantics2_receptive xi p) (bounded_determinate tp)

/-! ## The bounded stack makes no difference -/
open Behaviors (program_behaves program_behavior not_wrong)
/-- everything that the program does with a bounded stack it does with an unlimited one -/
theorem bounded_forward (tp : X86.Asm.program) : forward_simulation (Bounded.semantics cfg xi ext N tp) (X86.Asm.semantics cfg xi tp) :=
  forward_simulation_step _ _ (fun _ => rfl) (fun s s' => s' = s.1) (fun s i => ⟨s.1, i.1, rfl⟩) (fun _ _ _ e f => e ▸ f) (fun s t s' h s2 e => ⟨s'.1, e ▸ h.step, rfl⟩)
/-- where the bounded machine can go on, it can do so in every way in which the other one can -/
theorem lift_step {ge s d t1 s1 t2 s2} (h : Step cfg xi ext N ge (s, d) t1 s1) (D : ∀ {t1 s1 t2 s2}, X86.Asm.step cfg xi ge s t1 s1 → X86.Asm.step cfg xi ge s t2 s2 → match_traces (Genv.to_senv ge) t1 t2) (g : X86.Asm.step cfg xi ge s t2 s2) :
    Step cfg xi ext N ge (s, d) t2 (s2, d + grow ge s) :=
  ⟨g, rfl, h.used ▸ h.fits, fun n => h.room fun e => n (by have := match_len (D h.step g); subst e; exact List.length_eq_zero_iff.1 this.symm)⟩
/-- as long as it is safe, the bounded machine can do whatever the other one does -/
theorem bounded_backward (tp : X86.Asm.program) : backward_simulation (Bounded.semantics cfg xi ext N tp) (X86.Asm.semantics cfg xi tp) := by
  have D := X86.Asm.semantics_determinate_proof cfg xi tp
  refine .Backward_simulation (index := Unit) (fun _ _ => False) (fun _ s s' => s' = s.1) ⟨⟨fun _ => ⟨_, fun _ h => h.elim⟩⟩, ?_, ?_, ?_, ?_, ?_, fun _ => rfl⟩
  · exact fun s i => ⟨s.1, i.1⟩
  · exact fun s s' i j => ⟨(), s, i, D.sd_initial_determ _ _ j i.1⟩
  · exact fun _ s s' r e _ f => ⟨s, .star_refl _, by cases e; exact f⟩
  · intro _ s s' e S
    rcases S s (.star_refl _) with ⟨r, f⟩ | ⟨t, s2, h⟩
    · exact .inl ⟨r, e ▸ f⟩
    · exact .inr ⟨t, s2.1, e ▸ h.step⟩
  · rintro s t s' h _ ⟨s1, d⟩ rfl S
    rcases S _ (.star_refl _) with ⟨r, f⟩ | ⟨t1, s2, g⟩
    · exact absurd h (D.sd_final_nostep _ r f t s')
    · exact ⟨(), _, .inl (plus_one _ _ _ _ _ _ _ (lift_step g (fun a b => (D.sd_determ _ _ _ _ _ a b).1) h)), rfl⟩
/-- **With `N` bytes of stack a compiled program does exactly what it does with an unlimited stack**, if it passes the check and the Clight program never goes wrong -/
theorem bounded_iff (C : transf_clight2_program complete cfg sel inl ra en p = .OK tp) (K : check c ext N tp = true) (S : ∀ beh, program_behaves (Clight.semantics2 xi p) beh → not_wrong beh) {beh} :
    program_behaves (Bounded.semantics cfg xi ext N tp) beh ↔ program_behaves (X86.Asm.semantics cfg xi tp) beh := by
  have safe : ∀ b, program_behaves (Bounded.semantics cfg xi ext N tp) b → not_wrong b := fun b h => by
    have h' := Behaviors.backward_simulation_same_safe_behavior _ _ (bounded_correct (xi := xi) C K) S b h
    exact S b h'
  constructor
  · intro h
    obtain ⟨b, hb, e⟩ := Behaviors.forward_simulation_behavior_improves _ _ (bounded_forward tp) beh h
    rcases e with rfl | ⟨t, rfl, _⟩
    · exact hb
    · exact (safe _ h).elim
  · exact fun h => Behaviors.backward_simulation_same_safe_behavior _ _ (bounded_backward tp) safe beh h

/-- **A run of the assembly program**, on the machine with an unlimited stack, that takes `n` bytes of stack more than it gives back -/
inductive Uses (cfg : Config.CompilerConfig) (xi : ExternalCalls.ExternalCalls) (ge : AGe) : ASt → trace → ASt → Int → Prop
  | refl {s} : Uses cfg xi ge s E0 s 0
  | step {s t s1 t1 s' n} : X86.Asm.step cfg xi ge s t s1 → Uses cfg xi ge s1 t1 s' n → Uses cfg xi ge s (Eapp t t1) s' (grow ge s + n)
/-- every run has such a number -/
theorem uses_of {ge s t s'} (h : star (X86.Asm.step cfg xi) ge s t s') : ∃ n, Uses cfg xi ge s t s' n := by
  induction h with
  | star_refl => exact ⟨_, .refl⟩
  | star_step _ _ _ _ _ _ a _ e ih => obtain ⟨n, u⟩ := ih; subst e; exact ⟨_, Uses.step a u⟩
theorem star_assoc {G A : Type} {st : G → A → trace → A → Prop} {ge a b t0 t t1} (h : star st ge a (Eapp (Eapp t0 t) t1) b) : star st ge a (Eapp t0 (Eapp t t1)) b := by
  have e : Eapp (Eapp t0 t) t1 = Eapp t0 (Eapp t t1) := List.append_assoc _ _ _
  rw [← e]; exact h
theorem star_nil {G A : Type} {st : G → A → trace → A → Prop} {ge a b t0} (h : star st ge a t0 b) : star st ge a (Eapp t0 E0) b := by
  have e : Eapp t0 E0 = t0 := List.append_nil _
  rw [e]; exact h
/-- **At no moment are more than `N` bytes of stack in use**, and when an external function is called that shows an event, there is still room for what it needs -/
theorem never_exceeds (C : transf_clight2_program complete cfg sel inl ra en p = .OK tp) (K : check c ext N tp = true) (S : ∀ beh, program_behaves (Clight.semantics2 xi p) beh → not_wrong beh)
    {s0 t s n} (i : X86.Asm.initial_state tp s0) (h : Uses cfg xi (Genv.globalenv tp) s0 t s n) : n ≤ N ∧ ∀ t' s', X86.Asm.step cfg xi (Genv.globalenv tp) s t' s' → t' ≠ E0 → n + needs ext (Genv.globalenv tp) s ≤ N := by
  have D := X86.Asm.semantics_determinate_proof cfg xi tp
  let L := Bounded.semantics cfg xi ext N tp
  -- the bounded machine can always go on
  have safe : ∀ t s, star (Step cfg xi ext N) (Genv.globalenv tp) (s0, 0) t s → (∃ r, X86.Asm.final_state s.1 r) ∨ ∃ t' s', Step cfg xi ext N (Genv.globalenv tp) s t' s' := fun t s h => by
    refine Classical.byContradiction fun no => ?_
    have b : program_behaves L (.Goes_wrong t) := .program_runs (L := L) (s0, 0) _ ⟨i, rfl⟩ (.state_goes_wrong (L := L) t s h (fun t' s' g => no (.inr ⟨t', s', g⟩)) fun r f => no (.inl ⟨r, f⟩))
    exact S _ (Behaviors.backward_simulation_same_safe_behavior _ _ (bounded_correct (xi := xi) C K) S _ b)
  have key : ∀ {s1 t1 s n}, Uses cfg xi (Genv.globalenv tp) s1 t1 s n → ∀ t0 d, star (Step cfg xi ext N) (Genv.globalenv tp) (s0, 0) t0 (s1, d) → d ≤ N → star (Step cfg xi ext N) (Genv.globalenv tp) (s0, 0) (Eapp t0 t1) (s, d + n) ∧ d + n ≤ N := by
    intro s1 t1 s n h
    induction h with
    | refl => exact fun t0 d h l => ⟨by rw [Int.add_zero]; exact star_nil h, by omega⟩
    | step g u ih =>
      intro t0 d h l
      rcases safe _ _ h with ⟨r, f⟩ | ⟨t', s', g'⟩
      · exact absurd g (D.sd_final_nostep _ r f _ _)
      · have q := lift_step g' (fun a b => (D.sd_determ _ _ _ _ _ a b).1) g
        obtain ⟨a, b⟩ := ih _ _ (star_right _ _ _ _ _ _ _ _ _ _ h q rfl) q.fits
        rw [Int.add_assoc] at a b
        exact ⟨star_assoc a, b⟩
  obtain ⟨a, b⟩ := key h E0 0 (.star_refl _) (check_main K).1
  rw [Int.zero_add] at a b
  refine ⟨b, fun t' s' g ne => ?_⟩
  rcases safe _ _ a with ⟨r, f⟩ | ⟨t1, s1, g'⟩
  · exact absurd g (D.sd_final_nostep _ r f _ _)
  · exact (lift_step g' (fun a b => (D.sd_determ _ _ _ _ _ a b).1) g).room ne

/-! ## What is refused -/
/-- **The bound is needed**: if `main`'s own frame doesn't fit, the program goes wrong at once, on the machine with the bounded stack -/
theorem too_small {f sz a b l} (h : (tp.prog_main, .Gfun (.Internal f)) ∈ tp.prog_defs) (nd : Lib.Coqlib.list_norepet (AST.prog_defs_names tp)) (e : body f = .Pallocframe sz a b :: l) (lt : N < size sz)
    {beh} (hb : program_behaves (Bounded.semantics cfg xi ext N tp) beh) : beh = .Goes_wrong E0 := by
  obtain ⟨bl, h1, h2⟩ := (Genv.find_def_symbol _ _ tp _ _).1 (AST.prog_defmap_norepet _ _ tp _ _ nd h)
  have h2 := (Genv.find_funct_ptr_iff _ _ _ _ _).2 h2
  -- no step is possible from the start
  have no : ∀ s : ASt × Int, (X86.Asm.initial_state tp s.1 ∧ s.2 = 0) → ∀ t s', ¬ Step cfg xi ext N (Genv.globalenv tp) s t s' := by
    rintro ⟨s, d⟩ ⟨i, z⟩ t s' g
    cases i with
    | initial_state_intro m0 hm =>
      have pc : X86.Asm.initial_regset tp .PC = .Vptr bl Ptrofs.zero := by
        show Genv.symbol_address (Genv.globalenv tp) tp.prog_main Ptrofs.zero = _
        unfold Genv.symbol_address; rw [h1]
      have gr := grow_at (m := m0) pc h2 (i := .Pallocframe sz a b) (by rw [show f.fn_code = _ from e]; rfl)
      have u := g.used; have w := g.fits
      dsimp only at z u; rw [gr, z] at u
      have u : s'.2 = 0 + size sz := u
      omega
  have nf : ∀ s : ASt × Int, (X86.Asm.initial_state tp s.1 ∧ s.2 = 0) → ∀ r, ¬ X86.Asm.final_state s.1 r := by
    rintro ⟨s, d⟩ ⟨i, z⟩ r g
    cases i with
    | initial_state_intro m0 hm =>
      cases g with
      | final_state_intro _ _ _ hpc _ =>
        have pc : X86.Asm.initial_regset tp .PC = .Vptr bl Ptrofs.zero := by
          show Genv.symbol_address (Genv.globalenv tp) tp.prog_main Ptrofs.zero = _
          unfold Genv.symbol_address; rw [h1]
        cases pc.symm.trans hpc
  have st : ∀ s : ASt × Int, (X86.Asm.initial_state tp s.1 ∧ s.2 = 0) → ∀ t s', star (Step cfg xi ext N) (Genv.globalenv tp) s t s' → t = E0 ∧ s' = s := by
    intro s i t s' h
    cases h with
    | star_refl => exact ⟨rfl, rfl⟩
    | star_step _ _ _ _ _ _ g _ _ => exact absurd g (no s i _ _)
  cases hb with
  | program_goes_initially_wrong _ => rfl
  | program_runs s _ i hb =>
    cases hb with
    | state_terminates t s' r h f => obtain ⟨_, rfl⟩ := st s i _ _ h; exact absurd f (nf _ i r)
    | state_diverges t s' h f => obtain ⟨_, rfl⟩ := st s i _ _ h; exact (forever_silent_casesOn (motive := fun s : ASt × Int => (X86.Asm.initial_state tp s.1 ∧ s.2 = 0) → False) (fun s1 _ g _ i => no s1 i _ _ g) f i).elim
    | state_reacts T f => exact (forever_reactive_casesOn (motive := fun (s : ASt × Int) _ => (X86.Asm.initial_state tp s.1 ∧ s.2 = 0) → False) (fun s1 _ _ _ h ne _ i => ne (st s1 i _ _ h).1) f i).elim
    | state_goes_wrong t s' h _ _ => obtain ⟨rfl, _⟩ := st s i _ _ h; rfl
/-- **Recursion is refused**, whatever the table says: a function that calls itself never passes -/
theorem recursive_refused {id f j sg} (h : (id, .Gfun (.Internal f)) ∈ tp.prog_defs) (r : X86.Asm.instruction.Pcall_s j sg ∈ body f) (e : j = id) (pos : ∀ sz a b l, body f = .Pallocframe sz a b :: l → 0 < size sz) : check c ext N tp = false := by
  subst e
  cases K : check c ext N tp with
  | false => rfl
  | true =>
    have k := check_def K h
    unfold okD okF at k
    dsimp only at k
    split at k
    · next sz a b l e =>
      have p := pos sz a b l e
      unfold body at r
      rw [e] at r
      simp only [Bool.and_eq_true, decide_eq_true_eq] at k
      cases r with
      | tail _ r => have := of_decide_eq_true (List.all_eq_true.1 k.2 _ r); omega
    · cases k
end
#print axioms too_small
#print axioms recursive_refused
#print axioms mach_bounded
#print axioms bounded_correct
#print axioms bounded_iff
#print axioms never_exceeds
end StackBound
