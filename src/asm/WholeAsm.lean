-- SPDX-License-Identifier: LicenseRef-INRIA-CompCert
/-
  The whole kernel as machine code: the assembly program that the verified compiler makes (`KernelAsm.lean`), and the machine code of `user` (`UserCode.lean`) that it calls, with programs in user mode
  in between.  Neither half assumes anything about the other any more.
  This file depends on code under INRIA's non-commercial license (see ../README.md).

  A state of the machine is one of CompCert's assembly semantics, or, while `user` is called, that together with a state of the processor in the model of `Entry.lean`.  The assembly program goes from one to
  the next by CompCert's steps; when it is about to call the external function `user`, the processor's model takes over, one instruction at a time; and when `user` returns, the assembly program goes on with
  the words that are in the kernel's structure then, and with the answer in rax.

  Main theorems, for up to 2^64 calls of `user`: `whole_never_fails` (no step fails, on either side), `whole_history` (what happens is a history of the running system of Trap.lean), `whole_reached` (while a
  program runs, all theorems of Trap.lean apply), `whole_goes_on` (the assembly program doesn't run for ever without calling `user`), `whole_exit` (it ends only when no program can run any more, with exit code 0),
  `whole_talk` (what it has written by calls of `putc`, and what `getc` has answered, is in one order what programs have asked for with system calls 7 and 8), `whole_console` (the same for what is written).
-/
import KernelAsm
import UserWorld
open FailKAT
namespace MIR.Cl.KernelMain
open MIR MIR.Calls MIR.Calls.Paging MIR.Calls.Paging.Process MIR.Cl.TrapC
open MIR.Calls.Paging.Process.Trap.Entry (Cpu)
open MIR.Calls.Paging.Process.Trap.Entry.UserCode (ULay Phase Round Rounds Hist Called Kept CStep Begins handed)
open CompCert4Lean CompCert4Lean.Lib CompCert4Lean.Common CompCert4Lean.Common.Values
open CompCert4Lean.Common.Memory
open CompCert4Lean.Common.Events
open CompCert4Lean.Common.Behaviors (program_behaves state_behaves behavior_app)
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

/-! ## The machine -/
abbrev AState := X86.Asm.state
abbrev AGe := X86.Asm.genv
/-- **The assembly program is about to call `user`**, with a pointer to the 131,463 words `w` at `b`, `ofs` in the memory `m` and with `c`: whatever the world, its next step is this call, and then it goes on
    in state `k v m'`, where `v` is the answer and `m'` the memory with the new words. -/
def AtUser (cfg : Config.CompilerConfig) (ge : AGe) (st : AState) (b : Values.block) (ofs : Integers.ptrofs) (c : Integers.int64) (m : mem) (w : Nat → Integers.int64) (k : Integers.int64 → mem → AState) : Prop :=
  Words m b (Integers.Ptrofs.unsigned ofs) 131463 w ∧ ∀ (U : World) (r : Integers.int64) m', puts b (Integers.Ptrofs.unsigned ofs) (U (wordsOf 131463 w) c (.EVlong r)).1 131463 m = some m' →
    X86.Asm.step cfg (outer U) ge st [handover userName 131463 w c (.EVlong r)] (k (U (wordsOf 131463 w) c (.EVlong r)).2 m')
/-- **A state of the machine.**  `kern X st`: the assembly program runs, in state `st`; `X` is the memory outside of the kernel's structure.  `call b ofs m k s0 s`: it has called `user`, when the processor was in
    state `s0`, and now the code of `user` or a program runs, in state `s`; the rest is as in `AtUser`. -/
inductive WState
  | kern (X : X86.PMem) (st : AState)
  | call (b : Values.block) (ofs : Integers.ptrofs) (m : mem) (k : Integers.int64 → mem → AState) (s0 s : Cpu)
/-- no event, or a call of `putc`, `getc` or `rest` -/
def Quiet (t : List event) : Prop := t = E0 ∨ (∃ k r, t = [putE k r]) ∨ (∃ r, t = [getE r]) ∨ ∃ r, t = [restE r]
/-- **A step**, with the call of `user` that is over with it, if there is one, and what is written or read in it, if that happens; `none` is a fault or something else that must never happen -/
inductive WStep (cfg : Config.CompilerConfig) (ge : AGe) (u : ULay) (img : Nat → Nat) : WState → List Round → List Trap.Io → Option WState → Prop
  -- a step of the assembly program that has nothing to do with `user`: it shows nothing, or it is a call of `putc` or `getc`, whatever that answers
  | kern {X st st' t} : Quiet t → (∀ U, X86.Asm.step cfg (outer U) ge st t st') → WStep cfg ge u img (.kern X st) [] (ios t) (some (.kern X st'))
  -- the call: rsi is `c`, and the processor's memory contains what the assembly program has in its own.  The other registers may contain anything
  | call {X st b ofs c m w k s0} : AtUser cfg ge st b ofs c m w k → Called u s0 → s0.X = X → s0.h = shown img w → s0.g 4 = u64n c →
      WStep cfg ge u img (.kern X st) [] [] (some (.call b ofs m k s0 s0))
  -- a step of the code of `user`, or of a program
  | code {b ofs m k s0 s s'} : CStep u 0 (.code s0 s) [] (some (.code s0 s')) → WStep cfg ge u img (.call b ofs m k s0 s) [] [] (some (.call b ofs m k s0 s'))
  -- the return: the assembly program goes on with the answer, and with the words that are in the processor's memory now
  | ret {b ofs m k s0 s s' m'} : CStep u 0 (.code s0 s) [] (some (.back s0 s')) → Kept u 0 s0 s' → puts b (Integers.Ptrofs.unsigned ofs) (wd s'.h) 131463 m = some m' →
      WStep cfg ge u img (.call b ofs m k s0 s) [⟨s0.h, s0.g 4, s'.h, s'.g 0⟩] [] (some (.kern s'.X (k (L (s'.g 0)) m')))
  -- what must not happen: the code of `user` fails, or the caller doesn't find what it relies on, or the words can't be written,
  | fault {b ofs m k s0 s} : CStep u 0 (.code s0 s) [] none → WStep cfg ge u img (.call b ofs m k s0 s) [] [] none
  | broken {b ofs m k s0 s s'} : CStep u 0 (.code s0 s) [] (some (.back s0 s')) → ¬ Kept u 0 s0 s' → WStep cfg ge u img (.call b ofs m k s0 s) [] [] none
  | closed {b ofs m k s0 s s'} : CStep u 0 (.code s0 s) [] (some (.back s0 s')) → puts b (Integers.Ptrofs.unsigned ofs) (wd s'.h) 131463 m = none → WStep cfg ge u img (.call b ofs m k s0 s) [] [] none
  -- or the assembly program can't go on, although it hasn't come to its end
  | stuck {X st} : (∀ t st', Quiet t → ¬ ∀ U, X86.Asm.step cfg (outer U) ge st t st') → (∀ b ofs c m w k, ¬ AtUser cfg ge st b ofs c m w k) → (∀ r, ¬ X86.Asm.final_state st r) → WStep cfg ge u img (.kern X st) [] [] none
/-- **what the machine can reach**, with the calls of `user` that are over, and all that has been written and read, in one order.  At the start the assembly program is in its initial state, and the kernel's own page tables are in place -/
inductive WLog (cfg : Config.CompilerConfig) (tp : X86.Asm.program) (u : ULay) (img : Nat → Nat) (X : X86.PMem) : List Round → List Trap.Io → WState → Prop
  | start {st} : KTab X → X86.Asm.initial_state tp st → WLog cfg tp u img X [] [] (.kern X st)
  | go {l r o c ws ws'} : WLog cfg tp u img X l o ws → WStep cfg (Globalenvs.Genv.globalenv tp) u img ws r c (some ws') → WLog cfg tp u img X (l ++ r) (o ++ c) ws'
/-- the same, whatever has been written and read -/
def WHist (cfg : Config.CompilerConfig) (tp : X86.Asm.program) (u : ULay) (img : Nat → Nat) (X : X86.PMem) (l : List Round) (ws : WState) : Prop := ∃ o, WLog cfg tp u img X l o ws
section
variable {cfg : Config.CompilerConfig} {tp : X86.Asm.program} {u : ULay} {img : Nat → Nat} {X : X86.PMem}
theorem WHist.start {st} (T : KTab X) (i : X86.Asm.initial_state tp st) : WHist cfg tp u img X [] (.kern X st) := ⟨_, .start T i⟩
theorem WHist.go {l r c ws ws'} (H : WHist cfg tp u img X l ws) (g : WStep cfg (Globalenvs.Genv.globalenv tp) u img ws r c (some ws')) : WHist cfg tp u img X (l ++ r) ws' := let ⟨_, H⟩ := H; ⟨_, H.go g⟩
end

/-! ## Calls of external functions, in different worlds -/
/-- an event that isn't a call of `user` -/
def Other : event → Prop | .Event_syscall nm _ _ => nm ≠ userName | _ => True
/-- **What an external call can be**: something that has nothing to do with the world, and shows nothing or another event; or `user` -/
theorem ext_split {U : World} {ef ge vs m t v m'} (h : external_call (outer U) ef ge vs m t v m') :
    ((∀ U', external_call (outer U') ef ge vs m t v m') ∧ (t = E0 ∨ ∃ e, t = [e] ∧ Other e)) ∨
    ∃ b ofs c w r, eventval_type r = .Tlong ∧ t = [handover userName 131463 w c r] ∧ Words m b (Integers.Ptrofs.unsigned ofs) 131463 w ∧
      ∀ (U' : World) (r' : Integers.int64) m'', puts b (Integers.Ptrofs.unsigned ofs) (U' (wordsOf 131463 w) c (.EVlong r')).1 131463 m = some m'' →
        external_call (outer U') ef ge vs m [handover userName 131463 w c (.EVlong r')] (.Vlong (U' (wordsOf 131463 w) c (.EVlong r')).2) m'' := by
  -- the function itself, by whatever name the program calls it
  have key : ∀ {nm sg}, (outer U).external.sem nm sg ge vs m t v m' → ((∀ U', (outer U').external.sem nm sg ge vs m t v m') ∧ (t = E0 ∨ ∃ e, t = [e] ∧ Other e)) ∨ ∃ b ofs c w r, eventval_type r = .Tlong ∧ t = [handover userName 131463 w c r] ∧ Words m b (Integers.Ptrofs.unsigned ofs) 131463 w ∧
      ∀ (U' : World) (r' : Integers.int64) m'', puts b (Integers.Ptrofs.unsigned ofs) (U' (wordsOf 131463 w) c (.EVlong r')).1 131463 m = some m'' →
        (outer U').external.sem nm sg ge vs m [handover userName 131463 w c (.EVlong r')] (.Vlong (U' (wordsOf 131463 w) c (.EVlong r')).2) m'' := by
    rintro nm sg (⟨a, H⟩ | H)
    · cases H with
      | intro b ofs c _ w r _ long valid get put => exact .inr ⟨b, ofs, c, w, r, long, rfl, get, fun U' r' m'' p => .inl ⟨a, .intro b ofs c m w (.EVlong r') m'' rfl trivial get p⟩⟩
    · refine .inl ⟨fun _ => .inr H, .inr ?_⟩
      rcases H with ⟨_, H⟩ | ⟨_, H⟩ | ⟨_, H⟩
      · cases H; exact ⟨_, rfl, names.symm⟩
      · cases H; exact ⟨_, rfl, names_get.symm⟩
      · cases H; exact ⟨_, rfl, names_rest.symm⟩
  cases ef with
  | EF_external nm sg => exact key h
  | EF_builtin nm sg =>
    unfold external_call builtin_or_external_sem at h ⊢
    cases e : Builtins.lookup_builtin_function nm sg with
    | none => simp only [e] at h ⊢; exact key h
    | some bf => simp only [e] at h ⊢; exact .inl ⟨fun _ => h, .inl (by cases h; rfl)⟩
  | EF_runtime nm sg =>
    unfold external_call builtin_or_external_sem at h ⊢
    cases e : Builtins.lookup_builtin_function nm sg with
    | none => simp only [e] at h ⊢; exact key h
    | some bf => simp only [e] at h ⊢; exact .inl ⟨fun _ => h, .inl (by cases h; rfl)⟩
  | EF_inline_asm => exact False.elim h
  | EF_vload =>
    refine .inl ⟨fun _ => h, ?_⟩
    cases h with | volatile_load_sem_intro b ofs m t v l => cases l with
      | volatile_load_vol => exact .inr ⟨_, rfl, trivial⟩
      | volatile_load_nonvol => exact .inl rfl
  | EF_vstore =>
    refine .inl ⟨fun _ => h, ?_⟩
    cases h with | volatile_store_sem_intro b ofs m v t m' l => cases l with
      | volatile_store_vol => exact .inr ⟨_, rfl, trivial⟩
      | volatile_store_nonvol => exact .inl rfl
  | EF_annot => exact .inl ⟨fun _ => h, by cases h; exact .inr ⟨_, rfl, trivial⟩⟩
  | EF_annot_val => exact .inl ⟨fun _ => h, by cases h; exact .inr ⟨_, rfl, trivial⟩⟩
  | _ => exact .inl ⟨fun _ => h, .inl (by cases h <;> rfl)⟩
section
variable {cfg : Config.CompilerConfig} {ge : AGe}
/-- **What a step of the assembly program can be** -/
theorem step_split {U : World} {st t st'} (h : X86.Asm.step cfg (outer U) ge st t st') :
    ((∀ U', X86.Asm.step cfg (outer U') ge st t st') ∧ (t = E0 ∨ ∃ e, t = [e] ∧ Other e)) ∨ ∃ b ofs c m w k, AtUser cfg ge st b ofs c m w k := by
  cases h with
  | exec_step_internal b ofs f i rs m rs' m' h1 h2 h3 h4 => exact .inl ⟨fun _ => .exec_step_internal b ofs f i rs m rs' m' h1 h2 h3 h4, .inl rfl⟩
  | exec_step_builtin b ofs f ef args res rs m vargs t vres rs' m' h1 h2 h3 h4 h5 h6 =>
    rcases ext_split h5 with ⟨a, e⟩ | ⟨b', ofs', c, w, r, _, _, W, a⟩
    · exact .inl ⟨fun U' => .exec_step_builtin b ofs f ef args res rs m vargs t vres rs' m' h1 h2 h3 h4 (a U') h6, e⟩
    · exact .inr ⟨b', ofs', c, m, w, fun v m'' => .State (X86.Asm.nextinstr_nf (X86.Asm.set_res res (.Vlong v) (X86.Asm.undef_regs (List.map X86.Asm.preg_of (X86.Machregs.destroyed_by_builtin ef)) rs))) m'', W,
        fun U' r' m'' p => .exec_step_builtin b ofs f ef args res rs m vargs _ _ _ m'' h1 h2 h3 h4 (a U' r' m'' p) rfl⟩
  | exec_step_external b ef args res rs m t rs' m' h1 h2 h3 h4 h5 =>
    rcases ext_split h4 with ⟨a, e⟩ | ⟨b', ofs', c, w, r, _, _, W, a⟩
    · exact .inl ⟨fun U' => .exec_step_external b ef args res rs m t rs' m' h1 h2 h3 (a U') h5, e⟩
    · exact .inr ⟨b', ofs', c, m, w, fun v m'' => .State (X86.Asm.Pregmap.set .PC (X86.Asm.Pregmap.get .RA rs) (X86.Asm.set_pair (X86.Asm.loc_external_result (AST.ef_sig ef)) (.Vlong v) (X86.Asm.undef_caller_save_regs cfg rs))) m'', W,
        fun U' r' m'' p => .exec_step_external b ef args _ rs m _ _ m'' h1 h2 h3 (a U' r' m'' p) rfl⟩
end

/-! ## Histories -/
section
variable {X : X86.PMem} {img : Nat → Nat} {U : World} {s s' : Trap.Mach}
/-- the last call in a history: what was before it, and what happens then -/
theorem Story.last1 {t : List event} {e : event} {o} (S : Story X img U s (t ++ [e]) o s') : ∃ w c r as s1 oa o1 r1, e = handover userName 131463 w c r ∧ Story X img U s t oa (machOf X img w c) ∧ Trap.Life 0 (machOf X img w c) as s1 ∧ Leaves U w c r s1 ∧
    Trap.Talks 0 s1.h (u64n (U (wordsOf 131463 w) c r).2) s1.r o1 r1 ∧ Trap.Step 0 { s1 with r := r1 } (.trap (u64n (U (wordsOf 131463 w) c r).2)) s' ∧ o = oa ++ o1 := by
  induction t generalizing s o with
  | nil => cases S with | cons a l u le T st S => cases S; exact ⟨_, _, _, _, _, [], _, _, rfl, .nil _, l, le, T, st, List.append_nil _⟩
  | cons e t ih =>
    cases S with
    | cons a l u le T st S =>
      obtain ⟨w, c, r, as, s1, oa, o1, r1, e, S0, l', le', T', st', eo⟩ := ih S
      exact ⟨w, c, r, as, s1, _, o1, r1, e, .cons a l u le T st S0, l', le', T', st', by rw [eo, List.append_assoc]⟩
end
section
variable {complete : Bool} {cfg : Config.CompilerConfig} {sel : Backend.Selection.SelectionOracle}
  {inl : Backend.Inlining.InliningConfig} {ra : Backend.Allocation.RegallocOracle} {en : Backend.Linearize.EnumerationService}
  {tp : X86.Asm.program} {img : Nat → Nat} {pc : Nat} {X : X86.PMem} {U : World} {u : ULay} {st0 : AState}
abbrev AStar (cfg : Config.CompilerConfig) (tp : X86.Asm.program) (U : World) : AState → List event → AState → Prop := Smallstep.star (X86.Asm.step cfg (outer U)) (Globalenvs.Genv.globalenv tp)
theorem AStar.snoc {a b c : AState} {t t' : List event} (h : AStar cfg tp U a t b) (g : X86.Asm.step cfg (outer U) (Globalenvs.Genv.globalenv tp) b t' c) : AStar cfg tp U a (t ++ t') c :=
  Smallstep.star_right _ _ _ _ _ _ _ _ _ _ h g rfl
/-- **Everything that the assembly program can do in finitely many steps is a history**: `kernel_asm`, for the beginning of a behaviour -/
theorem star_story (C : CompiledKernel complete cfg sel inl ra en img pc tp) (law : Lawful X img U) (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (hp : pc + 65536 ≤ 2 ^ 47)
    (i0 : X86.Asm.initial_state tp st0) {t : List event} {st} (h : AStar cfg tp U st0 t st) : ∃ m0, Trap.Boots 0 X (Trap.image 0 img) pc m0 ∧ Sofar X img U m0 t := by
  obtain ⟨beh, hb⟩ := Behaviors.state_behaves_exists (X86.Asm.semantics cfg (outer U) tp) st
  have hb := program_behaves.program_runs (L := X86.Asm.semantics cfg (outer U) tp) st0 _ i0 (Behaviors.state_behaves_app (X86.Asm.semantics cfg (outer U) tp) st0 t st beh h hb)
  obtain ⟨m0, B, K⟩ := kernel_asm C law hi hp hb
  refine ⟨m0, B, ?_⟩
  cases beh with
  | Terminates t1 r =>
    rcases K with ⟨t2, s, e, S, _⟩ | ⟨T, e, _⟩
    · injection e with e; exact S.start (t' := (t1 : List event)) e.symm
    · cases e
  | Reacts T1 =>
    rcases K with ⟨t2, s, e, _⟩ | ⟨T, e, S⟩
    · cases e
    · injection e with e; subst e
      have S := S t.length
      rwa [inf_take t T1 (Nat.le_refl _), List.take_length] at S
  | Diverges t1 => rcases K with ⟨_, _, e, _⟩ | ⟨_, e, _⟩ <;> cases e
  | Goes_wrong t1 => rcases K with ⟨_, _, e, _⟩ | ⟨_, e, _⟩ <;> cases e
/-- the assembly program goes from its start to `st` in every world in which the calls of `user` do what the rounds `l` did, and shows the same events there: these calls, and `o`, what is written and read -/
def SyncO (cfg : Config.CompilerConfig) (tp : X86.Asm.program) (st0 : AState) (l : List Round) (o : List Trap.Io) (st : AState) : Prop :=
  ∃ t, calls t = events 0 l ∧ ios t = o ∧ ∀ U, Does U l → AStar cfg tp U st0 t st
def Sync (cfg : Config.CompilerConfig) (tp : X86.Asm.program) (st0 : AState) (l : List Round) (st : AState) : Prop := ∃ o, SyncO cfg tp st0 l o st
theorem Quiet.calls {t} (q : Quiet t) : calls t = [] := by
  rcases q with rfl | ⟨k, r, rfl⟩ | ⟨r, rfl⟩ | ⟨r, rfl⟩
  · rfl
  · exact List.filter_cons_of_neg (by rw [isCall_putE]; nofun)
  · exact List.filter_cons_of_neg (by rw [isCall_getE]; nofun)
  · exact List.filter_cons_of_neg (by rw [isCall_restE]; nofun)
theorem SyncO.quiet {l o st t st'} (S : SyncO cfg tp st0 l o st) (q : Quiet t) (g : ∀ U, X86.Asm.step cfg (outer U) (Globalenvs.Genv.globalenv tp) st t st') : SyncO cfg tp st0 l (o ++ ios t) st' := by
  obtain ⟨t0, e, rfl, S⟩ := S
  exact ⟨t0 ++ t, by rw [calls_app, q.calls, List.append_nil]; exact e, ios_app _ _, fun U D => (S U D).snoc (g U)⟩
theorem num_shown {w : Nat → Integers.int64} {i} (l : i < 131463) : num (shown img w) i = u64n (w i) := by
  unfold num shown arr; dsimp only; rw [if_pos (by omega)]; exact Int.toNat_natCast _
/-- `user` returns -/
theorem SyncO.round {l o st b ofs m w k} {s0 s' : Cpu} {m'} (S : SyncO cfg tp st0 l o st) (A : AtUser cfg (Globalenvs.Genv.globalenv tp) st b ofs (L (s0.g 4)) m w k) (eh : s0.h = shown img w)
    (p : puts b (Integers.Ptrofs.unsigned ofs) (wd s'.h) 131463 m = some m') : SyncO cfg tp st0 (l ++ [⟨s0.h, s0.g 4, s'.h, s'.g 0⟩]) o (k (L (s'.g 0)) m') := by
  obtain ⟨t0, e, eo, S⟩ := S
  have ew : wordsOf 131463 w = wordsOf 131463 (wd s0.h) := wordsOf_congr fun i li => by unfold wd; rw [eh, num_shown li, L_u64n]
  refine ⟨t0 ++ [handover userName 131463 w (L (s0.g 4)) (.EVlong (L l.length))], ?_, by rw [ios_app, ios_cons, eo]; exact List.append_nil _, fun U D => ?_⟩
  · rw [calls_app, calls_cons, e, events_snoc, Nat.zero_add]
    have ee : handover userName 131463 w (L (s0.g 4)) (.EVlong (L l.length)) = callEvent l.length ⟨s0.h, s0.g 4, s'.h, s'.g 0⟩ := by unfold callEvent handover; rw [ew]
    exact congrArg (fun q => events 0 l ++ [q]) ee
  · have d := D.last
    dsimp only at d
    rw [← ew] at d
    have a := A.2 U (L l.length) m' (by rw [d]; exact p)
    rw [d] at a
    exact (S U D.front).snoc a
/-- **The invariant**: the assembly program and the machine of `UserCode.lean` have the same history -/
def WInv (cfg : Config.CompilerConfig) (tp : X86.Asm.program) (u : ULay) (img : Nat → Nat) (pc : Nat) (X : X86.PMem) (st0 : AState) (l : List Round) (o : List Trap.Io) : WState → Prop
  | .kern X' st => X' = X ∧ SyncO cfg tp st0 l o st ∧
      -- `oa` was written and read before the last call of `user`, and `ob` since then
      (l = [] ∨ ∃ m0 l' oa ob s0 s, l = l' ++ [⟨s0.h, s0.g 4, s.h, s.g 0⟩] ∧ o = oa ++ ob ∧ Hist u 0 X (Trap.image 0 img) pc m0 l' oa (.back s0 s))
  | .call b ofs m k s0 s => ∃ st w m0, SyncO cfg tp st0 l o st ∧ AtUser cfg (Globalenvs.Genv.globalenv tp) st b ofs (L (s0.g 4)) m w k ∧ s0.h = shown img w ∧ Hist u 0 X (Trap.image 0 img) pc m0 l o (.code s0 s)
theorem whole_ext {h h' : Heap Val} (W : Whole img h) (W' : Whole img h') (e : ∀ i, i < 131463 → num h i = num h' i) : h = h' := by
  rw [W.shown, W'.shown]
  exact arr_congr fun i l => by unfold wd; rw [e i l]
theorem mach_congr {w w' : Nat → Integers.int64} (c) (e : wordsOf 131463 w = wordsOf 131463 w') : shown img w = shown img w' ∧ machOf X img w c = machOf X img w' c := by
  have : shown img w = shown img w' := arr_congr fun i l => by rw [wordsOf_inj e i l]
  exact ⟨this, by unfold machOf; rw [this]⟩
theorem WInv.good {l o X' st} (I : WInv cfg tp u img pc X st0 l o (.kern X' st)) : ∀ R ∈ l, ∃ s1, Good X img R s1 := by
  obtain ⟨_, _, rfl | ⟨m0, l', oa, ob, s0, s, rfl, rfl, H⟩⟩ := I
  · exact fun _ h => by cases h
  · exact hist_good H
/-- **The last round**: `user` has returned in state `s`, and in a world in which its calls do what they did, `o1` is written or read and `trap` leads to `s2`.  Then this is what the machine of `UserCode.lean` does -/
theorem last_round {m0 l' oa s1 s} (D : Does U (l' ++ [⟨s1.h, s1.g 4, s.h, s.g 0⟩])) (H : Hist u 0 X (Trap.image 0 img) pc m0 l' oa (.back s1 s)) {w1 c1 q1 as t1 s2 o1 r1} (e1 : callEvent (0 + l'.length) ⟨s1.h, s1.g 4, s.h, s.g 0⟩ = handover userName 131463 w1 c1 q1)
    (L1 : Trap.Life 0 (machOf X img w1 c1) as t1) (le : Leaves U w1 c1 q1 t1) (Tk : Trap.Talks 0 t1.h (u64n (U (wordsOf 131463 w1) c1 q1).2) t1.r o1 r1) (tr : Trap.Step 0 { t1 with r := r1 } (.trap (u64n (U (wordsOf 131463 w1) c1 q1).2)) s2) :
    Kept u 0 s1 s ∧ s.X = X ∧ ∃ r, Trap.Entry.UserCode.Hears 0 s o1 r ∧ ∃ w h' l, Calls.Runs Trap.prog (Trap.Entry.UserCode.again 0 s r) w (.done h' l) ∧ l 0 = .int s2.c ∧ s2.h = h' := by
  obtain ⟨a1, rfl, rfl⟩ := handover_inj e1
  obtain ⟨kept, eX', _, _, ok⟩ := Trap.Entry.UserCode.history_back H
  obtain ⟨g1, G1⟩ := hist_good H ⟨s1.h, s1.g 4, s.h, s.g 0⟩ (List.mem_append.2 (.inr (List.mem_singleton.2 rfl)))
  have hw : s.g 0 < 4 := G1.ok.2.2.2
  have d := D.last
  rw [Nat.zero_add] at le tr Tk
  unfold Leaves at le
  rw [← a1, d] at le tr Tk
  have em : machOf X img w1 (L (s1.g 4)) = handed 0 X s1.h (s1.g 4) := by rw [handed_shown G1.call]; exact ((mach_congr _ a1).2).symm
  have R1 := reached_life (em ▸ G1.call) L1
  have e3 : s.h = Trap.storeRegs 0 t1.r t1.h := by
    have W := stored_whole G1.after
    rw [← show s.h = _ from G1.ok.2.2.1] at W
    exact whole_ext W (stored_whole R1) fun i li => (u64n_L (W.num_lt li)).symm.trans (le i li)
  have e4 : u64n (L (s.g 0)) = s.g 0 := u64n_L (by omega)
  dsimp only at tr Tk
  rw [e4] at tr Tk
  obtain ⟨r2, T2, er⟩ := Trap.Entry.UserCode.Talks.congr (r1 := Trap.loadRegs 0 s.h) (h1 := s.h) (by rw [e3]; exact Trap.alone_store.symm) (fun i hi => by rw [e3]; exact (Trap.Entry.UserCode.load_stored 0 t1.r t1.h i hi).symm) Tk
  refine ⟨kept, eX', r2, T2, ?_⟩
  cases tr with
  | trap _ _ R e => exact ⟨_, _, _, (by unfold Trap.Entry.UserCode.again; rw [e3, Trap.store_twice, ← Trap.Entry.store_congr er]; exact R), e, rfl⟩
/-- how much has been written and read is known from the rounds -/
theorem same_split {l'} {oa ob oc od : List Trap.Io} (e : oa ++ ob = oc ++ od) (a : oa.length = talkIn l') (b : oc.length = talkIn l') : oa = oc ∧ ob = od := List.append_inj e (a.trans b.symm)
theorem hist_len {m0 l oa ph} (H : Hist u 0 X (Trap.image 0 img) pc m0 l oa ph) : oa.length = talkIn l := let ⟨_, O⟩ := hist_rounds H; (rounds_said O).2
theorem Does.said {U : World} {l : List Round} (D : Does U l) : ∀ i R, l[i]? = some R → U (wordsOf 131463 (wd R.h)) (L R.c) (.EVlong (L (0 + i : Nat))) = (wd R.h', L R.why) := fun i R q => by rw [Nat.zero_add]; exact D i R q
/-- the assembly program is about to call `user`, in a world in which the calls so far do what the rounds `l` did: then all that the rounds ask for has been written and read, and the state is one of Trap.lean -/
theorem call_story (C : CompiledKernel complete cfg sel inl ra en img pc tp) (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (hp : pc + 65536 ≤ 2 ^ 47) (i0 : X86.Asm.initial_state tp st0) {l o st} (n : l.length ≤ 2 ^ 64) (g : ∀ R ∈ l, ∃ s1, Good X img R s1)
    (Sy : SyncO cfg tp st0 l o st) {b ofs c m w k} (A : AtUser cfg (Globalenvs.Genv.globalenv tp) st b ofs c m w k) :
    ∃ m1 w', Trap.Boots 0 X (Trap.image 0 img) pc m1 ∧ Story X img (worldFrom X img l) m1 (events 0 l) o (machOf X img w' c) ∧ wordsOf 131463 w' = wordsOf 131463 w ∧ u64n c ≠ 0 := by
  have law := worldFrom_lawful (X := X) hi g
  have D : Does (worldFrom X img l) l := fun i R e => worldFrom_does n e
  obtain ⟨m', p⟩ := puts_some (w := (worldFrom X img l (wordsOf 131463 w) c (.EVlong (L 0))).1) fun i li => (A.1 i li).2
  obtain ⟨t0, et, eo, Sy⟩ := Sy
  obtain ⟨m1, B, S⟩ := star_story C law hi hp i0 ((Sy _ D).snoc (A.2 _ _ m' p))
  obtain ⟨w', S, ew, nz⟩ := S.call
  exact ⟨m1, w', B, et ▸ eo ▸ S.story, ew, nz⟩
/-- **What the compiled kernel does between two calls** is the step of the machine of `UserCode.lean`: `user` has returned in state `s`, and the assembly program is about to call it again, so `ob` has been written or read, and `trap` has run in between -/
theorem call_next (C : CompiledKernel complete cfg sel inl ra en img pc tp) (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (hp : pc + 65536 ≤ 2 ^ 47) (i0 : X86.Asm.initial_state tp st0) {m0 l' oa ob s1 s st}
    (n : (l' ++ [⟨s1.h, s1.g 4, s.h, s.g 0⟩]).length ≤ 2 ^ 64) (Sy : SyncO cfg tp st0 (l' ++ [⟨s1.h, s1.g 4, s.h, s.g 0⟩]) (oa ++ ob) st) (H : Hist u 0 X (Trap.image 0 img) pc m0 l' oa (.back s1 s))
    {b ofs c m w k s0} (A : AtUser cfg (Globalenvs.Genv.globalenv tp) st b ofs c m w k) (Cd : Called u s0) (eX : s0.X = X) (eh : s0.h = shown img w) (ec : s0.g 4 = u64n c) : CStep u 0 (.back s1 s) ob (some (.code s0 s0)) := by
  have g := hist_good H
  have D : Does (worldFrom X img _) _ := fun i R e => worldFrom_does n e
  obtain ⟨m1, w', B, S, ew, nz⟩ := call_story C hi hp i0 n g Sy A
  rw [events_snoc] at S
  obtain ⟨w1, c1, q1, as, t1, oc, od, r1, e1, S0, L1, le, Tk, tr, eo⟩ := Story.last1 (e := callEvent _ _) S
  obtain ⟨rfl, rfl⟩ := same_split eo (hist_len H) (story_said S0 (n := 0) D.front.said (fun R h => g R (List.mem_append.2 (.inl h))) rfl).2
  obtain ⟨kept, eX', r2, T2, _, _, _, R, e, h1⟩ := last_round D H e1 L1 le Tk tr
  exact .next kept T2 R e nz Cd (eX.trans eX'.symm) (eh.trans ((mach_congr (X := X) c ew).1.symm.trans h1)) ec
/-- **What it does at the end** is a step there too: the assembly program has come to its end, so `trap` has answered 0 -/
theorem call_stop {m0 l' oa ob s1 s} (D : Does U (l' ++ [⟨s1.h, s1.g 4, s.h, s.g 0⟩])) (H : Hist u 0 X (Trap.image 0 img) pc m0 l' oa (.back s1 s)) {m1 s2} (S : Story X img U m1 (events 0 (l' ++ [⟨s1.h, s1.g 4, s.h, s.g 0⟩])) (oa ++ ob) s2) (z : s2.c = 0) :
    ∃ h, CStep u 0 (.back s1 s) ob (some (.done h)) := by
  rw [events_snoc] at S
  obtain ⟨w1, c1, q1, as, t1, oc, od, r1, e1, S0, L1, le, Tk, tr, eo⟩ := Story.last1 (e := callEvent _ _) S
  obtain ⟨rfl, rfl⟩ := same_split eo (hist_len H) (story_said S0 (n := 0) D.front.said (fun R h => hist_good H R (List.mem_append.2 (.inl h))) rfl).2
  obtain ⟨kept, _, r2, T2, _, _, _, R, e, _⟩ := last_round D H e1 L1 le Tk tr
  exact ⟨_, .stop kept T2 R (by rw [e, z]; rfl)⟩
/-- **The first call** is the one with which the machine of `UserCode.lean` begins: `boot` has run, and nothing has been written or read -/
theorem call_first (C : CompiledKernel complete cfg sel inl ra en img pc tp) (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (hp : pc + 65536 ≤ 2 ^ 47) (T : KTab X) (i0 : X86.Asm.initial_state tp st0) {st o} (Sy : SyncO cfg tp st0 [] o st)
    {b ofs c m w k s0} (A : AtUser cfg (Globalenvs.Genv.globalenv tp) st b ofs c m w k) (Cd : Called u s0) (eX : s0.X = X) (eh : s0.h = shown img w) (ec : s0.g 4 = u64n c) : o = [] ∧ ∃ m1, Begins u 0 X (Trap.image 0 img) pc m1 s0 := by
  obtain ⟨m1, w', B, S, ew, nz⟩ := call_story C hi hp i0 (l := []) (Nat.zero_le _) (fun _ h => by cases h) Sy A
  generalize em : machOf X img w' c = m2 at S
  cases S
  exact ⟨rfl, m1, T, hp, B, Cd, eX, by rw [eh, ← em]; exact (mach_congr (X := X) c ew).1.symm, by rw [ec, ← em]; rfl⟩
/-- **The call**: the assembly program is about to call `user`, so the machine of `UserCode.lean` can be called in the same state -/
theorem WInv.call (C : CompiledKernel complete cfg sel inl ra en img pc tp) (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (hp : pc + 65536 ≤ 2 ^ 47) (T : KTab X)
    (i0 : X86.Asm.initial_state tp st0) {l o X' st} (n : l.length ≤ 2 ^ 64) (I : WInv cfg tp u img pc X st0 l o (.kern X' st)) {b ofs c m w k s0} (A : AtUser cfg (Globalenvs.Genv.globalenv tp) st b ofs c m w k)
    (Cd : Called u s0) (eX : s0.X = X') (eh : s0.h = shown img w) (ec : s0.g 4 = u64n c) : WInv cfg tp u img pc X st0 l o (.call b ofs m k s0 s0) := by
  obtain ⟨rfl, Sy, J⟩ := I
  have cL : L (s0.g 4) = c := by rw [ec, L_u64n]
  have key : ∃ m0, Hist u 0 X' (Trap.image 0 img) pc m0 l o (.code s0 s0) := by
    rcases J with rfl | ⟨m0, l', oa, ob, s1, s, rfl, rfl, H⟩
    · obtain ⟨rfl, m1, B⟩ := call_first C hi hp T i0 Sy A Cd eX eh ec; exact ⟨m1, .start B⟩
    · exact ⟨m0, H.go (call_next C hi hp i0 n Sy H A Cd eX eh ec)⟩
  obtain ⟨m0, H⟩ := key
  exact ⟨st, w, m0, Sy, cL ▸ A, eh, H⟩
/-- **the invariant holds of everything that the machine can reach**, up to 2^64 calls -/
theorem WLog.inv (C : CompiledKernel complete cfg sel inl ra en img pc tp) (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (hp : pc + 65536 ≤ 2 ^ 47) {l o ws} (H : WLog cfg tp u img X l o ws) :
    l.length ≤ 2 ^ 64 → KTab X ∧ ∃ st0, X86.Asm.initial_state tp st0 ∧ WInv cfg tp u img pc X st0 l o ws := by
  induction H with
  | @start st T i0 => exact fun _ => ⟨T, st, i0, rfl, ⟨[], rfl, rfl, fun U _ => .star_refl _⟩, .inl rfl⟩
  | @go l r o c ws ws' _ g ih =>
    intro n
    rw [List.length_append] at n
    obtain ⟨T, st0, i0, I⟩ := ih (by omega)
    refine ⟨T, st0, i0, ?_⟩
    generalize eo : some ws' = q at g
    cases g with
    | kern q g =>
      cases eo; rw [List.append_nil]
      obtain ⟨eX, Sy, J⟩ := I
      refine ⟨eX, Sy.quiet q g, ?_⟩
      rcases J with e | ⟨m0, l', oa, ob, s0, s, e, rfl, H⟩
      · exact .inl e
      · exact .inr ⟨m0, l', oa, ob ++ ios _, s0, s, e, List.append_assoc _ _ _, H⟩
    | call A Cd e1 e2 e3 => cases eo; rw [List.append_nil, List.append_nil]; exact I.call C hi hp T i0 (by omega) A Cd e1 e2 e3
    | code g =>
      cases eo; rw [List.append_nil, List.append_nil]
      obtain ⟨st, w, m0, Sy, A, eh, H⟩ := I
      have H' := H.go g
      rw [List.append_nil] at H'
      exact ⟨st, w, m0, Sy, A, eh, (List.append_nil l : l ++ (Phase.code _ _).round = l) ▸ H'⟩
    | @ret b ofs m k s0 s s' m' g kept p =>
      cases eo; rw [List.append_nil]
      obtain ⟨st, w, m0, Sy, A, eh, H⟩ := I
      have H' := H.go g
      rw [List.append_nil] at H'
      have H' : Hist u 0 X (Trap.image 0 img) pc m0 l o (.back s0 s') := (List.append_nil l : l ++ (Phase.code _ _).round = l) ▸ H'
      exact ⟨(Trap.Entry.UserCode.history_back H').2.1, Sy.round A eh p, .inr ⟨m0, l, o, [], s0, s', rfl, (List.append_nil _).symm, H'⟩⟩
    | _ => cases eo
theorem WHist.inv (C : CompiledKernel complete cfg sel inl ra en img pc tp) (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (hp : pc + 65536 ≤ 2 ^ 47) {l ws} (H : WHist cfg tp u img X l ws) (n : l.length ≤ 2 ^ 64) :
    KTab X ∧ ∃ st0, X86.Asm.initial_state tp st0 ∧ ∃ o, WInv cfg tp u img pc X st0 l o ws := by
  obtain ⟨o, H⟩ := H; obtain ⟨T, st0, i0, I⟩ := H.inv C hi hp n; exact ⟨T, st0, i0, o, I⟩

/-! ## Main theorems -/
/-- **Nothing goes wrong, on either side.**  Compile the whole kernel, and run it together with the machine code of `user`, for up to 2^64 calls, whatever programs do, whenever they are interrupted, wherever on its
    stack the kernel calls `user` and whatever else is in the registers then.  The assembly program never gets stuck: it never does anything undefined and never panics.  The code of `user` never faults, and gives the kernel
    all back that belongs to it. -/
theorem whole_never_fails (C : CompiledKernel complete cfg sel inl ra en img pc tp) (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (hp : pc + 65536 ≤ 2 ^ 47) {l ws r c}
    (H : WHist cfg tp u img X l ws) (n : l.length ≤ 2 ^ 64) : ¬ WStep cfg (Globalenvs.Genv.globalenv tp) u img ws r c none := fun g => by
  obtain ⟨T, st0, i0, o, I⟩ := H.inv C hi hp n
  generalize eo : none = o at g
  cases g with
  | fault g => obtain ⟨_, _, _, _, _, _, H⟩ := I; exact Trap.Entry.UserCode.user_never_fails H g
  | broken g k => obtain ⟨_, _, _, _, _, _, H⟩ := I; exact Trap.Entry.UserCode.user_never_fails (H.go g) (.broken k)
  | closed g p =>
    obtain ⟨_, _, _, _, A, _⟩ := I
    obtain ⟨m', q⟩ := puts_some (w := wd _) fun i li => (A.1 i li).2
    rw [p] at q; cases q
  | stuck s1 s2 s3 =>
    rename_i X' st
    have law := worldFrom_lawful (X := X) hi I.good
    have D : Does (worldFrom X img l) l := fun i R e => worldFrom_does n e
    obtain ⟨_, ⟨t0, _, _, Sy⟩, _⟩ := I
    have q := Sy _ D
    by_cases go : ∃ t st', X86.Asm.step cfg (outer (worldFrom X img l)) (Globalenvs.Genv.globalenv tp) st t st'
    · obtain ⟨t, st', go⟩ := go
      rcases step_split go with ⟨a, rfl | ⟨e, rfl, o⟩⟩ | ⟨b, ofs, c, m, w, k, A⟩
      · exact s1 _ _ (.inl rfl) a
      · obtain ⟨_, _, S⟩ := star_story C law hi hp i0 (q.snoc go)
        rcases S.kinds e (List.mem_append.2 (.inr (List.mem_singleton.2 rfl))) with ⟨_, _, _, rfl⟩ | ⟨k, r, rfl, _⟩ | ⟨r, rfl⟩ | ⟨r, rfl⟩
        · exact o rfl
        · exact s1 _ _ (.inr (.inl ⟨k, r, rfl⟩)) a
        · exact s1 _ _ (.inr (.inr (.inl ⟨r, rfl⟩))) a
        · exact s1 _ _ (.inr (.inr (.inr ⟨r, rfl⟩))) a
      · exact s2 _ _ _ _ _ _ A
    · have hb := program_behaves.program_runs (L := X86.Asm.semantics cfg (outer (worldFrom X img l)) tp) st0 _ i0
        (.state_goes_wrong _ _ q (fun t st' h => go ⟨t, st', h⟩) s3)
      obtain ⟨_, _, ⟨_, _, e, _⟩ | ⟨_, e, _⟩⟩ := kernel_asm C law hi hp hb <;> cases e
  | _ => cases eo
/-- **What happens is a history of the running system** of Trap.lean: whenever `user` has been called, there is a state that `boot` leaves, and from there on rounds in which programs do what the processor lets
    them do, a character is written or read, if the program asks for that, and then `trap` runs; and these are the rounds that have taken place.  (`o`: see `whole_talk`) -/
theorem whole_history (C : CompiledKernel complete cfg sel inl ra en img pc tp) (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (hp : pc + 65536 ≤ 2 ^ 47) {l b ofs m k s0 s}
    (H : WHist cfg tp u img X l (.call b ofs m k s0 s)) (n : l.length ≤ 2 ^ 64) : ∃ m0 o, Trap.Boots 0 X (Trap.image 0 img) pc m0 ∧ Rounds 0 X m0 l o (handed 0 X s0.h (s0.g 4)) := by
  obtain ⟨T, st0, i0, o, _, _, m0, _, _, _, H⟩ := H.inv C hi hp n
  exact ⟨m0, o, (hist_begins H).2, Trap.Entry.UserCode.history H⟩
/-- **While a program runs, all theorems of Trap.lean apply**: the machine is in one of its states, and the kernel can be entered -/
theorem whole_reached (C : CompiledKernel complete cfg sel inl ra en img pc tp) (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (hp : pc + 65536 ≤ 2 ^ 47) {l b ofs m k s0 s}
    (H : WHist cfg tp u img X l (.call b ofs m k s0 s)) (n : l.length ≤ 2 ^ 64) (md : s.mode = .user) :
    Trap.Entry.Sees 0 s.X s.h s.cr3 ∧ ∃ m, Trap.Entry.Shows s m ∧ Trap.Reached 0 X (Trap.image 0 img) m := by
  obtain ⟨T, st0, i0, _, _, _, m0, _, _, _, H⟩ := H.inv C hi hp n
  exact Trap.Entry.UserCode.user_is_reached H md
/-- what can be seen, when the calls of `user` are those of the rounds `l`: all that these ask for is written and read, except perhaps the last thing -/
theorem sofar_said {m0 t l} (S : Sofar X img U m0 t) (D : Does U l) (g : ∀ R ∈ l, ∃ s1, Good X img R s1) (e : calls t = events 0 l) :
    ∃ c : List Trap.Io, Trap.outs (ios t) ++ Trap.outs c = saidIn l ∧ (ios t).length + c.length = talkIn l ∧ c.length ≤ 1 := by
  obtain ⟨t2, s', S, e2, n⟩ := S.done
  have ⟨a, b⟩ := story_said S.story (n := 0) D.said g (by rw [calls_app, e2, List.append_nil]; exact e)
  rw [ios_app] at a b
  exact ⟨ios t2, by rw [← outs_app]; exact a, by rw [← List.length_append]; exact b, n⟩
/-- **The kernel always comes back to the programs**: its compiled code doesn't run for ever without calling `user`, whether it calls `putc`, `getc` or `rest` on its way or not.  (That the code of `user` comes to an end is `user_ends`.) -/
theorem whole_goes_on (C : CompiledKernel complete cfg sel inl ra en img pc tp) (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (hp : pc + 65536 ≤ 2 ^ 47) {l X' st}
    (H : WHist cfg tp u img X l (.kern X' st)) (n : l.length ≤ 2 ^ 64) : ¬ ∃ (f : Nat → AState) (e : Nat → List event), f 0 = st ∧ ∀ i, Quiet (e i) ∧ ∀ U, X86.Asm.step cfg (outer U) (Globalenvs.Genv.globalenv tp) (f i) (e i) (f (i + 1)) := by
  rintro ⟨f, e, rfl, h⟩
  obtain ⟨T, st0, i0, o, I⟩ := H.inv C hi hp n
  have g := I.good
  have law := worldFrom_lawful (X := X) hi g
  have D : Does (worldFrom X img l) l := fun i R e => worldFrom_does n e
  obtain ⟨_, Sy, _⟩ := I
  -- where it is after `i` steps
  have at_ : ∀ i, ∃ o, SyncO cfg tp st0 l o (f i) ∧ o.length ≤ talkIn l := fun i => by
    have : ∃ o, SyncO cfg tp st0 l o (f i) := by
      induction i with
      | zero => exact ⟨o, Sy⟩
      | succ i ih => obtain ⟨o, S⟩ := ih; exact ⟨_, S.quiet (h i).1 (h i).2⟩
    obtain ⟨o, S⟩ := this
    refine ⟨o, S, ?_⟩
    obtain ⟨t, ec, eo, S⟩ := S
    obtain ⟨_, _, S⟩ := star_story C law hi hp i0 (S _ D)
    obtain ⟨c, _, q, _⟩ := sofar_said S D g ec
    rw [← q, eo]; exact Nat.le_add_right _ _
  -- at most so many steps write or read, so from some step on none does
  have key : ∀ k i o, SyncO cfg tp st0 l o (f i) → talkIn l < o.length + k → ∃ N, ∀ j, N ≤ j → e j = E0 := by
    intro k
    induction k with
    | zero =>
      intro i o S lt
      obtain ⟨t, ec, eo, S⟩ := S
      obtain ⟨_, _, S⟩ := star_story C law hi hp i0 (S _ D)
      obtain ⟨c, _, q, _⟩ := sofar_said S D g ec
      rw [← q, eo] at lt; omega
    | succ k ih =>
      intro i o S lt
      by_cases q : ∀ j, i ≤ j → e j = E0
      · exact ⟨i, q⟩
      obtain ⟨j, q⟩ := Classical.not_forall.1 q
      obtain ⟨ij, q⟩ := Classical.not_imp.1 q
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ij
      have more : ∀ d, ∃ o', SyncO cfg tp st0 l o' (f (i + d)) ∧ o.length ≤ o'.length := fun d => by
        induction d with
        | zero => exact ⟨o, S, Nat.le_refl _⟩
        | succ d ih => obtain ⟨o', S', le⟩ := ih; exact ⟨_, S'.quiet (h _).1 (h _).2, by rw [List.length_append]; omega⟩
      obtain ⟨o', S', le⟩ := more d
      refine ih (i + d + 1) _ (S'.quiet (h _).1 (h _).2) ?_
      have one : (ios (e (i + d))).length = 1 := by
        rcases (h (i + d)).1 with z | ⟨k', r, z⟩ | ⟨r, z⟩ | ⟨r, z⟩
        · exact absurd z q
        · rw [z, show ios [putE k' r] = [.out (u64n (L k'))] from List.filterMap_cons_some ioOf_putE]; rfl
        · rw [z, show ios [getE r] = [.inp (answ r)] from List.filterMap_cons_some ioOf_getE]; rfl
        · rw [z, show ios [restE r] = [.rest] from List.filterMap_cons_some ioOf_restE]; rfl
      rw [List.length_append, one]; omega
  obtain ⟨N, z⟩ := key (talkIn l + 1) 0 o Sy (by omega)
  obtain ⟨_, ⟨t, _, _, Sy⟩, _⟩ := at_ N
  have go : Smallstep.forever_silent (X86.Asm.step cfg (outer (worldFrom X img l))) (Globalenvs.Genv.globalenv tp) (f N) :=
    Smallstep.forever_silent.coinduct _ _ (fun s => ∃ i, N ≤ i ∧ s = f i) (fun s ⟨i, le, e⟩ => by subst e; exact ⟨_, z i le ▸ (h i).2 _, _, Nat.le_succ_of_le le, rfl⟩) _ ⟨N, Nat.le_refl _, rfl⟩
  have hb := program_behaves.program_runs (L := X86.Asm.semantics cfg (outer (worldFrom X img l)) tp) st0 _ i0 (.state_diverges _ _ (Sy _ D) go)
  obtain ⟨_, _, ⟨_, _, e, _⟩ | ⟨_, e, _⟩⟩ := kernel_asm C law hi hp hb <;> cases e
theorem log_exit (C : CompiledKernel complete cfg sel inl ra en img pc tp) (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (hp : pc + 65536 ≤ 2 ^ 47) {l o X' st r}
    (H : WLog cfg tp u img X l o (.kern X' st)) (n : l.length ≤ 2 ^ 64) (f : X86.Asm.final_state st r) :
    r = I 0 ∧ ∃ U m0 s, Lawful X img U ∧ Does U l ∧ Trap.Boots 0 X (Trap.image 0 img) pc m0 ∧ Story X img U m0 (events 0 l) o s ∧ s.c = 0 := by
  obtain ⟨T, st0, i0, J⟩ := H.inv C hi hp n
  have law := worldFrom_lawful (X := X) hi J.good
  have D : Does (worldFrom X img l) l := fun i R e => worldFrom_does n e
  obtain ⟨_, ⟨t0, ec, eo, Sy⟩, _⟩ := J
  have hb := program_behaves.program_runs (L := X86.Asm.semantics cfg (outer (worldFrom X img l)) tp) st0 _ i0 (.state_terminates _ _ _ (Sy _ D) f)
  obtain ⟨m0, B, ⟨t, s, e, S, z⟩ | ⟨_, e, _⟩⟩ := kernel_asm C law hi hp hb
  · injection e with e1 e2; subst e1; exact ⟨e2, _, m0, s, law, D, B, ec ▸ eo ▸ S.story, z⟩
  · cases e
/-- **The end**: the assembly program comes to its end only when no program can run any more, and then with exit code 0 -/
theorem whole_exit (C : CompiledKernel complete cfg sel inl ra en img pc tp) (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (hp : pc + 65536 ≤ 2 ^ 47) {l X' st r}
    (H : WHist cfg tp u img X l (.kern X' st)) (n : l.length ≤ 2 ^ 64) (f : X86.Asm.final_state st r) :
    r = I 0 ∧ ∃ U m0 o s, Lawful X img U ∧ Does U l ∧ Trap.Boots 0 X (Trap.image 0 img) pc m0 ∧ Story X img U m0 (events 0 l) o s ∧ s.c = 0 :=
  let ⟨_, H⟩ := H; let ⟨a, U, m0, s, h⟩ := log_exit C hi hp H n f; ⟨a, U, m0, _, s, h⟩
/-- **Input and output of the whole machine.**  Let `o` be what the assembly program has written by calls of `putc` and what `getc` has answered, in one order, while `user` has returned as the rounds `l` say.  While `user` or a program runs, this is exactly
    what the programs have asked for in the history of the running system: each character that is written comes from the program that asked for that with system call 7, and each answer has gone to the program that asked for it with system call 8, and to nobody
    else (`Trap.Talk`, `Trap.talk_asked`, `Trap.call_reads`). -/
theorem whole_talk (C : CompiledKernel complete cfg sel inl ra en img pc tp) (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (hp : pc + 65536 ≤ 2 ^ 47) {l o b ofs m k s0 s}
    (H : WLog cfg tp u img X l o (.call b ofs m k s0 s)) (n : l.length ≤ 2 ^ 64) : ∃ m0 w, Trap.Boots 0 X (Trap.image 0 img) pc m0 ∧ Rounds 0 X m0 l o (handed 0 X s0.h (s0.g 4)) ∧ Trap.Talk 0 m0 (handed 0 X s0.h (s0.g 4)) w ∧ w.map Prod.snd = o := by
  obtain ⟨T, st0, i0, _, _, m0, _, _, _, H⟩ := H.inv C hi hp n
  have O := Trap.Entry.UserCode.history H
  obtain ⟨w, h, e⟩ := rounds_talk O
  exact ⟨m0, w, (hist_begins H).2, O, h, e⟩
/-- **The console of the whole machine**: the characters among it.  What the rounds ask for (`saidIn`) is the low byte of
    rdi for each system call 7, in this order.  While `user` or a program runs, exactly that has been written.  And it is what the programs have asked for in the history of the running system, in which each
    character has the number of its process (`Trap.Prints`, `Trap.prints_asked`). -/
theorem whole_console (C : CompiledKernel complete cfg sel inl ra en img pc tp) (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (hp : pc + 65536 ≤ 2 ^ 47) {l o b ofs m k s0 s}
    (H : WLog cfg tp u img X l o (.call b ofs m k s0 s)) (n : l.length ≤ 2 ^ 64) : Trap.outs o = saidIn l ∧
    ∃ m0 as w, Trap.Boots 0 X (Trap.image 0 img) pc m0 ∧ Trap.Prints 0 m0 as (handed 0 X s0.h (s0.g 4)) w ∧ Trap.outs o = w.map Prod.snd := by
  obtain ⟨m0, w, B, O, h, e⟩ := whole_talk C hi hp H n
  obtain ⟨as, P⟩ := h.prints (Trap.boot_runs B hp).1
  exact ⟨(rounds_said O).1, m0, as, _, B, P, by rw [Trap.outsQ_snd, e]⟩
/-- ... while compiled code runs, at most the last thing is still due ... -/
theorem whole_due (C : CompiledKernel complete cfg sel inl ra en img pc tp) (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (hp : pc + 65536 ≤ 2 ^ 47) {l o X' st}
    (H : WLog cfg tp u img X l o (.kern X' st)) (n : l.length ≤ 2 ^ 64) : ∃ c : List Trap.Io, Trap.outs o ++ Trap.outs c = saidIn l ∧ o.length + c.length = talkIn l ∧ c.length ≤ 1 := by
  obtain ⟨T, st0, i0, I⟩ := H.inv C hi hp n
  have g := I.good
  obtain ⟨_, ⟨t0, ec, eo, Sy⟩, _⟩ := I
  have D : Does (worldFrom X img l) l := fun i R e => worldFrom_does n e
  obtain ⟨_, _, S⟩ := star_story C (worldFrom_lawful (X := X) hi g) hi hp i0 (Sy _ D)
  rw [← eo]; exact sofar_said S D g ec
/-- ... and at the end nothing is -/
theorem whole_all_written (C : CompiledKernel complete cfg sel inl ra en img pc tp) (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (hp : pc + 65536 ≤ 2 ^ 47) {l o X' st r}
    (H : WLog cfg tp u img X l o (.kern X' st)) (n : l.length ≤ 2 ^ 64) (f : X86.Asm.final_state st r) : Trap.outs o = saidIn l ∧ o.length = talkIn l := by
  obtain ⟨T, st0, i0, I⟩ := H.inv C hi hp n
  obtain ⟨_, U, m0, s, _, D, _, S, _⟩ := log_exit C hi hp H n f
  exact story_said S (n := 0) D.said I.good rfl
end
/-- **The call is always possible**, so the theorems speak about something: whenever the assembly program is about to call `user`, there is a state of the processor for it (with the layout `ulay0`) -/
example {cfg ge img X st b ofs c m w k} (A : AtUser cfg ge st b ofs c m w k) : ∃ s0, WStep cfg ge Trap.Entry.UserCode.ulay0 img (.kern X st) [] [] (some (.call b ofs m k s0 s0)) := by
  obtain ⟨h, eh⟩ : ∃ h, h = shown img w := ⟨_, rfl⟩
  obtain ⟨n, en⟩ : ∃ n, n = u64n c := ⟨_, rfl⟩
  obtain ⟨s0, C, e1, e2, e3⟩ := Trap.Entry.UserCode.called0 X h n
  exact ⟨s0, .call A C e1 (e2.trans eh) (e3.trans en)⟩
#print axioms whole_never_fails
#print axioms whole_history
#print axioms whole_reached
#print axioms whole_goes_on
#print axioms whole_exit
#print axioms whole_console
#print axioms whole_talk
#print axioms whole_due
#print axioms whole_all_written
end MIR.Cl.KernelMain
