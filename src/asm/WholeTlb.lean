-- SPDX-License-Identifier: LicenseRef-INRIA-CompCert
/-
  The whole kernel as machine code (`WholeAsm.lean`), on a processor that remembers translations (`Tlb.lean`), and what a program notices in it.
  This file depends on code under INRIA's non-commercial license (see ../README.md).

  A state is one of `WholeAsm.lean`, together with the past: all contents that the page tables may have had since CR3 was last written.  At each level of a walk the processor may use any of them.  The code of `user` and
  programs go by the steps `UGo` of `Tlb.lean`.  The compiler's assembly goes by CompCert's steps, and at each of them it may write anything to the kernel's structure on its way, where all page tables of programs are, and the
  processor may remember any of that.  New ways to fail: an old entry leads the kernel astray, in the code of `user`, while a program runs, or while compiled code runs.

    Part 1  the machine
    Part 2  it does nothing that the machine of WholeAsm.lean doesn't do, and nothing goes wrong
    Part 3  from one state to a later one: the steps of the machine of UserCode.lean that belong to them
    Part 4  what a program notices
    Part 5  the first program does run, and a program that a device interrupts can always run again, so these theorems speak about something

  Main theorems, for up to 2^64 calls of `user`: `tlb_whole_never_fails`, `tlb_whole`, `tlb_whole_log` (so all theorems of WholeAsm.lean hold, also about the console), `tlb_whole_current` (while a program runs, whatever the processor remembers is current);
  `whole_unnoticed`, `whole_gives_back`, `whole_writes`, `whole_reads`, `whole_asks`, `whole_sleeps`, `whole_same_program`: what one program finds before and after compiled code and other programs have run, whatever entries the processor uses;
  `whole_starts`, `whole_comes_back`, `whole_calls_back`: such states are reached, and `kern_goes`: compiled code always gets to the next call of `user`, or to its end.
-/
import WholeAsm
import UserView
import Tlb
open FailKAT
namespace MIR.Cl.KernelMain
open MIR MIR.Calls MIR.Calls.Paging MIR.Calls.Paging.Process MIR.Cl.TrapC
open MIR.Calls.Paging.Process.Trap.Entry (Cpu UStep kcr3 own_sees)
open MIR.Calls.Paging.Process.Trap.Entry.UserCode (ULay Phase Round Rounds Hist Called Kept CStep Begins handed Along Not Lives Whose)
open MIR.Calls.Paging.Process.Trap.Entry.Tlb (Past Uses Finds Right UGo Calm finds)
open CompCert4Lean CompCert4Lean.Lib CompCert4Lean.Common CompCert4Lean.Common.Values
open CompCert4Lean.Common.Memory
open CompCert4Lean.Common.Events
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

/-! ## Part 1. The machine -/
/-- **A step**, for a processor that remembers; as `WStep`, with the past before and after it -/
inductive TWStep (cfg : Config.CompilerConfig) (ge : AGe) (u : ULay) (img : Nat → Nat) : WState → Past → List Round → List Trap.Io → Option (WState × Past) → Prop
  -- compiled code: on its way it may write anything to the kernel's structure, and all of it may be remembered
  | kern {X st st' t O} : Quiet t → (∀ U, X86.Asm.step cfg (outer U) ge st t st') → TWStep cfg ge u img (.kern X st) O [] (ios t) (some (.kern X st', O.any 0 X))
  -- the call of `user`
  | call {X st b ofs c m w k s0 O} : AtUser cfg ge st b ofs c m w k → Called u s0 → s0.X = X → s0.h = shown img w → s0.g 4 = u64n c →
      TWStep cfg ge u img (.kern X st) O [] [] (some (.call b ofs m k s0 s0, O.any 0 X))
  -- the code of `user`, or a program, which writes wherever old entries lead it
  | code {b ofs m k s0 s s' O O'} : UGo u 0 (.code s0 s) O [] (some (.code s0 s', O')) → TWStep cfg ge u img (.call b ofs m k s0 s) O [] [] (some (.call b ofs m k s0 s', O'))
  -- the return
  | ret {b ofs m k s0 s s' m' O O'} : UGo u 0 (.code s0 s) O [] (some (.back s0 s', O')) → Kept u 0 s0 s' → puts b (Integers.Ptrofs.unsigned ofs) (wd s'.h) 131479 m = some m' →
      TWStep cfg ge u img (.call b ofs m k s0 s) O [⟨s0.h, s0.g 4, s'.h, s'.g 0⟩] [] (some (.kern s'.X (k (L (s'.g 0)) m'), O'))
  -- what must not happen: what must not happen in `WholeAsm.lean`,
  | wrong {ws O r c} : WStep cfg ge u img ws r c none → TWStep cfg ge u img ws O r c none
  -- something wrong in `Tlb.lean`: besides faults, an old entry that leads the code of `user` astray, or the processor's way into the kernel while a program runs,
  | fault {b ofs m k s0 s O} : UGo u 0 (.code s0 s) O [] none → TWStep cfg ge u img (.call b ofs m k s0 s) O [] [] none
  -- or one that leads compiled code astray, whatever it has written.  It runs with the kernel's own page tables: `user` returns with them (`Kept`), and compiled code has no instruction that writes CR3
  | astray {X st O} : ¬ Finds (O.any 0 X) kcr3 → TWStep cfg ge u img (.kern X st) O [] [] none
/-- **what the machine can reach**, with the calls of `user` that are over, and all that has been written and read, in one order.  At the start the processor may remember anything that a machine with this memory outside of the kernel's structure can have had -/
inductive TWLog (cfg : Config.CompilerConfig) (tp : X86.Asm.program) (u : ULay) (img : Nat → Nat) (X : X86.PMem) : List Round → List Trap.Io → WState → Past → Prop
  | start {st O} : KTab X → X86.Asm.initial_state tp st → (∀ M, O M → ∃ h, M = machine X 0 h) → TWLog cfg tp u img X [] [] (.kern X st) O
  | go {l r o c ws ws' O O'} : TWLog cfg tp u img X l o ws O → TWStep cfg (Globalenvs.Genv.globalenv tp) u img ws O r c (some (ws', O')) → TWLog cfg tp u img X (l ++ r) (o ++ c) ws' O'
/-- the same, whatever has been written and read -/
def TWHist (cfg : Config.CompilerConfig) (tp : X86.Asm.program) (u : ULay) (img : Nat → Nat) (X : X86.PMem) (l : List Round) (ws : WState) (O : Past) : Prop := ∃ o, TWLog cfg tp u img X l o ws O
section
variable {cfg : Config.CompilerConfig} {tp : X86.Asm.program} {u : ULay} {img : Nat → Nat} {X : X86.PMem}
theorem TWHist.start {st O} (T : KTab X) (i : X86.Asm.initial_state tp st) (b : ∀ M, O M → ∃ h, M = machine X 0 h) : TWHist cfg tp u img X [] (.kern X st) O := ⟨_, .start T i b⟩
theorem TWHist.go {l r c ws ws' O O'} (H : TWHist cfg tp u img X l ws O) (g : TWStep cfg (Globalenvs.Genv.globalenv tp) u img ws O r c (some (ws', O'))) : TWHist cfg tp u img X (l ++ r) ws' O' :=
  let ⟨_, H⟩ := H; ⟨_, H.go g⟩
end

/-! ## Part 2. Nothing new, and nothing wrong -/
/-- nothing harmful is remembered -/
def WCalm (X : X86.PMem) : WState → Past → Prop
  | .kern X' _, O => X' = X ∧ KTab X ∧ ∀ M, O M → ∃ h, M = machine X 0 h
  | .call _ _ _ _ _ s, O => Calm 0 X s O
section
variable {complete : Bool} {cfg : Config.CompilerConfig} {sel : Backend.Selection.SelectionOracle}
  {inl : Backend.Inlining.InliningConfig} {ra : Backend.Allocation.RegallocOracle} {en : Backend.Linearize.EnumerationService}
  {tp : X86.Asm.program} {img : Nat → Nat} {pc : Nat} {X : X86.PMem} {u : ULay}
theorem WHist.code (C : CompiledKernel complete cfg sel inl ra en img pc tp) (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (hp : pc + 65536 ≤ 2 ^ 47) {l b ofs m k s0 s}
    (H : WHist cfg tp u img X l (.call b ofs m k s0 s)) (n : l.length ≤ 2 ^ 64) : ∃ m0 o, Hist u 0 X (Trap.image 0 img) pc m0 l o (.code s0 s) := by
  obtain ⟨_, _, _, o, _, _, m0, _, _, _, H⟩ := H.inv C hi hp n
  exact ⟨m0, o, H⟩
/-- **One step**: it is a step of `WholeAsm.lean`, and nothing harmful is remembered afterwards -/
theorem twstep_calm (C : CompiledKernel complete cfg sel inl ra en img pc tp) (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (hp : pc + 65536 ≤ 2 ^ 47) {l ws O r c ws' O'} (n : l.length ≤ 2 ^ 64)
    (H : WHist cfg tp u img X l ws) (K : WCalm X ws O) (g : TWStep cfg (Globalenvs.Genv.globalenv tp) u img ws O r c (some (ws', O'))) :
    WStep cfg (Globalenvs.Genv.globalenv tp) u img ws r c (some ws') ∧ WCalm X ws' O' := by
  generalize e : some (ws', O') = o at g
  cases g with
  | kern q g =>
    cases e
    obtain ⟨rfl, T, base⟩ := K
    exact ⟨.kern q g, rfl, T, fun M h => h.elim (base M) id⟩
  | call A Cd e1 e2 e3 =>
    cases e
    obtain ⟨rfl, T, base⟩ := K
    exact ⟨.call A Cd e1 e2 e3, e1, T, fun M h => h.elim (base M) id, .inl fun h => by rw [Cd.cr3]; exact own_sees T h⟩
  | code g =>
    cases e
    obtain ⟨m0, _, H⟩ := H.code C hi hp n
    have ⟨a, b⟩ := Trap.Entry.Tlb.ustep_calm H K g
    exact ⟨.code a, b⟩
  | ret g kept p =>
    cases e
    obtain ⟨m0, _, H⟩ := H.code C hi hp n
    have ⟨a, b⟩ := Trap.Entry.Tlb.ustep_calm H K g
    have b : Calm 0 X _ _ := b
    exact ⟨.ret a kept p, b.eq, b.tab, b.base⟩
  | _ => cases e
theorem TWLog.both (C : CompiledKernel complete cfg sel inl ra en img pc tp) (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (hp : pc + 65536 ≤ 2 ^ 47) {l o ws O} (H : TWLog cfg tp u img X l o ws O) :
    l.length ≤ 2 ^ 64 → WLog cfg tp u img X l o ws ∧ WCalm X ws O := by
  induction H with
  | start T i0 base => exact fun _ => ⟨.start T i0, rfl, T, base⟩
  | @go l r o c ws ws' O O' _ g ih =>
    intro n
    rw [List.length_append] at n
    have ⟨a, b⟩ := ih (by omega)
    have ⟨c, d⟩ := twstep_calm C hi hp (by omega) ⟨_, a⟩ b g
    exact ⟨a.go c, d⟩
theorem TWHist.both (C : CompiledKernel complete cfg sel inl ra en img pc tp) (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (hp : pc + 65536 ≤ 2 ^ 47) {l ws O} (H : TWHist cfg tp u img X l ws O) (n : l.length ≤ 2 ^ 64) :
    WHist cfg tp u img X l ws ∧ WCalm X ws O := by
  obtain ⟨o, H⟩ := H; have ⟨a, b⟩ := H.both C hi hp n; exact ⟨⟨o, a⟩, b⟩
/-- **Remembered translations change nothing**: whatever this machine reaches, the one of `WholeAsm.lean` reaches too.  So all that is proved there holds: `whole_history`, `whole_reached`, `whole_goes_on`, `whole_exit`. -/
theorem tlb_whole (C : CompiledKernel complete cfg sel inl ra en img pc tp) (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (hp : pc + 65536 ≤ 2 ^ 47) {l ws O}
    (H : TWHist cfg tp u img X l ws O) (n : l.length ≤ 2 ^ 64) : WHist cfg tp u img X l ws := (H.both C hi hp n).1
/-- ... and with the same things written and read, so `whole_talk` and `whole_console` hold too -/
theorem tlb_whole_log (C : CompiledKernel complete cfg sel inl ra en img pc tp) (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (hp : pc + 65536 ≤ 2 ^ 47) {l o ws O}
    (H : TWLog cfg tp u img X l o ws O) (n : l.length ≤ 2 ^ 64) : WLog cfg tp u img X l o ws := (H.both C hi hp n).1
/-- **Nothing goes wrong, on either side**: what `whole_never_fails` says, and no old entry ever leads the kernel astray, neither the code of `user`, nor the processor on its way into the kernel, nor the compiled kernel, whatever that
    writes to page tables on its way -/
theorem tlb_whole_never_fails (C : CompiledKernel complete cfg sel inl ra en img pc tp) (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (hp : pc + 65536 ≤ 2 ^ 47) {l ws O r c}
    (H : TWHist cfg tp u img X l ws O) (n : l.length ≤ 2 ^ 64) : ¬ TWStep cfg (Globalenvs.Genv.globalenv tp) u img ws O r c none := fun g => by
  have ⟨W, K⟩ := H.both C hi hp n
  generalize e : none = o at g
  cases g with
  | wrong g => exact whole_never_fails C hi hp W n g
  | fault g =>
    obtain ⟨m0, _, H⟩ := W.code C hi hp n
    have K : Calm 0 X _ _ := K
    generalize e : none = o at g
    cases g with
    | fail k => exact Trap.Entry.UserCode.user_never_fails H k
    | stale _ n => exact n K.right
    | lost md n => obtain ⟨m, F⟩ := Trap.Entry.Tlb.hist_fine H md; exact n (K.sees F md)
    | _ => cases e
  | astray n =>
    obtain ⟨rfl, T, base⟩ := K
    exact n (Trap.Entry.Tlb.own_finds (own_sees T) fun M h => h.elim (base M) id)
  | _ => cases e
/-- **While a program runs, whatever the processor remembers is current**: every address, for every kind of access, leads where the page tables in memory say now -/
theorem tlb_whole_current (C : CompiledKernel complete cfg sel inl ra en img pc tp) (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (hp : pc + 65536 ≤ 2 ^ 47) {l b ofs m k s0 s O}
    (H : TWHist cfg tp u img X l (.call b ofs m k s0 s) O) (n : l.length ≤ 2 ^ 64) (md : s.mode = .user) {M} (U : Uses O M) (va a) :
    X86.userO M (s.cr3 / 4096) va a = X86.user (s.mem 0) (s.cr3 / 4096) va a := by
  have ⟨W, K⟩ := H.both C hi hp n
  obtain ⟨m0, _, H⟩ := W.code C hi hp n
  obtain ⟨m, F⟩ := Trap.Entry.Tlb.hist_fine H md
  exact Calm.current K F md U va a

/-! ## Part 3. From one state to a later one -/
/-- **From one state to a later one**, with the calls of `user` that are over in between, and what is written and read in between, where each step from `s` to `s1` while a program runs is as `A s s1` says -/
inductive Passes (cfg : Config.CompilerConfig) (ge : AGe) (u : ULay) (img : Nat → Nat) (A : Cpu → Cpu → Prop) : WState → Past → List Round → List Trap.Io → WState → Past → Prop
  | nil {ws O} : Passes cfg ge u img A ws O [] [] ws O
  | cons {ws O r c ws1 O1 l o ws' O'} : TWStep cfg ge u img ws O r c (some (ws1, O1)) → (∀ b ofs m k s0 s s1, ws = .call b ofs m k s0 s → ws1 = .call b ofs m k s0 s1 → s.mode = .user → A s s1) →
      Passes cfg ge u img A ws1 O1 l o ws' O' → Passes cfg ge u img A ws O (r ++ l) (c ++ o) ws' O'
theorem Passes.log {A : Cpu → Cpu → Prop} {ws O l' o' ws' O'} (P : Passes cfg (Globalenvs.Genv.globalenv tp) u img A ws O l' o' ws' O') : ∀ {l o}, TWLog cfg tp u img X l o ws O → TWLog cfg tp u img X (l ++ l') (o ++ o') ws' O' := by
  induction P with
  | nil => intro l o H; rw [List.append_nil, List.append_nil]; exact H
  | cons g _ _ ih => intro l o H; rw [← List.append_assoc, ← List.append_assoc]; exact ih (H.go g)
/-- The state `ws` of this machine belongs to the phase `ph` of the machine of `UserCode.lean`: the code of `user` or a program runs, in the same state, or `user` has returned and the compiled kernel hasn't called it again yet.  `o` is what has been written and
    read, and `oa` what has been written and read there: something may be missing that is part of the next step -/
def Belongs (cfg : Config.CompilerConfig) (tp : X86.Asm.program) (u : ULay) (img : Nat → Nat) (pc : Nat) (X : X86.PMem) (st0 : AState) (m0 : Trap.Mach) (l : List Round) (o oa : List Trap.Io) (ph : Phase) : WState → Prop
  | .kern X' st => X' = X ∧ SyncO cfg tp st0 l o st ∧ ∃ l' s0 s ob, ph = .back s0 s ∧ l = l' ++ [⟨s0.h, s0.g 4, s.h, s.g 0⟩] ∧ o = oa ++ ob ∧ Hist u 0 X (Trap.image 0 img) pc m0 l' oa ph
  | .call b ofs m k s0 s => ∃ st w, SyncO cfg tp st0 l o st ∧ AtUser cfg (Globalenvs.Genv.globalenv tp) st b ofs (L (s0.g 4)) m w k ∧ s0.h = shown img w ∧ ph = .code s0 s ∧ o = oa ∧ Hist u 0 X (Trap.image 0 img) pc m0 l o ph
variable {st0 : AState} {m0 : Trap.Mach}
/-- **A step of the whole machine is a step of the machine of `UserCode.lean`**, or nothing there, if it is one of the compiled kernel between two calls -/
theorem Belongs.step (C : CompiledKernel complete cfg sel inl ra en img pc tp) (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (hp : pc + 65536 ≤ 2 ^ 47) (i0 : X86.Asm.initial_state tp st0) {l o oa ph ws r c ws'} (n : (l ++ r).length ≤ 2 ^ 64)
    (B : Belongs cfg tp u img pc X st0 m0 l o oa ph ws) (g : WStep cfg (Globalenvs.Genv.globalenv tp) u img ws r c (some ws')) :
    ∃ ph' o1, Belongs cfg tp u img pc X st0 m0 (l ++ r) (o ++ c) (oa ++ o1) ph' ws' ∧ (ph' = ph ∧ o1 = [] ∨ CStep u 0 ph o1 (some ph') ∧ ∀ s0 s s1, ph = .code s0 s → ph' = .code s0 s1 → ∃ b ofs m k, ws = .call b ofs m k s0 s ∧ ws' = .call b ofs m k s0 s1) := by
  generalize eo : some ws' = q at g
  cases g with
  | kern q g =>
    cases eo; rw [List.append_nil]
    obtain ⟨eX, Sy, l', s0, s, ob, e1, e2, rfl, H⟩ := B
    exact ⟨ph, [], ⟨eX, Sy.quiet q g, l', s0, s, ob ++ ios _, e1, e2, by rw [List.append_nil, List.append_assoc], by rw [List.append_nil]; exact H⟩, .inl ⟨rfl, rfl⟩⟩
  | @call _ st b ofs c m w k s1 A Cd e1 e2 e3 =>
    cases eo; rw [List.append_nil] at n ⊢
    obtain ⟨rfl, Sy, l', s0, s, ob, rfl, rfl, rfl, H⟩ := B
    have g := call_next C hi hp i0 n Sy H A Cd e1 e2 e3
    rw [List.append_nil]
    exact ⟨_, ob, ⟨st, w, Sy, by rw [e3, L_u64n]; exact A, e2, rfl, rfl, H.go g⟩, .inr ⟨g, fun _ _ _ e => by cases e⟩⟩
  | code g =>
    cases eo; rw [List.append_nil, List.append_nil]
    obtain ⟨st, w, Sy, A, eh, rfl, rfl, H⟩ := B
    have H' := H.go g
    rw [List.append_nil] at H'
    exact ⟨_, [], ⟨st, w, Sy, A, eh, rfl, (List.append_nil _).symm, (List.append_nil l : l ++ (Phase.code _ _).round = l) ▸ H'⟩, .inr ⟨g, fun _ _ _ e e' => by cases e; cases e'; exact ⟨_, _, _, _, rfl, rfl⟩⟩⟩
  | @ret b ofs m k s0 s s' m' g kept p =>
    cases eo
    obtain ⟨st, w, Sy, A, eh, rfl, rfl, H⟩ := B
    have H' := H.go g
    rw [List.append_nil] at H'
    have H' : Hist u 0 X (Trap.image 0 img) pc m0 l o (.back s0 s') := (List.append_nil l : l ++ (Phase.code _ _).round = l) ▸ H'
    rw [List.append_nil]
    exact ⟨.back s0 s', [], ⟨(Trap.Entry.UserCode.history_back H').2.1, Sy.round A eh p, l, s0, s', [], rfl, rfl, by rw [List.append_nil, List.append_nil], by rw [List.append_nil]; exact H'⟩, .inr ⟨g, fun _ _ _ e e' => by cases e'⟩⟩
  | _ => cases eo
/-- **... and any number of steps** -/
theorem Passes.along (C : CompiledKernel complete cfg sel inl ra en img pc tp) (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (hp : pc + 65536 ≤ 2 ^ 47) (i0 : X86.Asm.initial_state tp st0) {A : Cpu → Cpu → Prop} {ws O l' o' ws' O'}
    (P : Passes cfg (Globalenvs.Genv.globalenv tp) u img A ws O l' o' ws' O') : ∀ {l o oa ph}, (l ++ l').length ≤ 2 ^ 64 → TWHist cfg tp u img X l ws O → Belongs cfg tp u img pc X st0 m0 l o oa ph ws →
      TWHist cfg tp u img X (l ++ l') ws' O' ∧ ∃ ph' o1, Belongs cfg tp u img pc X st0 m0 (l ++ l') (o ++ o') (oa ++ o1) ph' ws' ∧ Along u 0 A ph o1 ph' := by
  induction P with
  | nil => intro l o oa ph n H B; rw [List.append_nil, List.append_nil]; exact ⟨H, ph, [], (List.append_nil oa).symm ▸ B, .nil⟩
  | @cons ws O r c ws1 O1 l1 o1 ws' O' g a _ ih =>
    intro l o oa ph n H B
    rw [← List.append_assoc] at n
    rw [← List.append_assoc, ← List.append_assoc]
    have n1 : (l ++ r).length ≤ 2 ^ 64 := by rw [List.length_append] at n; omega
    have n0 : l.length ≤ 2 ^ 64 := by rw [List.length_append] at n1; omega
    have ⟨W, K⟩ := H.both C hi hp n0
    obtain ⟨ph1, o2, B1, h⟩ := B.step C hi hp i0 n1 (twstep_calm C hi hp n0 W K g).1
    obtain ⟨H', ph', o3, B', P'⟩ := ih n (H.go g) B1
    rcases h with ⟨rfl, rfl⟩ | ⟨g', h⟩
    · rw [List.append_nil] at B'; exact ⟨H', ph', o3, B', P'⟩
    · rw [List.append_assoc oa] at B'
      exact ⟨H', ph', o2 ++ o3, B', .cons g' (fun s0 s s1 e e' md => by obtain ⟨b, ofs, m, k, e1, e2⟩ := h s0 s s1 e e'; exact a _ _ _ _ _ _ _ e1 e2 md) P'⟩
/-- two states in which `user` is called, one after the other -/
theorem Passes.both (C : CompiledKernel complete cfg sel inl ra en img pc tp) (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (hp : pc + 65536 ≤ 2 ^ 47) {A : Cpu → Cpu → Prop} {l b ofs m k s0 s s1 O O1 l' o' b' ofs' m' k' s0' s' O'}
    (H : TWHist cfg tp u img X l (.call b ofs m k s0 s) O) (g : UGo u 0 (.code s0 s) O [] (some (.code s0 s1, O1)))
    (P : Passes cfg (Globalenvs.Genv.globalenv tp) u img A (.call b ofs m k s0 s1) O1 l' o' (.call b' ofs' m' k' s0' s') O') (n : (l ++ l').length ≤ 2 ^ 64) :
    TWHist cfg tp u img X (l ++ l') (.call b' ofs' m' k' s0' s') O' ∧ ∃ m0 o, Hist u 0 X (Trap.image 0 img) pc m0 l o (.code s0 s) ∧ Along u 0 A (.code s0 s1) o' (.code s0' s') := by
  have n0 : l.length ≤ 2 ^ 64 := by rw [List.length_append] at n; omega
  have ⟨W, K⟩ := H.both C hi hp n0
  obtain ⟨_, st0, i0, o, st, w, m0, Sy, At, eh, Hs⟩ := W.inv C hi hp n0
  have c := (Trap.Entry.Tlb.ustep_calm Hs K g).1
  have H1 : TWHist cfg tp u img X l (.call b ofs m k s0 s1) O1 := (List.append_nil l) ▸ H.go (.code g)
  have Hs1 := Hs.go c
  rw [List.append_nil] at Hs1
  have Hs1 : Hist u 0 X (Trap.image 0 img) pc m0 l o (.code s0 s1) := (List.append_nil l : l ++ (Phase.code _ _).round = l) ▸ Hs1
  obtain ⟨H', ph', o1, B, P'⟩ := P.along C hi hp i0 n H1 (o := o) (oa := o) (ph := .code s0 s1) ⟨st, w, Sy, At, eh, rfl, rfl, Hs1⟩
  obtain ⟨_, _, _, _, _, rfl, e, _⟩ := B
  obtain rfl := List.append_cancel_left e
  exact ⟨H', m0, o, Hs, P'⟩

/-! ## Part 4. What a program notices -/
/-- **A program doesn't notice an interrupt.**  A program runs, on the kernel that the verified compiler has made, and a device interrupts it.  `user` returns, the compiled kernel runs, other programs run, are interrupted, and call the kernel, any
    number of times.  When the program runs again for the first time (its page tables are in use), its registers, its address and its flags are as they were; and whatever entries from the past the processor uses, before and after, the program finds the same
    in memory, or a fault where there was one, except in the window that it has opened for a message.  `q` is the program's number. -/
theorem whole_unnoticed (C : CompiledKernel complete cfg sel inl ra en img pc tp) (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (hp : pc + 65536 ≤ 2 ^ 47) {l b ofs m k s0 s v s1 O l' o' b' ofs' m' k' s0' s' O'}
    (H : TWHist cfg tp u img X l (.call b ofs m k s0 s) O) (low : s.ip < 2 ^ 47) (i : UStep u.int 0 s (.event (.irq v)) s1)
    (P : Passes cfg (Globalenvs.Genv.globalenv tp) u img (Not s.cr3) (.call b ofs m k s0 s1) (O.and (s1.mem 0)) l' o' (.call b' ofs' m' k' s0' s') O') (n : (l ++ l').length ≤ 2 ^ 64)
    (u' : s'.mode = .user) (c' : s'.cr3 = s.cr3) : (∀ i, i < 16 → s'.g i = s.g i) ∧ s'.ip = s.ip ∧ s'.fl = s.fl ∧
    ∃ q, Whose 0 s q ∧ ∀ va a, Outside (num s.h (0 + 131092 + q)) (num s.h (0 + 131108 + q)) va → ∀ M M', Uses O M → Uses O' M' →
      finds M' (s'.mem 0) (s'.cr3 / 4096) va a = finds M (s.mem 0) (s.cr3 / 4096) va a := by
  have n0 : l.length ≤ 2 ^ 64 := by rw [List.length_append] at n; omega
  obtain ⟨H', m0, _, Hs, P'⟩ := Passes.both C hi hp H (.user i nofun) P n
  obtain ⟨a, b, c, q, lv, W⟩ := Trap.Entry.UserCode.user_unnoticed Hs low i P' u' c'
  refine ⟨a, b, c, q, lv, fun va a o M M' U U' => ?_⟩
  have := W va a o
  unfold X86.uread at this
  unfold finds
  rw [tlb_whole_current C hi hp H n0 i.isUser U, tlb_whole_current C hi hp H' n u' U']; exact this
/-- **A page that a program gives back is gone.**  A program has 5 in rax and an address in rdi, and executes `int 128`; when it runs again for the first time, it finds 0 in rax.  Then it had a page there; now every access to it faults,
    whatever entries from the past the processor uses; and its other registers are as they were, and so is the rest of its memory, except in its window. -/
theorem whole_gives_back (C : CompiledKernel complete cfg sel inl ra en img pc tp) (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (hp : pc + 65536 ≤ 2 ^ 47) {l b ofs m k s0 s s1 O l' o' b' ofs' m' k' s0' s' O'}
    (H : TWHist cfg tp u img X l (.call b ofs m k s0 s) O) (low : s.ip < 2 ^ 47) (nr : s.g 0 = 5) (i : UStep u.int 0 s (.event (.int 128)) s1)
    (P : Passes cfg (Globalenvs.Genv.globalenv tp) u img (Not s.cr3) (.call b ofs m k s0 s1) (O.and (s1.mem 0)) l' o' (.call b' ofs' m' k' s0' s') O') (n : (l ++ l').length ≤ 2 ^ 64)
    (u' : s'.mode = .user) (c' : s'.cr3 = s.cr3) (ok : s'.g 0 = 0) : (∀ M, Uses O M → finds M (s.mem 0) (s.cr3 / 4096) (s.g 5) .read ≠ none) ∧
    (∀ va a, va / 4096 = s.g 5 / 4096 → ∀ M', Uses O' M' → X86.userO M' (s'.cr3 / 4096) va a = none) ∧ (∀ i, 1 ≤ i → i < 16 → s'.g i = s.g i) ∧ s'.ip = s.ip ∧ s'.fl = s.fl ∧
    ∃ q, Whose 0 s q ∧ ∀ va a, va / 4096 ≠ s.g 5 / 4096 → Outside (num s.h (0 + 131092 + q)) (num s.h (0 + 131108 + q)) va → ∀ M M', Uses O M → Uses O' M' →
      finds M' (s'.mem 0) (s'.cr3 / 4096) va a = finds M (s.mem 0) (s.cr3 / 4096) va a := by
  have n0 : l.length ≤ 2 ^ 64 := by rw [List.length_append] at n; omega
  obtain ⟨H', m0, _, Hs, P'⟩ := Passes.both C hi hp H (.user i nofun) P n
  obtain ⟨was, gone, a, b, c, q, lv, W⟩ := Trap.Entry.UserCode.user_gives_back Hs low nr i P' u' c' ok
  refine ⟨fun M U => ?_, fun va a e M' U' => ?_, a, b, c, q, lv, fun va a ne o M M' U U' => ?_⟩
  · unfold finds; rw [tlb_whole_current C hi hp H n0 i.isUser U]; exact was
  · rw [tlb_whole_current C hi hp H' n u' U']
    have := gone va a e
    unfold X86.uread at this
    exact Option.map_eq_none_iff.1 this
  · have := W va a ne o
    unfold X86.uread at this
    unfold finds
    rw [tlb_whole_current C hi hp H n0 i.isUser U, tlb_whole_current C hi hp H' n u' U']; exact this
/-- **A character that a program writes is written.**  A program has 7 in rax and a character in the low byte of rdi, and executes `int 128`, while `o` has been written and read.  When it runs again for the first time, it finds 0 in rax, and all the
    rest as it was, except in its window; and its character has been written, right behind `o`, whatever else has been written and read since then.  (The second part says that this is so for every way in which the machine can get there: the characters are known from the rounds.) -/
theorem whole_writes (C : CompiledKernel complete cfg sel inl ra en img pc tp) (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (hp : pc + 65536 ≤ 2 ^ 47) {l o b ofs m k s0 s s1 O l' o' b' ofs' m' k' s0' s' O'}
    (H : TWLog cfg tp u img X l o (.call b ofs m k s0 s) O) (low : s.ip < 2 ^ 47) (nr : s.g 0 = 7) (i : UStep u.int 0 s (.event (.int 128)) s1)
    (P : Passes cfg (Globalenvs.Genv.globalenv tp) u img (Not s.cr3) (.call b ofs m k s0 s1) (O.and (s1.mem 0)) l' o' (.call b' ofs' m' k' s0' s') O') (n : (l ++ l').length ≤ 2 ^ 64)
    (u' : s'.mode = .user) (c' : s'.cr3 = s.cr3) : (∃ w, o' = .out (s.g 5 % 256) :: w ∧ TWLog cfg tp u img X (l ++ l') (o ++ .out (s.g 5 % 256) :: w) (.call b' ofs' m' k' s0' s') O') ∧
    (∀ o2, TWLog cfg tp u img X (l ++ l') o2 (.call b' ofs' m' k' s0' s') O' → ∃ c, Trap.outs o2 = Trap.outs o ++ s.g 5 % 256 :: c) ∧
    s'.g 0 = 0 ∧ (∀ i, 1 ≤ i → i < 16 → s'.g i = s.g i) ∧ s'.ip = s.ip ∧ s'.fl = s.fl ∧
    ∃ q, Whose 0 s q ∧ ∀ va a, Outside (num s.h (0 + 131092 + q)) (num s.h (0 + 131108 + q)) va → ∀ M M', Uses O M → Uses O' M' →
      finds M' (s'.mem 0) (s'.cr3 / 4096) va a = finds M (s.mem 0) (s.cr3 / 4096) va a := by
  have n0 : l.length ≤ 2 ^ 64 := by rw [List.length_append] at n; omega
  have H0 : TWHist cfg tp u img X l (.call b ofs m k s0 s) O := ⟨o, H⟩
  obtain ⟨H', m0, _, Hs, P'⟩ := Passes.both C hi hp H0 (.user i nofun) P n
  obtain ⟨⟨w, e⟩, z, a, b1, c, q, lv, W⟩ := Trap.Entry.UserCode.user_writes Hs low nr i P' u' c'
  have H2 := P.log (H.go (.code (.user i nofun)))
  rw [List.append_nil, List.append_nil, e] at H2
  refine ⟨⟨w, e, H2⟩, fun o2 Ho => ⟨Trap.outs w, ?_⟩, z, a, b1, c, q, lv, fun va a o M M' U U' => ?_⟩
  · rw [(whole_console C hi hp (tlb_whole_log C hi hp Ho n) n).1, ← (whole_console C hi hp (tlb_whole_log C hi hp H2 n) n).1, outs_app]; rfl
  · have := W va a o
    unfold X86.uread at this
    unfold finds
    rw [tlb_whole_current C hi hp H0 n0 i.isUser U, tlb_whole_current C hi hp H' n u' U']; exact this
/-- **A program that asks for a character gets the next answer from outside.**  A program has 8 in rax and executes `int 128`, while `o` has been written and read.  When it runs again for the first time, it finds 0 in rax; the first thing that was written or read since then,
    right behind `o`, is an answer of `getc`, and this is what it finds in rdi, whatever other programs have read and written since then; and all the rest is as it was, except in its window. -/
theorem whole_reads (C : CompiledKernel complete cfg sel inl ra en img pc tp) (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (hp : pc + 65536 ≤ 2 ^ 47) {l o b ofs m k s0 s s1 O l' o' b' ofs' m' k' s0' s' O'}
    (H : TWLog cfg tp u img X l o (.call b ofs m k s0 s) O) (low : s.ip < 2 ^ 47) (nr : s.g 0 = 8) (i : UStep u.int 0 s (.event (.int 128)) s1)
    (P : Passes cfg (Globalenvs.Genv.globalenv tp) u img (Not s.cr3) (.call b ofs m k s0 s1) (O.and (s1.mem 0)) l' o' (.call b' ofs' m' k' s0' s') O') (n : (l ++ l').length ≤ 2 ^ 64)
    (u' : s'.mode = .user) (c' : s'.cr3 = s.cr3) : (∃ w, o' = .inp (s'.g 5) :: w ∧ TWLog cfg tp u img X (l ++ l') (o ++ .inp (s'.g 5) :: w) (.call b' ofs' m' k' s0' s') O') ∧
    s'.g 0 = 0 ∧ (∀ i, 1 ≤ i → i < 16 → i ≠ 5 → s'.g i = s.g i) ∧ s'.ip = s.ip ∧ s'.fl = s.fl ∧
    ∃ q, Whose 0 s q ∧ ∀ va a, Outside (num s.h (0 + 131092 + q)) (num s.h (0 + 131108 + q)) va → ∀ M M', Uses O M → Uses O' M' →
      finds M' (s'.mem 0) (s'.cr3 / 4096) va a = finds M (s.mem 0) (s.cr3 / 4096) va a := by
  have n0 : l.length ≤ 2 ^ 64 := by rw [List.length_append] at n; omega
  have H0 : TWHist cfg tp u img X l (.call b ofs m k s0 s) O := ⟨o, H⟩
  obtain ⟨H', m0, _, Hs, P'⟩ := Passes.both C hi hp H0 (.user i nofun) P n
  obtain ⟨⟨w, e⟩, z, a, b1, c, q, lv, W⟩ := Trap.Entry.UserCode.user_reads Hs low nr i P' u' c'
  have H2 := P.log (H.go (.code (.user i nofun)))
  rw [List.append_nil, List.append_nil, e] at H2
  refine ⟨⟨w, e, H2⟩, z, a, b1, c, q, lv, fun va a o M M' U U' => ?_⟩
  have := W va a o
  unfold X86.uread at this
  unfold finds
  rw [tlb_whole_current C hi hp H0 n0 i.isUser U, tlb_whole_current C hi hp H' n u' U']; exact this
/-- **A program that asks which of the processes that it has started are over**: it has 9 in rax and executes `int 128`.  When it runs again for the first time, it finds the answer in rax, 16 or less, and all the rest as it was, except in its window.  The answer is the
    one that `trap` has given in a state of the running system in which this program was running with these registers, so `learns`, `none_over`, `told_true` and `told_once` of `Trap.lean` say what it means. -/
theorem whole_asks (C : CompiledKernel complete cfg sel inl ra en img pc tp) (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (hp : pc + 65536 ≤ 2 ^ 47) {l o b ofs m k s0 s s1 O l' o' b' ofs' m' k' s0' s' O'}
    (H : TWLog cfg tp u img X l o (.call b ofs m k s0 s) O) (low : s.ip < 2 ^ 47) (nr : s.g 0 = 9) (i : UStep u.int 0 s (.event (.int 128)) s1)
    (P : Passes cfg (Globalenvs.Genv.globalenv tp) u img (Not s.cr3) (.call b ofs m k s0 s1) (O.and (s1.mem 0)) l' o' (.call b' ofs' m' k' s0' s') O') (n : (l ++ l').length ≤ 2 ^ 64)
    (u' : s'.mode = .user) (c' : s'.cr3 = s.cr3) : ∃ a a1 q, Trap.Entry.Shows s a ∧ Trap.Reached 0 X (Trap.image 0 img) a ∧ Trap.Running 0 a q ∧ Trap.Step 0 a (.trap 0) a1 ∧ s'.g 0 = Trap.reg 0 a1 q 0 ∧ s'.g 0 ≤ 16 ∧
    (∀ i, 1 ≤ i → i < 16 → s'.g i = s.g i) ∧ s'.ip = s.ip ∧ s'.fl = s.fl ∧ Whose 0 s q ∧ ∀ va a, Outside (num s.h (0 + 131092 + q)) (num s.h (0 + 131108 + q)) va → ∀ M M', Uses O M → Uses O' M' →
      finds M' (s'.mem 0) (s'.cr3 / 4096) va a = finds M (s.mem 0) (s.cr3 / 4096) va a := by
  have n0 : l.length ≤ 2 ^ 64 := by rw [List.length_append] at n; omega
  have H0 : TWHist cfg tp u img X l (.call b ofs m k s0 s) O := ⟨o, H⟩
  obtain ⟨H', m0, _, Hs, P'⟩ := Passes.both C hi hp H0 (.user i nofun) P n
  obtain ⟨a, a1, q, sh, R, r, st, z, le, a2, b1, c, lv, W⟩ := Trap.Entry.UserCode.user_asks Hs low nr i P' u' c'
  refine ⟨a, a1, q, sh, R, r, st, z, le, a2, b1, c, lv, fun va a o M M' U U' => ?_⟩
  have := W va a o
  unfold X86.uread at this
  unfold finds
  rw [tlb_whole_current C hi hp H0 n0 i.isUser U, tlb_whole_current C hi hp H' n u' U']; exact this
/-- **A program that asks to sleep**: it has 10 in rax and executes `int 128`.  When it runs again for the first time, it finds 0 or 1 in rax, and all the rest as it was, except in its window.  If it finds 0, something has happened that it may be waiting for: a message has used its
    window, or a process is over; either before this call and after its last one of this kind, or since then.  If it finds 1, all others slept, and the kernel rested until something had come in.  `wakes`, `no_lost_wakeup` and `turn` of `Trap.lean` say that it doesn't sleep longer than that. -/
theorem whole_sleeps (C : CompiledKernel complete cfg sel inl ra en img pc tp) (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (hp : pc + 65536 ≤ 2 ^ 47) {l o b ofs m k s0 s s1 O l' o' b' ofs' m' k' s0' s' O'}
    (H : TWLog cfg tp u img X l o (.call b ofs m k s0 s) O) (low : s.ip < 2 ^ 47) (nr : s.g 0 = 10) (i : UStep u.int 0 s (.event (.int 128)) s1)
    (P : Passes cfg (Globalenvs.Genv.globalenv tp) u img (Not s.cr3) (.call b ofs m k s0 s1) (O.and (s1.mem 0)) l' o' (.call b' ofs' m' k' s0' s') O') (n : (l ++ l').length ≤ 2 ^ 64)
    (u' : s'.mode = .user) (c' : s'.cr3 = s.cr3) : ∃ a a1 a' q, Trap.Entry.Shows s a ∧ Trap.Reached 0 X (Trap.image 0 img) a ∧ Trap.Running 0 a q ∧ Trap.Step 0 a (.trap 0) a1 ∧ Trap.Entry.Shows s' a' ∧ Trap.Away 0 q a1 a' ∧ s'.g 0 = Trap.reg 0 a1 q 0 ∧ s'.g 0 ≤ 1 ∧ (s'.g 0 = 1 → ∃ w, o' = .rest :: w) ∧
    (s'.g 0 = 0 → ∃ b c d, Trap.Reached 0 X (Trap.image 0 img) b ∧ Trap.Step 0 b c d ∧ Trap.Rings 0 q b c d ∧ (Trap.Busy 0 q d a ∨ Trap.Away 0 q a1 b ∧ Trap.Away 0 q d a')) ∧
    (∀ i, 1 ≤ i → i < 16 → s'.g i = s.g i) ∧ s'.ip = s.ip ∧ s'.fl = s.fl ∧ Whose 0 s q ∧ ∀ va a, Outside (num s.h (0 + 131092 + q)) (num s.h (0 + 131108 + q)) va → ∀ M M', Uses O M → Uses O' M' →
      finds M' (s'.mem 0) (s'.cr3 / 4096) va a = finds M (s.mem 0) (s.cr3 / 4096) va a := by
  have n0 : l.length ≤ 2 ^ 64 := by rw [List.length_append] at n; omega
  have H0 : TWHist cfg tp u img X l (.call b ofs m k s0 s) O := ⟨o, H⟩
  obtain ⟨H', m0, _, Hs, P'⟩ := Passes.both C hi hp H0 (.user i nofun) P n
  obtain ⟨a, a1, a', q, sh, R, r, st, sh', aw, z, le, rs, hap, a2, b1, c, lv, W⟩ := Trap.Entry.UserCode.user_sleeps Hs low nr i P' u' c'
  refine ⟨a, a1, a', q, sh, R, r, st, sh', aw, z, le, rs, hap, a2, b1, c, lv, fun va a o M M' U U' => ?_⟩
  have := W va a o
  unfold X86.uread at this
  unfold finds
  rw [tlb_whole_current C hi hp H0 n0 i.isUser U, tlb_whole_current C hi hp H' n u' U']; exact this
/-- **Programs don't change while they last.**  A program runs, and does something; any number of steps later one runs with the same page tables.  If the program hasn't ended in between, every instruction that the processor could fetch for it is still
    there, whatever entries from the past it uses. -/
theorem whole_same_program (C : CompiledKernel complete cfg sel inl ra en img pc tp) (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (hp : pc + 65536 ≤ 2 ^ 47) {l b ofs m k s0 s s1 O O1 l' o' b' ofs' m' k' s0' s' O'}
    (H : TWHist cfg tp u img X l (.call b ofs m k s0 s) O) (md : s.mode = .user) (g : UGo u 0 (.code s0 s) O [] (some (.code s0 s1, O1))) (lv : Lives u s.cr3 s s1)
    (P : Passes cfg (Globalenvs.Genv.globalenv tp) u img (Lives u s.cr3) (.call b ofs m k s0 s1) O1 l' o' (.call b' ofs' m' k' s0' s') O') (n : (l ++ l').length ≤ 2 ^ 64)
    (u' : s'.mode = .user) (c' : s'.cr3 = s.cr3) {va v M M'} (U : Uses O M) (U' : Uses O' M') (h : finds M (s.mem 0) (s.cr3 / 4096) va .exec = some v) : finds M' (s'.mem 0) (s'.cr3 / 4096) va .exec = some v := by
  have n0 : l.length ≤ 2 ^ 64 := by rw [List.length_append] at n; omega
  obtain ⟨H', m0, _, Hs, P'⟩ := Passes.both C hi hp H g P n
  have K := (H.both C hi hp n0).2
  have c := (Trap.Entry.Tlb.ustep_calm Hs K g).1
  have := Trap.Entry.UserCode.user_same_program (va := va) (v := v) Hs md (.cons (o1 := []) c (fun _ _ _ e e' _ => by cases e; cases e'; exact lv) P') u' c'
  unfold X86.uread at this
  unfold finds at h ⊢
  rw [tlb_whole_current C hi hp H n0 md U] at h
  rw [tlb_whole_current C hi hp H' n u' U']; exact this h

/-! ## Part 5. The program does come back -/
abbrev Ge (tp : X86.Asm.program) : AGe := Globalenvs.Genv.globalenv tp
variable {A : Cpu → Cpu → Prop}
theorem Passes.trans {ws O l o ws1 O1 l1 o1 ws' O'} (P : Passes cfg (Ge tp) u img A ws O l o ws1 O1) (Q : Passes cfg (Ge tp) u img A ws1 O1 l1 o1 ws' O') : Passes cfg (Ge tp) u img A ws O (l ++ l1) (o ++ o1) ws' O' := by
  induction P with
  | nil => exact Q
  | cons g a _ ih => rw [List.append_assoc, List.append_assoc]; exact .cons g a (ih Q)
theorem Passes.hist {ws O l' o' ws' O'} (P : Passes cfg (Ge tp) u img A ws O l' o' ws' O') : ∀ {l}, TWHist cfg tp u img X l ws O → TWHist cfg tp u img X (l ++ l') ws' O' := fun ⟨_, H⟩ => ⟨_, P.log H⟩
/-- compiled code between two calls of `user`; it may call `putc` and `getc`, and `o` is what is written and read -/
inductive Silent (cfg : Config.CompilerConfig) (ge : AGe) : AState → List Trap.Io → AState → Prop
  | nil {st} : Silent cfg ge st [] st
  | snoc {st st1 st' o t} : Silent cfg ge st o st1 → Quiet t → (∀ U, X86.Asm.step cfg (outer U) ge st1 t st') → Silent cfg ge st (o ++ ios t) st'
theorem Silent.passes {st o st'} (S : Silent cfg (Ge tp) st o st') (O : Past) : ∃ O', Passes cfg (Ge tp) u img A (.kern X st) O [] o (.kern X st') O' := by
  induction S with
  | nil => exact ⟨O, .nil⟩
  | @snoc _ _ _ t _ q g ih =>
    obtain ⟨O1, P⟩ := ih
    have k : Passes cfg (Ge tp) u img A (.kern X _) O1 ([] ++ []) (ios t ++ []) (.kern X _) _ := .cons (.kern q g) (fun _ _ _ _ _ _ _ e => by cases e) .nil
    simp only [List.append_nil] at k
    exact ⟨_, P.trans k⟩
theorem Silent.log {l o o1 st st'} (S : Silent cfg (Ge tp) st o1 st') (H : WLog cfg tp u img X l o (.kern X st)) : WLog cfg tp u img X l (o ++ o1) (.kern X st') := by
  induction S with
  | nil => rw [List.append_nil]; exact H
  | snoc _ q g ih => rw [← List.append_assoc]; exact (List.append_nil l) ▸ ih.go (.kern q g)
/-- **Compiled code always gets somewhere**: after finitely many steps it is about to call `user`, or it has come to its end -/
theorem kern_goes (C : CompiledKernel complete cfg sel inl ra en img pc tp) (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (hp : pc + 65536 ≤ 2 ^ 47) {l st} (H : WHist cfg tp u img X l (.kern X st)) (n : l.length ≤ 2 ^ 64) :
    ∃ st' o, Silent cfg (Ge tp) st o st' ∧ ((∃ b ofs c m w k, AtUser cfg (Ge tp) st' b ofs c m w k) ∨ ∃ r, X86.Asm.final_state st' r) := Classical.byContradiction fun no => by
  obtain ⟨o, H⟩ := H
  have nx : ∀ t, (∃ o1, Silent cfg (Ge tp) st o1 t) → ∃ t' e, Quiet e ∧ ∀ U, X86.Asm.step cfg (outer U) (Ge tp) t e t' := fun t ⟨o1, S⟩ => Classical.byContradiction fun ns =>
    whole_never_fails C hi hp ⟨_, S.log H⟩ n (.stuck (fun e t' q h => ns ⟨t', e, q, h⟩) (fun b ofs c m w k A => no ⟨t, _, S, .inl ⟨b, ofs, c, m, w, k, A⟩⟩) (fun r f => no ⟨t, _, S, .inr ⟨r, f⟩⟩))
  let f : Nat → { t // ∃ o1, Silent cfg (Ge tp) st o1 t } := fun i => Nat.rec ⟨st, _, .nil⟩ (fun _ t => ⟨Classical.choose (nx t.1 t.2), _, (Classical.choose_spec t.2).snoc (Classical.choose_spec (Classical.choose_spec (nx t.1 t.2))).1 (Classical.choose_spec (Classical.choose_spec (nx t.1 t.2))).2⟩) i
  exact whole_goes_on C hi hp ⟨_, H⟩ n ⟨fun i => (f i).1, fun i => Classical.choose (Classical.choose_spec (nx (f i).1 (f i).2)), rfl, fun i => Classical.choose_spec (Classical.choose_spec (nx (f i).1 (f i).2))⟩
/-- the code of `user` on its way, in the whole machine: it gets to where `Q` holds, with a program running or back in compiled code -/
theorem code_path (C : CompiledKernel complete cfg sel inl ra en img pc tp) (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (hp : pc + 65536 ≤ 2 ^ 47) {Q : Phase → Prop} {b ofs m k s0 l ph} (n : l.length ≤ 2 ^ 64) (Ld : Trap.Entry.UserCode.Lead u 0 Q ph) :
    ∀ {s O}, ph = .code s0 s → TWHist cfg tp u img X l (.call b ofs m k s0 s) O →
      (∃ s' O', Q (.code s0 s') ∧ Passes cfg (Ge tp) u img A (.call b ofs m k s0 s) O [] [] (.call b ofs m k s0 s') O') ∨
      ∃ s' m' O', Q (.back s0 s') ∧ Passes cfg (Ge tp) u img A (.call b ofs m k s0 s) O [⟨s0.h, s0.g 4, s'.h, s'.g 0⟩] [] (.kern s'.X (k (L (s'.g 0)) m')) O' := by
  induction Ld with
  | here q => intro s O e _; subst e; exact .inl ⟨s, O, q, .nil⟩
  | @step s0' s1 pc' md ex nf nxt ih =>
    intro s O e H
    injection e with e1 e2
    have e1 := e1.symm; have e2 := e2.symm
    subst e1 e2
    have W := (H.both C hi hp n).1
    obtain ⟨ph1, g⟩ := ex
    have g' := g
    generalize eo : some ph1 = q at g'
    cases g' with
    | one m1 c1 r1 =>
      obtain ⟨s2, _, rfl⟩ := Option.map_eq_some_iff.1 eo.symm
      have g2 : TWStep cfg (Ge tp) u img (.call b ofs m k s0 s) O [] [] (some (.call b ofs m k s0 s2, _)) := .code (.one m1 c1 g)
      have a : ∀ b' ofs' m' k' s0' s' s1', WState.call b ofs m k s0 s = .call b' ofs' m' k' s0' s' → WState.call b ofs m k s0 s2 = .call b' ofs' m' k' s0' s1' → s'.mode = .user → A s' s1' := fun _ _ _ _ _ _ _ e _ md' => by cases e; rw [md] at md'; cases md'
      rcases ih _ g rfl ((List.append_nil l) ▸ H.go g2) with ⟨s', O', q, P⟩ | ⟨s', m', O', q, P⟩
      · exact .inl ⟨s', O', q, .cons (c := []) g2 a P⟩
      · exact .inr ⟨s', m', O', q, .cons (c := []) g2 a P⟩
    | ret m1 c1 =>
      obtain ⟨s2, _, rfl⟩ := Option.map_eq_some_iff.1 eo.symm
      have kept : Kept u 0 s0 s2 := Classical.byContradiction fun c => whole_never_fails C hi hp W n (.broken g c)
      cases p : puts b (Integers.Ptrofs.unsigned ofs) (wd s2.h) 131479 m with
      | none => exact absurd (.closed g p) (whole_never_fails C hi hp W n)
      | some m' =>
        have q : Q (.back s0 s2) := by cases nxt _ g with | here q => exact q
        exact .inr ⟨s2, m', _, q, .cons (l := []) (o := []) (.ret (.ret m1 g) kept p) (fun _ _ _ _ _ _ _ _ e => by cases e) .nil⟩
    | user us => rw [us.isUser] at md; cases md
    | _ => cases eo
/-- **From an interrupt to the next program**, through the compiled kernel, if there is a program that can run, whatever is written or read on the way -/
theorem whole_event_path (C : CompiledKernel complete cfg sel inl ra en img pc tp) (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (hp : pc + 65536 ≤ 2 ^ 47) {l b ofs m k s0 s e s1 O O1 mt}
    (H : TWHist cfg tp u img X l (.call b ofs m k s0 s) O) (n : l.length + 1 ≤ 2 ^ 64) (F : Trap.Entry.Fine 0 X (Trap.image 0 img) s mt) (i : UStep u.int 0 s (.event e) s1) (e1 : O1 = O.and (s1.mem 0))
    (nz : ∀ o1 r1 m', Trap.Talks 0 mt.h e.why mt.r o1 r1 → Trap.Step 0 { mt with r := r1 } (.trap e.why) m' → m'.c ≠ 0) :
    ∃ R o1 r1 b' ofs' m' k' s0' s' O' mt', Passes cfg (Ge tp) u img A (.call b ofs m k s0 s1) O1 [R] o1 (.call b' ofs' m' k' s0' s') O' ∧ s'.mode = .user ∧ Trap.Entry.Fine 0 X (Trap.image 0 img) s' mt' ∧
      Trap.Talks 0 mt.h e.why mt.r o1 r1 ∧ Trap.Step 0 { mt with r := r1 } (.trap e.why) mt' := by
  subst e1
  obtain ⟨o, H⟩ := H
  have md := i.isUser
  have n0 : l.length ≤ 2 ^ 64 := by omega
  obtain ⟨_, _, Hs⟩ := (TWHist.both C hi hp ⟨_, H⟩ n0).1.code C hi hp n0
  have Cd : Called u s0 := by
    cases Hs.leads with
    | step m' => rw [md] at m'; cases m'
    | here Q => exact Q.1
  have H1 := H.go (.code (.user i nofun))
  rw [List.append_nil, List.append_nil] at H1
  rcases code_path (A := A) C hi hp n0 (Trap.Entry.UserCode.user_returns Hs i) rfl ⟨_, H1⟩ with ⟨_, _, ⟨_, e, _⟩, _⟩ | ⟨s2, m2, O2, ⟨_, e, g0, eh, eX, _⟩, P⟩
  · cases e
  cases e
  have eX : s2.X = X := eX.trans F.eX
  rw [eX] at P
  have H2 := P.log H1
  rw [List.append_nil] at H2
  have n2 : (l ++ [(⟨s0.h, s0.g 4, s2.h, s2.g 0⟩ : Round)]).length ≤ 2 ^ 64 := by rw [List.length_append]; exact n
  have W2 := (H2.both C hi hp n2).1
  obtain ⟨st3, o3, S3, h⟩ := kern_goes C hi hp ⟨_, W2⟩ n2
  obtain ⟨O3, P3⟩ := S3.passes (tp := tp) (u := u) (img := img) (X := X) (A := A) O2
  have W3 := S3.log W2
  obtain ⟨T, st0, i0, _, Sy, J⟩ := W3.inv C hi hp n2
  -- the last round in the history is this one, and what has been written or read since then is `o3`
  obtain ⟨m0, l', oa, ob, s0', s'', el, eo, Hb⟩ := J.resolve_left (by simp)
  obtain ⟨rfl, er⟩ := List.append_inj' el rfl
  injection er with er _
  injection er with er1 er2 er3 er4
  have lo : o.length = talkIn l := by
    obtain ⟨_, _, _, R, _⟩ := whole_talk C hi hp (tlb_whole_log C hi hp H n0) n0
    exact (rounds_said R).2
  obtain ⟨rfl, rfl⟩ := same_split eo lo (hist_len Hb)
  have eh2 : s''.h = Trap.storeRegs 0 mt.r mt.h := by rw [← er3, eh, F.shows.h, Trap.Entry.store_congr fun i hi => (F.shows.r md i hi).symm]
  have g2 : s''.g 0 = e.why := er4.symm.trans g0
  have hw : s''.g 0 < 2 ^ 64 := g2 ▸ Trap.Entry.why_lt e
  rw [er1, er2, er3, er4] at Sy
  rcases h with ⟨b', ofs', c, m3, w, k', At⟩ | ⟨r, f⟩
  · -- the next call, from the same place on the stack as before
    let s3 : Cpu := { s0 with X := X, h := shown img w, g := (fun r => if r = 4 then u64n c else s0.g r) }
    have g4 : s3.g 4 = u64n c := (if_pos rfl : (if 4 = 4 then u64n c else s0.g 4) = u64n c)
    have C3 : Called u s3 := ⟨Cd.mode, Cd.al, Cd.lo, Cd.hi, Cd.cr3⟩
    have g := call_next C hi hp i0 (by rw [← er1, ← er2, ← er3, ← er4]; exact n2) Sy Hb At C3 rfl rfl g4
    generalize eq : some (Phase.code s3 s3) = q at g
    cases g with
    | next _ Tk R e' z _ _ eh3 ec3 =>
      cases eq
      obtain ⟨r1, T1, mt', st, R', h1, h2⟩ := Trap.Entry.UserCode.trap_ready F md eh2 hw Tk R e'
      rw [g2] at T1 st
      have P4 : Passes cfg (Ge tp) u img A (.kern X st3) O3 [] [] (.call b' ofs' m3 k' s3 s3) (O3.any 0 X) := .cons (l := []) (o := []) (.call At C3 rfl rfl g4) (fun _ _ _ _ _ _ _ e => by cases e) .nil
      have H4 := P4.hist (P3.hist ⟨_, H2⟩)
      rw [List.append_nil, List.append_nil] at H4
      rcases code_path (A := A) C hi hp n2 (Trap.Entry.UserCode.call_fine T C3 rfl R' (eh3.trans h1.symm) (ec3.trans h2.symm) (h2 ▸ z)) rfl H4 with ⟨s', O', ⟨_, e, u', F'⟩, P5⟩ | ⟨_, _, _, ⟨_, e, _⟩, _⟩
      · cases e
        have Q := P.trans (l1 := []) (P3.trans (l1 := []) (P4.trans (l1 := []) P5))
        simp only [List.nil_append, List.append_nil] at Q
        exact ⟨_, _, r1, _, _, _, _, _, s', O', mt', Q, u', F', T1, st⟩
      · cases e
    | _ => cases eq
  · -- the end: then `trap` has found nobody who can run
    exfalso
    obtain ⟨_, U, m1, s4, _, D, _, S, z⟩ := log_exit C hi hp W3 n2 f
    rw [er1, er2, er3, er4] at D S
    obtain ⟨h, g⟩ := call_stop D Hb S z
    generalize eq : some (Phase.done h) = q at g
    cases g with
    | stop _ Tk R e' =>
      obtain ⟨r1, T1, mt', st, _, _, h2⟩ := Trap.Entry.UserCode.trap_ready F md eh2 hw Tk R (a := 0) e'
      rw [g2] at T1 st
      exact nz _ r1 mt' T1 st h2
    | _ => cases eq
/-- nothing is written or read after an interrupt by a device -/
theorem irq_quiet {h : Heap Val} {v : Nat} {r r1 : Nat → Nat} {o1} (T : Trap.Talks 0 h (Trap.Entry.Event.irq v).why r o1 r1) : o1 = [] ∧ r1 = r := by
  have a : Trap.asked (Trap.Entry.Event.irq v).why r = 256 := (if_neg fun h => Trap.Entry.irq_ne v h.1).trans (if_neg fun h => Trap.Entry.irq_ne v h.1)
  cases T with
  | quiet => exact ⟨rfl, rfl⟩
  | out h => rw [a] at h; omega
  | inp h => exact absurd h.1 (Trap.Entry.irq_ne v)
  | rest h => exact absurd h.1 (Trap.Entry.irq_ne v)
/-- **Every process that is awake gets there**, if the timer interrupts the others; with at most `n` calls of `user` more -/
theorem whole_turn_path (C : CompiledKernel complete cfg sel inl ra en img pc tp) (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (hp : pc + 65536 ≤ 2 ^ 47) {q c} : ∀ (n : Nat) {l b ofs m k s0 s O mt}, TWHist cfg tp u img X l (.call b ofs m k s0 s) O →
    l.length + n ≤ 2 ^ 64 → Trap.Entry.Fine 0 X (Trap.image 0 img) s mt → s.mode = .user → live 0 mt.h q → Trap.awake 0 mt q → cr3 0 mt.h q * 4096 = c → Trap.dist (num mt.h (0 + 131124)) q < n →
    ∃ l' b' ofs' m' k' s0' s' O', Passes cfg (Ge tp) u img (Not c) (.call b ofs m k s0 s) O l' [] (.call b' ofs' m' k' s0' s') O' ∧ l'.length ≤ n ∧ s'.mode = .user ∧ s'.cr3 = c
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, d => absurd d (Nat.not_lt_zero _)
  | n + 1, l, b, ofs, m, k, s0, s, O, mt, H, len, F, md, lv, ab, hc, d => by
    by_cases r : Trap.Running 0 mt q
    · exact ⟨[], b, ofs, m, k, s0, s, O, .nil, Nat.zero_le _, md, by rw [(F.runs md).1, r.2]; exact hc⟩
    have i : UStep u.int 0 s (.event (.irq 32)) (Trap.Entry.deliver u.int s (.irq 32) 0 0 0) := .event md ⟨by decide, by decide, by decide⟩
    have after : ∀ {m'}, Trap.Step 0 mt (.trap 1) m' → live 0 m'.h q ∧ Trap.awake 0 m' q ∧ cr3 0 m'.h q = cr3 0 mt.h q := fun st =>
      have a := (Trap.undisturbed F.reached lv (.cons st (.inl r) .nil)).1
      ⟨a, Trap.sleeps_itself F.reached lv ab st (fun h => r h.1) (fun h => r h.2.1), (Trap.trap_keeps F.reached lv (.inl r) st).2⟩
    obtain ⟨R, o1, r1, b2, ofs2, m2, k2, s2, s3, O3, mt3, P, u3, F3, T1, st⟩ := whole_event_path (A := Not c) C hi hp H (by omega) F i rfl fun _ _ m' T1 st z => by
      obtain ⟨_, rfl⟩ := irq_quiet (v := 32) T1
      have ⟨a, _⟩ := after st
      exact Trap.halts_idle (Trap.Entry.Reached.snoc F.reached st) z a (Trap.live_able (Trap.Entry.Reached.snoc F.reached st) a)
    obtain ⟨rfl, rfl⟩ := irq_quiet (v := 32) T1
    obtain ⟨a3, b3, c3⟩ := after st
    have g : TWStep cfg (Ge tp) u img (.call b ofs m k s0 s) O [] [] (some (.call b ofs m k s0 _, _)) := .code (.user i nofun)
    have H3 := P.hist ((List.append_nil l) ▸ H.go g)
    obtain ⟨l', b', ofs', m', k', s0', s', O', P', n', e⟩ := whole_turn_path C hi hp n H3 (by rw [List.length_append]; show l.length + 1 + n ≤ _; omega) F3 u3 a3 b3 (c := c) ((congrArg (· * 4096) c3).trans hc)
      (by have := Trap.Entry.UserCode.closer F.reached lv b3 r st; omega)
    refine ⟨[] ++ ([R] ++ l'), b', ofs', m', k', s0', s', O', .cons (c := []) (o := []) g (fun _ _ _ _ _ _ _ e _ _ => ?_) (P.trans P'), by show l'.length + 1 ≤ _; omega, e⟩
    cases e
    exact fun e => r ⟨lv, by have := (F.runs md).1; omega⟩
/-- **A program that a device interrupts can always run again**, through compiled code that is never stuck and always gets to the next call: so the hypotheses of `whole_unnoticed` can be met, whatever has happened before, and after at most 17 calls of
    `user`, the interrupted one included.  It is a path on which the timer interrupts the other programs. -/
theorem whole_comes_back (C : CompiledKernel complete cfg sel inl ra en img pc tp) (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (hp : pc + 65536 ≤ 2 ^ 47) {l b ofs m k s0 s v s1 O}
    (H : TWHist cfg tp u img X l (.call b ofs m k s0 s) O) (n : l.length + 17 ≤ 2 ^ 64) (low : s.ip < 2 ^ 47) (i : UStep u.int 0 s (.event (.irq v)) s1) :
    ∃ l' b' ofs' m' k' s0' s' O', Passes cfg (Ge tp) u img (Not s.cr3) (.call b ofs m k s0 s1) (O.and (s1.mem 0)) l' [] (.call b' ofs' m' k' s0' s') O' ∧ l'.length ≤ 17 ∧ s'.mode = .user ∧ s'.cr3 = s.cr3 := by
  have md := i.isUser
  have n0 : l.length ≤ 2 ^ 64 := by omega
  obtain ⟨_, _, Hs⟩ := (H.both C hi hp n0).1.code C hi hp n0
  obtain ⟨mt, F⟩ := Trap.Entry.Tlb.hist_fine Hs md
  obtain ⟨hc, q, r⟩ := F.runs md
  have l16 : mt.r 16 < 2 ^ 47 := by rw [F.shows.r md 16 (by decide)]; exact low
  have after : ∀ {m'}, Trap.Step 0 mt (.trap (Trap.Entry.Event.irq v).why) m' → live 0 m'.h q ∧ Trap.awake 0 m' q ∧ cr3 0 m'.h q = cr3 0 mt.h q := fun st =>
    have A : Trap.Away 0 q mt _ := .cons st (.inr ⟨Trap.Entry.beat_irq v, l16⟩) .nil
    have a := (Trap.undisturbed F.reached r.1 A).1
    ⟨a, Trap.sleeps_itself F.reached r.1 (Trap.runs_awake F.reached r) st (fun ⟨_, w, e, E⟩ => Trap.Entry.irq_goes_on v l16 ((show w = _ by injection e with e; exact e.symm) ▸ E)) (fun h => absurd h.1 (by intro h; injection h with h; exact Trap.Entry.irq_ne v h)), Trap.Entry.away_cr3 F.reached r.1 A⟩
  obtain ⟨R, o1, r1, b2, ofs2, m2, k2, s2, s3, O3, mt3, P, u3, F3, T1, st⟩ := whole_event_path (A := Not s.cr3) C hi hp H (by omega) F i rfl fun _ _ m' T1 st z => by
    obtain ⟨_, rfl⟩ := irq_quiet (v := v) T1
    have ⟨a, _⟩ := after st
    exact Trap.halts_idle (Trap.Entry.Reached.snoc F.reached st) z a (Trap.live_able (Trap.Entry.Reached.snoc F.reached st) a)
  obtain ⟨rfl, rfl⟩ := irq_quiet (v := v) T1
  obtain ⟨a3, b3, c3⟩ := after st
  have H3 := P.hist ((List.append_nil l) ▸ H.go (.code (.user i nofun)))
  obtain ⟨l', b', ofs', m', k', s0', s', O', P', n', e⟩ := whole_turn_path C hi hp 16 H3 (by rw [List.length_append]; show l.length + 1 + 16 ≤ _; omega) F3 u3 a3 b3 (c := s.cr3) (by rw [c3, hc, ← r.2]) (Nat.mod_lt _ (by decide))
  exact ⟨[R] ++ l', b', ofs', m', k', s0', s', O', P.trans P', by rw [List.length_append]; show 1 + l'.length ≤ _; omega, e⟩
/-- nothing is written or read after an error of a program -/
theorem exc_quiet {h : Heap Val} {r r1 : Nat → Nat} {o1} (T : Trap.Talks 0 h 2 r o1 r1) : o1 = [] ∧ r1 = r := by
  have a : Trap.asked 2 r = 256 := rfl
  cases T with
  | quiet => exact ⟨rfl, rfl⟩
  | out h => rw [a] at h; omega
  | inp h => cases h.1
  | rest h => cases h.1
/-- **... and so can one that has called the kernel**, for example to write a character, or to sleep, unless it has ended: there is a path on which it runs again, after at most 17 calls of `user`.  (If it sleeps, the path is one on which another program ends.)  So `whole_writes`, `whole_reads` and `whole_gives_back` speak about something. -/
theorem whole_calls_back (C : CompiledKernel complete cfg sel inl ra en img pc tp) (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (hp : pc + 65536 ≤ 2 ^ 47) {l b ofs m k s0 s e s1 O}
    (H : TWHist cfg tp u img X l (.call b ofs m k s0 s) O) (n : l.length + 17 ≤ 2 ^ 64) (ne : ¬ Trap.Ended e.why s.reg) (i : UStep u.int 0 s (.event e) s1) :
    ∃ l' o' b' ofs' m' k' s0' s' O', Passes cfg (Ge tp) u img (Not s.cr3) (.call b ofs m k s0 s1) (O.and (s1.mem 0)) l' o' (.call b' ofs' m' k' s0' s') O' ∧ l'.length ≤ 17 ∧ s'.mode = .user ∧ s'.cr3 = s.cr3 := by
  have md := i.isUser
  have n0 : l.length ≤ 2 ^ 64 := by omega
  obtain ⟨_, _, Hs⟩ := (H.both C hi hp n0).1.code C hi hp n0
  obtain ⟨mt, F⟩ := Trap.Entry.Tlb.hist_fine Hs md
  obtain ⟨hc, q, r⟩ := F.runs md
  have ne : ¬ Trap.Ended e.why mt.r := fun h => ne (by
    unfold Trap.Ended at h ⊢; rwa [F.shows.r md 16 (by decide), F.shows.r md 0 (by decide)] at h)
  have after : ∀ {o1 r1 m'}, Trap.Talks 0 mt.h e.why mt.r o1 r1 → Trap.Step 0 { mt with r := r1 } (.trap e.why) m' → live 0 m'.h q ∧ Trap.able 0 m' q ∧ cr3 0 m'.h q = cr3 0 mt.h q := fun T1 st =>
    have R1 := T1.reached (F.user.1 md) F.reached
    have ⟨a, c⟩ := Trap.trap_keeps R1 (q := q) r.1 (.inr fun h => ne (T1.ended.1 h)) st
    ⟨a, Trap.live_able (Trap.Entry.Reached.snoc R1 st) a, c⟩
  obtain ⟨R, o1, r1, b2, ofs2, m2, k2, s2, s3, O3, mt3, P, u3, F3, T1, st⟩ := whole_event_path (A := Not s.cr3) C hi hp H (by omega) F i rfl fun _ _ m' T1 st z =>
    have ⟨a, b, _⟩ := after T1 st
    Trap.halts_idle (Trap.Entry.Reached.snoc (T1.reached (F.user.1 md) F.reached) st) z a b
  obtain ⟨a3, _, c3⟩ := after T1 st
  have H3 := P.hist ((List.append_nil l) ▸ H.go (.code (.user i nofun)))
  by_cases b3 : Trap.awake 0 mt3 q
  · obtain ⟨l', b', ofs', m', k', s0', s', O', P', n', q'⟩ := whole_turn_path C hi hp 16 H3 (by rw [List.length_append]; show l.length + 1 + 16 ≤ _; omega) F3 u3 a3 b3 (c := s.cr3) (by rw [c3, hc, ← r.2]) (Nat.mod_lt _ (by decide))
    exact ⟨[R] ++ l', _, b', ofs', m', k', s0', s', O', P.trans P', by rw [List.length_append]; show 1 + l'.length ≤ _; omega, q'⟩
  -- it sleeps; the program that runs now does something wrong, and so wakes it
  obtain ⟨x, _, rx⟩ := Trap.watched F3.reached a3 b3
  have nr : ¬ Trap.Running 0 mt3 q := fun r => b3 (Trap.runs_awake F3.reached r)
  have i2 : UStep u.int 0 s3 (.event (.exc 13)) (Trap.Entry.deliver u.int s3 (.exc 13) 0 0 0) := .event u3 (by decide : 13 < 32)
  have after2 : ∀ {m'}, Trap.Step 0 mt3 (.trap 2) m' → live 0 m'.h q ∧ Trap.awake 0 m' q ∧ cr3 0 m'.h q = cr3 0 mt3.h q := fun st2 =>
    have ⟨a, c⟩ := Trap.trap_keeps F3.reached a3 (.inl nr) st2
    ⟨a, Trap.wakes F3.reached st2 (.inl ⟨x, rx, 2, rfl, .inl ⟨Nat.le_refl 2, by decide⟩⟩) a, c⟩
  obtain ⟨R2, o2, r2, b4, ofs4, m4, k4, s4, s5, O5, mt5, P2, u5, F5, T2, st2⟩ := whole_event_path (A := Not s.cr3) C hi hp H3 (by rw [List.length_append]; show l.length + 1 + 1 ≤ _; omega) F3 i2 rfl fun _ _ m' T2 st2 z => by
    obtain ⟨_, rfl⟩ := exc_quiet T2
    have ⟨a, _⟩ := after2 st2
    exact Trap.halts_idle (Trap.Entry.Reached.snoc F3.reached st2) z a (Trap.live_able (Trap.Entry.Reached.snoc F3.reached st2) a)
  obtain ⟨rfl, rfl⟩ := exc_quiet T2
  obtain ⟨a5, b5, c5⟩ := after2 st2
  have g : TWStep cfg (Ge tp) u img (.call b2 ofs2 m2 k2 s2 s3) O3 [] [] (some (.call b2 ofs2 m2 k2 s2 _, _)) := .code (.user i2 nofun)
  have H5 := P2.hist ((List.append_nil _) ▸ H3.go g)
  obtain ⟨l', b', ofs', m', k', s0', s', O', P', n', q'⟩ := whole_turn_path C hi hp 15 H5 (by rw [List.length_append, List.length_append]; show l.length + 1 + 1 + 15 ≤ _; omega) F5 u5 a5 b5 (c := s.cr3)
    (by rw [c5, c3, hc, ← r.2]) (by have := Trap.Entry.UserCode.closer F3.reached a3 b5 nr st2; have : Trap.dist (num mt3.h (0 + 131124)) q < 16 := Nat.mod_lt _ (by decide); omega)
  refine ⟨[R] ++ ([] ++ ([R2] ++ l')), _, b', ofs', m', k', s0', s', O', P.trans (.cons (c := []) g (fun _ _ _ _ _ _ _ e _ _ => ?_) (P2.trans P')), by show l'.length + 1 + 1 ≤ _; omega, q'⟩
  cases e
  exact fun e => nr ⟨a3, by have := (F3.runs u3).1; have := r.2; omega⟩
/-- **The first program does run**: from the initial state of the assembly program, for any state `s0` in which `user` can be called.  So the theorems about programs speak about something, if compilation succeeds. -/
theorem whole_starts (C : CompiledKernel complete cfg sel inl ra en img pc tp) (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (hp : pc + 65536 ≤ 2 ^ 47) {st} {O : Past} {s0} (T : KTab X) (i0 : X86.Asm.initial_state tp st) (base : ∀ M, O M → ∃ h, M = machine X 0 h)
    (Cd : Called u s0) : ∃ b ofs m k s1 s' O', TWHist cfg tp u img X [] (.call b ofs m k s1 s') O' ∧ s'.mode = .user := by
  have H : TWHist cfg tp u img X [] (.kern X st) O := .start T i0 base
  have n : ([] : List Round).length ≤ 2 ^ 64 := Nat.zero_le _
  have W : WLog cfg tp u img X [] [] (.kern X st) := .start T i0
  obtain ⟨st3, o3, S3, h⟩ := kern_goes C hi hp ⟨_, W⟩ n
  obtain ⟨O3, P3⟩ := S3.passes (tp := tp) (u := u) (img := img) (X := X) (A := fun _ _ => True) O
  have W3 := S3.log W
  rcases h with ⟨b, ofs, c, m, w, k, At⟩ | ⟨r, f⟩
  · let s3 : Cpu := { s0 with X := X, h := shown img w, g := (fun r => if r = 4 then u64n c else s0.g r) }
    have C3 : Called u s3 := ⟨Cd.mode, Cd.al, Cd.lo, Cd.hi, Cd.cr3⟩
    have H4 : TWHist cfg tp u img X [] (.call b ofs m k s3 s3) _ := (P3.hist H).go (.call At C3 rfl rfl (if_pos rfl : (if 4 = 4 then u64n c else s0.g 4) = u64n c))
    obtain ⟨_, st0, i1, _, Sy, _⟩ := W3.inv C hi hp n
    obtain ⟨_, m1, B⟩ := call_first C hi hp T i1 Sy At C3 rfl rfl (if_pos rfl : (if 4 = 4 then u64n c else s0.g 4) = u64n c)
    rcases code_path (A := fun _ _ => True) C hi hp n (Trap.Entry.UserCode.call_fine T C3 rfl B.ready.1 B.h B.c B.ready.2) rfl H4 with ⟨s', O', ⟨_, e, u', _⟩, P5⟩ | ⟨_, _, _, ⟨_, e, _⟩, _⟩
    · exact ⟨b, ofs, m, k, s3, s', O', P5.hist H4, by cases e; exact u'⟩
    · cases e
  · exfalso
    obtain ⟨_, U, m1, s4, _, _, B, S, z⟩ := log_exit C hi hp W3 n f
    cases S
    obtain ⟨_, q, r, _⟩ := Trap.boot_runs B hp
    exact absurd (r.2.symm.trans z) (Nat.succ_ne_zero _)
/-- **Why the start says something about the past**: if the processor could remember tables full of zeros, compiled code would be led astray at once.  So `astray` is a failure that this machine can have, and `tlb_whole_never_fails` excludes it -/
example {cfg ge u img X st} {O : Past} (h : O fun _ => 0) : TWStep cfg ge u img (.kern X st) O [] [] none := .astray fun F => by
  have := F (fun _ _ => 0) (fun _ => .inl h) 0 (by decide) .read
  exact absurd this (by decide +kernel)
end
#print axioms tlb_whole
#print axioms tlb_whole_log
#print axioms tlb_whole_never_fails
#print axioms tlb_whole_current
#print axioms whole_unnoticed
#print axioms whole_gives_back
#print axioms whole_writes
#print axioms whole_reads
#print axioms whole_asks
#print axioms whole_sleeps
#print axioms whole_same_program
#print axioms whole_comes_back
#print axioms whole_calls_back
#print axioms whole_starts
end MIR.Cl.KernelMain
