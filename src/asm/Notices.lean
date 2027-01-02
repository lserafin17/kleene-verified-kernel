-- SPDX-License-Identifier: LicenseRef-INRIA-CompCert
/-
  What a program notices, on the machine that executes the bytes in its memory, with a processor that remembers translations.

  `tlb_works` in TlbRuns.lean is about single states: whenever a program runs, memory and registers show a state of `Trap.lean`.  It doesn't say how the state at one moment and that at a later one belong together.
  `UserView.lean` says that, for the machine of `UserCode.lean`: what a program finds when it runs again.  Here the machine on bytes is followed from one moment to the other, through compiled code, `user`, `putc`, `getc` and `rest`, and other programs, and it is shown that its path is one of that machine, with the same number of calls and the same characters.

    Part 1  what is said about programs on the way     Part 4  paths of the machine that remembers
    Part 2  one step (`Follow.go`)                     Part 5  the theorems about programs (`Notices`)
    Part 3  from one moment to a later one

  Main theorem: `Begun.notices`, for compiled kernels.  For the running kernel in the finished file see `KernelNotices.lean`.
  This file depends on code under INRIA's non-commercial license (see ../README.md).
-/
import TlbRuns
import Turns
open Evaluate MIR.Cl MIR.Cl.KernelMain MIR.Calls.Paging MIR.Calls.Paging.Process
open CompCert4Lean CompCert4Lean.Common CompCert4Lean.Common.AST CompCert4Lean.Common.Events CompCert4Lean.Common.Memory CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Lib.Integers
open Machine Lower PlainCalls PlainWorld OutsideNums
open Trap.Entry (Cpu Event)
open Trap.Entry.UserCode (ULay Round Hist Called Kept CStep Phase AlongN Not Lives entry)
open Trap.Entry.Port (PLay Call onWire Uart)
open Trap.Entry.Tlb (Uses finds)
open OneCpu (Proc XCode Go Act)
open TlbBytes (TFull TStep TLeads Held Current now root)
set_option maxRecDepth 100000
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace KernelRuns
/-- the register for the first argument -/
abbrev rdi : Reg := 5

/-! ## Part 1. What is said about programs on the way -/
/-- no program runs whose page tables are at `c`.  (A condition on the step from `b` to `b'`, if a program runs in `b`) -/
def Elsewhere (c : Word) (b _ : Proc) : Prop := b.cr3 ≠ c
/-- **The program that runs in `b` ends with this step**: the processor enters the kernel, and that is because of an exception, or the program has got to the upper half, or it has asked for its end: `int 128` with 6 in rax -/
def Over (u : ULay) (b b' : Proc) : Prop := b'.prog = none ∧ (b'.ip = W (u.int.loc 9) ∨ b'.ip = W (u.int.loc 10) ∨ 2 ^ 47 ≤ b.ip.toNat ∨ b'.ip = W (u.int.loc 0) ∧ b.st.g rax = 6)
/-- the program whose page tables are at `c` doesn't end -/
def Lasts (u : ULay) (c : Word) (b b' : Proc) : Prop := b.cr3 = c → ¬ Over u b b'
/-- a condition on steps of this machine says at least what one says about the other -/
def Means (u : ULay) (P : Proc → Proc → Prop) (Co : Cpu → Cpu → Prop) : Prop := ∀ {b b' c c'}, OneCpu.Same u 0 b c → OneCpu.There u b c → c.mode = .user → OneCpu.There u b' c' → P b b' → Co c c'
theorem means_elsewhere {u : ULay} {c : Word} : Means u (Elsewhere c) (Not c.toNat) := fun S _ _ _ h e => h (BitVec.eq_of_toNat_eq (S.cr3.trans e))
theorem means_lasts {u : ULay} {c : Word} : Means u (Lasts u c) (Lives u c.toNat) := fun {b b' s s'} S T md T' h e ev cs ss err ok q E => by
  refine h (BitVec.eq_of_toNat_eq (S.cr3.trans e)) ?_
  subst q
  obtain ⟨p, i, _⟩ : b'.prog = none ∧ b'.ip = W (u.int.loc (Trap.Entry.idt ev.vec.1).1) ∧ _ := T'
  refine ⟨p, ?_⟩
  unfold OneCpu.There at T; rw [md] at T
  obtain ⟨_, _, _, tip⟩ := T
  rcases E with E | E | ⟨E, E'⟩
  · cases ev with
    | int n =>
      by_cases e : n = 128
      · subst e; exact absurd E (by decide)
      · have : (Event.int n).vec = (13, true) := by
          show (if (Trap.Entry.idt n).2 then (n, false) else (13, true)) = _
          rw [if_neg]; unfold Trap.Entry.idt; rw [if_neg e]; split
          · nofun
          · split
            · nofun
            · split <;> nofun
        rw [this] at i; exact .inr (.inl i)
    | exc v =>
      have ok : v < 32 := ok
      have i : b'.ip = W (u.int.loc (Trap.Entry.idt v).1) := i
      unfold Trap.Entry.idt at i
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)] at i
      split at i
      · exact .inr (.inl i)
      · exact .inl i
    | irq v => have := Trap.beat_iff.1 (Trap.Entry.beat_irq v); omega
  · exact .inr (.inr (.inl (by rw [tip]; exact E)))
  · refine .inr (.inr (.inr ⟨?_, BitVec.eq_of_toNat_eq ((S.regs rax).trans E')⟩))
    cases ev with
    | int n =>
      by_cases e : n = 128
      · subst e; exact i
      · exact absurd E (by show (if n = 128 then 0 else 2) ≠ 0; rw [if_neg e]; decide)
    | exc v => cases E
    | irq v => exact absurd E (Trap.Entry.irq_ne v)

/-! ## Part 2. One step -/
section
variable {img : Nat → Nat} {X : X86.PMem} {U : World} {cf : Config.CompilerConfig} {N : Nat} {p : X86.Asm.program} {u : ULay} {y : PLay} {code : XCode}
/-- the kernel goes on to the next call: `next_hist` in KernelOneCpu.lean, for a given history -/
theorem next_step {l : List Round} {oa ob : List Trap.Io} {m0 m1 w w' c s0 s1 s} (S : Story X img U m1 (events 0 (l ++ [⟨s0.h, s0.g 4, s.h, s.g 0⟩])) (oa ++ ob) (machOf X img w' c)) (ew : wordsOf 131479 w' = wordsOf 131479 w) (nz : u64n c ≠ 0)
    (D : Does U (l ++ [⟨s0.h, s0.g 4, s.h, s.g 0⟩])) (H : Hist u 0 X (Trap.image 0 img) pc m0 l oa (.back s0 s)) (Cd : Called u s1) (eX : s1.X = X) (eh : s1.h = shown img w) (ec : s1.g 4 = u64n c) : CStep u 0 (.back s0 s) ob (some (.code s1 s1)) := by
  have g := hist_good H
  rw [events_snoc] at S
  obtain ⟨w1, c1, q1, a1, t1, oc, od, r1, e1, S0, L1, le, Tk, tr, eo⟩ := Story.last1 (e := callEvent _ _) S
  obtain ⟨rfl, rfl⟩ := same_split eo (hist_len H) (story_said S0 (n := 0) D.front.said (fun R h => g R (List.mem_append.2 (.inl h))) rfl).2
  obtain ⟨kept, eX', r2, T2, _, _, _, R, e, h1⟩ := last_round D H e1 L1 le Tk tr
  have eh' := eh.trans ((mach_congr (X := X) c ew).1.symm.trans h1)
  exact .next kept T2 R e nz Cd (eX.trans eX'.symm) eh' ec
variable {top : Nat} {rd wr : Word → Bool} {sb : Values.block} {sym ent : AST.ident → Word} {C : Values.block → ptrofs → Word} {cc : Machine.Code} {gate : Word → Option AST.external_function} {m0 : mem} {adr0 : Values.block → Word} {b0 : Proc}
  {n : Nat} {t : List event} {b : Proc} {m1 : Trap.Mach}
/-- what `UserCode.lean` has for the state `b` when compiled code calls `user` -/
abbrev calling (X : X86.PMem) (img : Nat → Nat) (u : ULay) (b : Proc) : Cpu := OneCpu.shown b X (heap img u b) (.kern entry)
/-- **`user` is called**, after a given history -/
theorem Kern.enters [End] (Ck : Checks cf N img p) (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (A : BootedAt X u y code p N top rd wr sb sym ent C cc gate m0 adr0 b0) {l oa ob s0 s} (K : Kern X img u N top rd wr sb C cc gate b0 n (l ++ [⟨s0.h, s0.g 4, s.h, s.g 0⟩]) (oa ++ ob) t b)
    (big : n ≤ 2 ^ 64) (h : gate b.ip = some userF) (H : Hist u 0 X (Trap.image 0 img) pc m1 l oa (.back s0 s)) :
    CStep u 0 (.back s0 s) ob (some (.code (calling X img u b) (calling X img u b))) ∧ OneCpu.Inside u 0 X (Trap.image 0 img) pc m1 (l ++ [⟨s0.h, s0.g 4, s.h, s.g 0⟩]) (oa ++ ob) (calling X img u b) b.st.mem b (calling X img u b) := by
  obtain ⟨U, law, D, g, S⟩ := K.world Ck hi A big
  obtain ⟨t1, s', q, Ha⟩ := gate_called A h S
  obtain ⟨r1, r2, r3⟩ := Ha.room A need_user
  have Cd : Called u (calling X img u b) := ⟨rfl, r3, by show u.lo + 88 ≤ (b.st.g 7).toNat; have r1 : u.lo + 96 ≤ (b.st.g 7).toNat + 8 := r1; omega, r2, K.calm.cr3⟩
  rcases q.which with ⟨_, k, rfl, _, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩
  · rw [Ha.rdi rfl] at q
    have g' := CRun.imp (fun _ _ _ _ x => x.1) (g.snoc (.world h ⟨q, Ha⟩))
    obtain ⟨⟨beh, b1, q1⟩, _⟩ := Ck.on_cpu A.ready A.own law hi g'
    obtain ⟨m2, B, Sf⟩ := sofar_of Ck law hi b1 q1
    obtain ⟨w', Td, ew, nz⟩ := Sofar.call (t := t) Sf
    have St := Td.story
    rw [K.calls_, K.ios_] at St
    have c := next_step (u := u) St ew nz D H Cd rfl rfl (u64n_w64 _).symm
    exact ⟨c, .start (H.go c) (Kern.same K.tables _) rfl K.calm.prog ((A.gates _ _ h).1 rfl) rfl K.idt⟩
  · injection e with _ e; exact absurd e (user_put ▸ id)
  · injection e with _ e; exact absurd e (user_get ▸ id)
  · injection e with _ e; exact absurd e (user_rest ▸ id)

/-- **The kernel comes to its end**, after a given history -/
theorem Kern.stops [End] (Ck : Checks cf N img p) (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (A : BootedAt X u y code p N top rd wr sb sym ent C cc gate m0 adr0 b0) {l oa ob s0 s} (K : Kern X img u N top rd wr sb C cc gate b0 n (l ++ [⟨s0.h, s0.g 4, s.h, s.g 0⟩]) (oa ++ ob) t b)
    (big : n ≤ 2 ^ 64) (z : b.ip = stop) (H : Hist u 0 X (Trap.image 0 img) pc m1 l oa (.back s0 s)) : ∃ h, CStep u 0 (.back s0 s) ob (some (.done h)) := by
  obtain ⟨U, law, D, g, _⟩ := K.world Ck hi A big
  obtain ⟨_, k⟩ := Ck.on_cpu A.ready A.own law hi (CRun.imp (fun _ _ _ _ x => x.1) g)
  obtain ⟨b1, _⟩ := k z
  obtain ⟨_, _, _, _, G⟩ := Ck.compiled
  obtain ⟨m2, B, ⟨t2, s2, e, S, c⟩ | ⟨_, e, _⟩⟩ := kernel_asm G law hi (by decide) b1
  · injection e with e1 _
    subst e1
    have St := S.story
    rw [K.calls_, K.ios_] at St
    exact call_stop D H St c
  · cases e

/-- **Where the machine is, and how it got there** from an earlier moment, at which it was in the phase `ph0` of the other machine with the start `m1`, and `o1` had been written and read: by the path in the last argument, on which a program has got the processor `k` times.  Cases as in `Stage` in KernelOneCpu.lean.  `n`: how often `user` has been entered.  `Z`: what is true if the kernel has rested on the way -/
inductive Follow (X : X86.PMem) (img : Nat → Nat) (u : ULay) (y : PLay) (N top : Nat) (rd wr : Word → Bool) (sb : Values.block) (C : Values.block → ptrofs → Word) (cc : Machine.Code) (gate : Word → Option AST.external_function) (b0 : Proc) (m1 : Trap.Mach) (Co : Cpu → Cpu → Prop) (ph0 : Phase) (o1 : List Trap.Io) (n k : Nat) (Z : Prop) (b : Proc) : Prop
  | kern {l ob w t s0 s} : Kern X img u N top rd wr sb C cc gate b0 n (l ++ [⟨s0.h, s0.g 4, s.h, s.g 0⟩]) (o1 ++ w ++ ob) t b → Hist u 0 X (Trap.image 0 img) pc m1 l (o1 ++ w) (.back s0 s) → AlongN u 0 Co ph0 k w (.back s0 s) → (Trap.Io.rest ∈ w ++ ob → Z) → Follow X img u y N top rd wr sb C cc gate b0 m1 Co ph0 o1 n k Z b
  | user {l w t b1 n1 s0 c} : Kern X img u N top rd wr sb C cc gate b0 n1 l (o1 ++ w) t b1 → n1 + 1 ≤ n → gate b1.ip = some userF → OneCpu.Same u 0 b1 s0 → OneCpu.Inside u 0 X (Trap.image 0 img) pc m1 l (o1 ++ w) s0 b1.st.mem b c → b.port.wire = b1.port.wire →
      AlongN u 0 Co ph0 k w (.code s0 c) → (Trap.Io.rest ∈ w → Z) → Follow X img u y N top rd wr sb C cc gate b0 m1 Co ph0 o1 n k Z b
  | io {l ob w t b1 md c s0 s} {j : Call} : Kern X img u N top rd wr sb C cc gate b0 n (l ++ [⟨s0.h, s0.g 4, s.h, s.g 0⟩]) (o1 ++ w ++ ob) t b1 → (gate b1.ip = some putF ∧ (∃ c, j = .put c) ∨ gate b1.ip = some getF ∧ j = .get ∨ gate b1.ip = some restF ∧ j = .rest) → Trap.Entry.Port.Roomy u (b1.st.g 7).toNat →
      OneCpu.Doing y u 0 (OneCpu.shown b1 X (heap img u b1) md) b1.port.wire j b1.st.mem b c → Hist u 0 X (Trap.image 0 img) pc m1 l (o1 ++ w) (.back s0 s) → AlongN u 0 Co ph0 k w (.back s0 s) → (Trap.Io.rest ∈ w ++ ob → Z) → Follow X img u y N top rd wr sb C cc gate b0 m1 Co ph0 o1 n k Z b
/-- whether a program runs, in both models -/
theorem runs_iff {b : Proc} {c : Cpu} (T : OneCpu.There u b c) : b.prog.isSome ↔ c.mode = .user := by
  unfold OneCpu.There at T
  split at T <;> rename_i md
  · rw [T.1, md]; exact ⟨nofun, nofun⟩
  · obtain ⟨f, e, _⟩ := T; rw [e, md]; exact ⟨fun _ => rfl, fun _ => rfl⟩
  · cases T
/-- a program gets the processor in the step from `b` to `b'` -/
def begins (b b' : Proc) : Nat := if b.prog = none ∧ b'.prog.isSome then 1 else 0
theorem begins_iff {b b' : Proc} {c c' s0} (T : OneCpu.There u b c) (T' : OneCpu.There u b' c') : Trap.Entry.UserCode.starts (.code s0 c) (.code s0 c') = begins b b' := by
  have a := runs_iff T; have a' := runs_iff T'
  have k : (c.mode ≠ .user ∧ c'.mode = .user) ↔ (b.prog = none ∧ b'.prog.isSome) := by
    refine and_congr ⟨fun h => ?_, fun h e => ?_⟩ a'.symm
    · cases e : b.prog with
      | none => rfl
      | some _ => exact absurd (a.1 (by rw [e]; rfl)) h
    · have := a.2 e; rw [h] at this; cases this
  unfold Trap.Entry.UserCode.starts begins
  dsimp only
  by_cases h : c.mode ≠ .user ∧ c'.mode = .user
  · rw [if_pos h, if_pos (k.1 h)]
  · rw [if_neg h, if_neg (mt k.2 h)]
theorem begins_none {b b' : Proc} (h : b'.prog = none) : begins b b' = 0 := if_neg fun x => by have := x.2; rw [h] at this; cases this
/-- the number of calls may be larger -/
theorem Follow.more {Co : Cpu → Cpu → Prop} {ph0 : Phase} {o1 : List Trap.Io} {k n' : Nat} {Z : Prop} (F : Follow X img u y N top rd wr sb C cc gate b0 m1 Co ph0 o1 n k Z b) (h : n ≤ n') : Follow X img u y N top rd wr sb C cc gate b0 m1 Co ph0 o1 n' k Z b := by
  cases F with
  | kern K a b z => exact .kern (K.more h) a b z
  | user K a b c d e f z => exact .user K (Nat.le_trans a h) b c d e f z
  | io K a b c d e z => exact .io (K.more h) a b c d e z
theorem Follow.mono {Co : Cpu → Cpu → Prop} {ph0 : Phase} {o1 : List Trap.Io} {k : Nat} {Z Z' : Prop} (F : Follow X img u y N top rd wr sb C cc gate b0 m1 Co ph0 o1 n k Z b) (i : Z → Z') : Follow X img u y N top rd wr sb C cc gate b0 m1 Co ph0 o1 n k Z' b := by
  cases F with
  | kern K a b z => exact .kern K a b (i ∘ z)
  | user K a b c d e f z => exact .user K a b c d e f (i ∘ z)
  | io K a b c d e z => exact .io K a b c d e (i ∘ z)
section
variable [End] (Ck : Checks cf N img p) (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (A : BootedAt X u y code p N top rd wr sb sym ent C cc gate m0 adr0 b0) {P : Proc → Proc → Prop} {Co : Cpu → Cpu → Prop} (M : Means u P Co) {ph0 : Phase} {o1 : List Trap.Io} {k : Nat} {Z Z' : Prop}
include Ck hi A
include M in
/-- a step of `user`, or of a program -/
theorem follow_user {l w b1 n1 s0 c} (K : Kern X img u N top rd wr sb C cc gate b0 n1 l (o1 ++ w) t b1) (a : n1 + 1 ≤ n) (big : n ≤ 2 ^ 64) (h : gate b1.ip = some userF) (S : OneCpu.Same u 0 b1 s0) (I : OneCpu.Inside u 0 X (Trap.image 0 img) pc m1 l (o1 ++ w) s0 b1.st.mem b c) (we : b.port.wire = b1.port.wire)
    (Al : AlongN u 0 Co ph0 k w (.code s0 c)) (z : Trap.Io.rest ∈ w → Z) {b'} (g : Go u code b (some b')) (co : b.prog.isSome → P b b') : Follow X img u y N top rd wr sb C cc gate b0 m1 Co ph0 o1 n (k + begins b b') Z b' := by
  have w' := (inside_wire A.user_ I g).trans we
  rcases I.go A.user_ g with ⟨c', g1, I'⟩ | ⟨c', g1, B⟩
  · have Al' := Al.snoc g1 fun s0' s s1 e e' md => by
      cases e; cases e'
      exact M I.same I.there md I'.there (co ((runs_iff I.there).2 md))
    rw [List.append_nil, begins_iff I.there I'.there] at Al'
    exact .user K a h S I' w' Al' z
  · have Al' := Al.snoc g1 fun _ _ _ _ e _ => by cases e
    rw [List.append_nil] at Al'
    rw [begins_none B.prog]
    exact .kern (ob := []) (by rw [List.append_nil]; exact (K.returned Ck hi A (by omega) h B S w').more a) B.hist Al' (by rw [List.append_nil]; exact z)
/-- a step of `putc` or `getc` -/
theorem follow_io {l ob w b1 md c s0 s} {j : Call} (K : Kern X img u N top rd wr sb C cc gate b0 n (l ++ [⟨s0.h, s0.g 4, s.h, s.g 0⟩]) (o1 ++ w ++ ob) t b1) (big : n ≤ 2 ^ 64) (h : gate b1.ip = some putF ∧ (∃ c, j = .put c) ∨ gate b1.ip = some getF ∧ j = .get ∨ gate b1.ip = some restF ∧ j = .rest) (on_ : Trap.Entry.Port.Roomy u (b1.st.g 7).toNat)
    (D : OneCpu.Doing y u 0 (OneCpu.shown b1 X (heap img u b1) md) b1.port.wire j b1.st.mem b c) (H : Hist u 0 X (Trap.image 0 img) pc m1 l (o1 ++ w) (.back s0 s)) (Al : AlongN u 0 Co ph0 k w (.back s0 s)) (z : Trap.Io.rest ∈ w ++ ob → Z) (im : Z → Z') {b'} (hz : b'.prog = none → b'.port.got.isSome = true → Z') (g : Go u code b (some b')) :
    Follow X img u y N top rd wr sb C cc gate b0 m1 Co ph0 o1 n (k + begins b b') Z' b' := by
  obtain ⟨_, _, h'⟩ := D.go A.io A.tab K.calm.cr3 on_ g
  rcases h' with ⟨c', _, D'⟩ | ⟨c', _, D'⟩
  · rw [begins_none D'.prog]; exact .io K h on_ D' H Al (im ∘ z)
  · obtain ⟨_, x, ix, K'⟩ := K.answered Ck hi A big on_ D' h
    rw [List.append_assoc] at K'
    rw [begins_none K'.calm.prog]
    refine .kern K' H Al fun m => ?_
    rw [← List.append_assoc] at m
    rcases List.mem_append.1 m with m | m
    · exact im (z m)
    · -- the kernel has rested just now, and something has come in
      exact hz K'.calm.prog (D'.done.woke (ix.1 (List.mem_singleton.1 m).symm))
include M in
open Classical in
/-- **One step of the machine** -/
theorem Follow.go (F : Follow X img u y N top rd wr sb C cc gate b0 m1 Co ph0 o1 n k Z b) (big : n + (if b.prog = none ∧ b.ip = W (u.int.loc entry) then 1 else 0) ≤ 2 ^ 64) {b'} (g : Go u code b (some b')) (co : b.prog.isSome → P b b') (im : Z → Z') (hz : b'.prog = none → b'.port.got.isSome = true → Z') :
    Follow X img u y N top rd wr sb C cc gate b0 m1 Co ph0 o1 (n + if b.prog = none ∧ b.ip = W (u.int.loc entry) then 1 else 0) (k + begins b b') Z' b' := by
  have big' : n ≤ 2 ^ 64 := by omega
  cases F with
  | @kern l ob w t s0 s K H Al z =>
    rcases K.next Ck hi A big' with (e | h | h | h | h) | h
    · exact absurd g (ended_stops A.stop ⟨K.calm.prog, e⟩)
    · obtain ⟨c, I⟩ := K.enters Ck hi A big' h H
      have q : b.prog = none ∧ b.ip = W (u.int.loc entry) := ⟨K.calm.prog, (A.gates _ _ h).1 rfl⟩
      rw [if_pos q] at big ⊢
      have Al' := Al.snoc c fun _ _ _ e => by cases e
      rw [List.append_assoc] at K I
      exact (follow_user Ck hi A M K (Nat.le_refl _) big h (Kern.same K.tables _) I rfl Al' z g co).mono im
    · obtain ⟨D, on_⟩ := K.enter_io Ck hi A big' (k := .put 0) (.inl ⟨h, rfl⟩)
      exact (follow_io Ck hi A K big' (.inl ⟨h, _, rfl⟩) on_ D H Al z im hz g).more (Nat.le_add_right _ _)
    · obtain ⟨D, on_⟩ := K.enter_io Ck hi A big' (k := .get) (.inr (.inl ⟨h, rfl⟩))
      exact (follow_io Ck hi A K big' (.inr (.inl ⟨h, rfl⟩)) on_ D H Al z im hz g).more (Nat.le_add_right _ _)
    · obtain ⟨D, on_⟩ := K.enter_io Ck hi A big' (k := .rest) (.inr (.inr ⟨h, rfl⟩))
      exact (follow_io Ck hi A K big' (.inr (.inr ⟨h, rfl⟩)) on_ D H Al z im hz g).more (Nat.le_add_right _ _)
    · have K' := ((K.ran A h).2.2 b' g).1
      rw [begins_none K'.calm.prog]
      exact (Follow.kern K' H Al (im ∘ z)).more (Nat.le_add_right _ _)
  | user K a h S I w Al z => exact ((follow_user Ck hi A M K a big' h S I w Al z g co).mono im).more (Nat.le_add_right _ _)
  | io K h on_ D H Al z => exact (follow_io Ck hi A K big' h on_ D H Al z im hz g).more (Nat.le_add_right _ _)

/-! ## Part 3. From one moment to a later one -/
open Classical in
/-- **A path of the machine from `b1` on**, in which each step while a program runs is as `P` says; how often `user` has been entered; and how often a program has got the processor -/
inductive Paths (u : ULay) (code : XCode) (P : Proc → Proc → Prop) (b1 : Proc) : Nat → Nat → Proc → Prop
  | nil : Paths u code P b1 0 0 b1
  | snoc {n k y z} : Paths u code P b1 n k y → Go u code y (some z) → (y.prog.isSome → P y z) → Paths u code P b1 (n + if y.prog = none ∧ y.ip = W (u.int.loc entry) then 1 else 0) (k + begins y z) z
include M in
theorem Follow.paths {n' k' b'} (F : Follow X img u y N top rd wr sb C cc gate b0 m1 Co ph0 o1 n k True b) (Q : Paths u code P b n' k' b') (big : n + n' ≤ 2 ^ 64) : Follow X img u y N top rd wr sb C cc gate b0 m1 Co ph0 o1 (n + n') (k + k') True b' := by
  induction Q with
  | nil => exact F
  | snoc _ g co ih => rw [← Nat.add_assoc, ← Nat.add_assoc]; exact (ih (by omega)).go Ck hi A M (by omega) g co id fun _ _ => trivial
end
/-- **What the state `c` of the other model has in common with `b`**, while a program runs: its registers, address and flags, the words of the kernel's structure and CR3; and what the program finds at each address -/
structure Mirror (X : X86.PMem) (u : ULay) (b : Proc) (f : Word) (c : Cpu) : Prop where
  user : c.mode = .user
  X : c.X = X
  same : OneCpu.Same u 0 b c
  ip : b.ip.toNat = c.ip
  fl : f.toNat = c.fl
  walks : ∀ va a, X86.user (OneCpu.tabs b.st.mem) (b.cr3.toNat / 4096) va a = X86.user (machine c.X 0 c.h) (c.cr3 / 4096) va a
  reads : ∀ va a, X86.uread (OneCpu.tabs b.st.mem) (b.cr3.toNat / 4096) va a = X86.uread (machine c.X 0 c.h) (c.cr3 / 4096) va a
theorem Inside.mirror {l o s0 mem1 c f} (I : OneCpu.Inside u 0 X (Trap.image 0 img) pc m1 l o s0 mem1 b c) (h : b.prog = some f) : Mirror X u b f c := by
  have md := (runs_iff I.there).1 (by rw [h]; rfl)
  have Th := I.there
  unfold OneCpu.There at Th; rw [md] at Th
  obtain ⟨f', e, tf, ti⟩ := Th
  cases h.symm.trans e
  obtain ⟨_, m, F, _⟩ := OneCpu.user_known I.hist md
  refine ⟨md, I.X, I.same, ti, tf, OneCpu.user_same I.same F md, fun va a => ?_⟩
  unfold X86.uread
  rw [OneCpu.user_same I.same F md va a]
  cases e : X86.user (machine c.X 0 c.h) (c.cr3 / 4096) va a with
  | none => rfl
  | some pa =>
    have := OneCpu.user_in F md e
    exact congrArg some (I.same.tabs_in (k := pa / 8) (by omega))
section
variable [End] (Ck : Checks cf N img p) (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (A : BootedAt X u y code p N top rd wr sb sym ent C cc gate m0 adr0 b0) {P : Proc → Proc → Prop} {Co : Cpu → Cpu → Prop} (M : Means u P Co)
include Ck hi A
/-- while a program runs, the machine is in a call of `user` -/
theorem running_inside (R : Runs u code b0 n b) (big : n ≤ 2 ^ 64) (h : b.prog.isSome) : ∃ m1 l o t b1 n1 s0 c, Kern X img u N top rd wr sb C cc gate b0 n1 l o t b1 ∧ n1 + 1 ≤ n ∧ gate b1.ip = some userF ∧ OneCpu.Same u 0 b1 s0 ∧ OneCpu.Inside u 0 X (Trap.image 0 img) pc m1 l o s0 b1.st.mem b c ∧ b.port.wire = b1.port.wire := by
  cases R.inv Ck hi A big with
  | kern K => rw [K.calm.prog] at h; cases h
  | io _ _ _ D => rw [D.prog] at h; cases h
  | user K a g S I w => exact ⟨_, _, _, _, _, _, _, _, K, a, g, S, I, w⟩
omit [End] in
/-- an interrupt of the program that runs in `b`; the port may have done something before -/
def Enters (u : ULay) (b : Proc) (e : Event) (b1 : Proc) : Prop := ∃ f d cs ss err, b.prog = some f ∧ Trap.Entry.Port.Own b.port d ∧ e.ok ∧ b1 = OneCpu.Proc.deliver u { b with port := d } f e cs ss err
/-- **A program runs and is interrupted**: then that is a step of the machine of `UserCode.lean`, and `user` is on its way in -/
theorem start_inside {e b1 f} (R : Runs u code b0 n b) (h : b.prog = some f) (E : Enters u b e b1) (big : n ≤ 2 ^ 64) :
    ∃ m1 l o t b2 n1 s0 c c1, Hist u 0 X (Trap.image 0 img) pc m1 l o (.code s0 c) ∧ Trap.Entry.UStep u.int 0 c (.event e) c1 ∧ Mirror X u b f c ∧ b.port.wire = b0.port.wire ++ o.filterMap onWire ∧
      Kern X img u N top rd wr sb C cc gate b0 n1 l o t b2 ∧ n1 + 1 ≤ n ∧ gate b2.ip = some userF ∧ OneCpu.Same u 0 b2 s0 ∧ OneCpu.Inside u 0 X (Trap.image 0 img) pc m1 l o s0 b2.st.mem b1 c1 ∧ b1.port.wire = b2.port.wire := by
  obtain ⟨m1, l, o, t, b2, n1, s0, c, K, a, g, S, I, we⟩ := running_inside Ck hi A R big (by rw [h]; rfl)
  have Mi := Inside.mirror I h
  obtain ⟨f1, d, cs, ss, err, e1, ow, ok, rfl⟩ := E
  cases h.symm.trans e1
  obtain ⟨Sv, m, F, em⟩ := OneCpu.user_known I.hist Mi.user
  have Ps : c.cr3 = s0.g 4 * 4096 := by have Ps := I.pos; rw [Mi.user] at Ps; exact Ps
  have Id := I.port d
  obtain ⟨S', T', St', q, md', wh⟩ := OneCpu.deliver_ok Id.same (OneCpu.call_known I.hist).1 Sv Ps Mi.fl Mi.ip ok cs ss err
  have g1 : Trap.Entry.UStep u.int 0 c (.event e) (Trap.Entry.deliver u.int c e cs.toNat ss.toNat err.toNat) := .event (cs := cs.toNat) (ss := ss.toNat) (err := err.toNat) Mi.user ok
  have I' : OneCpu.Inside u 0 X (Trap.image 0 img) pc m1 l o s0 b2.st.mem (OneCpu.Proc.deliver u { b with port := d } f e cs ss err) (Trap.Entry.deliver u.int c e cs.toNat ss.toNat err.toNat) :=
    ⟨OneCpu.Hist.step (c' := _) I.hist (.user g1) (.inl rfl), S', T', I.X, I.root, by rw [md']; exact wh, I.stay.trans St', I.idt⟩
  exact ⟨m1, l, o, t, b2, n1, s0, c, _, I.hist, g1, Mi, we.trans K.wire, K, a, g, S, I', ow.wire.trans we⟩
/-- ... and what follows can be followed there -/
theorem start_event {e b1 f} (R : Runs u code b0 n b) (h : b.prog = some f) (E : Enters u b e b1) (big : n ≤ 2 ^ 64) :
    ∃ m1 l o s0 c c1, Hist u 0 X (Trap.image 0 img) pc m1 l o (.code s0 c) ∧ Trap.Entry.UStep u.int 0 c (.event e) c1 ∧ Mirror X u b f c ∧ b.port.wire = b0.port.wire ++ o.filterMap onWire ∧ ∀ Co, Follow X img u y N top rd wr sb C cc gate b0 m1 Co (.code s0 c1) o n 0 False b1 := by
  obtain ⟨m1, l, o, t, b2, n1, s0, c, c1, H, g1, Mi, we, K, a, g, S, I, we'⟩ := start_inside Ck hi A R h E big
  exact ⟨m1, l, o, s0, c, c1, H, g1, Mi, we, fun Co => .user (by rw [List.append_nil]; exact K) a g S (by rw [List.append_nil]; exact I) we' .nil nofun⟩
include M in
/-- **... and any number of steps follow**: then that is a path of that machine -/
theorem follow_event {e b1 n' k' b' f} (R : Runs u code b0 n b) (h : b.prog = some f) (E : Enters u b e b1) (Q : Paths u code P b1 n' k' b') (big : n + n' ≤ 2 ^ 64) :
    ∃ m1 l o s0 c c1, Hist u 0 X (Trap.image 0 img) pc m1 l o (.code s0 c) ∧ Trap.Entry.UStep u.int 0 c (.event e) c1 ∧ Mirror X u b f c ∧ b.port.wire = b0.port.wire ++ o.filterMap onWire ∧ Follow X img u y N top rd wr sb C cc gate b0 m1 Co (.code s0 c1) o (n + n') k' True b' := by
  obtain ⟨m1, l, o, s0, c, c1, H, g1, Mi, we, F0⟩ := start_event Ck hi A R h E (by omega)
  have F1 := ((F0 Co).mono False.elim).paths Ck hi A M Q big
  rw [Nat.zero_add] at F1
  exact ⟨m1, l, o, s0, c, c1, H, g1, Mi, we, F1⟩
include M in
/-- the same without an interrupt at the beginning -/
theorem follows {n' k' b' f f'} (R : Runs u code b0 n b) (h : b.prog = some f) (Q : Paths u code P b n' k' b') (big : n + n' ≤ 2 ^ 64) (h' : b'.prog = some f') :
    ∃ m1 l o s0 c w s0' c', Hist u 0 X (Trap.image 0 img) pc m1 l o (.code s0 c) ∧ AlongN u 0 Co (.code s0 c) k' w (.code s0' c') ∧ Mirror X u b f c ∧ Mirror X u b' f' c' ∧ b'.port.wire = b.port.wire ++ w.filterMap onWire := by
  obtain ⟨m1, l, o, t, b2, n1, s0, c, K, a, g, S, I, we⟩ := running_inside Ck hi A R (by omega) (by rw [h]; rfl)
  have F0 : Follow X img u y N top rd wr sb C cc gate b0 m1 Co (.code s0 c) o n 0 True b := .user (w := []) (by rw [List.append_nil]; exact K) a g S (by rw [List.append_nil]; exact I) we .nil fun _ => trivial
  have F1 := F0.paths Ck hi A M Q big
  rw [Nat.zero_add] at F1
  cases F1 with
  | kern K => rw [K.calm.prog] at h'; cases h'
  | io _ _ _ D => rw [D.prog] at h'; cases h'
  | user K' _ _ _ I'' we' Al =>
    refine ⟨m1, l, o, s0, c, _, _, _, I.hist, Al, Inside.mirror I h, Inside.mirror I'' h', ?_⟩
    rw [we', K'.wire, we, K.wire, List.filterMap_append, List.append_assoc]
end
end

/-! ## Part 4. Paths of the machine that remembers -/
open Classical in
/-- **A path of this machine from `t1` on**, on which each step while a program runs is as `P` says.  The numbers: how often `user` has been entered, and how often a program has got the processor -/
inductive Passes [End] (u : ULay) (P : Proc → Proc → Prop) (t1 : TFull) : Nat → Nat → TFull → Prop
  | nil : Passes u P t1 0 0 t1
  | snoc {n k y z} : Passes u P t1 n k y → ¬ Ended y.x.p → TStep y (some z) → (y.x.p.prog.isSome → P y.x.p z.x.p) → Passes u P t1 (n + if y.x.p.prog = none ∧ y.x.p.ip = W (u.int.loc entry) then 1 else 0) (k + begins y.x.p z.x.p) z
/-- **A program runs in the state `t`, and `e` interrupts it**: its own `int n`, an exception, or a device -/
def Interrupted (u : ULay) (t : TFull) (e : Event) (t1 : TFull) : Prop := TStep t (some t1) ∧ Enters u t.x.p e t1.x.p
section
variable {cf : Config.CompilerConfig} {N : Nat} {img : Nat → Nat} {p : X86.Asm.program} {X : X86.PMem} {u : ULay} {y : PLay} {code : XCode} {top : Nat} {rd wr : Word → Bool} {sb : Values.block} {sym ent : AST.ident → Word} {C : Values.block → ptrofs → Word}
  {cc : Machine.Code} {gate : Word → Option AST.external_function} {m0 : mem} {adr0 : Values.block → Word} {K : Word → Prop} {A : StartUp.Book} {m : Word → BitVec 8} {t0 t t1 t' : TFull} {n n' k' : Nat} {P : Proc → Proc → Prop} {e : Event}
theorem Interrupted.prog (I : Interrupted u t e t1) : t.x.p.prog.isSome := by obtain ⟨_, _, _, _, _, _, h, _⟩ := I; rw [h]; rfl
theorem Interrupted.none (I : Interrupted u t e t1) : t1.x.p.prog = none := by obtain ⟨_, _, _, _, _, _, _, _, _, h⟩ := I; rw [h]; rfl
variable [End]
theorem runsT_prog (R : RunsT u t0 n t) (h : t.x.p.prog.isSome) (g : TStep t (some t1)) : RunsT u t0 n t1 := by
  have q : ¬ t.x.p.prog = none := fun e => by rw [e] at h; cases h
  have := R.snoc (fun E => q E.1) g
  rwa [if_neg fun x => q x.1] at this
theorem Passes.runs (Q : Passes u P t1 n' k' t') (R : RunsT u t0 n t1) : RunsT u t0 (n + n') t' := by
  induction Q with
  | nil => exact R
  | snoc _ ne g _ ih => rw [← Nat.add_assoc]; exact ih.snoc ne g
/-- a path of this machine is one of the machine whose code is a list -/
theorem Passes.paths (Ck : Checks cf N img p) (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (B : BootedAt X u y code p N top rd wr sb sym ent C cc gate m0 adr0 t0.x.p) (Rm : Rom u wr K) (F : Reads code K m) (Fi : Fits A u K m) (s0 : Kept A K m t0.x)
    (H0 : Held t0.x.p t0.old) (n0 : t0.old (now t0.x.p)) (Q : Passes u P t1 n' k' t') (R : RunsT u t0 n t1) : n + n' ≤ 2 ^ 64 → Paths u code P t1.x.p n' k' t'.x.p := by
  induction Q with
  | nil => exact fun _ => .nil
  | @snoc n1 k1 y1 z Q ne g co ih =>
    intro big
    obtain ⟨R', s⟩ := tlb_runs Ck hi B Rm F Fi s0 H0 n0 (Q.runs R) (by omega)
    rcases (R'.inv Ck hi B (by omega)).all Ck hi B (by omega) with E | ⟨nn, _, _⟩
    · exact absurd E ne
    · exact (ih (by omega)).snoc ((tlb_go Ck hi B Rm F Fi R' (by omega) s nn).2 z g).1 co
/-- **On the way from `t1` to `t'` there is a moment at which the kernel runs and a character has come in**, and hasn't been fetched -/
def Typed (u : ULay) (P : Proc → Proc → Prop) (t1 t' : TFull) : Prop := ∃ n1 k1 t2 n2 k2, Passes u P t1 n1 k1 t2 ∧ t2.x.p.prog = none ∧ t2.x.p.port.got.isSome = true ∧ Passes u P t2 n2 k2 t'
/-- `Passes.paths` and `Follow.go` together, with this in addition: if the kernel has rested on the way, there is such a moment -/
theorem Passes.follow {m1 : Trap.Mach} {Co : Cpu → Cpu → Prop} {ph0 : Phase} {o1 : List Trap.Io} (Ck : Checks cf N img p) (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (B : BootedAt X u y code p N top rd wr sb sym ent C cc gate m0 adr0 t0.x.p) (Rm : Rom u wr K) (F : Reads code K m) (Fi : Fits A u K m) (s0 : Kept A K m t0.x)
    (H0 : Held t0.x.p t0.old) (n0 : t0.old (now t0.x.p)) (M : Means u P Co) (Q : Passes u P t1 n' k' t') (R : RunsT u t0 n t1) (F0 : Follow X img u y N top rd wr sb C cc gate t0.x.p m1 Co ph0 o1 n 0 False t1.x.p) :
    n + n' ≤ 2 ^ 64 → Follow X img u y N top rd wr sb C cc gate t0.x.p m1 Co ph0 o1 (n + n') k' (Typed u P t1 t') t'.x.p := by
  induction Q with
  | nil => exact fun _ => F0.mono False.elim
  | @snoc n1 k1 y1 z Q ne g co ih =>
    intro big
    obtain ⟨R', s⟩ := tlb_runs Ck hi B Rm F Fi s0 H0 n0 (Q.runs R) (by omega)
    rcases (R'.inv Ck hi B (by omega)).all Ck hi B (by omega) with E | ⟨nn, _, _⟩
    · exact absurd E ne
    · have G := ((tlb_go Ck hi B Rm F Fi R' (by omega) s nn).2 z g).1
      rw [← Nat.add_assoc]
      exact (ih (by omega)).go Ck hi B M (by omega) G co (fun ⟨_, _, t2, _, _, a, b, c, d⟩ => ⟨_, _, t2, _, _, a, b, c, d.snoc ne g co⟩) fun a b => ⟨_, _, z, _, _, Q.snoc ne g co, a, b, .nil⟩
/-- **Two moments at which a program runs**, the first one just before an interrupt: the paths from one to the other are those of `UserCode.lean`; and if the kernel has rested in between, then until something had come in -/
theorem Begun.between {Co : Cpu → Cpu → Prop} {f f'} (Bg : Begun cf N img p X u y t0) (M : Means u P Co) (R : RunsT u t0 n t) (I : Interrupted u t e t1) (Q : Passes u P t1 n' k' t') (big : n + n' < 2 ^ 64) (h : t.x.p.prog = some f) (h' : t'.x.p.prog = some f') :
    (∃ m1 l o s0 c c1 w s0' c', Hist u 0 X (Trap.image 0 img) pc m1 l o (.code s0 c) ∧ Trap.Entry.UStep u.int 0 c (.event e) c1 ∧ AlongN u 0 Co (.code s0 c1) k' w (.code s0' c') ∧ Mirror X u t.x.p f c ∧ Mirror X u t'.x.p f' c' ∧ t'.x.p.port.wire = t.x.p.port.wire ++ w.filterMap onWire ∧ (Trap.Io.rest ∈ w → Typed u P t1 t')) ∧ Current t ∧ Current t' := by
  have R1 := runsT_prog R I.prog I.1
  refine ⟨?_, (Bg.works n t R (by omega)).2.2.2.2, (Bg.works _ t' (Q.runs R1) big).2.2.2.2⟩
  obtain ⟨Ck, hi, B, Rm, F, Fi, s, H, n0⟩ := Bg
  obtain ⟨m1, l, o, s0, c, c1, H1, i, Mi, we, F0⟩ := start_event Ck hi B (tlb_runs Ck hi B Rm F Fi s H n0 R (by omega)).1 h I.2 (by omega)
  have F1 := Q.follow Ck hi B Rm F Fi s H n0 M R1 (F0 Co) (by omega)
  cases F1 with
  | kern K => rw [K.calm.prog] at h'; cases h'
  | io _ _ _ D => rw [D.prog] at h'; cases h'
  | user K' _ _ _ I'' we' Al z =>
    refine ⟨m1, l, o, s0, c, _, _, _, _, H1, i, Al, Mi, Inside.mirror I'' h', ?_, z⟩
    rw [we', K'.wire, we, List.filterMap_append, List.append_assoc]
/-- ... and without an interrupt at the beginning -/
theorem Begun.later {Co : Cpu → Cpu → Prop} {f f'} (Bg : Begun cf N img p X u y t0) (M : Means u P Co) (R : RunsT u t0 n t) (Q : Passes u P t n' k' t') (big : n + n' < 2 ^ 64) (h : t.x.p.prog = some f) (h' : t'.x.p.prog = some f') :
    (∃ m1 l o s0 c w s0' c', Hist u 0 X (Trap.image 0 img) pc m1 l o (.code s0 c) ∧ AlongN u 0 Co (.code s0 c) k' w (.code s0' c') ∧ Mirror X u t.x.p f c ∧ Mirror X u t'.x.p f' c' ∧ t'.x.p.port.wire = t.x.p.port.wire ++ w.filterMap onWire) ∧ Current t ∧ Current t' := by
  refine ⟨?_, (Bg.works n t R (by omega)).2.2.2.2, (Bg.works _ t' (Q.runs R) big).2.2.2.2⟩
  obtain ⟨Ck, hi, B, Rm, F, Fi, s, H, n0⟩ := Bg
  exact follows Ck hi B M (tlb_runs Ck hi B Rm F Fi s H n0 R (by omega)).1 h (Q.paths Ck hi B Rm F Fi s H n0 R (by omega)) (by omega) h'
/-- a program is left by an interrupt only -/
theorem Begun.left (Bg : Begun cf N img p X u y t0) (R : RunsT u t0 n t) (big : n < 2 ^ 64) (h : t.x.p.prog.isSome) (g : TStep t (some t1)) (z : t1.x.p.prog = none) : ∃ e, Interrupted u t e t1 := by
  obtain ⟨Ck, hi, B, Rm, F, Fi, s, H, n0⟩ := Bg
  obtain ⟨R', s⟩ := tlb_runs Ck hi B Rm F Fi s H n0 R (by omega)
  rcases (R'.inv Ck hi B (by omega)).all Ck hi B (by split <;> omega) with E | ⟨nn, _, _⟩
  · rw [E.1] at h; cases h
  · obtain ⟨⟨ow, a⟩, _⟩ := (tlb_go Ck hi B Rm F Fi R' (by omega) s nn).2 t1 g
    rename_i d
    obtain ⟨f, ef⟩ := Option.isSome_iff_exists.1 h
    have ef' : ({ t.x.p with port := d } : Proc).prog = some f := ef
    generalize eo : some t1.x.p = o at a
    cases a with
    | plain _ q => cases q.symm.trans ef'
    | status q => cases q.symm.trans ef'
    | fetch q => cases q.symm.trans ef'
    | send q => cases q.symm.trans ef'
    | arm q => cases q.symm.trans ef'
    | wait _ _ _ q => cases q.symm.trans ef'
    | comp q => have := Option.some.inj eo; rw [this] at z; cases z
    | write q => have := Option.some.inj eo; rw [this] at z; exact absurd (z.symm.trans ef') nofun
    | @event f' e cs ss err q _ ok => exact ⟨e, g, f, d, cs, ss, err, ef, ow, ok, by cases q.symm.trans ef'; exact Option.some.inj eo⟩
    | _ => cases eo

/-- **While a program runs, the timer (32) and the serial port (36) can interrupt it**, at any moment: so there are such steps, whatever has happened before -/
theorem Begun.device (Bg : Begun cf N img p X u y t0) (R : RunsT u t0 n t) (big : n < 2 ^ 64) (h : t.x.p.prog.isSome) {v : Nat} (hv : v = 32 ∨ v = 36) : ∃ t1, Interrupted u t (.irq v) t1 := by
  obtain ⟨Ck, hi, B, Rm, F, Fi, s, H, n0⟩ := Bg
  obtain ⟨R', s⟩ := tlb_runs Ck hi B Rm F Fi s H n0 R (by omega)
  have Mi := (R'.inv Ck hi B (by omega)).mid (by omega)
  have V := Mi.free B.tab
  have S := Fi.set s.1 V
  have I := Mi.usual h
  obtain ⟨f, ef⟩ := Option.isSome_iff_exists.1 h
  have c : t.x.comes (.irq v) := ⟨by omega, .inr (.inr (.inl (by
    rw [s.1.regs.pic1]
    rcases hv with rfl | rfl
    · exact ⟨0, by decide, rfl, .inl (by decide)⟩
    · exact ⟨4, by decide, rfl, .inl (by decide)⟩)))⟩
  have ok : (Event.irq v).ok := ⟨by omega, by omega, by omega⟩
  have g : StartUp.Step t.x _ := .mk (d := t.x.p.port) (Trap.Entry.Port.Own.refl _) (.event (x := t.x.uart t.x.p.port) (f := f) (e := .irq v) (cs := 0) (ss := 0) (err := 0) ef c)
  have q : (t.x.uart t.x.p.port).enter f (.irq v) 0 0 0 = some (OneCpu.Proc.deliver u t.x.p f (.irq v) 0 0 0) := StartUp.enter_is S I V ok
  rw [q] at g
  exact ⟨_, .step g, f, t.x.p.port, 0, 0, 0, ef, Trap.Entry.Port.Own.refl _, ok, rfl⟩

/-! ## Part 5. The theorems about programs -/
omit [End] in
/-- the word `i` of the kernel's structure -/
abbrev kword (u : ULay) (b : Proc) (i : Nat) : Nat := OneCpu.wd b.st.mem (u.int.kv + 8 * i)
/-- **the process `q` is the one that runs**: the kernel's table has the frame of its top table, and CR3 names that -/
def Who (u : ULay) (b : Proc) (q : Nat) : Prop := q < 16 ∧ kword u b (131076 + q) ≠ 0 ∧ b.cr3.toNat = (kword u b (131076 + q) + 4095) * 4096
/-- **the address `va` isn't in the window that the process `q` has opened for a message** -/
def Beside (u : ULay) (b : Proc) (q va : Nat) : Prop := Outside (kword u b (131092 + q)) (kword u b (131108 + q)) va
/-- **The program that runs in `t'` finds at `va` what the one in `t` found there**: the same word, or a fault in both, for a reading access or for an instruction (`a`), wherever the processor has the translations from -/
def Alike (t t' : TFull) (va : Nat) (a : X86.Acc) : Prop := ∀ M M', Uses t.old M → Uses t'.old M' → finds M' (now t'.x.p) (root t'.x.p) va a = finds M (now t.x.p) (root t.x.p) va a
/-- **All but some registers are as they were**, the address of the next instruction and rflags among them -/
def Resumed (t t' : TFull) (but : List Reg) : Prop := (∀ r, r ∉ but → t'.x.p.st.g r = t.x.p.st.g r) ∧ t'.x.p.ip = t.x.p.ip ∧ t'.x.p.prog = t.x.p.prog
/-- memory is as it was, for the program, except in its window -/
def Undisturbed (u : ULay) (t t' : TFull) : Prop := ∃ q, Who u t.x.p q ∧ ∀ va a, Beside u t.x.p q va → Alike t t' va a
/-- CR3 for the process `q`: the kernel's table has the frame of its top table -/
def topOf (u : ULay) (b : Proc) (q : Nat) : Word := W ((kword u b (131076 + q) + 4095) * 4096)
/-- **What a program notices**, from the state `t0` on, for ever.  In each case: `t` is any state that the machine gets to, in which a program runs, at an address in the lower half; it is interrupted; then any number of steps follow, of the kernel and of other programs, but none of this one; and in `t'` it runs again -/
structure Notices (X : X86.PMem) (img : Nat → Nat) (u : ULay) (t0 : TFull) : Prop where
  /-- a program is left by an interrupt only -/
  left : ∀ {n t t1}, RunsT u t0 n t → n < 2 ^ 64 → t.x.p.prog.isSome → TStep t (some t1) → t1.x.p.prog = none → ∃ e, Interrupted u t e t1
  /-- the timer can interrupt it at any moment -/
  timer : ∀ {n t}, RunsT u t0 n t → n < 2 ^ 64 → t.x.p.prog.isSome → ∃ t1, Interrupted u t (.irq 32) t1
  /-- ... and so can the serial port, which does it when a character has come in -/
  port : ∀ {n t}, RunsT u t0 n t → n < 2 ^ 64 → t.x.p.prog.isSome → ∃ t1, Interrupted u t (.irq 36) t1
  /-- **when something is typed, everybody runs soon, also whoever sleeps**: `q` is a process that is there when the port interrupts, whoever runs then.  It runs at the 16th time that a program gets the processor, at the latest.  (If it is the one that is interrupted, at an address in the lower half) -/
  typed : ∀ {n t t1 n' k' t' q}, RunsT u t0 n t → Interrupted u t (.irq 36) t1 → q < 16 → kword u t.x.p (131076 + q) ≠ 0 → t.x.p.ip.toNat < 2 ^ 47 ∨ t.x.p.cr3 ≠ topOf u t.x.p q → Passes u (Elsewhere (topOf u t.x.p q)) t1 n' k' t' → n + n' < 2 ^ 64 →
    k' ≤ 16 ∧ (k' = 16 → t'.x.p.prog.isSome → t'.x.p.cr3 = topOf u t.x.p q)
  /-- ... and the kernel doesn't come to its end before that -/
  typed_awaited : ∀ {n t t1 n' k' t' q}, RunsT u t0 n t → Interrupted u t (.irq 36) t1 → q < 16 → kword u t.x.p (131076 + q) ≠ 0 → t.x.p.ip.toNat < 2 ^ 47 ∨ t.x.p.cr3 ≠ topOf u t.x.p q → Passes u (Elsewhere (topOf u t.x.p q)) t1 n' k' t' → n + n' < 2 ^ 64 → ¬ Ended t'.x.p
  /-- **an interrupt by a device isn't noticed**: all registers are as they were, and so is what the program finds in its memory, except in its window; and nothing has gone over the wire for it -/
  unnoticed : ∀ {n t v t1 n' k' t'}, RunsT u t0 n t → Interrupted u t (.irq v) t1 → Passes u (Elsewhere t.x.p.cr3) t1 n' k' t' → n + n' < 2 ^ 64 → t'.x.p.prog.isSome → t'.x.p.cr3 = t.x.p.cr3 → t.x.p.ip.toNat < 2 ^ 47 →
    Resumed t t' [] ∧ Undisturbed u t t'
  /-- **it isn't for long**: a program that a device has interrupted, or that has called the kernel, but not for its end or for sleep, runs again at the 16th time that a program gets the processor, at the latest -/
  turn : ∀ {n t e t1 n' k' t'}, RunsT u t0 n t → Interrupted u t e t1 → Passes u (Elsewhere t.x.p.cr3) t1 n' k' t' → n + n' < 2 ^ 64 → t.x.p.ip.toNat < 2 ^ 47 → (∃ v, e = .irq v) ∨ e = .int 128 ∧ t.x.p.st.g rax ≠ 6 ∧ t.x.p.st.g rax ≠ 10 →
    k' ≤ 16 ∧ (k' = 16 → t'.x.p.prog.isSome → t'.x.p.cr3 = t.x.p.cr3)
  /-- ... and the kernel doesn't come to its end before that -/
  awaited : ∀ {n t e t1 n' k' t'}, RunsT u t0 n t → Interrupted u t e t1 → Passes u (Elsewhere t.x.p.cr3) t1 n' k' t' → n + n' < 2 ^ 64 → t.x.p.ip.toNat < 2 ^ 47 → (∃ v, e = .irq v) ∨ e = .int 128 ∧ t.x.p.st.g rax ≠ 6 ∧ t.x.p.st.g rax ≠ 10 → ¬ Ended t'.x.p
  /-- **a page that a program gives back is gone** (5 in rax, the address in rdi): if it finds 0 in rax, there was a page, and now every access there faults; all the rest is as it was -/
  gives_back : ∀ {n t t1 n' k' t'}, RunsT u t0 n t → Interrupted u t (.int 128) t1 → Passes u (Elsewhere t.x.p.cr3) t1 n' k' t' → n + n' < 2 ^ 64 → t'.x.p.prog.isSome → t'.x.p.cr3 = t.x.p.cr3 → t.x.p.ip.toNat < 2 ^ 47 →
    t.x.p.st.g rax = 5 → t'.x.p.st.g rax = 0 → Resumed t t' [rax] ∧ (∀ M, Uses t.old M → finds M (now t.x.p) (root t.x.p) (t.x.p.st.g rdi).toNat .read ≠ none) ∧
    (∀ va a, va / 4096 = (t.x.p.st.g rdi).toNat / 4096 → ∀ M', Uses t'.old M' → finds M' (now t'.x.p) (root t'.x.p) va a = none) ∧
    ∃ q, Who u t.x.p q ∧ ∀ va a, va / 4096 ≠ (t.x.p.st.g rdi).toNat / 4096 → Beside u t.x.p q va → Alike t t' va a
  /-- **a character that a program writes** (7 in rax, the character in rdi) is the first thing that goes over the wire after its call -/
  writes : ∀ {n t t1 n' k' t'}, RunsT u t0 n t → Interrupted u t (.int 128) t1 → Passes u (Elsewhere t.x.p.cr3) t1 n' k' t' → n + n' < 2 ^ 64 → t'.x.p.prog.isSome → t'.x.p.cr3 = t.x.p.cr3 → t.x.p.ip.toNat < 2 ^ 47 →
    t.x.p.st.g rax = 7 → t'.x.p.st.g rax = 0 ∧ Resumed t t' [rax] ∧ Undisturbed u t t' ∧ ∃ w, t'.x.p.port.wire = t.x.p.port.wire ++ .out ((t.x.p.st.g rdi).toNat % 256) :: w
  /-- **a character that a program asks for** (8 in rax) is in rdi: the first one that has come over the wire since its call; or there is 256 or more, and none has come for it -/
  reads : ∀ {n t t1 n' k' t'}, RunsT u t0 n t → Interrupted u t (.int 128) t1 → Passes u (Elsewhere t.x.p.cr3) t1 n' k' t' → n + n' < 2 ^ 64 → t'.x.p.prog.isSome → t'.x.p.cr3 = t.x.p.cr3 → t.x.p.ip.toNat < 2 ^ 47 →
    t.x.p.st.g rax = 8 → t'.x.p.st.g rax = 0 ∧ Resumed t t' [rax, rdi] ∧ Undisturbed u t t' ∧ ((t'.x.p.st.g rdi).toNat < 256 → ∃ w, t'.x.p.port.wire = t.x.p.port.wire ++ .inp (t'.x.p.st.g rdi).toNat :: w)
  /-- **which of its children are over** (9 in rax): the answer is the one of `trap` in the state `m` of `Trap.lean` that the machine shows at the call; `learns`, `told_true` and the others there say what it means -/
  asks : ∀ {n t t1 n' k' t'}, RunsT u t0 n t → Interrupted u t (.int 128) t1 → Passes u (Elsewhere t.x.p.cr3) t1 n' k' t' → n + n' < 2 ^ 64 → t'.x.p.prog.isSome → t'.x.p.cr3 = t.x.p.cr3 → t.x.p.ip.toNat < 2 ^ 47 →
    t.x.p.st.g rax = 9 → Resumed t t' [rax] ∧ Undisturbed u t t' ∧ (t'.x.p.st.g rax).toNat ≤ 16 ∧
    ∃ m m1 q, Visible X u t.x.p m ∧ Trap.Reached 0 X (Trap.image 0 img) m ∧ Trap.Running 0 m q ∧ Trap.Step 0 m (.trap 0) m1 ∧ (t'.x.p.st.g rax).toNat = Trap.reg 0 m1 q 0
  /-- **sleep** (10 in rax): the program finds 0 or 1 in rax, and if it is 0, something has happened that it may be waiting for (`Rings`): a message has used its window, or a process is over; before this call, but after its last one of this kind (`Busy`), or since then.  If it is 1, all others slept, and the kernel has waited until something had come in from the serial port (`Typed`) -/
  sleeps : ∀ {n t t1 n' k' t'}, RunsT u t0 n t → Interrupted u t (.int 128) t1 → Passes u (Elsewhere t.x.p.cr3) t1 n' k' t' → n + n' < 2 ^ 64 → t'.x.p.prog.isSome → t'.x.p.cr3 = t.x.p.cr3 → t.x.p.ip.toNat < 2 ^ 47 →
    t.x.p.st.g rax = 10 → Resumed t t' [rax] ∧ Undisturbed u t t' ∧ (t'.x.p.st.g rax).toNat ≤ 1 ∧
    ∃ m m1 m' q, Visible X u t.x.p m ∧ Trap.Reached 0 X (Trap.image 0 img) m ∧ Trap.Running 0 m q ∧ Trap.Step 0 m (.trap 0) m1 ∧ Visible X u t'.x.p m' ∧ Trap.Away 0 q m1 m' ∧ (t'.x.p.st.g rax).toNat = Trap.reg 0 m1 q 0 ∧
      ((t'.x.p.st.g rax).toNat = 1 → Typed u (Elsewhere t.x.p.cr3) t1 t') ∧
      ((t'.x.p.st.g rax).toNat = 0 → ∃ sa a sb, Trap.Reached 0 X (Trap.image 0 img) sa ∧ Trap.Step 0 sa a sb ∧ Trap.Rings 0 q sa a sb ∧ (Trap.Busy 0 q sb m ∨ Trap.Away 0 q m1 sa ∧ Trap.Away 0 q sb m'))
  /-- **programs don't change while they last**: whatever this program and others do, unless it ends, every instruction that the processor could fetch for it is still there -/
  same_program : ∀ {n t n' k' t'}, RunsT u t0 n t → Passes u (Lasts u t.x.p.cr3) t n' k' t' → n + n' < 2 ^ 64 → t.x.p.prog.isSome → t'.x.p.prog.isSome → t'.x.p.cr3 = t.x.p.cr3 →
    ∀ va v M M', Uses t.old M → Uses t'.old M' → finds M (now t.x.p) (root t.x.p) va .exec = some v → finds M' (now t'.x.p) (root t'.x.p) va .exec = some v
section
variable {f f' : Word} {c c' : Cpu} {b b' : Proc}
omit [End]
theorem current_finds (H : Current t) (h : t.x.p.prog = some f) {M} (U : Uses t.old M) (va a) : finds M (now t.x.p) (root t.x.p) va a = X86.uread (now t.x.p) (root t.x.p) va a := by
  unfold Trap.Entry.Tlb.finds
  rw [H.user (by rw [h]; rfl) M U va a]; rfl
theorem Mirror.word (M : Mirror X u b f c) {i} (h : i < 131479) : kword u b i = num c.h (0 + i) := M.same.words i h
theorem Mirror.whose (M : Mirror X u b f c) {q} (h : Trap.Entry.UserCode.Whose 0 c q) : Who u b q := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have e := M.word (i := 131076 + q) (by omega)
  rw [show 0 + (131076 + q) = 0 + 131076 + q by omega] at e
  exact ⟨h1, by rw [e]; exact h2, by rw [e, M.same.cr3]; exact h3⟩
/-- the state of `Trap.lean` that the other model shows is seen in the bytes, too -/
theorem Mirror.visible {m} (M : Mirror X u b f c) (Sh : Trap.Entry.Shows c m) (h : b.prog = some f) : Visible X u b m := by
  have hc : c.cr3 = m.c * 4096 := by have := Sh.c; rwa [if_neg (by rw [M.user]; nofun)] at this
  have hc' : c.cr3 / 4096 = m.c := by omega
  refine ⟨Sh.X.trans M.X, fun i li => ?_, fun r => ?_, ?_, fun f'' h'' => ?_, by rw [M.same.cr3, hc], fun va acc => ?_, fun va acc => ?_⟩
  · have := M.word li; rw [Nat.zero_add] at this; rw [Sh.h]; exact this
  · rw [M.same.regs r, Sh.r M.user _ (by omega)]; unfold Cpu.reg; rw [if_pos r.isLt]
  · rw [M.ip, Sh.r M.user _ (by decide)]; rfl
  · cases h.symm.trans h''; rw [M.fl, Sh.r M.user _ (by decide)]; rfl
  · rw [M.walks, hc', M.X, Sh.h]
  · rw [M.reads, hc', M.X, Sh.h]
/-- registers that are equal in the other model -/
theorem mirror_reg (M : Mirror X u b f c) (M' : Mirror X u b' f' c') {r : Reg} (e : c'.g r.val = c.g r.val) : b'.st.g r = b.st.g r := BitVec.eq_of_toNat_eq (by rw [M.same.regs, M'.same.regs, e])
theorem mirror_resumed (M : Mirror X u t.x.p f c) (M' : Mirror X u t'.x.p f' c') (h : t.x.p.prog = some f) (h' : t'.x.p.prog = some f') {but : List Reg} (g : ∀ r : Reg, r ∉ but → c'.g r.val = c.g r.val) (ip : c'.ip = c.ip) (fl : c'.fl = c.fl) : Resumed t t' but :=
  ⟨fun r n => mirror_reg M M' (g r n), BitVec.eq_of_toNat_eq (by rw [M.ip, M'.ip, ip]), by rw [h, h']; exact congrArg some (BitVec.eq_of_toNat_eq (by rw [M.fl, M'.fl, fl]))⟩
theorem mirror_alike (M : Mirror X u t.x.p f c) (M' : Mirror X u t'.x.p f' c') (h : t.x.p.prog = some f) (h' : t'.x.p.prog = some f') (H : Current t) (H' : Current t') {va a}
    (e : X86.uread (machine c'.X 0 c'.h) (c'.cr3 / 4096) va a = X86.uread (machine c.X 0 c.h) (c.cr3 / 4096) va a) : Alike t t' va a := fun N N' U U' => by
  rw [current_finds H h U, current_finds H' h' U']
  exact (M'.reads va a).trans (e.trans (M.reads va a).symm)
theorem Mirror.beside (M : Mirror X u b f c) {q va} (hq : q < 16) (o : Beside u b q va) : Outside (num c.h (0 + 131092 + q)) (num c.h (0 + 131108 + q)) va := by
  have e1 := M.word (i := 131092 + q) (by omega)
  have e2 := M.word (i := 131108 + q) (by omega)
  rw [show 0 + (131092 + q) = 0 + 131092 + q by omega] at e1
  rw [show 0 + (131108 + q) = 0 + 131108 + q by omega] at e2
  rw [← e1, ← e2]; exact o
theorem mirror_undisturbed (M : Mirror X u t.x.p f c) (M' : Mirror X u t'.x.p f' c') (h : t.x.p.prog = some f) (h' : t'.x.p.prog = some f') (H : Current t) (H' : Current t') {q} (w : Trap.Entry.UserCode.Whose 0 c q)
    (e : ∀ va a, Outside (num c.h (0 + 131092 + q)) (num c.h (0 + 131108 + q)) va → X86.uread (machine c'.X 0 c'.h) (c'.cr3 / 4096) va a = X86.uread (machine c.X 0 c.h) (c.cr3 / 4096) va a) : Undisturbed u t t' :=
  ⟨q, M.whose w, fun va a o => mirror_alike M M' h h' H H' (e va a (M.beside w.1.1 o))⟩
end
omit [End] in
/-- an interrupt by a device, or a call of the kernel that is neither for the end nor for sleep, in the other model -/
theorem goes_on_ {b : Proc} {f : Word} {c : Cpu} (M : Mirror X u b f c) (low : b.ip.toNat < 2 ^ 47) (ev : (∃ v, e = .irq v) ∨ e = .int 128 ∧ b.st.g rax ≠ 6 ∧ b.st.g rax ≠ 10) : ¬ Trap.Ended e.why c.reg ∧ (e.why = 0 → c.g 0 ≠ 10) := by
  have ra : (b.st.g rax).toNat = c.g 0 := M.same.regs rax
  have ne : ∀ x : Nat, x < 2 ^ 64 → b.st.g rax ≠ BitVec.ofNat 64 x → c.g 0 ≠ x := fun x lx n e => n (BitVec.eq_of_toNat_eq (by rw [ra, e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt lx]))
  have low : c.ip < 2 ^ 47 := M.ip ▸ low
  rcases ev with ⟨v, rfl⟩ | ⟨rfl, n6, n10⟩
  · exact ⟨Trap.Entry.irq_goes_on v low, fun h => absurd h (Trap.Entry.irq_ne v)⟩
  · refine ⟨?_, fun _ => ne 10 (by decide) n10⟩
    have := ne 6 (by decide) n6
    show ¬ ((2 ≤ 0 ∧ 0 ≠ 3) ∨ 2 ^ 47 ≤ c.ip ∨ 0 = 0 ∧ c.g 0 = 6)
    omega
/-- the kernel doesn't end while the program waits for its turn -/
theorem Begun.awaited_ (Bg : Begun cf N img p X u y t0) (R : RunsT u t0 n t) (I : Interrupted u t e t1) (Q : Passes u (Elsewhere t.x.p.cr3) t1 n' k' t') (low : t.x.p.ip.toNat < 2 ^ 47) (ev : (∃ v, e = .irq v) ∨ e = .int 128 ∧ t.x.p.st.g rax ≠ 6 ∧ t.x.p.st.g rax ≠ 10) (big : n + n' < 2 ^ 64) : ¬ Ended t'.x.p := fun E => by
  obtain ⟨f, ef⟩ := Option.isSome_iff_exists.1 I.prog
  have R1 := runsT_prog R I.prog I.1
  obtain ⟨Ck, hi, B, Rm, F, Fi, s, H, n0⟩ := Bg
  have Go' := (tlb_runs Ck hi B Rm F Fi s H n0 (Q.runs R1) (by omega)).1
  obtain ⟨m1, l, o, s0, c, c1, Hs, i, M, _, F1⟩ := follow_event Ck hi B means_elsewhere (tlb_runs Ck hi B Rm F Fi s H n0 R (by omega)).1 ef I.2 (Q.paths Ck hi B Rm F Fi s H n0 R1 (by omega)) (by omega)
  cases F1 with
  | user K _ _ _ I' _ _ => exact absurd (I'.safe B.user_).2.choose_spec (ended_stops B.stop E)
  | io K _ on_ D _ _ => exact absurd (D.safe B.io B.tab K.calm.cr3 on_).2.choose_spec (ended_stops B.stop E)
  | kern K H' Al =>
    obtain ⟨h, g⟩ := K.stops Ck hi B (by omega) E.2 H'
    rw [M.same.cr3] at Al
    obtain ⟨a, b⟩ := goes_on_ M low ev
    exact Trap.Entry.UserCode.user_awaited Hs i a b Al g
/-- the number of times that programs get the processor, at any state on the way -/
theorem Begun.turn_ (Bg : Begun cf N img p X u y t0) (R : RunsT u t0 n t) (I : Interrupted u t e t1) (Q : Passes u (Elsewhere t.x.p.cr3) t1 n' k' t') (low : t.x.p.ip.toNat < 2 ^ 47) (ev : (∃ v, e = .irq v) ∨ e = .int 128 ∧ t.x.p.st.g rax ≠ 6 ∧ t.x.p.st.g rax ≠ 10) : n + n' < 2 ^ 64 →
    k' ≤ 16 ∧ (k' = 16 → t'.x.p.prog.isSome → t'.x.p.cr3 = t.x.p.cr3) := by
  obtain ⟨f, ef⟩ := Option.isSome_iff_exists.1 I.prog
  have run : ∀ {n' k' t' f'}, Passes u (Elsewhere t.x.p.cr3) t1 n' k' t' → n + n' < 2 ^ 64 → t'.x.p.prog = some f' → k' ≤ 16 ∧ (k' = 16 → t'.x.p.cr3 = t.x.p.cr3) := fun {n' k' t' f'} Q big ef' => by
    obtain ⟨⟨m1, l, o, s0, c, c1, w, s0', c', Hs, i, P, M, M', _⟩, _, _⟩ := Bg.between means_elsewhere R I Q big ef ef'
    rw [M.same.cr3] at P
    obtain ⟨g1, g2⟩ := goes_on_ M low ev
    obtain ⟨a, b⟩ := Trap.Entry.UserCode.user_turn Hs i g1 g2 P M'.user
    exact ⟨a, fun h => BitVec.eq_of_toNat_eq (by rw [M.same.cr3, M'.same.cr3, b h])⟩
  induction Q with
  | nil => exact fun _ => ⟨Nat.zero_le _, fun h => by cases h⟩
  | @snoc n1 k1 y1 z Q ne g co ih =>
    intro big
    cases ez : z.x.p.prog with
    | some fz => obtain ⟨a, b⟩ := run (Q.snoc ne g co) big ez; exact ⟨a, fun h _ => b h⟩
    | none =>
      rw [begins_none ez]
      exact ⟨(ih (by omega)).1, fun _ h => by first | cases h | (rw [ez] at h; cases h)⟩
omit [End] in
/-- a process of the kernel's table, in the other model -/
theorem Mirror.there {b : Proc} {f : Word} {c : Cpu} (M : Mirror X u b f c) {q} (hq : q < 16) (h : kword u b (131076 + q) ≠ 0) : live 0 c.h q ∧ topOf u b q = W (cr3 0 c.h q * 4096) := by
  have e := M.word (i := 131076 + q) (by omega)
  rw [show 0 + (131076 + q) = 0 + 131076 + q by omega] at e
  exact ⟨⟨hq, by rw [← e]; exact h⟩, by unfold topOf; rw [e]; rfl⟩
/-- the kernel doesn't end while somebody who has been woken waits for its turn -/
theorem Begun.typed_awaited_ (Bg : Begun cf N img p X u y t0) (R : RunsT u t0 n t) (I : Interrupted u t (.irq 36) t1) {q} (hq : q < 16) (there : kword u t.x.p (131076 + q) ≠ 0) (low : t.x.p.ip.toNat < 2 ^ 47 ∨ t.x.p.cr3 ≠ topOf u t.x.p q)
    (Q : Passes u (Elsewhere (topOf u t.x.p q)) t1 n' k' t') (big : n + n' < 2 ^ 64) : ¬ Ended t'.x.p := fun E => by
  obtain ⟨f, ef⟩ := Option.isSome_iff_exists.1 I.prog
  have R1 := runsT_prog R I.prog I.1
  obtain ⟨Ck, hi, B, Rm, F, Fi, s, H, n0⟩ := Bg
  have Go' := (tlb_runs Ck hi B Rm F Fi s H n0 (Q.runs R1) (by omega)).1
  obtain ⟨m1, l, o, s0, c, c1, Hs, i, M, _, F1⟩ := follow_event Ck hi B means_elsewhere (tlb_runs Ck hi B Rm F Fi s H n0 R (by omega)).1 ef I.2 (Q.paths Ck hi B Rm F Fi s H n0 R1 (by omega)) (by omega)
  cases F1 with
  | user K _ _ _ I' _ _ => exact absurd (I'.safe B.user_).2.choose_spec (ended_stops B.stop E)
  | io K _ on_ D _ _ => exact absurd (D.safe B.io B.tab K.calm.cr3 on_).2.choose_spec (ended_stops B.stop E)
  | kern K H' Al =>
    obtain ⟨h, g⟩ := K.stops Ck hi B (by omega) E.2 H'
    obtain ⟨lv, et⟩ := M.there hq there
    have small := Trap.Entry.UserCode.root_small Hs M.user lv
    rw [et, OneCpu.W_nat small] at Al
    refine Trap.Entry.UserCode.user_typed_awaited Hs i lv (low.imp (fun h => M.ip ▸ h) fun h e => h ?_) Al g
    rw [et]; exact BitVec.eq_of_toNat_eq (by rw [M.same.cr3, e, OneCpu.W_nat small])
/-- after an interrupt by the port: the number of times that programs get the processor before `q` does -/
theorem Begun.typed_ (Bg : Begun cf N img p X u y t0) (R : RunsT u t0 n t) (I : Interrupted u t (.irq 36) t1) {q} (hq : q < 16) (there : kword u t.x.p (131076 + q) ≠ 0) (low : t.x.p.ip.toNat < 2 ^ 47 ∨ t.x.p.cr3 ≠ topOf u t.x.p q)
    (Q : Passes u (Elsewhere (topOf u t.x.p q)) t1 n' k' t') : n + n' < 2 ^ 64 → k' ≤ 16 ∧ (k' = 16 → t'.x.p.prog.isSome → t'.x.p.cr3 = topOf u t.x.p q) := by
  obtain ⟨f, ef⟩ := Option.isSome_iff_exists.1 I.prog
  have run : ∀ {n' k' t' f'}, Passes u (Elsewhere (topOf u t.x.p q)) t1 n' k' t' → n + n' < 2 ^ 64 → t'.x.p.prog = some f' → k' ≤ 16 ∧ (k' = 16 → t'.x.p.cr3 = topOf u t.x.p q) := fun {n' k' t' f'} Q big ef' => by
    obtain ⟨⟨m1, l, o, s0, c, c1, w, s0', c', Hs, i, P, M, M', _⟩, _, _⟩ := Bg.between means_elsewhere R I Q big ef ef'
    obtain ⟨lv, et⟩ := M.there hq there
    have small := Trap.Entry.UserCode.root_small Hs M.user lv
    rw [et, OneCpu.W_nat small] at P
    obtain ⟨a, b⟩ := Trap.Entry.UserCode.user_typed Hs i lv (low.imp (fun h => M.ip ▸ h) fun h e => h (by rw [et]; exact BitVec.eq_of_toNat_eq (by rw [M.same.cr3, e, OneCpu.W_nat small]))) P M'.user
    exact ⟨a, fun h => by rw [et]; exact BitVec.eq_of_toNat_eq (by rw [M'.same.cr3, b h, OneCpu.W_nat small])⟩
  induction Q with
  | nil => exact fun _ => ⟨Nat.zero_le _, fun h => by cases h⟩
  | @snoc n1 k1 y1 z Q ne g co ih =>
    intro big
    cases ez : z.x.p.prog with
    | some fz => obtain ⟨a, b⟩ := run (Q.snoc ne g co) big ez; exact ⟨a, fun h _ => b h⟩
    | none =>
      rw [begins_none ez]
      exact ⟨(ih (by omega)).1, fun _ h => by first | cases h | (rw [ez] at h; cases h)⟩
/-- **Main theorem, for compiled kernels** -/
theorem Begun.notices (Bg : Begun cf N img p X u y t0) : Notices X img u t0 where
  left := fun R big h g z => Bg.left R big h g z
  timer := fun R big h => Bg.device R big h (.inl rfl)
  port := fun R big h => Bg.device R big h (.inr rfl)
  typed := fun R I hq there low Q big => Bg.typed_ R I hq there low Q big
  typed_awaited := fun R I hq there low Q big => Bg.typed_awaited_ R I hq there low Q big
  turn := fun R I Q big low ev => Bg.turn_ R I Q low ev big
  awaited := fun R I Q big low ev => Bg.awaited_ R I Q low ev big
  unnoticed := fun {n t v t1 n' k' t'} R I Q big h' cr low => by
    obtain ⟨f, ef⟩ := Option.isSome_iff_exists.1 I.prog
    obtain ⟨f', ef'⟩ := Option.isSome_iff_exists.1 h'
    obtain ⟨⟨m1, l, o, s0, c, c1, w, s0', c', Hs, i, P, M, M', _⟩, H, H'⟩ := Bg.between means_elsewhere R I Q big ef ef'
    rw [M.same.cr3] at P
    obtain ⟨a, b, d, q, wh, g⟩ := Trap.Entry.UserCode.user_unnoticed Hs (M.ip ▸ low) i P.along M'.user (by rw [← M.same.cr3, ← M'.same.cr3, cr])
    exact ⟨mirror_resumed M M' ef ef' (fun r _ => a r.val r.isLt) b d, mirror_undisturbed M M' ef ef' H H' wh g⟩
  gives_back := fun {n t t1 n' k' t'} R I Q big h' cr low nr ok => by
    obtain ⟨f, ef⟩ := Option.isSome_iff_exists.1 I.prog
    obtain ⟨f', ef'⟩ := Option.isSome_iff_exists.1 h'
    obtain ⟨⟨m1, l, o, s0, c, c1, w, s0', c', Hs, i, P, M, M', _⟩, H, H'⟩ := Bg.between means_elsewhere R I Q big ef ef'
    rw [M.same.cr3] at P
    have r0 : c.g 0 = 5 := (M.same.regs rax).symm.trans (by rw [nr]; rfl)
    have r5 : (t.x.p.st.g rdi).toNat = c.g 5 := M.same.regs rdi
    obtain ⟨a, b, d, e1, e2, q, wh, g⟩ := Trap.Entry.UserCode.user_gives_back Hs (M.ip ▸ low) r0 i P.along M'.user (by rw [← M.same.cr3, ← M'.same.cr3, cr]) ((M'.same.regs rax).symm.trans (by rw [ok]; rfl))
    refine ⟨mirror_resumed M M' ef ef' (fun r n => d r.val (Nat.pos_of_ne_zero fun e => n (List.mem_singleton.2 (Fin.ext e))) r.isLt) e1 e2, fun N U => ?_, fun va a e N U => ?_, q, M.whose wh, fun va a n o => ?_⟩
    · rw [current_finds H ef U, r5]; exact fun e => a ((M.reads _ _).symm.trans e)
    · rw [current_finds H' ef' U]; exact (M'.reads _ _).trans (b va a (r5 ▸ e))
    · exact mirror_alike M M' ef ef' H H' (g va a (r5 ▸ n) (M.beside wh.1.1 o))
  writes := fun {n t t1 n' k' t'} R I Q big h' cr low nr => by
    obtain ⟨f, ef⟩ := Option.isSome_iff_exists.1 I.prog
    obtain ⟨f', ef'⟩ := Option.isSome_iff_exists.1 h'
    obtain ⟨⟨m1, l, o, s0, c, c1, w, s0', c', Hs, i, P, M, M', wi, _⟩, H, H'⟩ := Bg.between means_elsewhere R I Q big ef ef'
    rw [M.same.cr3] at P
    have r0 : c.g 0 = 7 := (M.same.regs rax).symm.trans (by rw [nr]; rfl)
    have r5 : (t.x.p.st.g rdi).toNat = c.g 5 := M.same.regs rdi
    obtain ⟨⟨w1, ew⟩, z, d, e1, e2, q, wh, g⟩ := Trap.Entry.UserCode.user_writes Hs (M.ip ▸ low) r0 i P.along M'.user (by rw [← M.same.cr3, ← M'.same.cr3, cr])
    refine ⟨BitVec.eq_of_toNat_eq ((M'.same.regs rax).trans z), mirror_resumed M M' ef ef' (fun r n => d r.val (Nat.pos_of_ne_zero fun e => n (List.mem_singleton.2 (Fin.ext e))) r.isLt) e1 e2, mirror_undisturbed M M' ef ef' H H' wh g, w1.filterMap onWire, ?_⟩
    rw [wi, ew, r5, List.filterMap_cons_some (show onWire _ = _ from rfl), Nat.mod_mod]
  reads := fun {n t t1 n' k' t'} R I Q big h' cr low nr => by
    obtain ⟨f, ef⟩ := Option.isSome_iff_exists.1 I.prog
    obtain ⟨f', ef'⟩ := Option.isSome_iff_exists.1 h'
    obtain ⟨⟨m1, l, o, s0, c, c1, w, s0', c', Hs, i, P, M, M', wi, _⟩, H, H'⟩ := Bg.between means_elsewhere R I Q big ef ef'
    rw [M.same.cr3] at P
    have r0 : c.g 0 = 8 := (M.same.regs rax).symm.trans (by rw [nr]; rfl)
    have r5 : (t'.x.p.st.g rdi).toNat = c'.g 5 := M'.same.regs rdi
    obtain ⟨⟨w1, ew⟩, z, d, e1, e2, q, wh, g⟩ := Trap.Entry.UserCode.user_reads Hs (M.ip ▸ low) r0 i P.along M'.user (by rw [← M.same.cr3, ← M'.same.cr3, cr])
    refine ⟨BitVec.eq_of_toNat_eq ((M'.same.regs rax).trans z), mirror_resumed M M' ef ef' (fun r n => ?_) e1 e2, mirror_undisturbed M M' ef ef' H H' wh g, fun lt => ⟨w1.filterMap onWire, ?_⟩⟩
    · have n1 : r ≠ rax := fun e => n (by rw [e]; decide)
      have n2 : r ≠ rdi := fun e => n (by rw [e]; decide)
      exact d r.val (Nat.pos_of_ne_zero fun e => n1 (Fin.ext e)) r.isLt fun e => n2 (Fin.ext e)
    · rw [wi, ew, r5, List.filterMap_cons_some (show onWire (.inp (c'.g 5)) = some (.inp (c'.g 5)) from if_pos (r5 ▸ lt))]
  asks := fun {n t t1 n' k' t'} R I Q big h' cr low nr => by
    obtain ⟨f, ef⟩ := Option.isSome_iff_exists.1 I.prog
    obtain ⟨f', ef'⟩ := Option.isSome_iff_exists.1 h'
    obtain ⟨⟨m1, l, o, s0, c, c1, w, s0', c', Hs, i, P, M, M', wi, _⟩, H, H'⟩ := Bg.between means_elsewhere R I Q big ef ef'
    rw [M.same.cr3] at P
    have r0 : c.g 0 = 9 := (M.same.regs rax).symm.trans (by rw [nr]; rfl)
    have x0 : (t'.x.p.st.g rax).toNat = c'.g 0 := M'.same.regs rax
    obtain ⟨a, a1, q, sh, Rc, ru, st, z, le, d, e1, e2, wh, g⟩ := Trap.Entry.UserCode.user_asks Hs (M.ip ▸ low) r0 i P.along M'.user (by rw [← M.same.cr3, ← M'.same.cr3, cr])
    exact ⟨mirror_resumed M M' ef ef' (fun r n => d r.val (Nat.pos_of_ne_zero fun e => n (List.mem_singleton.2 (Fin.ext e))) r.isLt) e1 e2, mirror_undisturbed M M' ef ef' H H' wh g, x0 ▸ le, a, a1, q, M.visible sh ef, Rc, ru, st, x0.trans z⟩
  sleeps := fun {n t t1 n' k' t'} R I Q big h' cr low nr => by
    obtain ⟨f, ef⟩ := Option.isSome_iff_exists.1 I.prog
    obtain ⟨f', ef'⟩ := Option.isSome_iff_exists.1 h'
    obtain ⟨⟨m1, l, o, s0, c, c1, w, s0', c', Hs, i, P, M, M', wi, ty⟩, H, H'⟩ := Bg.between means_elsewhere R I Q big ef ef'
    rw [M.same.cr3] at P
    have r0 : c.g 0 = 10 := (M.same.regs rax).symm.trans (by rw [nr]; rfl)
    have x0 : (t'.x.p.st.g rax).toNat = c'.g 0 := M'.same.regs rax
    obtain ⟨a, a1, a', q, sh, Rc, ru, st, sh', aw, z, le, rs, why, d, e1, e2, wh, g⟩ := Trap.Entry.UserCode.user_sleeps Hs (M.ip ▸ low) r0 i P.along M'.user (by rw [← M.same.cr3, ← M'.same.cr3, cr])
    exact ⟨mirror_resumed M M' ef ef' (fun r n => d r.val (Nat.pos_of_ne_zero fun e => n (List.mem_singleton.2 (Fin.ext e))) r.isLt) e1 e2, mirror_undisturbed M M' ef ef' H H' wh g, x0 ▸ le, a, a1, a', q, M.visible sh ef, Rc, ru, st, M'.visible sh' ef', aw, x0.trans z, fun e => ty (by obtain ⟨w1, e⟩ := rs (x0 ▸ e); rw [e]; exact List.mem_cons_self), fun e => why (x0 ▸ e)⟩
  same_program := fun {n t n' k' t'} R Q big h h' cr va v N N' U U' e => by
    obtain ⟨f, ef⟩ := Option.isSome_iff_exists.1 h
    obtain ⟨f', ef'⟩ := Option.isSome_iff_exists.1 h'
    obtain ⟨⟨m1, l, o, s0, c, w, s0', c', Hs, P, M, M', _⟩, H, H'⟩ := Bg.later means_lasts R Q big ef ef'
    rw [M.same.cr3] at P
    rw [current_finds H ef U] at e
    rw [current_finds H' ef' U']
    exact (M'.reads va _).trans (Trap.Entry.UserCode.user_same_program Hs M.user P.along M'.user (by rw [← M.same.cr3, ← M'.same.cr3, cr]) ((M.reads va _).symm.trans e))
end
end KernelRuns
#print axioms KernelRuns.Begun.notices
