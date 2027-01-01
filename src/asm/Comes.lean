-- SPDX-License-Identifier: LicenseRef-INRIA-CompCert
/-
  There are paths on which programs run again, on the machine that executes the bytes in its memory, with a processor that remembers translations.

  `Notices` in Notices.lean and `Serves` in Serves.lean say what a program finds when it runs again, and what a process finds when it runs after a message or for the first time.  All of that has a path as a hypothesis: if the machine gets from here to there, then ...  Here it is proved that it can get there.
  So these theorems speak about something in every state that the machine gets to.  What may stand in the way is only that the kernel waits for the serial port; on these paths the port is ready when it is asked, and a device interrupts each other program before it does anything.

    Part 1  compiled code gets on (`Kern.can_come`), and calls `user` first (`Kern.first_call`, `gate_entry`)     Part 3  from one program to the next one, and to a given one
    Part 2  from the machine whose code is a list to this one (`can_tlb`)                                        Part 4  the theorems (`Comes`), and messages and new processes (`Serves.mail_comes`, `Serves.birth_comes`)

  Main theorems: `Begun.comes`, for compiled kernels; `mail_comes`, `birth_comes`.  For the running kernel in the finished file see `KernelComes.lean`.
  This file depends on code under INRIA's non-commercial license (see ../README.md).
-/
import Serves
import Paths
open Evaluate MIR.Cl MIR.Cl.KernelMain MIR.Calls.Paging MIR.Calls.Paging.Process
open CompCert4Lean CompCert4Lean.Common CompCert4Lean.Common.AST CompCert4Lean.Common.Events CompCert4Lean.Common.Memory CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Lib.Integers
open Machine Lower PlainCalls PlainWorld OutsideNums
open Trap.Entry (Cpu Event)
open Trap.Entry.UserCode (ULay Round Hist Called CStep Phase AlongN Idles entry)
open Trap.Entry.Port (PLay Call onWire Uart Own)
open Trap.Entry.Tlb (Uses finds)
open OneCpu (Proc XCode Go Act Can entries)
open TlbBytes (TFull TStep TLeads Held Current past now root)
open Decode (fetch)
set_option maxRecDepth 100000
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace KernelRuns

/-! ## Part 1. Compiled code gets on -/
section
variable {img : Nat → Nat} {X : X86.PMem} {cf : Config.CompilerConfig} {N : Nat} {p : X86.Asm.program} {u : ULay} {y : PLay} {code : XCode} {top : Nat} {rd wr : Word → Bool} {sb : Values.block} {sym ent : AST.ident → Word} {C : Values.block → ptrofs → Word} {cc : Machine.Code}
  {gate : Word → Option AST.external_function} {m0 : mem} {adr0 : Values.block → Word} {b0 b : Proc} {n : Nat} {l : List Round} {o : List Trap.Io} {t : List event}
/-- `user` runs on its way in, or on its way out, and gets to where `Q` holds: `T` is what is known about the instruction, and it isn't the first one.  `inside_leads`, with this in addition -/
theorem inside_can {J : Proc → Prop} {m1 s0 c mem1} (P : OneCpu.Placed u code) {T : Nat → Prop} (nT : ¬ T 48) {Q : Phase → Prop} (I : OneCpu.Inside u 0 X (Trap.image 0 img) pc m1 l o s0 mem1 b c) (L : Trap.Entry.UserCode.Lead u 0 Q (.code s0 c)) (tc : ∀ q, c.mode = .kern q → T q)
    (st : ∀ {q s s'}, s.mode = .kern q → T q → CStep u 0 (.code s0 s) [] (some (.code s0 s')) → ∀ q', s'.mode = .kern q' → T q') (j : ∀ b' c', OneCpu.Inside u 0 X (Trap.image 0 img) pc m1 l o s0 mem1 b' c' → J b') :
    Can J u code (fun b' => b'.port.wire = b.port.wire ∧ ((∃ c', Q (.code s0 c') ∧ OneCpu.Inside u 0 X (Trap.image 0 img) pc m1 l o s0 mem1 b' c') ∨
      ∃ q s c', T q ∧ s.mode = .kern q ∧ CStep u 0 (.code s0 s) [] (some (.back s0 c')) ∧ OneCpu.Back u 0 X (Trap.image 0 img) pc m1 l o s0 mem1 b' c')) 0 b := by
  generalize e : Phase.code s0 c = ph at L
  induction L generalizing b c with
  | here q => subst e; exact .here ⟨rfl, .inl ⟨c, q, I⟩⟩
  | @step _ _ q md _ _ k ih =>
    cases e
    have Th := I.there; have Ps := I.pos
    unfold OneCpu.There at Th; rw [md] at Th Ps
    obtain ⟨pn, ip, _⟩ := Th
    refine .step (e' := 0) (d := b.port) (Trap.Entry.Port.Own.refl _) pn (j _ _ I) (I.safe P).1 (I.safe P).2 (fun b' g => ?_) ?_
    · have w := inside_wire P I g
      rcases I.go P g with ⟨c', g, I'⟩ | ⟨c', g, B⟩
      · exact (ih _ g I' (st md (tc _ md) g) rfl).imp fun _ h => ⟨h.1.trans w, h.2⟩
      · exact .here ⟨w, .inr ⟨q, _, c', tc _ md, md, g, B⟩⟩
    · unfold entries
      rw [if_neg fun h => nT (by have := OneCpu.entry_only P Ps.lt (ip.symm.trans h.2); subst this; exact tc _ md)]
      exact Nat.le_refl _
/-- while a program runs, in the other model -/
theorem inside_runs {m1 s0 c mem1} (I : OneCpu.Inside u 0 X (Trap.image 0 img) pc m1 l o s0 mem1 b c) (md : c.mode = .user) : b.prog.isSome := (runs_iff I.there).2 md
/-- **`user` gets from its first instruction to a program**, and it is there only once -/
theorem entry_can {J : Proc → Prop} {m1 s0 c mem1} (P : OneCpu.Placed u code) {q : Nat} (md : c.mode = .kern q) (h : 48 ≤ q) (I : OneCpu.Inside u 0 X (Trap.image 0 img) pc m1 l o s0 mem1 b c) (j : ∀ b' c', OneCpu.Inside u 0 X (Trap.image 0 img) pc m1 l o s0 mem1 b' c' → J b') :
    Can J u code (fun b' => b'.prog.isSome) 1 b := by
  have go : ∀ {b c}, OneCpu.Inside u 0 X (Trap.image 0 img) pc m1 l o s0 mem1 b c → (∀ q, c.mode = .kern q → 48 < q) → Can J u code (fun b' => b'.prog.isSome) 0 b := fun {b c} I tc => by
    refine (inside_can (T := fun q => 48 < q) P (by decide) I (Trap.Entry.UserCode.user_ends I.hist) tc (fun {q s s'} m lt g q' e => ?_) j).imp fun b' h => ?_
    · obtain ⟨_, e1, h⟩ := OneCpu.after_step m (by omega) g
      cases e1
      rcases h with h | ⟨_, h, l⟩
      · rw [h] at e; cases e
      · rw [h] at e; cases e; exact l
    · obtain ⟨_, ⟨c', q, I'⟩ | ⟨_, _, _, lt, m, g, _⟩⟩ := h
      · rcases q with ⟨s', e, md⟩ | ⟨s', e⟩
        · cases e; exact inside_runs I' md
        · cases e
      · obtain ⟨_, e, _⟩ := OneCpu.after_step m (by omega) g
        cases e
  have Th := I.there
  unfold OneCpu.There at Th; rw [md] at Th
  refine .step (e' := 0) (d := b.port) (Trap.Entry.Port.Own.refl _) Th.1 (j _ _ I) (I.safe P).1 (I.safe P).2 (fun b' g => ?_) (by unfold entries; split <;> omega)
  rcases I.go P g with ⟨c', g, I'⟩ | ⟨c', g, _⟩
  · refine go I' fun q' e => ?_
    obtain ⟨_, e1, h⟩ := OneCpu.after_step md h g
    cases e1
    rcases h with h | ⟨_, h, l⟩
    · rw [h] at e; cases e
    · rw [h] at e; cases e; exact l
  · obtain ⟨_, e, _⟩ := OneCpu.after_step md h g
    cases e
variable [End] (Ck : Checks cf N img p) (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (A : BootedAt X u y code p N top rd wr sb sym ent C cc gate m0 adr0 b0)
include Ck hi A
omit Ck hi in
/-- `putc`, `getc` or `rest` returns, if the port is kind -/
theorem kern_io {b1 b md c} {k : Call} (K : Kern X img u N top rd wr sb C cc gate b0 n l o t b1) (big : n ≤ 2 ^ 64) (on_ : Trap.Entry.Port.Roomy u (b1.st.g 7).toNat) (D : OneCpu.Doing y u 0 (OneCpu.shown b1 X (heap img u b1) md) b1.port.wire k b1.st.mem b c) :
    Can (Mid X img u y N top rd wr sb C cc gate b0) u code (fun b' => ∃ c', OneCpu.Did u 0 (OneCpu.shown b1 X (heap img u b1) md) b1.port.wire k b1.st.mem b' c') 0 b :=
  OneCpu.io_can A.user_ A.io A.tab K.calm.cr3 on_ (fun _ _ D => .io K big on_ D) D
/-- **At the start** neither the end nor the port is what compiled code gets to: the first that it calls is `user` -/
theorem Kern.first (K : Kern X img u N top rd wr sb C cc gate b0 n [] [] t b) (big : n ≤ 2 ^ 64) (h : b.ip = stop ∨ gate b.ip = some userF ∨ gate b.ip = some putF ∨ gate b.ip = some getF ∨ gate b.ip = some restF) : gate b.ip = some userF := by
  have no : ∀ {k : Call}, (gate b.ip = some putF ∧ (∃ c, k = .put c) ∨ gate b.ip = some getF ∧ k = .get ∨ gate b.ip = some restF ∧ k = .rest) →
      OneCpu.Doing y u 0 (OneCpu.shown b X (heap img u b) (.kern k.start)) b.port.wire k b.st.mem b (OneCpu.shown b X (heap img u b) (.kern k.start)) → Trap.Entry.Port.Roomy u (b.st.g 7).toNat → False := fun {k} h D on_ => by
    obtain ⟨b', c', D'⟩ := (kern_io A K big on_ D).exists
    obtain ⟨e, x, _, K'⟩ := K.answered Ck hi A big on_ D' h
    have := K'.due Ck hi A big
    exact absurd this (by show ¬ 1 ≤ 0; decide)
  rcases h with z | h | h | h | h
  · exfalso
    obtain ⟨U, law, D, g, _⟩ := K.world Ck hi A big
    obtain ⟨_, k⟩ := Ck.on_cpu A.ready A.own law hi (CRun.imp (fun _ _ _ _ x => x.1) g)
    obtain ⟨b1, _⟩ := k z
    obtain ⟨_, _, _, _, G⟩ := Ck.compiled
    obtain ⟨m2, B, ⟨t2, s2, e, S, c⟩ | ⟨_, e, _⟩⟩ := kernel_asm G law hi (by decide) b1
    · injection e with e1 _
      subst e1
      have St := S.story
      rw [K.calls_, K.ios_] at St
      generalize e1 : events 0 [] = ev at St
      generalize ([] : List Trap.Io) = os at St
      cases St with
      | nil =>
        obtain ⟨_, q, r, _⟩ := Trap.boot_runs B (by decide)
        exact absurd (r.2.symm.trans c) (Nat.succ_ne_zero _)
      | cons => cases e1
    · cases e
  · exact h
  · obtain ⟨D, on_⟩ := K.enter_io Ck hi A big (k := .put 0) (.inl ⟨h, rfl⟩)
    exact (no (.inl ⟨h, _, rfl⟩) D on_).elim
  · obtain ⟨D, on_⟩ := K.enter_io Ck hi A big (k := .get) (.inr (.inl ⟨h, rfl⟩))
    exact (no (.inr (.inl ⟨h, rfl⟩)) D on_).elim
  · obtain ⟨D, on_⟩ := K.enter_io Ck hi A big (k := .rest) (.inr (.inr ⟨h, rfl⟩))
    exact (no (.inr (.inr ⟨h, rfl⟩)) D on_).elim
omit [End] Ck hi A in
theorem Along.exists {I Q : Proc → Prop} (h : Along I u code Q b) : ∃ b', Q b' := by
  induction h with
  | here q => exact ⟨_, q⟩
  | step _ _ x _ ih => obtain ⟨b', g⟩ := x; exact ih b' g
omit [End] Ck hi A in
/-- where compiled code gets to in the model of `Machine.lean` it is at the end or at a call -/
theorem gate_ends [End] (A : BootedAt X u y code p N top rd wr sb sym ent C cc gate m0 adr0 b0) {O : Outside} (z : Machine.St × Word) (h : z.2 = End.stop ∨ ∃ ef, gate z.2 = some ef ∧ ∃ t s', O ef z.1 t s') : ¬ ∃ z', Machine.Step rd wr cc z z' := fun ⟨z', q⟩ => by
  cases q with
  | go c _ =>
    rcases h with h | ⟨ef, h, _⟩
    · have h : _ = stop := h
      subst h; cases c.symm.trans A.ready.gates.stop.1
    · cases c.symm.trans (A.ready.gates.no_code _ _ h)
omit Ck hi in
/-- the state in which the kernel begins -/
theorem kern_start : ∃ t, Kern X img u N top rd wr sb C cc gate b0 0 [] [] t b0 := by
  have T : KTab (OneCpu.tabs b0.st.mem) := by
    have key : ∀ k, 2095104 ≤ k → k < 2096640 → OneCpu.tabs b0.st.mem k = X k := fun k h1 h2 => by
      unfold OneCpu.tabs; rw [if_pos (by omega)]; exact A.tables k h1 h2
    exact ⟨(key _ (by omega) (by omega)).trans A.tab.top, (key _ (by omega) (by omega)).trans A.tab.l3, fun i hi => (key _ (by omega) (by omega)).trans (A.tab.l2 i hi), fun i hi n => (key _ (by omega) (by omega)).trans (A.tab.no3 i hi n), fun i hi n => (key _ (by omega) (by omega)).trans (A.tab.no4 i hi n)⟩
  refine ⟨[], ⟨A.prog, A.cr3, T⟩, A.df, A.tables, rfl, rfl, fun U _ => ?_, .inl rfl, Nat.le_refl _, (List.append_nil _).symm, A.idt⟩
  unfold Way1; rw [A.ip]; exact .nil
/-- **Compiled code calls `user` at its first instruction**; so no instruction of compiled code is there -/
theorem gate_entry : gate (W (u.int.loc entry)) = some userF := by
  obtain ⟨t, K⟩ := kern_start A
  obtain ⟨U, _, _, _, S⟩ := K.world Ck hi A (Nat.zero_le _)
  obtain ⟨b', h⟩ := (Kern.to_call Ck hi A (Q := fun b' => gate b'.ip = some userF) (Nat.zero_le _) (fun b K h => .here (K.first Ck hi A (Nat.zero_le _) h)) S (gate_ends A) rfl K).exists
  rwa [(A.gates _ _ h).1 rfl] at h
/-- `Kern.to_call`, on a path that is counted: compiled code gets to the next call or to the end -/
theorem Kern.can_call {Q : Proc → Prop} {e : Nat} (big : n ≤ 2 ^ 64) (i : ∀ b, Kern X img u N top rd wr sb C cc gate b0 n l o t b → (b.ip = stop ∨ gate b.ip = some userF ∨ gate b.ip = some putF ∨ gate b.ip = some getF ∨ gate b.ip = some restF) → Can (Mid X img u y N top rd wr sb C cc gate b0) u code Q e b)
    {P : Machine.St × Word → Prop} {z} (L : Lower.Leads rd wr cc P z) : (∀ z, P z → ¬ ∃ z', Machine.Step rd wr cc z z') → ∀ {b}, (b.st, b.ip) = z → Kern X img u N top rd wr sb C cc gate b0 n l o t b → Can (Mid X img u y N top rd wr sb C cc gate b0) u code Q e b := by
  have ge := gate_entry Ck hi A
  intro no
  induction L with
  | here q =>
    intro b e K
    subst e
    rcases K.next Ck hi A big with h | h
    · exact i b K h
    · exact absurd h (no _ q)
  | step h _ ih =>
    intro b e K
    subst e
    obtain ⟨a, n, k⟩ := K.ran A h
    refine .step (d := b.port) (Trap.Entry.Port.Own.refl _) K.calm.prog (.kern K big) n a (fun b' g => ih _ (k b' g).2 rfl (k b' g).1) ?_
    have e0 : entries u b = 0 := if_neg fun x => by
      obtain ⟨_, h⟩ := h
      cases h with
      | go c _ =>
        have c : cc b.ip = _ := c
        rw [x.2, A.ready.gates.no_code _ _ ge] at c; cases c
    rw [e0, Nat.zero_add]; exact Nat.le_refl _
/-- **Compiled code gets to a program, or to its end, if the port is kind**; and `user` is entered once at most -/
theorem Kern.can_come : ∀ (d : Nat) {l o t b}, talkIn l ≤ o.length + d → Kern X img u N top rd wr sb C cc gate b0 n l o t b → n ≤ 2 ^ 64 → Can (Mid X img u y N top rd wr sb C cc gate b0) u code (fun b' => b'.prog.isSome ∨ Ended b') 1 b := by
  intro d
  induction d with
  | zero | succ d ih =>
    intro l o t b le K big
    obtain ⟨U, _, _, _, S⟩ := K.world Ck hi A big
    refine Kern.can_call Ck hi A big (fun b K h => ?_) S (gate_ends A) rfl K
    have io : ∀ {k : Call}, (gate b.ip = some putF ∧ (∃ c, k = .put c) ∨ gate b.ip = some getF ∧ k = .get ∨ gate b.ip = some restF ∧ k = .rest) →
        OneCpu.Doing y u 0 (OneCpu.shown b X (heap img u b) (.kern k.start)) b.port.wire k b.st.mem b (OneCpu.shown b X (heap img u b) (.kern k.start)) → Trap.Entry.Port.Roomy u (b.st.g 7).toNat → Can (Mid X img u y N top rd wr sb C cc gate b0) u code (fun b' => b'.prog.isSome ∨ Ended b') 1 b := fun {k} h D on_ => by
      refine ((kern_io A K big on_ D).bind (e' := 1) fun b' q => ?_).more (Nat.le_refl _)
      obtain ⟨c', D'⟩ := q
      obtain ⟨e, x, _, K'⟩ := K.answered Ck hi A big on_ D' h
      have := K'.due Ck hi A big
      rw [List.length_append, List.length_singleton] at this
      first
        | exact ih (by rw [List.length_append, List.length_singleton]; omega) K' big
        | omega
    rcases h with h | h | h | h | h
    · exact .here (.inr ⟨K.calm.prog, h⟩)
    · obtain ⟨m1, I, _⟩ := K.enter Ck hi A big h
      exact (entry_can A.user_ (q := 48) rfl (Nat.le_refl _) I fun _ _ I => .user K big I).imp fun _ q => .inl q
    · obtain ⟨D, on_⟩ := K.enter_io Ck hi A big (k := .put 0) (.inl ⟨h, rfl⟩)
      exact io (.inl ⟨h, _, rfl⟩) D on_
    · obtain ⟨D, on_⟩ := K.enter_io Ck hi A big (k := .get) (.inr (.inl ⟨h, rfl⟩))
      exact io (.inr (.inl ⟨h, rfl⟩)) D on_
    · obtain ⟨D, on_⟩ := K.enter_io Ck hi A big (k := .rest) (.inr (.inr ⟨h, rfl⟩))
      exact io (.inr (.inr ⟨h, rfl⟩)) D on_
/-- **The first program does run** -/
theorem can_begin : Can (Mid X img u y N top rd wr sb C cc gate b0) u code (fun b' => b'.prog.isSome) 1 b0 := by
  obtain ⟨t, K⟩ := kern_start A
  obtain ⟨U, _, _, _, S⟩ := K.world Ck hi A (Nat.zero_le _)
  refine Kern.can_call Ck hi A (Nat.zero_le _) (fun b K h => ?_) S (gate_ends A) rfl K
  obtain ⟨m1, I, _⟩ := K.enter Ck hi A (Nat.zero_le _) (K.first Ck hi A (Nat.zero_le _) h)
  exact entry_can A.user_ (q := 48) rfl (Nat.le_refl _) I fun _ _ I => .user K (Nat.zero_le _) I
/-- **From everywhere** the machine can get to a program or to the end -/
theorem Stage.can (S : Stage X img u y N top rd wr sb C cc gate b0 n b) (big : n ≤ 2 ^ 64) : Can (Mid X img u y N top rd wr sb C cc gate b0) u code (fun b' => b'.prog.isSome ∨ Ended b') 1 b := by
  cases S with
  | @kern l _ _ K => exact K.can_come Ck hi A (talkIn l) (Nat.le_add_left _ _) big
  | @io l o t b1 md c k K h on_ D =>
    refine ((kern_io A K big on_ D).bind (e' := 1) fun b' q => ?_).more (Nat.le_refl _)
    obtain ⟨c', D'⟩ := q
    obtain ⟨e, x, _, K'⟩ := K.answered Ck hi A big on_ D' h
    exact K'.can_come Ck hi A _ (Nat.le_add_left _ _) big
  | @user l o t b1 n1 m1 s0 c K a h S I w =>
    have j : ∀ b' c', OneCpu.Inside u 0 X (Trap.image 0 img) pc m1 l o s0 b1.st.mem b' c' → Mid X img u y N top rd wr sb C cc gate b0 b' := fun _ _ I => .user K (by omega) I
    cases md : c.mode with
    | user => exact .here (.inl (inside_runs I md))
    | halted => have Th := I.there; unfold OneCpu.There at Th; rw [md] at Th; cases Th
    | kern q =>
      by_cases lt : 48 ≤ q
      · exact (entry_can A.user_ md lt I j).imp fun _ q => .inl q
      · refine ((inside_can (T := fun q => q < 48) A.user_ (by decide) I (Trap.Entry.UserCode.user_ends I.hist) (fun q' e => ?_) (fun {q s s'} m lt g q' e => ?_) j).bind (e' := 1) fun b' h' => ?_).more (Nat.le_refl _)
        · rw [md] at e; cases e; omega
        · obtain ⟨_, h, l⟩ := OneCpu.before_step m lt g
          rw [h] at e; cases e; exact l
        · obtain ⟨w', ⟨c', q, I'⟩ | ⟨_, _, c', _, _, _, B'⟩⟩ := h'
          · rcases q with ⟨s', e, md⟩ | ⟨s', e⟩
            · cases e; exact .here (.inl (inside_runs I' md))
            · cases e
          · have K' := (K.returned Ck hi A (by omega) h B' S (w'.trans w)).more a
            exact K'.can_come Ck hi A _ (Nat.le_add_left _ _) big
end

/-! ## Part 2. On the machine that decodes its memory, and remembers -/
section
variable {cf : Config.CompilerConfig} {N : Nat} {img : Nat → Nat} {p : X86.Asm.program} {X : X86.PMem} {u : ULay} {y : PLay} {code : XCode} {top : Nat} {rd wr : Word → Bool} {sb : Values.block} {sym ent : AST.ident → Word} {C : Values.block → ptrofs → Word}
  {cc : Machine.Code} {gate : Word → Option AST.external_function} {m0 : mem} {adr0 : Values.block → Word} {K : Word → Prop} {A : StartUp.Book} {m : Word → BitVec 8} {t0 t t1 t2 t' : TFull} {n n' k n1 k1 k' q : Nat} {P P' : Proc → Proc → Prop} {e : Event}
/-- the same state with another port -/
abbrev other (t : TFull) (d : Uart) : TFull := ⟨t.x.uart d, t.old⟩
/-- what the machine can do if the port has done something first, it can do -/
theorem tstep_other {d : Uart} {z : TFull} (o : Trap.Entry.Port.Own t.x.p.port d) (g : TStep (other t d) (some z)) : TStep t (some z) := by
  generalize ez : some z = oz at g
  cases g with
  | step h =>
    cases ez
    generalize ey : some _ = oy at h
    cases h with
    | mk o' h => subst ey; exact .step (.mk (o.trans o') h)
  | write o' h U => cases ez; exact .write (o.trans o') h U
  | _ => cases ez
/-- on these steps no program does anything -/
def Quiet (_ _ : Proc) : Prop := False
variable [End]
theorem Passes.trans (a : Passes u P t1 n k t2) (b : Passes u P t2 n1 k1 t') : Passes u P t1 (n + n1) (k + k1) t' := by
  induction b with
  | nil => exact a
  | snoc _ ne g co ih => rw [← Nat.add_assoc, ← Nat.add_assoc]; exact ih.snoc ne g co
theorem Passes.imp (a : Passes u P t1 n k t2) (i : ∀ y z, P y z → P' y z) : Passes u P' t1 n k t2 := by
  induction a with
  | nil => exact .nil
  | snoc _ ne g co ih => exact ih.snoc ne g fun h => i _ _ (co h)
/-- **What the machine whose code is a list can get to, this one can**, by a path that is counted -/
theorem can_tlb {J Q : Proc → Prop} {R : TFull → Prop} {e : Nat} {b : Proc} (h : Can J u code Q e b) (stop_ : code stop = none)
    (st : ∀ t : TFull, J t.x.p → R t → ¬ Go u code t.x.p none → (∀ o, TStep t o → ∃ o', Go u code t.x.p o' ∧ o = o'.map fun b => t.to (t.x.with b)) ∧ ((∃ b', Go u code t.x.p (some b')) → ∃ y, TStep t (some y)))
    (kp : ∀ (t : TFull) b', J t.x.p → R t → Go u code t.x.p (some b') → R (t.to (t.x.with b'))) (pt : ∀ (t : TFull) d, R t → R (other t d)) :
    ∀ t : TFull, t.x.p = b → R t → ∃ n' k' t', Passes u Quiet t n' k' t' ∧ n' ≤ e ∧ Q t'.x.p ∧ (t.x.p.prog = none → k' = if t'.x.p.prog.isSome then 1 else 0) ∧ (t.x.p.prog.isSome → k' = 0) := by
  induction h with
  | here q => intro t e r; subst e; exact ⟨0, 0, t, .nil, Nat.zero_le _, q, fun h => by rw [h]; rfl, fun _ => rfl⟩
  | @step e e' b d o pn j n x a le ih =>
    intro t et r; subst et
    obtain ⟨s1, s2⟩ := st (other t d) j (pt t d r) n
    obtain ⟨z, g⟩ := s2 x
    obtain ⟨o', g', q⟩ := s1 _ g
    cases o' with
    | none => cases q
    | some b' =>
      cases q
      obtain ⟨n2, k2, t2, Ps, le2, q2, k0, k3⟩ := ih b' g' _ rfl (kp (other t d) b' j (pt t d r) g')
      have ne : ¬ Ended t.x.p := fun E => ended_stops stop_ (b := (other t d).x.p) E g'
      refine ⟨_, _, t2, (Passes.nil.snoc ne (tstep_other o g) fun h => by rw [pn] at h; cases h).trans Ps, ?_, q2, fun _ => ?_, fun h => by rw [pn] at h; cases h⟩
      · rw [Nat.zero_add]
        exact Nat.le_trans (Nat.add_le_add_left le2 _) le
      · rw [Nat.zero_add]
        cases eb : b'.prog with
        | none =>
          rw [begins_none (show (TFull.to (other t d) ((other t d).x.with b')).x.p.prog = none from eb), Nat.zero_add]; exact k0 eb
        | some f =>
          have h2 : b'.prog.isSome := by rw [eb]; rfl
          have : begins t.x.p b' = 1 := if_pos ⟨pn, h2⟩
          show begins t.x.p b' + k2 = _
          rw [this, k3 h2]
          cases Ps with
          | nil => exact (if_pos h2).symm
          | snoc P1 _ _ co =>
            -- the program would have to do something
            exfalso
            have : ∀ {n k t''}, Passes u Quiet ((other t d).to ((other t d).x.with b')) n k t'' → t''.x.p.prog.isSome := fun Q => by
              induction Q with
              | nil => exact h2
              | snoc _ _ _ co ih => exact (co ih).elim
            exact co (this P1)
/-- the same for the running kernel: what `Fits.tlb` asks for holds on the way -/
theorem can_tlb' {Q : Proc → Prop} {e : Nat} {b : Proc} (Ck : Checks cf N img p) (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (B : BootedAt X u y code p N top rd wr sb sym ent C cc gate m0 adr0 t0.x.p) (Rm : Rom u wr K) (F : Reads code K m) (Fi : Fits A u K m)
    (h : Can (Mid X img u y N top rd wr sb C cc gate t0.x.p) u code Q e b) (t : TFull) (et : t.x.p = b) (s : Kept A K m t.x ∧ Held t.x.p t.old ∧ t.old (now t.x.p)) :
    ∃ n' k' t', Passes u Quiet t n' k' t' ∧ n' ≤ e ∧ Q t'.x.p ∧ (t.x.p.prog = none → k' = if t'.x.p.prog.isSome then 1 else 0) ∧ (t.x.p.prog.isSome → k' = 0) := by
  have ag : ∀ t : TFull, Mid X img u y N top rd wr sb C cc gate t0.x.p t.x.p → Kept A K m t.x → t.x.p.prog = none → ∀ r, code t.x.p.ip = some r → fetch t.x.p t.x.p.ip = some r := fun t M s _ r c => F t.x.p (M.free B.tab) s.same _ r c
  exact can_tlb (R := fun t => Kept A K m t.x ∧ Held t.x.p t.old ∧ t.old (now t.x.p)) h B.stop
    (fun t M s n => Fi.tlb s.1 (M.free B.tab) (ag t M s.1) s.2.1 M.runs n)
    (fun t b' M s g => ⟨⟨fun a k => (M.keeps Ck hi B Rm g a k).trans (s.1.same a k), ⟨s.1.regs.gdt, s.1.regs.tss, s.1.regs.pic1, s.1.regs.pic2⟩⟩, M.held Ck hi B s.2.1 (fun nl q r k c => nl ⟨q, r, k, ag t M s.1 q _ c⟩) g, .inl rfl⟩)
    (fun t d s => ⟨⟨s.1.same, ⟨s.1.regs.gdt, s.1.regs.tss, s.1.regs.pic1, s.1.regs.pic2⟩⟩, ⟨s.2.1.kern, s.2.1.user⟩, s.2.2⟩) t et s
/-- **From every state that a run gets to, there is a path to a program, or to the end**, on which no program does anything and `user` is entered once at most -/
theorem Begun.next_ (Bg : Begun cf N img p X u y t0) (R : RunsT u t0 n t) (big : n ≤ 2 ^ 64) : ∃ n' k' t', Passes u Quiet t n' k' t' ∧ n' ≤ 1 ∧ (t'.x.p.prog.isSome ∨ Ended t'.x.p) ∧ (t.x.p.prog = none → k' = if t'.x.p.prog.isSome then 1 else 0) := by
  obtain ⟨Ck, hi, B, Rm, F, Fi, s, H, n0⟩ := Bg
  obtain ⟨R', s'⟩ := tlb_runs Ck hi B Rm F Fi s H n0 R big
  obtain ⟨n', k', t', Ps, a, b, c, _⟩ := can_tlb' Ck hi B Rm F Fi ((R'.inv Ck hi B big).can Ck hi B big) t rfl s'
  exact ⟨n', k', t', Ps, a, b, c⟩
/-- **From the first instruction of compiled code there is a path to the first program** -/
theorem Begun.starts_ (Bg : Begun cf N img p X u y t0) : ∃ n' k' t', Passes u Quiet t0 n' k' t' ∧ n' ≤ 1 ∧ t'.x.p.prog.isSome := by
  obtain ⟨Ck, hi, B, Rm, F, Fi, s, H, n0⟩ := Bg
  obtain ⟨n', k', t', Ps, a, b, _⟩ := can_tlb' Ck hi B Rm F Fi (can_begin Ck hi B) t0 rfl ⟨s, H, n0⟩
  exact ⟨n', k', t', Ps, a, b⟩

/-! ## Part 3. From one program to the next one, and to a given one -/
/-- **A program can be interrupted by its own `int`, or by an exception, at any moment**; the port does nothing on its own meanwhile -/
theorem Begun.interrupts_ (Bg : Begun cf N img p X u y t0) (R : RunsT u t0 n t) (big : n < 2 ^ 64) (h : t.x.p.prog.isSome) (ok : e.ok) (c : t.x.comes e) : ∃ t1, Interrupted u t e t1 ∧ t1.x.p.port = t.x.p.port := by
  obtain ⟨Ck, hi, B, Rm, F, Fi, s, H, n0⟩ := Bg
  obtain ⟨R', s⟩ := tlb_runs Ck hi B Rm F Fi s H n0 R (by omega)
  have Mi := (R'.inv Ck hi B (by omega)).mid (by omega)
  have V := Mi.free B.tab
  have S := Fi.set s.1 V
  obtain ⟨f, ef⟩ := Option.isSome_iff_exists.1 h
  have g : StartUp.Step t.x _ := .mk (d := t.x.p.port) (Trap.Entry.Port.Own.refl _) (.event (x := t.x.uart t.x.p.port) (f := f) (e := e) (cs := 0) (ss := 0) (err := 0) ef c)
  rw [show (t.x.uart t.x.p.port).enter f e 0 0 0 = some (OneCpu.Proc.deliver u t.x.p f e 0 0 0) from StartUp.enter_is S (Mi.usual h) V ok] at g
  exact ⟨_, ⟨.step g, f, t.x.p.port, 0, 0, 0, ef, Trap.Entry.Port.Own.refl _, ok, rfl⟩, rfl⟩
/-- **A program can be interrupted at any moment**, by its own `int`, by an exception, by the timer or by the serial port: so there is such a step -/
theorem Begun.interrupts (Bg : Begun cf N img p X u y t0) (R : RunsT u t0 n t) (big : n < 2 ^ 64) (h : t.x.p.prog.isSome) (ok : e.ok) (hv : ∀ v, e = .irq v → v = 32 ∨ v = 36) : ∃ t1, Interrupted u t e t1 := by
  cases e with
  | irq v => exact Bg.device R big h (hv v rfl)
  | int n => exact (Bg.interrupts_ R big h ok ok).imp fun _ => And.left
  | exc v => exact (Bg.interrupts_ R big h ok ok).imp fun _ => And.left
/-- **The interrupt `e` of the program that runs in `b` doesn't end the process `q`**: that is another one; or `q` is at an address in the lower half, and `e` comes from a device, or is a system call, but not the one for the end -/
def Spares (u : ULay) (b : Proc) (e : Event) (q : Nat) : Prop := b.cr3 ≠ topOf u b q ∨ b.ip.toNat < 2 ^ 47 ∧ ((∃ v, e = .irq v) ∨ e = .int 128 ∧ b.st.g rax ≠ 6)
omit [End] in
theorem Mirror.spares {b : Proc} {f : Word} {c : Cpu} (M : Mirror X u b f c) (h : Spares u b e q) (et : topOf u b q = W (cr3 0 c.h q * 4096)) (small : cr3 0 c.h q * 4096 < 2 ^ 64) : ¬ Trap.Ended e.why c.reg ∨ c.cr3 ≠ cr3 0 c.h q * 4096 := by
  rcases h with h | ⟨low, h⟩
  · exact .inr fun x => h (by rw [et]; exact BitVec.eq_of_toNat_eq (by rw [M.same.cr3, x, OneCpu.W_nat small]))
  · have low : c.ip < 2 ^ 47 := M.ip ▸ low
    rcases h with ⟨v, rfl⟩ | ⟨rfl, n6⟩
    · exact .inl (Trap.Entry.irq_goes_on v low)
    · refine .inl ?_
      have : c.g 0 ≠ 6 := fun x => n6 (BitVec.eq_of_toNat_eq ((M.same.regs rax).trans x))
      show ¬ ((2 ≤ 0 ∧ 0 ≠ 3) ∨ 2 ^ 47 ≤ c.ip ∨ 0 = 0 ∧ c.g 0 = 6)
      omega
/-- if CR3 names the page tables of `q`, it is the process that runs -/
theorem Begun.who_ (Bg : Begun cf N img p X u y t0) (R : RunsT u t0 n t) (big : n < 2 ^ 64) (h : t.x.p.prog.isSome) (pr : Present u t.x.p q) (e : t.x.p.cr3 = topOf u t.x.p q) : Who u t.x.p q := by
  obtain ⟨f, ef⟩ := Option.isSome_iff_exists.1 h
  obtain ⟨⟨m1, l, o, s0, c, w, s0', c', Hs, P, M, M', _⟩, _, _⟩ := Bg.later (means_idle (Q := fun _ => False)) R .nil big ef ef
  obtain ⟨lv, et⟩ := M.there pr.1 pr.2
  have small := Trap.Entry.UserCode.root_small Hs M.user lv
  exact M.whose ⟨lv, by rw [← M.same.cr3, e, et, OneCpu.W_nat small]⟩
/-- **A process that waits is there, with its page tables where they were** -/
theorem Begun.stays_ (Bg : Begun cf N img p X u y t0) (R : RunsT u t0 n t) (I : Interrupted u t e t1) (pr : Present u t.x.p q) (sp : Spares u t.x.p e q) (Q : Passes u (Elsewhere (topOf u t.x.p q)) t1 n' k' t') (big : n + n' < 2 ^ 64) (h' : t'.x.p.prog.isSome) :
    Present u t'.x.p q ∧ topOf u t'.x.p q = topOf u t.x.p q := by
  obtain ⟨f, ef⟩ := Option.isSome_iff_exists.1 I.prog
  obtain ⟨f', ef'⟩ := Option.isSome_iff_exists.1 h'
  obtain ⟨⟨m1, l, o, s0, c, c1, w, s0', c', Hs, i, P, M, M', _⟩, _, _⟩ := Bg.between means_elsewhere R I Q big ef ef'
  obtain ⟨lv, et⟩ := M.there pr.1 pr.2
  have small := Trap.Entry.UserCode.root_small Hs M.user lv
  have sp := M.spares sp et small
  rw [et, OneCpu.W_nat small] at P
  obtain ⟨a, b⟩ := Trap.Entry.UserCode.user_there Hs i lv sp P M'.user
  have e := M'.word (i := 131076 + q) (by have := pr.1; omega)
  rw [show 0 + (131076 + q) = 0 + 131076 + q by omega] at e
  have pr' : kword u t'.x.p (131076 + q) ≠ 0 := by rw [e]; exact a.2
  exact ⟨⟨pr.1, pr'⟩, by rw [(M'.there pr.1 pr').2, b, et]⟩
/-- **... and the kernel doesn't come to its end** -/
theorem Begun.open_ (Bg : Begun cf N img p X u y t0) (R : RunsT u t0 n t) (I : Interrupted u t e t1) (pr : Present u t.x.p q) (sp : Spares u t.x.p e q) (Q : Passes u (Elsewhere (topOf u t.x.p q)) t1 n' k' t') (big : n + n' < 2 ^ 64) : ¬ Ended t'.x.p := fun E => by
  obtain ⟨f, ef⟩ := Option.isSome_iff_exists.1 I.prog
  have R1 := runsT_prog R I.prog I.1
  obtain ⟨Ck, hi, B, Rm, F, Fi, s, H, n0⟩ := Bg
  obtain ⟨m1, l, o, s0, c, c1, Hs, i, M, _, F1⟩ := follow_event Ck hi B means_elsewhere (tlb_runs Ck hi B Rm F Fi s H n0 R (by omega)).1 ef I.2 (Q.paths Ck hi B Rm F Fi s H n0 R1 (by omega)) (by omega)
  cases F1 with
  | user K _ _ _ I' _ _ => exact absurd (I'.safe B.user_).2.choose_spec (ended_stops B.stop E)
  | io K _ on_ D _ _ => exact absurd (D.safe B.io B.tab K.calm.cr3 on_).2.choose_spec (ended_stops B.stop E)
  | kern K H' Al =>
    obtain ⟨h, g⟩ := K.stops Ck hi B (by omega) E.2 H'
    obtain ⟨lv, et⟩ := M.there pr.1 pr.2
    have small := Trap.Entry.UserCode.root_small Hs M.user lv
    have sp := M.spares sp et small
    rw [et, OneCpu.W_nat small] at Al
    exact Trap.Entry.UserCode.user_open Hs i lv sp Al g
/-- on these steps the process `q`, with its page tables at `c`, doesn't run: `Elsewhere`, as `Notices` says it, and `Idle`, as `Serves` does -/
def Waiting (u : ULay) (c : Word) (q : Nat) (b b' : Proc) : Prop := Elsewhere c b b' ∧ Idle u (· = q) b b'
/-- the two mean the same -/
theorem Begun.waiting_ (Bg : Begun cf N img p X u y t0) (R : RunsT u t0 n t) (I : Interrupted u t e t1) (pr : Present u t.x.p q) (sp : Spares u t.x.p e q) (Q : Passes u (Elsewhere (topOf u t.x.p q)) t1 n' k' t') : n + n' < 2 ^ 64 → Passes u (Waiting u (topOf u t.x.p q) q) t1 n' k' t' := by
  induction Q with
  | nil => exact fun _ => .nil
  | @snoc n1 k1 y1 z Q ne g co ih =>
    intro big
    refine (ih (by omega)).snoc ne g fun h => ⟨co h, fun q' e w => ?_⟩
    subst e
    obtain ⟨_, et⟩ := Bg.stays_ R I pr sp Q (by omega) h
    refine co h ?_
    rw [← et]; unfold topOf; rw [← w.2.2]; exact (OneCpu.W_to _).symm
omit [End] in
theorem steps_none {b : Proc} (h : b.prog.isSome) : (if b.prog = none ∧ b.ip = W (u.int.loc entry) then 1 else 0) = 0 := if_neg fun x => by have := x.1; rw [this] at h; cases h
/-- one more step, by which a program is interrupted -/
theorem Passes.interrupted (Q : Passes u P t1 n' k' t) (I : Interrupted u t e t2) (co : P t.x.p t2.x.p) : Passes u P t1 n' k' t2 := by
  have := Q.snoc (fun E => by have := I.prog; rw [E.1] at this; cases this) I.1 fun _ => co
  rwa [steps_none I.prog, begins_none I.none] at this
/-- **After an interrupt by the serial port there is a path to every process**, also to one that sleeps: the timer interrupts each other program before it does anything -/
theorem Begun.typed_comes (Bg : Begun cf N img p X u y t0) (R : RunsT u t0 n t) (I : Interrupted u t (.irq 36) t1) (pr : Present u t.x.p q) (low : t.x.p.ip.toNat < 2 ^ 47 ∨ t.x.p.cr3 ≠ topOf u t.x.p q) (big : n + 16 < 2 ^ 64) :
    ∃ n' k' t', Passes u (Elsewhere (topOf u t.x.p q)) t1 n' k' t' ∧ n' ≤ 16 ∧ t'.x.p.prog.isSome ∧ t'.x.p.cr3 = topOf u t.x.p q := by
  have R1 := runsT_prog R I.prog I.1
  have q1 : ∀ {a b : Proc}, Quiet a b → Elsewhere (topOf u t.x.p q) a b := fun h => h.elim
  have go : ∀ (j n' k' : Nat) (t' : TFull), k' + j = 16 → n' ≤ k' → Passes u (Elsewhere (topOf u t.x.p q)) t1 n' k' t' → t'.x.p.prog.isSome → ∃ n' k' t', Passes u (Elsewhere (topOf u t.x.p q)) t1 n' k' t' ∧ n' ≤ 16 ∧ t'.x.p.prog.isSome ∧ t'.x.p.cr3 = topOf u t.x.p q := by
    intro j
    induction j with
    | zero => exact fun n' k' t' e le Q h => ⟨n', k', t', Q, by omega, h, (Bg.typed_ R I pr.1 pr.2 low Q (by omega)).2 (by omega) h⟩
    | succ j ih =>
      intro n' k' t' e le Q h
      by_cases c : t'.x.p.cr3 = topOf u t.x.p q
      · exact ⟨n', k', t', Q, by omega, h, c⟩
      · obtain ⟨t2, I2⟩ := Bg.device (Q.runs R1) (by omega) h (.inl rfl)
        have Q2 := Q.interrupted I2 c
        obtain ⟨n3, k3, t3, P3, l3, x3, b3⟩ := Bg.next_ (Q2.runs R1) (by omega)
        have Q3 := Q2.trans (P3.imp fun _ _ => q1)
        have x3 : t3.x.p.prog.isSome := x3.resolve_right (Bg.typed_awaited_ R I pr.1 pr.2 low Q3 (by omega))
        have b3 : k3 = 1 := by rw [b3 I2.none, if_pos x3]
        exact ih (n' + n3) (k' + k3) t3 (by omega) (by omega) Q3 x3
  obtain ⟨n3, k3, t3, P3, l3, x3, b3⟩ := Bg.next_ R1 (by omega)
  have Q3 := P3.imp (P' := Elsewhere (topOf u t.x.p q)) fun _ _ => q1
  have x3 : t3.x.p.prog.isSome := x3.resolve_right (Bg.typed_awaited_ R I pr.1 pr.2 low Q3 (by omega))
  have b3 : k3 = 1 := by rw [b3 I.none, if_pos x3]
  exact go 15 n3 k3 t3 (by omega) (by omega) Q3 x3
/-- **From a program there is a path to every process** -/
theorem Begun.reaches_ (Bg : Begun cf N img p X u y t0) (R : RunsT u t0 n t) (h : t.x.p.prog.isSome) (pr : Present u t.x.p q) (big : n + 16 < 2 ^ 64) :
    ∃ n' k' t', Passes u (Waiting u (topOf u t.x.p q) q) t n' k' t' ∧ n' ≤ 16 ∧ t'.x.p.prog.isSome ∧ t'.x.p.cr3 = topOf u t.x.p q ∧ Who u t'.x.p q := by
  by_cases c : t.x.p.cr3 = topOf u t.x.p q
  · exact ⟨0, 0, t, .nil, Nat.zero_le _, h, c, Bg.who_ R (by omega) h pr c⟩
  · obtain ⟨t1, I⟩ := Bg.device R (by omega) h (.inr rfl)
    obtain ⟨n', k', t', Q, le, h', e⟩ := Bg.typed_comes R I pr (.inr c) big
    obtain ⟨a, b⟩ := Bg.stays_ R I pr (.inl c) Q (by omega) h'
    have w := Bg.who_ (Q.runs (runsT_prog R I.prog I.1)) (by omega) h' a (e.trans b.symm)
    have first : Passes u (Waiting u (topOf u t.x.p q) q) t 0 0 t1 := Passes.nil.interrupted I ⟨c, fun q' e w0 => by subst e; exact c (by unfold topOf; rw [← w0.2.2]; exact (OneCpu.W_to _).symm)⟩
    have := first.trans (Bg.waiting_ R I pr (.inl c) Q (by omega))
    rw [Nat.zero_add, Nat.zero_add] at this
    exact ⟨n', k', t', this, le, h', e, w⟩
/-- **After any interrupt there is a path to a program**, if a process is left: the kernel answers, and doesn't come to its end -/
theorem Begun.answered_ (Bg : Begun cf N img p X u y t0) (R : RunsT u t0 n t) (I : Interrupted u t e t1) (pr : Present u t.x.p q) (sp : Spares u t.x.p e q) (big : n + 1 < 2 ^ 64) : ∃ n' k' t', Passes u Quiet t1 n' k' t' ∧ n' ≤ 1 ∧ t'.x.p.prog.isSome := by
  obtain ⟨n3, k3, t3, P3, l3, x3, _⟩ := Bg.next_ (runsT_prog R I.prog I.1) (by omega)
  exact ⟨n3, k3, t3, P3, l3, x3.resolve_right (Bg.open_ R I pr sp (P3.imp fun _ _ h => h.elim) (by omega))⟩
/-- **After any interrupt there is a path to every process that isn't ended by it** -/
theorem Begun.back_ (Bg : Begun cf N img p X u y t0) (R : RunsT u t0 n t) (I : Interrupted u t e t1) (pr : Present u t.x.p q) (sp : Spares u t.x.p e q) (big : n + 17 < 2 ^ 64) :
    ∃ n' k' t', Passes u (Waiting u (topOf u t.x.p q) q) t1 n' k' t' ∧ n' ≤ 17 ∧ t'.x.p.prog.isSome ∧ t'.x.p.cr3 = topOf u t.x.p q ∧ Who u t'.x.p q := by
  obtain ⟨n2, k2, t2, P2, l2, h2⟩ := Bg.answered_ R I pr sp (by omega)
  obtain ⟨a, b⟩ := Bg.stays_ R I pr sp (P2.imp fun _ _ h => h.elim) (by omega) h2
  obtain ⟨n3, k3, t3, P3, l3, h3, e3, w3⟩ := Bg.reaches_ (P2.runs (runsT_prog R I.prog I.1)) h2 a (by omega)
  rw [b] at P3 e3
  exact ⟨n2 + n3, k2 + k3, t3, (P2.imp fun _ _ h => h.elim).trans P3, by omega, h3, e3, w3⟩

/-! ## Part 4. The theorems -/
/-- **There are paths**, from the state `t0` on, for ever.  In each case the machine can get from the first state to the last one, in finitely many steps: that is what `Passes` says; and `n'`, how often `user` is entered on the way, has a small bound.  On the way, `Quiet`: no program does anything; or `Waiting`: the process `q` doesn't run -/
structure Comes (u : ULay) (t0 : TFull) : Prop where
  /-- the first program does run -/
  starts : ∃ n' k' t', Passes u Quiet t0 n' k' t' ∧ n' ≤ 1 ∧ t'.x.p.prog.isSome
  /-- **from everywhere there is a path to a program**, or to the kernel's end; also from where it waits for the port -/
  next : ∀ {n t}, RunsT u t0 n t → n < 2 ^ 64 → ∃ n' k' t', Passes u Quiet t n' k' t' ∧ n' ≤ 1 ∧ (t'.x.p.prog.isSome ∨ Ended t'.x.p)
  /-- a program can call the kernel at any moment, or be interrupted by the timer or the port, or do something wrong -/
  interrupts : ∀ {n t e}, RunsT u t0 n t → n < 2 ^ 64 → t.x.p.prog.isSome → e.ok → (∀ v, e = .irq v → v = 32 ∨ v = 36) → ∃ t1, Interrupted u t e t1
  /-- **after any interrupt there is a path to a program**, if there is a process that isn't ended by it -/
  answered : ∀ {n t e t1 q}, RunsT u t0 n t → Interrupted u t e t1 → Present u t.x.p q → Spares u t.x.p e q → n + 1 < 2 ^ 64 → ∃ n' k' t', Passes u Quiet t1 n' k' t' ∧ n' ≤ 1 ∧ t'.x.p.prog.isSome
  /-- **... and a path to every such process**: the one that has been interrupted, or has called the kernel, for sleep too; and any other one, awake or asleep.  So all that `Notices` and `Serves` say about a program that runs again is about something -/
  back : ∀ {n t e t1 q}, RunsT u t0 n t → Interrupted u t e t1 → Present u t.x.p q → Spares u t.x.p e q → n + 17 < 2 ^ 64 →
    ∃ n' k' t', Passes u (Waiting u (topOf u t.x.p q) q) t1 n' k' t' ∧ n' ≤ 17 ∧ t'.x.p.prog.isSome ∧ t'.x.p.cr3 = topOf u t.x.p q ∧ Who u t'.x.p q
  /-- the same from a moment at which a program runs -/
  reaches : ∀ {n t q}, RunsT u t0 n t → t.x.p.prog.isSome → Present u t.x.p q → n + 16 < 2 ^ 64 →
    ∃ n' k' t', Passes u (Waiting u (topOf u t.x.p q) q) t n' k' t' ∧ n' ≤ 16 ∧ t'.x.p.prog.isSome ∧ t'.x.p.cr3 = topOf u t.x.p q ∧ Who u t'.x.p q
/-- **Main theorem, for compiled kernels** -/
theorem Begun.comes (Bg : Begun cf N img p X u y t0) : Comes u t0 where
  starts := Bg.starts_
  next := fun R big => let ⟨n', k', t', a, b, c, _⟩ := Bg.next_ R (Nat.le_of_lt big); ⟨n', k', t', a, b, c⟩
  interrupts := Bg.interrupts
  answered := fun R I pr sp big => Bg.answered_ R I pr sp big
  back := fun R I pr sp big => Bg.back_ R I pr sp big
  reaches := fun R h pr big => Bg.reaches_ R h pr big
/-- **A program that a device interrupts can run again**, and then it finds everything as it was -/
theorem Notices.comes (No : Notices X img u t0) (S : Serves u t0) (Co : Comes u t0) {v : Nat} (R : RunsT u t0 n t) (I : Interrupted u t (.irq v) t1) (low : t.x.p.ip.toNat < 2 ^ 47) (big : n + 17 < 2 ^ 64) :
    ∃ n' k' t', Passes u (Elsewhere t.x.p.cr3) t1 n' k' t' ∧ n' ≤ 17 ∧ t'.x.p.prog.isSome ∧ t'.x.p.cr3 = t.x.p.cr3 ∧ Resumed t t' [] ∧ Undisturbed u t t' := by
  obtain ⟨q, w, _⟩ := S.own R (by omega) I.prog
  have et : topOf u t.x.p q = t.x.p.cr3 := by unfold topOf; rw [← w.2.2]; exact OneCpu.W_to _
  obtain ⟨n', k', t', P, le, h', c, _⟩ := Co.back R I ⟨w.1, w.2.1⟩ (.inr ⟨low, .inl ⟨v, rfl⟩⟩) big
  rw [et] at P c
  have P := P.imp (P' := Elsewhere t.x.p.cr3) fun _ _ h => h.1
  obtain ⟨a, b⟩ := No.unnoticed R I P (by omega) h' c low
  exact ⟨n', k', t', P, le, h', c, a, b⟩
/-- **A message that can be delivered arrives, on some path**: the program `q` runs and has the registers of service 3; the receiver is there, this program may use its window (service 14), which is large enough, and the receiver can write there; and the sender can read what it sends.  Then the machine can get to a state in which the receiver runs, for the first time since,
    and the processor finds the words that the sender had in the receiver's window, wherever it has the translations from -/
theorem Serves.mail_comes (S : Serves u t0) (Co : Comes u t0) {q' : Nat} (R : RunsT u t0 n t) (h : t.x.p.prog.isSome) (w : Who u t.x.p q) (low : t.x.p.ip.toNat < 2 ^ 47) (nr : (t.x.p.st.g rax).toNat = 3) (to : (t.x.p.st.g rdi).toNat = q') (ne : q' ≠ q) (pr : Present u t.x.p q') (ad : allowed u t.x.p q' = 16 ∨ allowed u t.x.p q' = q)
    (n0 : 0 < (t.x.p.st.g rdx).toNat) (n1 : (t.x.p.st.g rdx).toNat ≤ winLen u t.x.p q') (al : (t.x.p.st.g rsi).toNat % 8 = 0) (hv : (t.x.p.st.g rsi).toNat < 2 ^ 47) (rd : ∀ i, i < (t.x.p.st.g rdx).toNat → sight u t.x.p q ((t.x.p.st.g rsi).toNat + 8 * i) ≠ none)
    (wr : ∀ i, i < (t.x.p.st.g rdx).toNat → sight u t.x.p q' (winAt u t.x.p q' + 8 * i) .write ≠ none) (big : n + 17 < 2 ^ 64) :
    ∃ n' k' t', Passes u (Idle u (· = q')) t n' k' t' ∧ n' ≤ 17 ∧ t'.x.p.prog.isSome ∧ Who u t'.x.p q' ∧
      ∀ i, i < (t.x.p.st.g rdx).toNat → ∀ M, Uses t'.old M → finds M (now t'.x.p) (root t'.x.p) (winAt u t.x.p q' + 8 * i) .read = sight u t.x.p q ((t.x.p.st.g rsi).toNat + 8 * i) := by
  obtain ⟨t1, I⟩ := Co.interrupts (e := .int 128) R (by omega) h (show 128 < 256 by decide) nofun
  have R1 := runsT_prog R I.prog I.1
  have n6 : t.x.p.st.g rax ≠ 6 := fun e => by rw [e] at nr; cases nr
  obtain ⟨n1', k1', ta, P1, le1, ha⟩ := Co.answered R I pr (.inr ⟨low, .inr ⟨rfl, n6⟩⟩) (by omega)
  have As : ∀ Q, Asked u t0 t ta q 3 Q := fun Q => ⟨n, t1, n1', k1', R, I, P1.imp fun _ _ h => h.elim, by omega, ha, w, low, nr⟩
  have ok := S.arrives (As _) to ne pr ad n0 n1 al hv rd wr
  have pa := (S.delivers (As _) to ne ok).2.1
  obtain ⟨n2, k2, t', P2, le2, h', _, w'⟩ := Co.reaches (P1.runs R1) ha pa (by omega)
  have P2 := P2.imp (P' := Idle u (· = q')) fun _ _ h => h.2
  obtain ⟨_, _, un, _⟩ := S.own R (by omega) h
  have first : Passes u (Idle u (· = q')) t 0 0 t1 := Passes.nil.interrupted I fun x e w1 => by subst e; exact ne ((un _ w1).trans (un _ w).symm)
  exact ⟨_, _, t', (first.trans (P1.imp fun _ _ h => h.elim)).trans P2, by omega, h', w', fun i hi M U => (S.mail (As _) to ne ok (P1.runs R1) P2 (by omega) h' w' hi U).1⟩
/-- **A new process does run, on some path**: the program `q` runs and has the registers of service 0, with good addresses, and there is a number for a new process.  Then the machine can get to a state in which this process runs for the first time, with 0 in its registers, at the address that its parent gave, and finds the copy of the page -/
theorem Serves.birth_comes (S : Serves u t0) (Co : Comes u t0) (R : RunsT u t0 n t) (h : t.x.p.prog.isSome) (w : Who u t.x.p q) (low : t.x.p.ip.toNat < 2 ^ 47) (nr : (t.x.p.st.g rax).toNat = 0) (h1 : (t.x.p.st.g rdi).toNat < 2 ^ 47) (h2 : (t.x.p.st.g rsi).toNat < 2 ^ 47)
    (rd : sight u t.x.p q (t.x.p.st.g rsi).toNat ≠ none) (room : ∃ q', q' < 16 ∧ ¬ Present u t.x.p q') (big : n + 17 < 2 ^ 64) :
    ∃ q' n' k' t', q' < 16 ∧ ¬ Present u t.x.p q' ∧ Passes u (Idle u (· = q')) t n' k' t' ∧ n' ≤ 17 ∧ Who u t'.x.p q' ∧ (∀ r, t'.x.p.st.g r = 0) ∧ t'.x.p.ip = t.x.p.st.g rdi ∧ t'.x.p.prog = some 514 ∧
      ∀ M, Uses t'.old M → ∀ a, a ≠ .write → ∀ i, i < 512 → finds M (now t'.x.p) (root t'.x.p) ((t.x.p.st.g rdi).toNat / 4096 * 4096 + 8 * i) a = sight u t.x.p q ((t.x.p.st.g rsi).toNat / 4096 * 4096 + 8 * i) := by
  obtain ⟨t1, I⟩ := Co.interrupts (e := .int 128) R (by omega) h (show 128 < 256 by decide) nofun
  have R1 := runsT_prog R I.prog I.1
  have n6 : t.x.p.st.g rax ≠ 6 := fun e => by rw [e] at nr; cases nr
  obtain ⟨n1', k1', ta, P1, le1, ha⟩ := Co.answered (q := q) R I ⟨w.1, w.2.1⟩ (.inr ⟨low, .inr ⟨rfl, n6⟩⟩) (by omega)
  have As : ∀ Q, Asked u t0 t ta q 0 Q := fun Q => ⟨n, t1, n1', k1', R, I, P1.imp fun _ _ h => h.elim, by omega, ha, w, low, nr⟩
  have lt := (S.launches (As _)).2 h1 h2 rd room
  obtain ⟨np, pa, _⟩ := S.begins (As _) rfl lt
  obtain ⟨n2, k2, t', P2, le2, h', _, w'⟩ := Co.reaches (P1.runs R1) ha pa (by omega)
  have P2 := P2.imp (P' := Idle u (· = regOf u ta.x.p q 0)) fun _ _ h => h.2
  have first : Passes u (Idle u (· = regOf u ta.x.p q 0)) t 0 0 t1 := Passes.nil.interrupted I fun x e w1 => np (e ▸ ⟨w1.1, w1.2.1⟩)
  obtain ⟨r, ip, fl, v, rd', fd⟩ := S.birth (As _) rfl lt (P1.runs R1) P2 (by omega) h' w'
  refine ⟨_, _, _, t', lt, np, (first.trans (P1.imp fun _ _ h => h.elim)).trans P2, by omega, w', r, ip, fl, fun M U a na i hi => ?_⟩
  rw [fd M U _ a, if_pos ⟨by omega, na⟩, rd' _ (by omega)]
  exact congrArg (fun x => some (v x)) (by omega)
end
end KernelRuns
#print axioms KernelRuns.Begun.comes
#print axioms KernelRuns.Notices.comes
#print axioms KernelRuns.Serves.mail_comes
#print axioms KernelRuns.Serves.birth_comes
