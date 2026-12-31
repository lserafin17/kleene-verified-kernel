-- SPDX-License-Identifier: LicenseRef-INRIA-CompCert
/-
  Whatever is typed, there is a run of the kernel on which the program gets it.

  `Obeys.lean` says what a program finds on every run, and that from everywhere there is a run to a later moment (`Begun.obeys_on`), without saying what the program reads there.  Here the characters are given.
  Take a program that is alone, any moment at which it runs, and a list `x` of characters: if it can get to some view on the machine of `Solo.lean` when `x` is typed from now on (`Solo.Gets`), then there is a run of the real machine, on which it does what its instructions say, that gets to this view, and on which exactly `x` comes in over the wire (`Begun.gets`).
  So a theorem about what a program can answer on the small machine is one about the kernel, too.

    Part 1  compiled code and `user`, from an interrupt to the next program; it stops where `getc` is called (`between_can`)     Part 3  one system call (`Begun.serviced`)
    Part 2  `getc`, with a port that has the given character (`get_passes`), and the whole way (`Begun.typed_way`)              Part 4  the theorem (`Begun.gets`); the first program, from every moment on every run (`Begun.anytime`)

  The run is one that the model allows: a character is in the port when the kernel looks, and no device interrupts the program.  Nothing says that it is likely.
  This file depends on code under INRIA's non-commercial license (see ../README.md).
-/
import Obeys
import Answers
open Evaluate MIR.Cl MIR.Cl.KernelMain MIR.Calls.Paging MIR.Calls.Paging.Process
open CompCert4Lean CompCert4Lean.Common CompCert4Lean.Common.AST CompCert4Lean.Common.Events CompCert4Lean.Common.Memory CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Lib.Integers
open Machine Lower PlainCalls PlainWorld OutsideNums
open Trap.Entry (Cpu Event legal)
open Trap.Entry.UserCode (ULay Round Hist Called CStep Phase Along AlongN Idles entry)
open Trap.Entry.Port (PLay Call onWire Uart Picks)
open Trap.Entry.Tlb (Uses)
open OneCpu (Proc XCode Go Act Can entries)
open TlbBytes (TFull TStep TLeads Held Current past now root)
open Decode (fetch)
open MIR.Calls (upd)
open Solo (Map Leads look tables Did Within Fit Safe viewOf viewOf_congr wire_grows)
set_option maxRecDepth 100000
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace KernelRuns

/-! ## Part 1. From an interrupt to `getc`, or to the next program -/
/-- every character that has been fetched is `c` -/
def Fetches (c : Nat) (w : List Trap.Io) : Prop := ∀ x, Trap.Io.inp x ∈ w → x = c
theorem Fetches.snoc {c : Nat} {w : List Trap.Io} {e : Trap.Io} (h : Fetches c w) (g : ∀ x, e = .inp x → x = c) : Fetches c (w ++ [e]) := fun x m => by
  rcases List.mem_append.1 m with m | m
  · exact h x m
  · exact g x (List.mem_singleton.1 m).symm
/-- no program does anything -/
abbrev Nobody (_ _ : Cpu) : Prop := False
section
variable {img : Nat → Nat} {X : X86.PMem} {cf : Config.CompilerConfig} {N : Nat} {p : X86.Asm.program} {u : ULay} {y : PLay} {code : XCode} {top : Nat} {rd wr : Word → Bool} {sb : Values.block} {sym ent : AST.ident → Word} {C : Values.block → ptrofs → Word} {cc : Machine.Code}
  {gate : Word → Option AST.external_function} {m0 : mem} {adr0 : Values.block → Word} {b0 b : Proc} {n : Nat} {l : List Round} {o o1 w : List Trap.Io} {t : List event}
/-- `Lead`, with the path on which it gets there -/
theorem lead_along {Q : Phase → Prop} {Co : Cpu → Cpu → Prop} {ph0 ph : Phase} (L : Trap.Entry.UserCode.Lead u 0 Q ph) : ∀ {k : Nat}, AlongN u 0 Co ph0 k w ph → Trap.Entry.UserCode.Lead u 0 (fun ph => Q ph ∧ ∃ k, AlongN u 0 Co ph0 k w ph) ph := by
  induction L with
  | here q => exact fun {k} A => .here ⟨q, k, A⟩
  | step md e no _ ih =>
    refine fun {k} A => .step md e no fun ph' g => ?_
    have := A.snoc g fun _ _ _ a _ m => by (cases a; rw [md] at m; cases m)
    rw [List.append_nil] at this
    exact ih ph' g this
/-- `inside_can`, which says also that `Q` holds when `user` has returned -/
theorem inside_to {J : Proc → Prop} {m1 s0 c mem1} (P : OneCpu.Placed u code) {T : Nat → Prop} (nT : ¬ T 48) {Q : Phase → Prop} (I : OneCpu.Inside u 0 X (Trap.image 0 img) pc m1 l o s0 mem1 b c) (L : Trap.Entry.UserCode.Lead u 0 Q (.code s0 c)) (tc : ∀ q, c.mode = .kern q → T q)
    (st : ∀ {q s s'}, s.mode = .kern q → T q → CStep u 0 (.code s0 s) [] (some (.code s0 s')) → ∀ q', s'.mode = .kern q' → T q') (j : ∀ b' c', OneCpu.Inside u 0 X (Trap.image 0 img) pc m1 l o s0 mem1 b' c' → J b') :
    Can J u code (fun b' => b'.port.wire = b.port.wire ∧ ((∃ c', Q (.code s0 c') ∧ OneCpu.Inside u 0 X (Trap.image 0 img) pc m1 l o s0 mem1 b' c') ∨
      ∃ q s c', T q ∧ s.mode = .kern q ∧ CStep u 0 (.code s0 s) [] (some (.back s0 c')) ∧ Q (.back s0 c') ∧ OneCpu.Back u 0 X (Trap.image 0 img) pc m1 l o s0 mem1 b' c')) 0 b := by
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
      · have L' := k _ g
        generalize e : Phase.back s0 c' = ph at L'
        cases L' with
        | here q' => exact .here ⟨w, .inr ⟨q, _, c', tc _ md, md, g, e ▸ q', B⟩⟩
        | step => cases e
    · unfold entries
      rw [if_neg fun h => nT (by have := OneCpu.entry_only P Ps.lt (ip.symm.trans h.2); subst this; exact tc _ md)]
      exact Nat.le_refl _
/-- `entry_can`, with the path: `user` gets from its first instruction to a program -/
theorem entry_to {J : Proc → Prop} {m1 s0 c mem1} {Co : Cpu → Cpu → Prop} {ph0 : Phase} {k : Nat} (P : OneCpu.Placed u code) {q : Nat} (md : c.mode = .kern q) (h : 48 ≤ q) (I : OneCpu.Inside u 0 X (Trap.image 0 img) pc m1 l o s0 mem1 b c) (Al : AlongN u 0 Co ph0 k w (.code s0 c))
    (j : ∀ b' c', OneCpu.Inside u 0 X (Trap.image 0 img) pc m1 l o s0 mem1 b' c' → J b') :
    Can J u code (fun b' => b'.port.wire = b.port.wire ∧ ∃ c' k', c'.mode = .user ∧ OneCpu.Inside u 0 X (Trap.image 0 img) pc m1 l o s0 mem1 b' c' ∧ AlongN u 0 Co ph0 k' w (.code s0 c')) 1 b := by
  have Th := I.there
  unfold OneCpu.There at Th; rw [md] at Th
  refine .step (e' := 0) (d := b.port) (Trap.Entry.Port.Own.refl _) Th.1 (j _ _ I) (I.safe P).1 (I.safe P).2 (fun b' g => ?_) (by unfold entries; split <;> omega)
  have wi := inside_wire P I g
  rcases I.go P g with ⟨c', g, I'⟩ | ⟨c', g, _⟩
  · have tc : ∀ q', c'.mode = .kern q' → 48 < q' := fun q' e => by
      obtain ⟨_, e1, h⟩ := OneCpu.after_step md h g
      cases e1
      rcases h with h | ⟨_, h, l⟩
      · rw [h] at e; cases e
      · rw [h] at e; cases e; exact l
    have Al' := Al.snoc g fun _ _ _ a _ m => by (cases a; rw [md] at m; cases m)
    rw [List.append_nil] at Al'
    refine (inside_to (T := fun q => 48 < q) P (by decide) I' (lead_along (Trap.Entry.UserCode.user_ends I'.hist) Al') tc (fun {q s s'} m lt g q' e => ?_) j).imp fun b' h => ?_
    · obtain ⟨_, e1, h⟩ := OneCpu.after_step m (by omega) g
      cases e1
      rcases h with h | ⟨_, h, l⟩
      · rw [h] at e; cases e
      · rw [h] at e; cases e; exact l
    · obtain ⟨w', ⟨c', ⟨q, k', A⟩, I'⟩ | ⟨_, _, _, lt, m, g, _⟩⟩ := h
      · rcases q with ⟨s', e, md⟩ | ⟨s', e⟩
        · cases e; exact ⟨w'.trans wi, _, _, md, I', A⟩
        · cases e
      · obtain ⟨_, e, _⟩ := OneCpu.after_step m (by omega) g
        cases e
  · obtain ⟨_, e, _⟩ := OneCpu.after_step md h g
    cases e
variable (X img u N top rd wr sb C cc gate b0)
/-- **The next program runs**, after an interrupt that has led from `s0` to `c1` in the other model, and all characters that the kernel has fetched since are `c`; `w`: all that it has written and read since -/
def Next (m1 : Trap.Mach) (o1 : List Trap.Io) (s0 c1 : Cpu) (c : Nat) (b : Proc) : Prop := ∃ l w t b1 n1 s0' c' k, Kern X img u N top rd wr sb C cc gate b0 n1 l (o1 ++ w) t b1 ∧ OneCpu.Inside u 0 X (Trap.image 0 img) pc m1 l (o1 ++ w) s0' b1.st.mem b c' ∧ c'.mode = .user ∧ b.port.wire = b1.port.wire ∧
  AlongN u 0 Nobody (.code s0 c1) k w (.code s0' c') ∧ Fetches c w
/-- **Compiled code runs**, between the interrupt and the next program: at most `d` things are left to be written and read -/
def Amid (m1 : Trap.Mach) (o1 : List Trap.Io) (s0 c1 : Cpu) (c n d : Nat) (b : Proc) : Prop := ∃ l ob w t s0' s k, Kern X img u N top rd wr sb C cc gate b0 n (l ++ [⟨s0'.h, s0'.g 4, s.h, s.g 0⟩]) (o1 ++ w ++ ob) t b ∧ Hist u 0 X (Trap.image 0 img) pc m1 l (o1 ++ w) (.back s0' s) ∧
  AlongN u 0 Nobody (.code s0 c1) k w (.back s0' s) ∧ Fetches c (w ++ ob) ∧ talkIn (l ++ [⟨s0'.h, s0'.g 4, s.h, s.g 0⟩]) ≤ (o1 ++ w ++ ob).length + d
variable {X img u N top rd wr sb C cc gate b0}
variable [End] (Ck : Checks cf N img p) (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (A : BootedAt X u y code p N top rd wr sb sym ent C cc gate m0 adr0 b0)
include Ck hi A
omit Ck hi A [End] in
/-- what a call of `putc`, `getc` or `rest` adds to the wire is what it adds to the record -/
theorem wired_one {b1 b' s0 c x e mem1} {j : Call} {t' : List event} (K : Kern X img u N top rd wr sb C cc gate b0 n l o t b1) (D : OneCpu.Did u 0 s0 b1.port.wire j mem1 b' c) (K' : Kern X img u N top rd wr sb C cc gate b0 n l (o ++ [x]) (t' ++ [e]) b') :
    j.wired (s0.g 5) (c.g 0) = [x].filterMap onWire := by
  have w1 := D.done.wire.symm.trans K'.wire
  rw [K.wire, List.filterMap_append, ← List.append_assoc] at w1
  exact List.append_cancel_left w1
/-- something has been written or read: less is left -/
theorem amid_less {m1 s0 c1 c d s0' s k ob e x} {l : List Round} (big : n ≤ 2 ^ 64) (K' : Kern X img u N top rd wr sb C cc gate b0 n (l ++ [⟨s0'.h, s0'.g 4, s.h, s.g 0⟩]) (o1 ++ w ++ ob ++ [x]) (t ++ [e]) b) (H : Hist u 0 X (Trap.image 0 img) pc m1 l (o1 ++ w) (.back s0' s))
    (Al : AlongN u 0 Nobody (.code s0 c1) k w (.back s0' s)) (v : Fetches c (w ++ ob)) (le : talkIn (l ++ [⟨s0'.h, s0'.g 4, s.h, s.g 0⟩]) ≤ (o1 ++ w ++ ob).length + d) (hx : ∀ y, x = .inp y → y = c) : ∃ d', d' < d ∧ Amid img X N u top rd wr sb C cc gate b0 m1 o1 s0 c1 c n d' b := by
  have := K'.due Ck hi A big
  rw [List.length_append, List.length_singleton] at this
  exact ⟨d - 1, by omega, l, ob ++ [x], w, _, s0', s, k, by rw [← List.append_assoc]; exact K', H, Al, by rw [← List.append_assoc]; exact v.snoc hx, by rw [← List.append_assoc, List.length_append, List.length_singleton]; omega⟩
/-- **From there the kernel gets to the next program, to its end, or to a call of `getc`**; or it has written something, or rested, and less is left -/
theorem between_can {m1 s0 c1 c d} (S : Amid img X N u top rd wr sb C cc gate b0 m1 o1 s0 c1 c n d b) (big : n ≤ 2 ^ 64) :
    Can (Mid X img u y N top rd wr sb C cc gate b0) u code (fun b' => Next img X N u top rd wr sb C cc gate b0 m1 o1 s0 c1 c b' ∨ Ended b' ∨ (Amid img X N u top rd wr sb C cc gate b0 m1 o1 s0 c1 c n d b' ∧ gate b'.ip = some getF) ∨ ∃ d', d' < d ∧ Amid img X N u top rd wr sb C cc gate b0 m1 o1 s0 c1 c n d' b') 1 b := by
  obtain ⟨l, ob, w, t, s0', s, k, K, H, Al, v, le⟩ := S
  obtain ⟨U, _, _, _, S⟩ := K.world Ck hi A big
  refine Kern.can_call Ck hi A big (fun b K h => ?_) S (gate_ends A) rfl K
  have io : ∀ {j : Call}, (gate b.ip = some putF ∧ (∃ c, j = .put c) ∨ gate b.ip = some getF ∧ j = .get ∨ gate b.ip = some restF ∧ j = .rest) → j ≠ .get →
      OneCpu.Doing y u 0 (OneCpu.shown b X (heap img u b) (.kern j.start)) b.port.wire j b.st.mem b (OneCpu.shown b X (heap img u b) (.kern j.start)) → Trap.Entry.Port.Roomy u (b.st.g 7).toNat → Can (Mid X img u y N top rd wr sb C cc gate b0) u code (fun b' => ∃ d', d' < d ∧ Amid img X N u top rd wr sb C cc gate b0 m1 o1 s0 c1 c n d' b') 1 b := fun {j} h ng D on_ => by
    refine ((kern_io A K big on_ D).bind (e' := 1) fun b' q => ?_).more (Nat.le_refl _)
    obtain ⟨c', D'⟩ := q
    obtain ⟨e, x, ix, K'⟩ := K.answered Ck hi A big on_ D' h
    refine .here (amid_less Ck hi A big K' H Al v le fun y ex => ?_)
    -- nothing has been fetched
    have w1 := wired_one K D' K'
    subst ex
    exfalso
    rcases h with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · have w1 : [Trap.Io.out _] = List.filterMap onWire [Trap.Io.inp y] := w1
      unfold onWire at w1
      by_cases c : y < 256
      · simp [c] at w1
      · simp [c] at w1
    · exact ng rfl
    · cases ix.2 rfl
  rcases h with h | h | h | h | h
  · exact .here (.inr (.inl ⟨K.calm.prog, h⟩))
  · obtain ⟨c2, I⟩ := K.enters Ck hi A big h H
    have Al' := Al.snoc c2 fun _ _ _ e => by cases e
    rw [List.append_assoc] at K I
    exact (entry_to A.user_ (q := 48) rfl (Nat.le_refl _) I Al' fun _ _ I => .user K big I).imp fun b' ⟨w', c', k', md, I', A'⟩ => .inl ⟨_, _, _, _, _, _, _, _, K, I', md, w', A', v⟩
  · obtain ⟨D, on_⟩ := K.enter_io Ck hi A big (k := .put 0) (.inl ⟨h, rfl⟩)
    exact (io (.inl ⟨h, _, rfl⟩) nofun D on_).imp fun _ h => .inr (.inr (.inr h))
  · exact .here (.inr (.inr (.inl ⟨⟨l, ob, w, _, s0', s, k, K, H, Al, v, le⟩, h⟩)))
  · obtain ⟨D, on_⟩ := K.enter_io Ck hi A big (k := .rest) (.inr (.inr ⟨h, rfl⟩))
    exact (io (.inr (.inr ⟨h, rfl⟩)) nofun D on_).imp fun _ h => .inr (.inr (.inr h))
/-- **From the interrupt on**: `user` returns to compiled code -/
theorem inward_can {m1 s0 c c1 b1 b2 n1 e} (K : Kern X img u N top rd wr sb C cc gate b0 n1 l o t b2) (a : n1 + 1 ≤ n) (big : n ≤ 2 ^ 64) (h : gate b2.ip = some userF) (S : OneCpu.Same u 0 b2 s0) (g : Trap.Entry.UStep u.int 0 c (.event e) c1)
    (I : OneCpu.Inside u 0 X (Trap.image 0 img) pc m1 l o s0 b2.st.mem b1 c1) (wi : b1.port.wire = b2.port.wire) (ch : Nat) :
    Can (Mid X img u y N top rd wr sb C cc gate b0) u code (fun b' => Next img X N u top rd wr sb C cc gate b0 m1 o s0 c1 ch b' ∨ Amid img X N u top rd wr sb C cc gate b0 m1 o s0 c1 ch n 1 b') 0 b1 := by
  obtain ⟨q, md, lt⟩ := OneCpu.before_event (s0 := s0) g
  have no : Fetches ch [] := fun _ m => by cases m
  refine (inside_to (T := fun q => q < 48) A.user_ (by decide) I (lead_along (Trap.Entry.UserCode.user_ends I.hist) (Co := Nobody) .nil) (fun q' e => ?_) (fun {q s s'} m lt g q' e => ?_) fun _ _ I => .user K (by omega) I).imp fun b' h' => ?_
  · rw [md] at e; cases e; exact lt
  · obtain ⟨_, h, l⟩ := OneCpu.before_step m lt g
    rw [h] at e; cases e; exact l
  · obtain ⟨w', ⟨c', ⟨q, k, Al⟩, I'⟩ | ⟨_, _, c', _, _, _, ⟨_, k, Al⟩, B'⟩⟩ := h'
    · rcases q with ⟨s', e, md⟩ | ⟨s', e⟩
      · cases e
        exact .inl ⟨l, [], t, b2, n1, s0, _, k, by rw [List.append_nil]; exact K, by rw [List.append_nil]; exact I', md, w'.trans wi, Al, no⟩
      · cases e
    · have K' := (K.returned Ck hi A (by omega) h B' S (w'.trans wi)).more a
      have hl : o.length = talkIn l := hist_len B'.hist
      refine .inr ⟨l, [], [], _, s0, c', k, by rw [List.append_nil, List.append_nil]; exact K', by rw [List.append_nil]; exact B'.hist, Al, no, ?_⟩
      rw [talkIn_app, talkIn_one, List.append_nil, List.append_nil, hl]; split <;> omega
end

/-! ## Part 2. `getc`; and the whole way -/
section
variable {cf : Config.CompilerConfig} {N : Nat} {img : Nat → Nat} {p : X86.Asm.program} {X : X86.PMem} {u : ULay} {y : PLay} {code : XCode} {top : Nat} {rd wr : Word → Bool} {sb : Values.block} {sym ent : AST.ident → Word} {C : Values.block → ptrofs → Word}
  {cc : Machine.Code} {gate : Word → Option AST.external_function} {m0 : mem} {adr0 : Values.block → Word} {K : Word → Prop} {A : StartUp.Book} {m : Word → BitVec 8} {t0 t t1 t' : TFull} {n n' k' q : Nat} {e : Event} [End]
/-- what is true of a state besides what compiled code needs: the tables and the code are in memory, and nothing harmful is remembered -/
abbrev Sound (A : StartUp.Book) (K : Word → Prop) (m : Word → BitVec 8) (t : TFull) : Prop := Kept A K m t.x ∧ Held t.x.p t.old ∧ t.old (now t.x.p)
/-- **One step of the kernel that is chosen**, by what the port does before it: it is one of the whole machine -/
theorem exact_step (Ck : Checks cf N img p) (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (B : BootedAt X u y code p N top rd wr sb sym ent C cc gate m0 adr0 t0.x.p) (Rm : Rom u wr K) (F : Reads code K m) (Fi : Fits A u K m) {d : Uart} {b' : Proc} (s : Sound A K m t) (o : Trap.Entry.Port.Own t.x.p.port d)
    (M : Mid X img u y N top rd wr sb C cc gate t0.x.p { t.x.p with port := d }) (pn : t.x.p.prog = none) (nw : ∀ n, code t.x.p.ip ≠ some (.wait, n)) (ne : t.x.p.ip ≠ W (u.int.loc entry)) (g : Act u code { t.x.p with port := d } (some b')) (pn' : b'.prog = none) :
    ∃ t', Passes u Quiet t 0 0 t' ∧ t'.x.p = b' ∧ Sound A K m t' := by
  have s1 : Sound A K m (other t d) := ⟨⟨s.1.same, ⟨s.1.regs.gdt, s.1.regs.tss, s.1.regs.pic1, s.1.regs.pic2⟩⟩, ⟨s.2.1.kern, s.2.1.user⟩, s.2.2⟩
  have G : Go u code (other t d).x.p (some b') := .mk (Trap.Entry.Port.Own.refl _) g
  have V := M.free B.tab
  have ag : ∀ r, code t.x.p.ip = some r → fetch (other t d).x.p t.x.p.ip = some r := fun r c => F _ V s1.1.same _ r c
  obtain ⟨r, c⟩ : ∃ r, code t.x.p.ip = some r := by
    cases c : code t.x.p.ip with
    | some r => exact ⟨r, rfl⟩
    | none =>
      exfalso
      generalize eo : some b' = ob at g
      cases g with
      | plain _ _ c' => cases c.symm.trans c'
      | status _ c' => cases c.symm.trans c'
      | fetch _ c' => cases c.symm.trans c'
      | send _ c' => cases c.symm.trans c'
      | arm _ c' => cases c.symm.trans c'
      | wait _ _ _ _ c' => cases c.symm.trans c'
      | comp h => cases pn.symm.trans h
      | write h => cases pn.symm.trans h
      | event h => cases pn.symm.trans h
      | _ => cases eo
  have St := StartUp.step_exact (x := (other t d).x) (Fi.set s1.1 V) pn (StartUp.next_none (ag r c)) (c.trans (ag r c).symm) nw g
  have T := tstep_other (t := t) o (.step St)
  refine ⟨(other t d).to ((other t d).x.with b'), ?_, rfl, ⟨fun a k => (M.keeps Ck hi B Rm G a k).trans (s1.1.same a k), ⟨s.1.regs.gdt, s.1.regs.tss, s.1.regs.pic1, s.1.regs.pic2⟩⟩, M.held Ck hi B s1.2.1 (fun nl q r k c => nl ⟨q, r, k, ag _ c⟩) G, .inl rfl⟩
  have := (Passes.nil (u := u) (P := Quiet) (t1 := t)).snoc (fun E => ended_stops B.stop (b := (other t d).x.p) E G) T fun h => by rw [pn] at h; cases h
  rwa [if_neg fun h => ne h.2, begins_none (show (TFull.to (other t d) ((other t d).x.with b')).x.p.prog = none from pn')] at this
/-- **`getc` returns with the character that has been chosen** -/
theorem get_passes (Ck : Checks cf N img p) (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (B : BootedAt X u y code p N top rd wr sb sym ent C cc gate m0 adr0 t0.x.p) (Rm : Rom u wr K) (F : Reads code K m) (Fi : Fits A u K m) {l : List Round} {o : List Trap.Io} {tr : List event} {b1 : Proc} {md : Trap.Entry.Mode}
    (Ke : Kern X img u N top rd wr sb C cc gate t0.x.p n l o tr b1) (big : n ≤ 2 ^ 64) (on_ : Trap.Entry.Port.Roomy u (b1.st.g 7).toNat) (c : Fin 256) : ∀ (j : Nat) {t : TFull} {d : Uart} {s : Cpu} {pc : Nat}, 17 ≤ pc + j → Trap.Entry.Port.Own t.x.p.port d →
      OneCpu.Doing y u 0 (OneCpu.shown b1 X (heap img u b1) md) b1.port.wire .get b1.st.mem { t.x.p with port := d } s → s.mode = .kern pc → Picks c s d pc → Sound A K m t →
      ∃ t' s', Passes u Quiet t 0 0 t' ∧ OneCpu.Did u 0 (OneCpu.shown b1 X (heap img u b1) md) b1.port.wire .get b1.st.mem t'.x.p s' ∧ s'.g 0 = c ∧ Sound A K m t' := by
  intro j
  induction j with
  | zero =>
    intro t d s pc le o D mo Pk s0
    have := (OneCpu.pick_act B.io B.tab Ke.calm.cr3 on_ D mo Pk).1; omega
  | succ j ih =>
    intro t d s pc le o D mo Pk s0
    obtain ⟨lt, nw, b', g, h⟩ := OneCpu.pick_act B.io B.tab Ke.calm.cr3 on_ D mo Pk
    have pn' : b'.prog = none := by rcases h with ⟨_, D', _⟩ | ⟨_, D', _⟩ <;> exact D'.prog
    obtain ⟨t2, P, e, s2⟩ := exact_step Ck hi B Rm F Fi s0 o (.io Ke big on_ D) D.prog nw (fun e => OneCpu.io_only B.user_ B.io (show pc < 32 by omega) ((D.ip pc mo).symm.trans e)) g pn'
    subst e
    rcases h with ⟨s', D', mo', Pk'⟩ | ⟨s', D', ans⟩
    · obtain ⟨t3, s3, P3, a, b, c⟩ := ih (t := t2) (d := t2.x.p.port) (by omega) (Trap.Entry.Port.Own.refl _) D' mo' Pk' s2
      exact ⟨t3, s3, P.trans P3, a, b, c⟩
    · exact ⟨t2, s', P, D', ans, s2⟩
/-- **From compiled code to the next program, or to the end**, where all characters that are fetched are the one that has been chosen -/
theorem amid_passes (Ck : Checks cf N img p) (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (B : BootedAt X u y code p N top rd wr sb sym ent C cc gate m0 adr0 t0.x.p) (Rm : Rom u wr K) (F : Reads code K m) (Fi : Fits A u K m) (so : Sound A K m t0) {m1 : Trap.Mach} {o1 : List Trap.Io} {s0 c1 : Cpu} {nk : Nat} (big : nk ≤ 2 ^ 64) (c : Fin 256) :
    ∀ (D d : Nat) {n : Nat} {t : TFull}, d < D → Amid img X N u top rd wr sb C cc gate t0.x.p m1 o1 s0 c1 c nk d t.x.p → RunsT u t0 n t → n + d + 1 ≤ 2 ^ 64 →
      ∃ n' k' t', Passes u Quiet t n' k' t' ∧ n' ≤ d + 1 ∧ (Next img X N u top rd wr sb C cc gate t0.x.p m1 o1 s0 c1 c t'.x.p ∨ Ended t'.x.p) := by
  have sound : ∀ {n t}, RunsT u t0 n t → n ≤ 2 ^ 64 → Sound A K m t := fun R b => (tlb_runs Ck hi B Rm F Fi so.1 so.2.1 so.2.2 R b).2
  intro D
  induction D with
  | zero => exact fun _ _ _ h => absurd h (Nat.not_lt_zero _)
  | succ D ih =>
    intro d n t lt S R bg
    obtain ⟨n1, k1, t2, P, le, h, _⟩ := can_tlb' Ck hi B Rm F Fi (between_can Ck hi B S big) t rfl (sound R (by omega))
    have R2 := P.runs R
    -- where something has been written or read, `user` hasn't been entered yet
    have on : ∀ {n3 k3 t3 d'}, Passes u Quiet t n3 k3 t3 → n3 ≤ 1 → d' < d → Amid img X N u top rd wr sb C cc gate t0.x.p m1 o1 s0 c1 c nk d' t3.x.p →
        ∃ n' k' t', Passes u Quiet t n' k' t' ∧ n' ≤ d + 1 ∧ (Next img X N u top rd wr sb C cc gate t0.x.p m1 o1 s0 c1 c t'.x.p ∨ Ended t'.x.p) := fun {n3 k3 t3 d'} P3 l3 l' S' => by
      obtain ⟨n4, k4, t4, P4, l4, h4⟩ := ih d' (by omega) S' (P3.runs R) (by omega)
      exact ⟨n3 + n4, k3 + k4, t4, P3.trans P4, by omega, h4⟩
    rcases h with h | h | ⟨S', h⟩ | ⟨d', l', S'⟩
    · exact ⟨n1, k1, t2, P, by omega, .inl h⟩
    · exact ⟨n1, k1, t2, P, by omega, .inr h⟩
    · -- `getc` is called: the character is there
      obtain ⟨l, ob, w, tr, s0', s, k, Ke, H, Al, v, lk⟩ := S'
      obtain ⟨Do, on_⟩ := Ke.enter_io Ck hi B big (k := .get) (.inr (.inl ⟨h, rfl⟩))
      have ow := Trap.Entry.Port.type_own t2.x.p.port c
      obtain ⟨t3, s3, P3, Di, ans, _⟩ := get_passes Ck hi B Rm F Fi Ke big on_ c 9 (pc := 8) (Nat.le_refl _) ow (Do.port ow) rfl (show Picks c _ _ 8 from rfl) (sound R2 (by omega))
      obtain ⟨_, x, _, K'⟩ := Ke.answered Ck hi B big on_ Di (.inr (.inl ⟨h, rfl⟩))
      obtain ⟨d', l', S'⟩ := amid_less Ck hi B big K' H Al v lk fun y ex => by
        have w1 := wired_one Ke Di K'
        subst ex
        rw [ans] at w1
        have w1 : [Trap.Io.inp c.val].filterMap onWire = [Trap.Io.inp y].filterMap onWire := w1
        rw [List.filterMap_cons_some (show onWire (.inp c.val) = some (.inp c.val) from if_pos c.isLt)] at w1
        by_cases q : y < 256
        · rw [List.filterMap_cons_some (show onWire (.inp y) = some (.inp y) from if_pos q)] at w1
          injection w1 with w1; injection w1 with w1; exact w1.symm
        · rw [List.filterMap_cons_none (show onWire (.inp y) = none from if_neg q)] at w1; cases w1
      exact on (P.trans P3) (by omega) l' S'
    · exact on P (by omega) l' S'
/-- **From an interrupt to the next program, or to the kernel's end**, by a path on which the character is the one that has been chosen, if the program has asked for one -/
theorem Begun.typed_way (Bg : Begun cf N img p X u y t0) (R : RunsT u t0 n t) (I : Interrupted u t e t1) (c : Fin 256) (big : n + 2 < 2 ^ 64) :
    ∃ n' k' t', Passes u Quiet t1 n' k' t' ∧ n' ≤ 2 ∧ (t'.x.p.prog.isSome ∨ Ended t'.x.p) ∧ (t'.x.p.prog.isSome → e = .int 128 → t.x.p.st.g rax = 8 → t.x.p.ip.toNat < 2 ^ 47 → t'.x.p.port.wire = t.x.p.port.wire ++ [.inp c]) := by
  obtain ⟨f, ef⟩ := Option.isSome_iff_exists.1 I.prog
  have R1 := runsT_prog R I.prog I.1
  obtain @⟨code, top, rd, wr, sb, sym, ent, C, cc, gate, mm, adr0, K, A, mb, Ck, hi, B, Rm, F, Fi, s, H, n0⟩ := Bg
  obtain ⟨m1, l, o, tr, b2, n1, s0, c0, c1, Hs, i, M, we, Ke, a, g, S, In, wi⟩ := start_inside Ck hi B (tlb_runs Ck hi B Rm F Fi s H n0 R (by omega)).1 ef I.2 (by omega)
  obtain ⟨n2, k2, t2, P2, l2, h2, _⟩ := can_tlb' Ck hi B Rm F Fi (inward_can Ck hi B Ke a (by omega) g S i In wi c) t1 rfl (tlb_runs Ck hi B Rm F Fi s H n0 R1 (by omega)).2
  -- what the program finds at the end: `trap` has run once, with the answer of `getc`
  have fin : ∀ {t' : TFull}, Next img X N u top rd wr sb C cc gate t0.x.p m1 o s0 c1 c t'.x.p → t'.x.p.prog.isSome ∧ (e = .int 128 → t.x.p.st.g rax = 8 → t.x.p.ip.toNat < 2 ^ 47 → t'.x.p.port.wire = t.x.p.port.wire ++ [.inp c]) := fun ⟨l', w, tr', b1, n3, s0', c', k, K', I', md, w', Al, v⟩ => by
    refine ⟨inside_runs I' md, fun ee e8 low => ?_⟩
    subst ee
    obtain ⟨_, m, Fn, _⟩ := OneCpu.user_known Hs M.user
    obtain ⟨m', F', o1, r', T, st, e⟩ := Al.along.arrives (T := fun w m' => ∃ o1 r', Trap.Talks 0 m.h 0 m.r o1 r' ∧ Trap.Step 0 { m with r := r' } (.trap 0) m' ∧ w = o1) (Hs.go (.user i)) (Trap.Entry.UserCode.event_carries (w := []) Hs Fn i fun o1 r' m' T st => ⟨o1, r', T, st, rfl⟩) (fun _ _ _ _ _ _ _ n _ => n.elim) md
    have Sh := M.shown Fn ef
    have r8 : m.r 0 = 8 := (Sh.reg rax).symm.trans (by rw [e8]; rfl)
    have low : m.r 16 < 2 ^ 47 := by rw [← Sh.cpu (by decide)]; exact low
    obtain ⟨q, r⟩ := Trap.some_runs Fn.reached (Fn.user.1 M.user)
    obtain ⟨x, e1, _⟩ := Trap.call_reads Fn.reached r low r8 T st
    subst e1; subst e
    have := v x (List.mem_singleton.2 rfl)
    subst this
    rw [w', K'.wire, we, List.filterMap_append, List.append_assoc]
    rw [show [Trap.Io.inp c.val].filterMap onWire = [.inp c.val] from List.filterMap_cons_some (show onWire (.inp c.val) = some (.inp c.val) from if_pos c.isLt)]
  rcases h2 with h | S'
  · obtain ⟨a, b⟩ := fin h
    exact ⟨n2, k2, t2, P2, by omega, .inl a, fun _ => b⟩
  · obtain ⟨n3, k3, t3, P3, l3, h⟩ := amid_passes Ck hi B Rm F Fi ⟨s, H, n0⟩ (by omega) c 2 1 (by decide) S' (P2.runs R1) (by omega)
    rcases h with h | h
    · obtain ⟨a, b⟩ := fin h
      exact ⟨n2 + n3, k2 + k3, t3, P2.trans P3, by omega, .inl a, fun _ => b⟩
    · exact ⟨n2 + n3, k2 + k3, t3, P2.trans P3, by omega, .inr h, fun a => by rw [h.1] at a; cases a⟩

/-! ## Part 3. One system call of a program that is alone -/
/-- **How many frames a program has that is alone**, after an interrupt by a device or a system call, when it runs again: as many as before, unless it has asked for a page and got it; and then at most four more -/
theorem Begun.counted (Bg : Begun cf N img p X u y t0) (R : RunsT u t0 n t) (I : Interrupted u t e t1) (w : Who u t.x.p q) (o : Only u t.x.p q) (low : t.x.p.ip.toNat < 2 ^ 47) (us : Usual t e) (P : Passes u (Idle u (· = q)) t1 n' k' t') (big : n + n' < 2 ^ 64) (h' : t'.x.p.prog.isSome) (w2 : Who u t'.x.p q) :
    ((e = .int 128 → t.x.p.st.g 0 = 1 → t'.x.p.st.g 0 ≠ 0) → count u t'.x.p q = count u t.x.p q) ∧ count u t'.x.p q ≤ count u t.x.p q + 4 := by
  obtain ⟨m, oo, r1, m1, m', wr, Sh, Rc, nz, T, tr, Sh', Aw, _, so⟩ := Bg.after R I P big h'
  have r := (Sh.runs q).1 w
  have r' := (Sh'.runs q).1 w2
  have lm : m.r 16 < 2 ^ 47 := by rw [← Sh.cpu (by decide)]; exact low
  have So : Trap.Sole 0 m q := fun x l => o x ((Sh.there x).2 l)
  rw [Sh'.num_ w.1, Sh.num_ w.1]
  rcases us with ⟨v, rfl⟩ | ⟨rfl, nr⟩
  · obtain rfl := T.same fun a => Trap.Entry.irq_ne v a.1
    have := (Trap.undisturbed_frames Rc r.1 (.cons tr (.inr ⟨Trap.Entry.beat_irq v, lm⟩) Aw)).1
    exact ⟨fun _ => this, by omega⟩
  · have R2 : Trap.Reached 0 X (Trap.image 0 img) m1 := (T.reached nz Rc).next tr
    have tr : Trap.Step 0 { m with r := r1 } (.trap 0) m1 := tr
    have T : Trap.Talks 0 m.h 0 m.r oo r1 := T
    have m0 : m.r 0 = (t.x.p.st.g 0).toNat := (Sh.reg rax).symm
    have l2 : live 0 m1.h q := by
      refine (Trap.call_returns (s := { m with r := r1 }) (T.reached nz Rc) r (by show r1 16 < _; rw [T.reg (by decide)]; exact lm) (by show r1 0 ≠ 6; rw [T.reg (by decide), m0]; rcases nr with e | e | e | e <;> rw [show t.x.p.st.g 0 = _ from e] <;> decide) tr).1
    rw [(Trap.undisturbed_frames R2 l2 Aw).1]
    have keep : m.r 0 = 7 ∨ m.r 0 = 8 ∨ m.r 0 = 10 → Trap.frames 0 m1.h q = Trap.frames 0 m.h q := fun nr => Trap.alone_keeps Rc So r lm nr T tr
    rcases nr with e | e | e | e
    · have e0 : m.r 0 = 1 := by rw [m0, show t.x.p.st.g 0 = _ from e]; rfl
      obtain rfl := T.same fun a => by have := a.2.1; omega
      have cm := Trap.costs_most Rc r.1 (m.r 5)
      have tk := Trap.call_takes Rc r lm tr (.inl e0)
      refine ⟨fun h => ?_, by split at tk <;> omega⟩
      rwa [if_neg fun g0 => h rfl e ?_] at tk
      have x := (Trap.undisturbed R2 l2 Aw).2.2.1 0 (by decide)
      rw [g0] at x
      unfold Trap.reg at x; rw [if_pos r'.2] at x
      exact BitVec.eq_of_toNat_eq ((Sh'.reg rax).trans x)
    all_goals
      have := keep (by rw [m0, show t.x.p.st.g 0 = _ from e]; decide)
      exact ⟨fun _ => this, by omega⟩
/-- **A system call of a program that is alone, with the answer that has been chosen**: from `t`, where it is about to call the kernel, there is a run on which it does what its instructions say, to the moment at which it runs again.  One step of `Solo.lean` has taken place; if the program has asked for a character, it has got `c`;
    if it has asked for a page where it has none, and has no more than 76 frames with four more, it has got it; and nobody else has written or read anything -/
theorem Begun.serviced (Bg : Begun cf N img p X u y t0) (R : RunsT u t0 n t) (h : t.x.p.prog.isSome) (w : Who u t.x.p q) (z : winLen u t.x.p q = 0) (o : Only u t.x.p q) (S : (look (tables t.x.p) t.x.p).Fine) (cs : (look (tables t.x.p) t.x.p).calls) (c : Fin 256) (big : n + 2 < 2 ^ 64) :
    ∃ n' t' es, Obeys u q t n' t' ∧ n' ≤ 2 ∧ t'.x.p.prog.isSome ∧ Who u t'.x.p q ∧ winLen u t'.x.p q = 0 ∧ Only u t'.x.p q ∧ Solo.Step (look (tables t.x.p) t.x.p) es (look (tables t'.x.p) t'.x.p) ∧ t'.x.p.port.wire = t.x.p.port.wire ++ es.filterMap onWire ∧
      (t.x.p.st.g 0 = 8 → es = [.inp c]) ∧ (t.x.p.st.g 0 ≠ 1 → count u t'.x.p q = count u t.x.p q) ∧
      (t.x.p.st.g 0 = 1 → (t.x.p.st.g 5).toNat < 2 ^ 47 → (look (tables t.x.p) t.x.p).rd (t.x.p.st.g 5) = false → count u t.x.p q + 4 ≤ 76 → t'.x.p.st.g 0 = 0 ∧ count u t'.x.p q ≤ count u t.x.p q + 4) := by
  obtain ⟨F, _⟩ := Bg.fit R (by omega) h
  have C := (Bg.works n t R (by omega)).2.2.2.2
  have L : Leads t (tables t.x.p) := fun va a => ⟨fun _ => now t.x.p, fun _ => C.now_, (X86.userO_const _ _ _ _).symm⟩
  obtain ⟨low, nr⟩ : (t.x.p.ip + 2).toNat < 2 ^ 47 ∧ (t.x.p.st.g rax = 1 ∨ t.x.p.st.g rax = 7 ∨ t.x.p.st.g rax = 8 ∨ t.x.p.st.g rax = 10) := by
    rcases S.2 with ⟨_, _, e, _⟩ | h
    · rw [Solo.View.calls_next cs] at e; cases e
    · exact h.2
  -- the program gets behind `int 128` and calls the kernel
  obtain ⟨f, ef⟩ := Option.isSome_iff_exists.1 h
  have leg : legal f.toNat = true := by
    obtain ⟨⟨m1, l, o, s0, c, _, _, _, Hs, _, M, _, _⟩, _, _⟩ := Bg.later means_quiet R .nil (by omega) ef ef
    obtain ⟨_, m, Fn, _⟩ := OneCpu.user_known Hs M.user
    rw [M.fl]; exact Fn.leg M.user
  obtain ⟨t1, g, e1⟩ := steps_over ef leg (t.x.p.ip + 2)
  have R1 := runsT_prog R h g
  have h1 : t1.x.p.prog.isSome := by rw [e1]; exact h
  have w1 : Who u t1.x.p q := by rw [e1]; exact w
  have o1 : Only u t1.x.p q := by rw [e1]; exact o
  have low1 : t1.x.p.ip.toNat < 2 ^ 47 := by rw [e1]; exact low
  have ra : t1.x.p.st.g = t.x.p.st.g := by rw [e1]
  have wi1 : t1.x.p.port.wire = t.x.p.port.wire := by rw [e1]
  have co1 : count u t1.x.p q = count u t.x.p q := by rw [e1]; rfl
  have lk1 : look (tables t1.x.p) t1.x.p = { look (tables t.x.p) t.x.p with ip := (look (tables t.x.p) t.x.p).ip + 2 } := by rw [e1]; rfl
  obtain ⟨t2, I⟩ := Bg.interrupts (e := .int 128) R1 (by omega) h1 (show 128 < 256 by decide) nofun
  have us : Usual t1 (.int 128) := .inr ⟨rfl, by rw [ra]; exact nr⟩
  have sp : Spares u t1.x.p (.int 128) q := .inr ⟨low1, .inr ⟨rfl, fun e => by rw [ra] at e; rw [e] at nr; revert nr; decide⟩⟩
  obtain ⟨n', k', t', P, le, h', ty⟩ := Bg.typed_way R1 I c (by omega)
  have h' := h'.resolve_right (Bg.open_ R1 I ⟨w1.1, w1.2.1⟩ sp (P.imp fun _ _ h => h.elim) (by omega))
  have P := P.imp (P' := Idle u (· = q)) fun _ _ h => h.elim
  obtain ⟨o2, w2⟩ := Bg.only_after R1 I us o1 P (by omega) h'
  obtain ⟨a, _, b, _⟩ := Bg.resumed R1 I w1 (by rw [e1]; exact z) low1 us P (by omega) h' w2
  obtain ⟨es, w0, st, wi, no⟩ := b rfl _ cs lk1
  rw [no o1, List.append_nil, wi1] at wi
  have O : Obeys u q t (0 + n') t' := (Obeys.call .nil h w L cs g (Trap.Entry.Port.Own.refl _) e1 I).passes P
  rw [Nat.zero_add] at O
  have cs' := Bg.counted R1 I w1 o1 low1 us P (by omega) h' w2
  rw [ra, co1] at cs'
  -- in the words of Trap.lean
  obtain ⟨m, oo, r1, m1, m', wr, Sh, Rc, nz, T, tr, Sh', Aw, _, so⟩ := Bg.after R1 I P (by omega) h'
  have r := (Sh.runs q).1 w1
  have r' := (Sh'.runs q).1 w2
  have lm : m.r 16 < 2 ^ 47 := by rw [← Sh.cpu (by decide)]; exact low1
  have So : Trap.Sole 0 m q := fun x l => o1 x ((Sh.there x).2 l)
  have R2 : Trap.Reached 0 X (Trap.image 0 img) m1 := (T.reached nz Rc).next tr
  have tr : Trap.Step 0 { m with r := r1 } (.trap 0) m1 := tr
  have T : Trap.Talks 0 m.h 0 m.r oo r1 := T
  have m0 : m.r 0 = (t.x.p.st.g 0).toNat := by rw [← ra]; exact (Sh.reg rax).symm
  have l2 : live 0 m1.h q := by
    refine (Trap.call_returns (s := { m with r := r1 }) (T.reached nz Rc) r (by show r1 16 < _; rw [T.reg (by decide)]; exact lm) (by show r1 0 ≠ 6; rw [T.reg (by decide), m0]; rcases nr with e | e | e | e <;> rw [show t.x.p.st.g 0 = _ from e] <;> decide) tr).1
  have cn0 : count u t.x.p q = Trap.frames 0 m.h q := co1.symm.trans (Sh.num_ w.1)
  refine ⟨n', t', es, O, le, h', w2, a, o2, st, wi, fun e8 => ?_, fun n1 => ?_, fun e1' lt5 rd0 few => ?_⟩
  · -- the character
    have ty := ty h' rfl (by rw [ra]; exact e8) low1
    rw [wi, wi1] at ty
    have ty := List.append_cancel_left ty
    have e8 : (look (tables t.x.p) t.x.p).st.g 0 = 8 := e8
    obtain ⟨x, rfl⟩ := st.asks cs e8
    by_cases l : x.toNat < 256
    · rwa [List.filterMap_cons_some (show onWire (.inp x.toNat) = some (.inp x.toNat) from if_pos l)] at ty
    · rw [List.filterMap_cons_none (show onWire (.inp x.toNat) = none from if_neg l)] at ty; cases ty
  · exact cs'.1 fun _ e => absurd e n1
  · -- the page
    have e0 : m.r 0 = 1 := by rw [m0, e1']; rfl
    have r5 : m.r 5 = (t.x.p.st.g 5).toNat := by rw [← ra]; exact (Sh.reg 5).symm
    obtain rfl := T.same fun a => by have := a.2.1; omega
    have new : Trap.sees 0 m q (m.r 5) = none := by
      have F1 := (Bg.fit R1 (by omega) h1).1
      have := congrFun (congrArg Solo.View.rd (lk1.symm.trans (Sh.look F1 r))) (t.x.p.st.g 5)
      rw [show ({ look (tables t.x.p) t.x.p with ip := (look (tables t.x.p) t.x.p).ip + 2 } : Solo.View).rd (t.x.p.st.g 5) = false from rd0] at this
      rw [r5]; exact Option.isNone_iff_eq_none.1 (by rw [Option.isNone_iff_eq_none]; exact Option.not_isSome_iff_eq_none.1 (by rw [show (Trap.sees 0 m q (t.x.p.st.g 5).toNat .read).isSome = false from this.symm]; decide))
    have cm := Trap.costs_most Rc r.1 (m.r 5)
    have g0 := Trap.alone_gets Rc So r lm tr e0 (by rw [r5]; exact lt5) new (by omega)
    refine ⟨?_, cs'.2⟩
    have x := (Trap.undisturbed R2 l2 Aw).2.2.1 0 (by decide)
    rw [g0] at x
    unfold Trap.reg at x; rw [if_pos r'.2] at x
    exact BitVec.eq_of_toNat_eq ((Sh'.reg rax).trans x)

/-! ## Part 4. Any number of steps -/
/-- **What a program can get to on the small machine, when `x` is typed, it can get to on the kernel**: the program runs in `t`, it is alone, its window for messages is closed, it is safe, and it has few enough frames for the pages that it will ask for.  If it can get from its view to one with `Q` (`Solo.Gets`),
    then there is a run from `t` on which it does what its instructions say, to a moment at which it runs and has such a view; and what has gone over the wire is exactly what it has read, `x`, and what it has written -/
theorem Begun.gets (Bg : Begun cf N img p X u y t0) {Q : List Trap.Io → Solo.View → Prop} {g k : Nat} {x : List Nat} {es : List Trap.Io} {s : Solo.View} (G : Solo.Gets Q g k x es s) :
    ∀ {n : Nat} {t : TFull}, RunsT u t0 n t → t.x.p.prog.isSome → Who u t.x.p q → winLen u t.x.p q = 0 → Only u t.x.p q → look (tables t.x.p) t.x.p = s → Safe s → count u t.x.p q + 4 * g ≤ 76 → n + 2 * k + 1 < 2 ^ 64 →
      ∃ n' t' es', Obeys u q t n' t' ∧ n' ≤ 2 * k ∧ t'.x.p.prog.isSome ∧ Who u t'.x.p q ∧ Solo.Steps s es' (look (tables t'.x.p) t'.x.p) ∧ Q (es ++ es') (look (tables t'.x.p) t'.x.p) ∧ Solo.Parrot.read es' = x ∧ t'.x.p.port.wire = t.x.p.port.wire ++ es'.filterMap onWire := by
  -- after a system call it goes on
  have on : ∀ {g k : Nat} {x : List Nat} {es e1 : List Trap.Io} {s : Solo.View} {n n1 : Nat} {t t1 : TFull}, RunsT u t0 n t → Safe s → Obeys u q t n1 t1 → n + n1 < 2 ^ 64 → Solo.Step s e1 (look (tables t1.x.p) t1.x.p) → t1.x.p.port.wire = t.x.p.port.wire ++ e1.filterMap onWire →
      (RunsT u t0 (n + n1) t1 → Safe (look (tables t1.x.p) t1.x.p) → ∃ n' t' es', Obeys u q t1 n' t' ∧ n' ≤ 2 * k ∧ t'.x.p.prog.isSome ∧ Who u t'.x.p q ∧ Solo.Steps (look (tables t1.x.p) t1.x.p) es' (look (tables t'.x.p) t'.x.p) ∧ Q (es ++ e1 ++ es') (look (tables t'.x.p) t'.x.p) ∧ Solo.Parrot.read es' = x ∧ t'.x.p.port.wire = t1.x.p.port.wire ++ es'.filterMap onWire) →
      ∃ n' t' es', Obeys u q t n' t' ∧ n' ≤ n1 + 2 * k ∧ t'.x.p.prog.isSome ∧ Who u t'.x.p q ∧ Solo.Steps s es' (look (tables t'.x.p) t'.x.p) ∧ Q (es ++ es') (look (tables t'.x.p) t'.x.p) ∧ Solo.Parrot.read es' = Solo.Parrot.read e1 ++ x ∧ t'.x.p.port.wire = t.x.p.port.wire ++ es'.filterMap onWire :=
    fun {g k x es e1 s n n1 t t1} R S O big st wi h => by
      have S1 : Safe (look (tables t1.x.p) t1.x.p) := fun l v P => S _ _ ((Solo.Steps.snoc .nil st).trans P)
      obtain ⟨n', t', es', O', le', h', w', P, q', rx, wi'⟩ := h (O.runs Bg R (by omega)) S1
      exact ⟨n1 + n', t', e1 ++ es', O.trans O', by omega, h', w', (Solo.Steps.snoc .nil st).trans P, by rw [← List.append_assoc]; exact q', by rw [Solo.Parrot.read_app, rx], by rw [wi', wi, List.filterMap_append, List.append_assoc]⟩
  -- which step it was
  have two : ∀ {v : Solo.View} {a b : Word}, v.st.g 0 = a → v.st.g 0 = b → a ≠ b → False := fun e e' ne => ne (e.symm.trans e')
  induction G with
  | here q' =>
    intro n t R h w z o lk S few big
    exact ⟨0, t, [], .nil, Nat.zero_le _, h, w, by rw [lk]; exact .nil, by rw [lk, List.append_nil]; exact q', rfl, (List.append_nil _).symm⟩
  | @op g k x es s any oo nx st ip e ex _ ih =>
    intro n t R h w z o lk S few big
    subst lk
    obtain ⟨F, _⟩ := Bg.fit R (by omega) h
    have C := (Bg.works n t R (by omega)).2.2.2.2
    have L : Leads t (tables t.x.p) := fun va a => ⟨fun _ => now t.x.p, fun _ => C.now_, (X86.userO_const _ _ _ _).symm⟩
    obtain ⟨t', W, D⟩ := Solo.does F h (fun t1 W => (Bg.within R (by omega) W).2) ex
    obtain ⟨w2, a2, lk, wi, on_⟩ := Bg.executed R (by omega) h w ex W D
    have cn : count u t'.x.p q = count u t.x.p q := Bg.kwords R (by omega) h D (131447 + q) (by have := w.1; omega) (.inr (by omega))
    have O : Obeys u q t 0 t' := .op .nil h w L e ex W D
    have := on (g := g) (k := k) (es := es) R S O (by omega) (by rw [lk]; exact .op e ex) (by rw [wi]; exact (List.append_nil _).symm) fun R1 S1 => by
      rw [List.append_nil]; rw [lk] at S1 ⊢
      exact ih R1 W.prog w2 (a2.trans z) (on_ o) lk S1 (by rw [cn]; exact few) big
    rw [Nat.zero_add] at this; exact this
  | @out g k x es s cs g0 _ ih =>
    intro n t R h w z o lk S few big
    subst lk
    obtain ⟨n1, t1, e1, O, le, h1, w1, z1, o1, st, wi, _, cn, _⟩ := Bg.serviced R h w z o (S _ _ .nil) cs 0 (by omega)
    have cn := cn fun e => two g0 e (by decide)
    obtain ⟨rfl, lk⟩ := st.is_out cs g0
    obtain ⟨n', t', es', a, b, c⟩ := on (g := g) (k := k) (x := x) (es := es) R S O (by omega) st wi fun R1 S1 => by
      rw [lk] at S1 ⊢
      exact ih R1 h1 w1 z1 o1 lk S1 (by rw [cn]; exact few) (by omega)
    exact ⟨n', t', es', a, by omega, c⟩
  | @inp g k c x es s cs g0 lt _ ih =>
    intro n t R h w z o lk S few big
    subst lk
    obtain ⟨n1, t1, e1, O, le, h1, w1, z1, o1, st, wi, ch, cn, _⟩ := Bg.serviced R h w z o (S _ _ .nil) cs ⟨c, lt⟩ (by omega)
    have cn := cn fun e => two g0 e (by decide)
    have ch := ch g0
    subst ch
    have lk := st.is_inp
    obtain ⟨n', t', es', a, b, h2, w2, P, q', rx, c'⟩ := on (g := g) (k := k) (x := x) (es := es) R S O (by omega) st wi fun R1 S1 => by
      rw [lk] at S1 ⊢
      exact ih R1 h1 w1 z1 o1 lk S1 (by rw [cn]; exact few) (by omega)
    exact ⟨n', t', es', a, by omega, h2, w2, P, q', rx.trans (congrArg (· ++ x) (show Solo.Parrot.read [.inp c] = [c] from List.filterMap_cons_some (if_pos lt))), c'⟩
  | @sleep g k x es s cs g0 _ ih =>
    intro n t R h w z o lk S few big
    subst lk
    -- something has to be typed, or the kernel would rest for ever; it isn't fetched
    obtain ⟨n1, t1, e1, O, le, h1, w1, z1, o1, st, wi, _, cn, _⟩ := Bg.serviced R h w z o (S _ _ .nil) cs 0 (by omega)
    have cn := cn fun e => two g0 e (by decide)
    obtain ⟨rfl, a, la, lk⟩ := st.is_sleep cs g0
    obtain ⟨n', t', es', a, b, c⟩ := on (g := g) (k := k) (x := x) (es := es) R S O (by omega) st wi fun R1 S1 => by
      rw [List.append_nil]; rw [lk] at S1 ⊢
      exact ih a la R1 h1 w1 z1 o1 lk S1 (by rw [cn]; exact few) (by omega)
    exact ⟨n', t', es', a, by omega, c⟩
  | @page g k x es s cs g0 lt5 fr _ ih =>
    intro n t R h w z o lk S few big
    subst lk
    obtain ⟨n1, t1, e1, O, le, h1, w1, z1, o1, st, wi, _, _, pg⟩ := Bg.serviced R h w z o (S _ _ .nil) cs 0 (by omega)
    obtain ⟨g1, cn⟩ := pg g0 lt5 (fr _ rfl) (by omega)
    obtain ⟨rfl, lk⟩ := st.is_page cs g0 g1
    obtain ⟨n', t', es', a, b, c⟩ := on (g := g) (k := k) (x := x) (es := es) R S O (by omega) st wi fun R1 S1 => by
      rw [List.append_nil]; rw [lk] at S1 ⊢
      exact ih R1 h1 w1 z1 o1 lk S1 (by omega) (by omega)
    exact ⟨n', t', es', a, by omega, c⟩
/-- **The first program, when it begins, has at most 65 frames** -/
theorem Begun.first_count (Bg : Begun cf N img p X u y t0) (Q : Passes u Quiet t0 n' k' t) (big : n' < 2 ^ 64) (h : t.x.p.prog.isSome) (w : Who u t.x.p q) : count u t.x.p q ≤ 65 := by
  obtain ⟨f, ef⟩ := Option.isSome_iff_exists.1 h
  obtain ⟨Ck, hi, B, Rm, Rd, Fi, s, H, n0⟩ := Bg
  cases Paths.dawn Ck hi B (Q.paths Ck hi B Rm Rd Fi s H n0 .nil (by omega)) with
  | kern K => rw [K.calm.prog] at h; cases h
  | @user _ b1 m1 s0 c K Bo I L we =>
    have M := Inside.mirror I ef
    cases L with
    | step m' => rw [M.user] at m'; cases m'
    | here Q =>
      obtain ⟨_, e, _, Fn⟩ := Q
      cases e
      rw [(M.shown Fn ef).num_ w.1]
      exact Trap.boot_frames Bo (by decide) Fn.reached w.1
/-- what is known about the first program at every moment, besides its view: it can still read its image; and as long as it can read nothing else, it has at most 65 frames, as in the beginning -/
def Frugal (img : Nat → Nat) (u : ULay) (q : Nat) (b : Proc) : Prop := (∀ a, (Solo.first img).rd a = true → (look (tables b) b).rd a = true) ∧ ((look (tables b) b).rd = (Solo.first img).rd → count u b q ≤ 65)
/-- ... while it runs, or since it was interrupted -/
inductive Slim (img : Nat → Nat) (u : ULay) (t0 : TFull) (q n : Nat) (z : TFull) : Prop
  | runs : z.x.p.prog.isSome → Who u z.x.p q → Frugal img u q z.x.p → Slim img u t0 q n z
  | waits {y1 z1 e n1 n2 k} : RunsT u t0 n1 y1 → Interrupted u y1 e z1 → Who u y1.x.p q → Only u y1.x.p q → winLen u y1.x.p q = 0 → y1.x.p.ip.toNat < 2 ^ 47 → Usual y1 e → (e = .int 128 → ∃ s : Solo.View, s.calls ∧ look (tables y1.x.p) y1.x.p = { s with ip := s.ip + 2 }) →
      Frugal img u q y1.x.p → Passes u (Idle u (· = q)) z1 n2 k z → n1 + n2 = n → Slim img u t0 q n z
/-- when it runs again, it is still so -/
theorem Slim.settle (Bg : Begun cf N img p X u y t0) {z : TFull} (S : Slim img u t0 q n z) (big : n < 2 ^ 64) (h : z.x.p.prog.isSome) (w : Who u z.x.p q) : Frugal img u q z.x.p := by
  cases S with
  | runs _ _ l => exact l
  | @waits y1 z1 e n1 n2 k R I w1 o1 cl low us cs l P en =>
    obtain ⟨c1, _⟩ := Bg.counted R I w1 o1 low us P (by omega) h w
    obtain ⟨_, b1, b2, _⟩ := Bg.resumed R I w1 cl low us P (by omega) h w
    rcases us with ⟨v, rfl⟩ | ⟨rfl, _⟩
    · have c1 := c1 nofun
      have e := b1 ⟨v, rfl⟩
      unfold Frugal; rw [e, c1]; exact l
    · obtain ⟨s, cs, lk⟩ := cs rfl
      obtain ⟨es, _, st, _⟩ := b2 rfl s cs lk
      have rd1 : (look (tables y1.x.p) y1.x.p).rd = s.rd := by rw [lk]
      have g1 : y1.x.p.st.g = s.st.g := congrArg (fun s : Solo.View => s.st.g) lk
      obtain ⟨a, b⟩ := st.rights
      refine ⟨fun x hx => a x (by rw [← rd1]; exact l.1 x hx), fun e => ?_⟩
      rcases b with ⟨same, n0⟩ | ⟨x, x0, x1⟩
      · rw [c1 fun _ e1 => n0 cs (by rw [← g1]; exact e1)]
        exact l.2 (by rw [rd1, ← same, e])
      · -- it has got a page: then it can read something new
        rw [e] at x1
        have := l.1 x x1
        rw [rd1, x0] at this; cases this
/-- **On every run of the first program**, if it is safe on the small machine -/
theorem Begun.slim (Bg : Begun cf N img p X u y t0) (R : RunsT u t0 n t) (h : t.x.p.prog.isSome) (w : Who u t.x.p q) (z : winLen u t.x.p q = 0) (o : Only u t.x.p q) (S : Safe (look (tables t.x.p) t.x.p)) (l : Frugal img u q t.x.p) (O : Obeys u q t n' t') : n + n' < 2 ^ 64 → Slim img u t0 q (n + n') t' := by
  induction O with
  | nil => exact fun _ => .runs h w l
  | @other n1 y1 z1 O ne g co ih =>
    intro big
    cases ih (by omega) with
    | runs pr w1 => exact absurd w1 (co pr)
    | waits R I w1 o1 cl low us cs l P en => exact .waits R I w1 o1 cl low us cs l (P.snoc ne g fun pr q' e w' => co pr (e ▸ w')) (by omega)
  | @device n1 y1 z1 v O w1 I ih =>
    intro big
    obtain ⟨es, _, a, b, _, _, so⟩ := (Bg.state R h w z S O big).settle Bg big I.prog w1
    exact .waits (O.runs Bg R big) I w1 (so o).2 a (S _ _ b).1 (.inl ⟨_, rfl⟩) nofun ((ih big).settle Bg big I.prog w1) .nil rfl
  | @op n1 y1 z1 T any oo nx st ip O pr w1 L e1 e2 W D ih =>
    intro big
    have R1 := O.runs Bg R big
    obtain rfl := (Bg.fit R1 big pr).2.1 T L
    have l1 := (ih big).settle Bg big pr w1
    obtain ⟨w2, _, lk, _⟩ := Bg.executed R1 big pr w1 e2 W D
    have cn : count u z1.x.p q = count u y1.x.p q := Bg.kwords R1 big pr D (131447 + q) (by have := w.1; omega) (.inr (by omega))
    refine .runs W.prog w2 ?_
    unfold Frugal; rw [lk, cn]; exact l1
  | @call n1 y1 y2 z1 T d O pr w1 L cs g ow e1 I ih =>
    intro big
    have R1 := O.runs Bg R big
    obtain rfl := (Bg.fit R1 big pr).2.1 T L
    obtain ⟨es, _, a, b, _, _, so⟩ := (Bg.state R h w z S O big).settle Bg big pr w1
    have l1 := (ih big).settle Bg big pr w1
    obtain ⟨low, nr⟩ : (y1.x.p.ip + 2).toNat < 2 ^ 47 ∧ (y1.x.p.st.g rax = 1 ∨ y1.x.p.st.g rax = 7 ∨ y1.x.p.st.g rax = 8 ∨ y1.x.p.st.g rax = 10) := by
      rcases (S _ _ b).2 with ⟨_, _, e, _⟩ | h
      · rw [Solo.View.calls_next cs] at e; cases e
      · exact h.2
    exact .waits (runsT_prog R1 pr g) I (by rw [e1]; exact w1) (by rw [e1]; exact (so o).2) (by rw [e1]; exact a) (by rw [e1]; exact low) (.inr ⟨rfl, by rw [e1]; exact nr⟩) (fun _ => ⟨_, cs, by rw [e1]; rfl⟩) (by rw [e1]; exact l1) .nil rfl
  | @wild n1 y1 z1 T O pr w1 L no nc g ih =>
    intro big
    have R1 := O.runs Bg R big
    obtain rfl := (Bg.fit R1 big pr).2.1 T L
    obtain ⟨es, _, _, b, _⟩ := (Bg.state R h w z S O big).settle Bg big pr w1
    rcases (S _ _ b).2 with ⟨oo, nx, e, ex⟩ | h
    · have := ex ⟨false, false, false, false⟩
      rw [no _ oo nx e] at this; cases this
    · exact absurd h.1 nc
/-- **It can always get the processor again**: from every moment on every run there is a run to one at which it runs -/
theorem Begun.again (Bg : Begun cf N img p X u y t0) (R : RunsT u t0 n t) (h : t.x.p.prog.isSome) (w : Who u t.x.p q) (z : winLen u t.x.p q = 0) (o : Only u t.x.p q) (S : Safe (look (tables t.x.p) t.x.p)) (O : Obeys u q t n' t') (big : n + n' + 1 < 2 ^ 64) :
    ∃ n2 t2, Obeys u q t' n2 t2 ∧ n2 ≤ 1 ∧ t2.x.p.prog.isSome ∧ Who u t2.x.p q := by
  cases Bg.state R h w z S O (by omega) with
  | runs a b => exact ⟨0, t', .nil, Nat.zero_le _, a, b⟩
  | @waits _ v1 y1 z1 e n1 n2 k s R1 I w1 cl low us Q en St h' c d so =>
    have sp : Spares u y1.x.p e q := .inr ⟨low, us.imp id fun ⟨a, b⟩ => ⟨a, by rcases b with b | b | b | b <;> rw [b] <;> decide⟩⟩
    obtain ⟨n3, k3, t2, P, l3, x, _⟩ := Bg.next_ (O.runs Bg R (by omega)) (by omega)
    have P' : Passes u (Idle u (· = q)) t' n3 k3 t2 := P.imp fun _ _ h => h.elim
    have Q2 := Q.trans P'
    have h2 := x.resolve_right (Bg.open_ R1 I ⟨w1.1, w1.2.1⟩ sp (Bg.elsewhere_ R1 I ⟨w1.1, w1.2.1⟩ sp Q2 (by omega)) (by omega))
    obtain ⟨_, w2⟩ := Bg.only_after R1 I us (so o).2 Q2 (by omega) h2
    have := (Obeys.nil (u := u) (q := q)).passes P'
    rw [Nat.zero_add] at this
    exact ⟨n3, t2, this, l3, h2, w2⟩
/-- **The first program can always go on as it can on the small machine**: `t` is the first moment at which a program runs, on any path from the kernel's first instruction on.  If the image is safe on the machine of `Solo.lean`, then on every run on which the program does what its instructions say, to any later moment `t'`:
    * there is a run on to a moment at which it runs;
    * and if it runs in `t'`, then `es0` is what it has read and written until then, all of which, and nothing else, has gone over the wire; and whatever it can get to from its view when `x` is typed from now on (`Solo.Gets`), it can get to here: there is a run from `t'` on, on which exactly `x` comes in, to such a view.
    It may ask for two pages more, if it hasn't got any yet, and for none otherwise -/
theorem Begun.anytime (Bg : Begun cf N img p X u y t0) (P : Passes u Quiet t0 n k' t) (big : n < 2 ^ 64) (h : t.x.p.prog.isSome) : ∃ q, Who u t.x.p q ∧ (Safe (Solo.first img) → ∀ {n' t'}, Obeys u q t n' t' → n + n' + 1 < 2 ^ 64 →
    (∃ n2 t2, Obeys u q t' n2 t2 ∧ n2 ≤ 1 ∧ t2.x.p.prog.isSome ∧ Who u t2.x.p q) ∧
    (t'.x.p.prog.isSome → Who u t'.x.p q → ∃ es0, Solo.Steps (Solo.first img) es0 (look (tables t'.x.p) t'.x.p) ∧ t'.x.p.port.wire = t0.x.p.port.wire ++ es0.filterMap onWire ∧
      ∀ {Q : List Trap.Io → Solo.View → Prop} {g k : Nat} {x : List Nat}, Solo.Gets Q g k x es0 (look (tables t'.x.p) t'.x.p) → (g = 0 ∨ g ≤ 2 ∧ (look (tables t'.x.p) t'.x.p).rd = (Solo.first img).rd) → n + n' + 2 * k + 1 < 2 ^ 64 →
        ∃ n2 t2 es, Obeys u q t' n2 t2 ∧ n2 ≤ 2 * k ∧ t2.x.p.prog.isSome ∧ Who u t2.x.p q ∧ Solo.Steps (look (tables t'.x.p) t'.x.p) es (look (tables t2.x.p) t2.x.p) ∧ Q (es0 ++ es) (look (tables t2.x.p) t2.x.p) ∧ Solo.Parrot.read es = x ∧ t2.x.p.port.wire = t'.x.p.port.wire ++ es.filterMap onWire)) := by
  obtain ⟨q, w, z, lk, o, wi⟩ := Bg.first_view P big h
  have R : RunsT u t0 n t := by have := P.runs .nil; rwa [Nat.zero_add] at this
  have l : Frugal img u q t.x.p := ⟨by rw [lk]; exact fun _ => id, fun _ => Bg.first_count P big h w⟩
  refine ⟨q, w, fun S {n' t'} O big' => ?_⟩
  have S' : Safe (look (tables t.x.p) t.x.p) := by rw [lk]; exact S
  refine ⟨Bg.again R h w z o S' O big', fun h' w' => ?_⟩
  have R' := O.runs Bg R (by omega)
  obtain ⟨es0, v, z', St, wv, _, so⟩ := (Bg.state R h w z S' O (by omega)).settle Bg (by omega) h' w'
  have l' := (Bg.slim R h w z o S' l O (by omega)).settle Bg (by omega) h' w'
  rw [lk] at St
  refine ⟨es0, St, by rw [wv, wi, (so o).1], fun {Q g k x} G hg big2 => ?_⟩
  have S2 : Safe (look (tables t'.x.p) t'.x.p) := fun l v P => S _ _ (St.trans P)
  have most : count u t'.x.p q ≤ 76 := by
    obtain ⟨m, Sh, Rc, _⟩ := Bg.shows R' (by omega) h'
    rw [Sh.num_ w.1]; exact Trap.frames_most Rc w.1
  exact Bg.gets G R' h' w' z' (so o).2 rfl S2 (by rcases hg with rfl | ⟨g2, rd⟩; exact most; have := l'.2 rd; omega) big2
end
end KernelRuns
#print axioms KernelRuns.Begun.typed_way
#print axioms KernelRuns.Begun.serviced
#print axioms KernelRuns.Begun.gets
#print axioms KernelRuns.Begun.anytime
