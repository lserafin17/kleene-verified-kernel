-- SPDX-License-Identifier: LicenseRef-INRIA-CompCert
/-
  What is typed is fetched, on every run of the kernel.

  `InTime.lean` says that a program on the finished kernel answers everything that the kernel has fetched, in a bounded number of turns.  A kernel that never fetched anything would meet that too.  Here is the step from the fingers to the kernel: a character that is in the port when the program asks for one is the answer (`Begun.heard`), and one that comes in while everybody sleeps ends the sleep.
  So everything that is typed is fetched, if nobody types over a character that hasn't been fetched yet: the port has room for one (`Unhurried`).

    Part 1  from system call 8 to the answer, on every path (`Hears`, `Begun.heard`)
    Part 2  what a step of a run does to the port, and what has been typed (`typed`) on a run
    Part 3  the program asks, on every run (`Begun.gets_char`); from one character to the next one (`Begun.next_char`, `Begun.round_`, `Begun.whole`)

  This file depends on code under INRIA's non-commercial license (see ../README.md).
-/
import InTime
import Typed
open Evaluate MIR.Cl MIR.Cl.KernelMain MIR.Calls.Paging MIR.Calls.Paging.Process
open CompCert4Lean CompCert4Lean.Common CompCert4Lean.Common.AST CompCert4Lean.Common.Events CompCert4Lean.Common.Memory CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Lib.Integers
open Machine Lower PlainCalls PlainWorld OutsideNums
open Trap.Entry (Cpu Event legal)
open Trap.Entry.UserCode (ULay Round Hist Called CStep Phase Along AlongN Idles entry)
open Trap.Entry.Port (PLay Call onWire Uart Own Sure)
open Trap.Entry.Tlb (Uses)
open OneCpu (Proc XCode Go Act entries Got Turns typed)
open TlbBytes (TFull TStep TLeads Held Current past now root)
open Decode (fetch)
open MIR.Calls (upd)
open Solo (Map Leads look tables Did Within Fit Safe wire_grows Given Soon Due Asking Dozing Modest)
open Solo.Parrot (read written read_app)
set_option maxRecDepth 100000
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace KernelRuns

/-! ## Part 1. From the call to the answer -/
/-- every answer in the record is a character; or there is one, at least -/
def Heeded (w : List Trap.Io) : Prop := (∀ x, Trap.Io.inp x ∈ w → x < 256) ∨ ∃ c, c < 256 ∧ Trap.Io.inp c ∈ w
theorem Heeded.one {x : Nat} (h : Heeded [.inp x]) : x < 256 := by
  rcases h with h | ⟨c, l, m⟩
  · exact h x (List.mem_singleton.2 rfl)
  · cases List.mem_singleton.1 m; exact l
theorem Heeded.snoc {w : List Trap.Io} {e : Trap.Io} (h : Heeded w) (g : ∀ x, e = .inp x → x < 256) : Heeded (w ++ [e]) := by
  rcases h with h | ⟨c, l, m⟩
  · exact .inl fun x m => (List.mem_append.1 m).elim (h x) fun m => g x (List.mem_singleton.1 m).symm
  · exact .inr ⟨c, l, List.mem_append_left _ m⟩
/-- a character on the wire is in the record -/
theorem on_record {w : List Trap.Io} {c : Nat} (h : Trap.Io.inp c ∈ w.filterMap onWire) : Trap.Io.inp c ∈ w := by
  obtain ⟨e, m, h⟩ := List.mem_filterMap.1 h
  cases e with
  | inp x => unfold onWire at h; dsimp only at h; split at h <;> cases h; exact m
  | _ => cases h
/-- **Where the machine is, and how it got there**, as `Follow` in Notices.lean; and in addition: since `o1` had been written and read, `getc` has given a character whenever there was one.  A character had come in then (`Got`, which is said beside this) -/
inductive Hears (X : X86.PMem) (img : Nat → Nat) (u : ULay) (y : PLay) (N top : Nat) (rd wr : Word → Bool) (sb : Values.block) (C : Values.block → ptrofs → Word) (cc : Machine.Code) (gate : Word → Option AST.external_function) (b0 : Proc) (m1 : Trap.Mach) (ph0 : Phase) (o1 : List Trap.Io) (n k : Nat) (b : Proc) : Prop
  | kern {l ob w t s0 s} : Kern X img u N top rd wr sb C cc gate b0 n (l ++ [⟨s0.h, s0.g 4, s.h, s.g 0⟩]) (o1 ++ w ++ ob) t b → Hist u 0 X (Trap.image 0 img) pc m1 l (o1 ++ w) (.back s0 s) → AlongN u 0 Nobody ph0 k w (.back s0 s) → Heeded (w ++ ob) → Hears X img u y N top rd wr sb C cc gate b0 m1 ph0 o1 n k b
  | user {l w t b1 n1 s0 c} : Kern X img u N top rd wr sb C cc gate b0 n1 l (o1 ++ w) t b1 → n1 + 1 ≤ n → gate b1.ip = some userF → OneCpu.Same u 0 b1 s0 → OneCpu.Inside u 0 X (Trap.image 0 img) pc m1 l (o1 ++ w) s0 b1.st.mem b c → b.port.wire = b1.port.wire →
      AlongN u 0 Nobody ph0 k w (.code s0 c) → Heeded w → Hears X img u y N top rd wr sb C cc gate b0 m1 ph0 o1 n k b
  | io {l ob w t b1 md c s0 s} {j : Call} : Kern X img u N top rd wr sb C cc gate b0 n (l ++ [⟨s0.h, s0.g 4, s.h, s.g 0⟩]) (o1 ++ w ++ ob) t b1 → (gate b1.ip = some putF ∧ (∃ c, j = .put c) ∨ gate b1.ip = some getF ∧ j = .get ∨ gate b1.ip = some restF ∧ j = .rest) → Trap.Entry.Port.Roomy u (b1.st.g 7).toNat →
      OneCpu.Doing y u 0 (OneCpu.shown b1 X (heap img u b1) md) b1.port.wire j b1.st.mem b c → Hist u 0 X (Trap.image 0 img) pc m1 l (o1 ++ w) (.back s0 s) → AlongN u 0 Nobody ph0 k w (.back s0 s) → Heeded (w ++ ob) →
      (j = .get → (∃ c, c < 256 ∧ Trap.Io.inp c ∈ w ++ ob) ∨ ∃ pc, c.mode = .kern pc ∧ Sure c b.port pc) → Hears X img u y N top rd wr sb C cc gate b0 m1 ph0 o1 n k b
section
variable {img : Nat → Nat} {X : X86.PMem} {cf : Config.CompilerConfig} {N : Nat} {p : X86.Asm.program} {u : ULay} {y : PLay} {code : XCode} {top : Nat} {rd wr : Word → Bool} {sb : Values.block} {sym ent_ : AST.ident → Word} {C : Values.block → ptrofs → Word} {cc : Machine.Code}
  {gate : Word → Option AST.external_function} {m0 : mem} {adr0 : Values.block → Word} {b0 b : Proc} {n k : Nat} {t : List event} {m1 : Trap.Mach} {ph0 : Phase} {o1 : List Trap.Io}
theorem Hears.more {n' : Nat} (F : Hears X img u y N top rd wr sb C cc gate b0 m1 ph0 o1 n k b) (h : n ≤ n') : Hears X img u y N top rd wr sb C cc gate b0 m1 ph0 o1 n' k b := by
  cases F with
  | kern K a b z => exact .kern (K.more h) a b z
  | user K a b c d e f z => exact .user K (Nat.le_trans a h) b c d e f z
  | io K a b c d e z s => exact .io (K.more h) a b c d e z s
variable [End] (Ck : Checks cf N img p) (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (A : BootedAt X u y code p N top rd wr sb sym ent_ C cc gate m0 adr0 b0)
include Ck hi A
/-- a step of `user`; `follow_user` -/
theorem hears_user {l w b1 n1 s0 c} (K : Kern X img u N top rd wr sb C cc gate b0 n1 l (o1 ++ w) t b1) (a : n1 + 1 ≤ n) (big : n ≤ 2 ^ 64) (h : gate b1.ip = some userF) (S : OneCpu.Same u 0 b1 s0) (I : OneCpu.Inside u 0 X (Trap.image 0 img) pc m1 l (o1 ++ w) s0 b1.st.mem b c) (we : b.port.wire = b1.port.wire)
    (Al : AlongN u 0 Nobody ph0 k w (.code s0 c)) (z : Heeded w) {b'} (g : Go u code b (some b')) (co : b.prog.isSome → Quiet b b') : Hears X img u y N top rd wr sb C cc gate b0 m1 ph0 o1 n (k + begins b b') b' := by
  have w' := (inside_wire A.user_ I g).trans we
  rcases I.go A.user_ g with ⟨c', g1, I'⟩ | ⟨c', g1, B⟩
  · have Al' := Al.snoc g1 fun s0' s s1 e e' md => by
      cases e; cases e'
      exact co ((runs_iff I.there).2 md)
    rw [List.append_nil, begins_iff I.there I'.there] at Al'
    exact .user K a h S I' w' Al' z
  · have Al' := Al.snoc g1 fun _ _ _ _ e _ => by cases e
    rw [List.append_nil] at Al'
    rw [begins_none B.prog]
    exact .kern (ob := []) (by rw [List.append_nil]; exact (K.returned Ck hi A (by omega) h B S w').more a) B.hist Al' (by rw [List.append_nil]; exact z)
/-- a step of `putc`, `getc` or `rest`: if a character was there when `getc` was called, it returns with one -/
theorem hears_io {l ob w b1 md c s0 s} {j : Call} (K : Kern X img u N top rd wr sb C cc gate b0 n (l ++ [⟨s0.h, s0.g 4, s.h, s.g 0⟩]) (o1 ++ w ++ ob) t b1) (big : n ≤ 2 ^ 64) (h : gate b1.ip = some putF ∧ (∃ c, j = .put c) ∨ gate b1.ip = some getF ∧ j = .get ∨ gate b1.ip = some restF ∧ j = .rest) (on_ : Trap.Entry.Port.Roomy u (b1.st.g 7).toNat)
    (D : OneCpu.Doing y u 0 (OneCpu.shown b1 X (heap img u b1) md) b1.port.wire j b1.st.mem b c) (H : Hist u 0 X (Trap.image 0 img) pc m1 l (o1 ++ w) (.back s0 s)) (Al : AlongN u 0 Nobody ph0 k w (.back s0 s)) (z : Heeded (w ++ ob))
    (su : j = .get → (∃ c, c < 256 ∧ Trap.Io.inp c ∈ w ++ ob) ∨ ∃ pc, c.mode = .kern pc ∧ Sure c b.port pc) {b'} (g : Go u code b (some b')) : Hears X img u y N top rd wr sb C cc gate b0 m1 ph0 o1 n (k + begins b b') b' := by
  have done : ∀ {c'}, OneCpu.Did u 0 (OneCpu.shown b1 X (heap img u b1) md) b1.port.wire j b1.st.mem b' c' → (j = .get → (∃ c, c < 256 ∧ Trap.Io.inp c ∈ w ++ ob) ∨ c'.g 0 < 256) → Hears X img u y N top rd wr sb C cc gate b0 m1 ph0 o1 n (k + begins b b') b' := fun {c'} D' s' => by
    obtain ⟨_, x, ix, K'⟩ := K.answered Ck hi A big on_ D' h
    have w1 := wired_one K D' K'
    rw [List.append_assoc] at K'
    rw [begins_none K'.calm.prog]
    refine .kern K' H Al ?_
    rw [← List.append_assoc]
    rcases h with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · refine z.snoc fun v ex => ?_
      subst ex
      have w1 : [Trap.Io.out _] = List.filterMap onWire [Trap.Io.inp v] := w1
      unfold onWire at w1
      by_cases c : v < 256
      · exact c
      · simp [c] at w1
    · rcases s' rfl with ⟨v, l, m⟩ | lt
      · exact .inr ⟨v, l, List.mem_append_left _ m⟩
      · refine z.snoc fun v ex => ?_
        subst ex
        have w1 : [Trap.Io.inp (c'.g 0)].filterMap onWire = [Trap.Io.inp v].filterMap onWire := w1
        rw [List.filterMap_cons_some (show onWire (.inp (c'.g 0)) = some (.inp (c'.g 0)) from if_pos lt)] at w1
        by_cases q : v < 256
        · exact q
        · rw [List.filterMap_cons_none (show onWire (.inp v) = none from if_neg q)] at w1; cases w1
    · obtain rfl := ix.2 rfl
      exact z.snoc nofun
  have plain : (j = .get → ∃ c, c < 256 ∧ Trap.Io.inp c ∈ w ++ ob) → Hears X img u y N top rd wr sb C cc gate b0 m1 ph0 o1 n (k + begins b b') b' := fun q => by
    obtain ⟨_, _, ⟨c', _, D'⟩ | ⟨c', _, D'⟩⟩ := D.go A.io A.tab K.calm.cr3 on_ g
    · rw [begins_none D'.prog]; exact .io K h on_ D' H Al z fun e => .inl (q e)
    · exact done D' fun e => .inl (q e)
  by_cases e : j = .get
  · subst e
    rcases su rfl with q | ⟨pc, m, S⟩
    · exact plain fun _ => q
    · rcases D.sure A.io A.tab K.calm.cr3 on_ m S g with ⟨c', pc', D', m', S'⟩ | ⟨c', D', lt⟩
      · rw [begins_none D'.prog]; exact .io K h on_ D' H Al z fun _ => .inr ⟨pc', m', S'⟩
      · exact done D' fun _ => .inr lt
  · exact plain fun q => absurd q e
open Classical in
/-- **One step**, if a character has come in -/
theorem Hears.go (F : Hears X img u y N top rd wr sb C cc gate b0 m1 ph0 o1 n k b) (G : Got (b0.port.wire ++ o1.filterMap onWire) b.port) (big : n + (if b.prog = none ∧ b.ip = W (u.int.loc entry) then 1 else 0) ≤ 2 ^ 64) {b'} (g : Go u code b (some b')) (co : b.prog.isSome → Quiet b b') :
    Hears X img u y N top rd wr sb C cc gate b0 m1 ph0 o1 (n + if b.prog = none ∧ b.ip = W (u.int.loc entry) then 1 else 0) (k + begins b b') b' := by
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
      exact hears_user Ck hi A K (Nat.le_refl _) big h (Kern.same K.tables _) I rfl Al' z g co
    · obtain ⟨D, on_⟩ := K.enter_io Ck hi A big' (k := .put 0) (.inl ⟨h, rfl⟩)
      exact (hears_io Ck hi A K big' (.inl ⟨h, _, rfl⟩) on_ D H Al z nofun g).more (Nat.le_add_right _ _)
    · obtain ⟨D, on_⟩ := K.enter_io Ck hi A big' (k := .get) (.inr (.inl ⟨h, rfl⟩))
      refine (hears_io Ck hi A K big' (.inr (.inl ⟨h, rfl⟩)) on_ D H Al z (fun _ => ?_) g).more (Nat.le_add_right _ _)
      -- a character is there, or one has been fetched before
      obtain ⟨s, es, q⟩ := G
      rw [K.wire, List.append_assoc o1, List.filterMap_append, ← List.append_assoc] at es
      obtain rfl := List.append_cancel_left es
      exact q.symm.imp (fun ⟨c, l, m⟩ => ⟨c, l, on_record m⟩) fun q => ⟨8, rfl, q⟩
    · obtain ⟨D, on_⟩ := K.enter_io Ck hi A big' (k := .rest) (.inr (.inr ⟨h, rfl⟩))
      exact (hears_io Ck hi A K big' (.inr (.inr ⟨h, rfl⟩)) on_ D H Al z nofun g).more (Nat.le_add_right _ _)
    · have K' := ((K.ran A h).2.2 b' g).1
      rw [begins_none K'.calm.prog]
      exact (Hears.kern K' H Al z).more (Nat.le_add_right _ _)
  | user K a h S I w Al z => exact (hears_user Ck hi A K a big' h S I w Al z g co).more (Nat.le_add_right _ _)
  | io K h on_ D H Al z s => exact (hears_io Ck hi A K big' h on_ D H Al z s g).more (Nat.le_add_right _ _)
theorem Hears.paths {n' k' b'} (F : Hears X img u y N top rd wr sb C cc gate b0 m1 ph0 o1 n k b) (G : Got (b0.port.wire ++ o1.filterMap onWire) b.port) (Q : Paths u code Quiet b n' k' b') (big : n + n' ≤ 2 ^ 64) :
    Hears X img u y N top rd wr sb C cc gate b0 m1 ph0 o1 (n + n') (k + k') b' ∧ Got (b0.port.wire ++ o1.filterMap onWire) b'.port := by
  induction Q with
  | nil => exact ⟨F, G⟩
  | snoc _ g co ih =>
    obtain ⟨F, G⟩ := ih (by omega)
    rw [← Nat.add_assoc, ← Nat.add_assoc]; exact ⟨F.go Ck hi A G (by omega) g co, G.go g⟩
end
section
variable {cf : Config.CompilerConfig} {N : Nat} {img : Nat → Nat} {p : X86.Asm.program} {X : X86.PMem} {u : ULay} {y : PLay} {t0 t t1 t' z : TFull} {n n1 n' k' q : Nat}
variable [End]
/-- **What is in the port when a program asks for a character is the answer**, on every path: a program is in system call 8, and something has come in.  When the next program runs, a character has gone over the wire, and nothing else.  (Which one, isn't said, since another one may have come in over it; see `Unhurried`) -/
theorem Begun.heard (Bg : Begun cf N img p X u y t0) (R : RunsT u t0 n t) (I : Interrupted u t (.int 128) t1) (e8 : t.x.p.st.g rax = 8) (low : t.x.p.ip.toNat < 2 ^ 47) (h : t.x.p.port.got.isSome = true) (P : Passes u Quiet t1 n' k' t') (big : n + n' < 2 ^ 64) (h' : t'.x.p.prog.isSome) :
    ∃ c : Fin 256, t'.x.p.port.wire = t.x.p.port.wire ++ [.inp c] := by
  obtain ⟨f, ef⟩ := Option.isSome_iff_exists.1 I.prog
  have R1 := runsT_prog R I.prog I.1
  obtain @⟨code, top, rd, wr, sb, sym, ent0, C, cc, gate, mm, adr0, K0, A, mb, Ck, hi, B, Rm, F, Fi, s, H, n0⟩ := Bg
  obtain ⟨m1, l, o, tr, b2, n2, s0, c0, c1, Hs, i, M, we, Ke, a, g, S, In, wi⟩ := start_inside Ck hi B (tlb_runs Ck hi B Rm F Fi s H n0 R (by omega)).1 ef I.2 (by omega)
  have F0 : Hears X img u y N top rd wr sb C cc gate t0.x.p m1 (.code s0 c1) o n 0 t1.x.p := .user (w := []) (by rw [List.append_nil]; exact Ke) a g S (by rw [List.append_nil]; exact In) wi .nil (.inl nofun)
  have G0 : Got (t0.x.p.port.wire ++ o.filterMap onWire) t1.x.p.port := by
    obtain ⟨_, _, d, _, _, _, _, ow, _, e1⟩ := I
    rw [← we, e1]; exact (Got.start h).own ow
  obtain ⟨F1, _⟩ := F0.paths Ck hi B G0 (P.paths Ck hi B Rm F Fi s H n0 R1 (by omega)) (by omega)
  cases F1 with
  | kern K => rw [K.calm.prog] at h'; cases h'
  | io _ _ _ D => rw [D.prog] at h'; cases h'
  | user K' _ _ _ I' w' Al z =>
    have md := (runs_iff I'.there).1 h'
    obtain ⟨_, m, Fn, _⟩ := OneCpu.user_known Hs M.user
    obtain ⟨m', F', o2, r', T, st, e⟩ := Al.along.arrives (T := fun w m' => ∃ o1 r', Trap.Talks 0 m.h 0 m.r o1 r' ∧ Trap.Step 0 { m with r := r' } (.trap 0) m' ∧ w = o1) (Hs.go (.user i)) (Trap.Entry.UserCode.event_carries (w := []) Hs Fn i fun o1 r' m' T st => ⟨o1, r', T, st, rfl⟩) (fun _ _ _ _ _ _ _ n _ => n.elim) md
    have Sh := M.shown Fn ef
    have r8 : m.r 0 = 8 := (Sh.reg rax).symm.trans (by rw [e8]; rfl)
    have low : m.r 16 < 2 ^ 47 := by rw [← Sh.cpu (by decide)]; exact low
    obtain ⟨q, r⟩ := Trap.some_runs Fn.reached (Fn.user.1 M.user)
    obtain ⟨x, e1, _⟩ := Trap.call_reads Fn.reached r low r8 T st
    subst e1; subst e
    have lt := z.one
    refine ⟨⟨x, lt⟩, ?_⟩
    rw [w', K'.wire, we, List.filterMap_append, List.append_assoc]
    rw [show [Trap.Io.inp x].filterMap onWire = [.inp x] from List.filterMap_cons_some (show onWire (.inp x) = some (.inp x) from if_pos lt)]
end

/-! ## Part 2. The port on a run, and what has been typed -/
/-- **Nobody types over a character**: one that is in the port stays there until it is fetched.  (The port has room for one.  A terminal that waits, or somebody who types slowly, does this) -/
def Unhurried (b : Nat → Proc) : Prop := ∀ i c, (b i).port.got = some c → (b (i + 1)).port.got = some c ∨ (b (i + 1)).port.wire = (b i).port.wire ++ [.inp c]
/-- **The text `x` is typed on this run**, from its beginning on, and nothing else; and whenever there is no character in the port and something is left, the next one comes in with the next step -/
def Types (x : List Nat) (b : Nat → Proc) : Prop := (∀ i, typed (b i).port <+: typed (b 0).port ++ x) ∧ ∀ i, (b i).port.got = none → typed (b i).port = typed (b 0).port ++ x ∨ (typed (b i).port).length < (typed (b (i + 1)).port).length
section
variable {cf : Config.CompilerConfig} {N : Nat} {img : Nat → Nat} {p : X86.Asm.program} {X : X86.PMem} {u : ULay} {y : PLay} {t0 t t1 t' z : TFull} {n n1 n' k' q : Nat} {r : Nat → TFull} {w : Nat → What}
variable [End]
/-- what a step does to the port, whoever makes it -/
theorem Begun.turns (Bg : Begun cf N img p X u y t0) (R : RunsT u t0 n t) (big : n < 2 ^ 64) (ne : ¬ Ended t.x.p) (g : TStep t (some z)) : ∃ d : Uart, Trap.Entry.Port.Own t.x.p.port d ∧ Turns d z.x.p.port := by
  obtain ⟨Ck, hi, B, Rm, F, Fi, s, H, n0⟩ := Bg
  obtain ⟨R', s⟩ := tlb_runs Ck hi B Rm F Fi s H n0 R (by omega)
  rcases (R'.inv Ck hi B (by omega)).all Ck hi B (by split <;> omega) with E | ⟨nn, _, _⟩
  · exact absurd E ne
  · obtain ⟨⟨ow, a⟩, _⟩ := (tlb_go Ck hi B Rm F Fi R' (by omega) s nn).2 z g
    exact ⟨_, ow, OneCpu.act_turned a⟩
theorem prog_open {b : Proc} (h : b.prog.isSome) : ¬ Ended b := fun E => by rw [E.1] at h; cases h
/-- ... in a step of a run -/
theorem Begun.port_step (Bg : Begun cf N img p X u y t0) (Lo : Lone img u t0 q n t) (O : Obeys u q t n1 (r 0)) (Rn : Run u q (n + n1) r w) {i : Nat} (big : n + n1 + ent u (procs r) i < 2 ^ 64) : ∃ d : Uart, Trap.Entry.Port.Own (procs r i).port d ∧ Turns d (procs r (i + 1)).port := by
  have R := (Rn.obeys O big).runs Bg Lo.run (by omega)
  have big : n + (n1 + ent u (procs r) i) < 2 ^ 64 := by omega
  have M := Rn i (by omega)
  generalize w i = wi at M
  cases M with
  | other ne g _ => exact Bg.turns R big ne g
  | device _ I => exact Bg.turns R big (prog_open I.prog) I.1
  | op _ _ _ _ _ W D => obtain ⟨_, _, d, e, _, _, ow⟩ := D.rest; exact ⟨d, ow, .inl (by show (r (i + 1)).x.p.port = _; rw [e])⟩
  | call pr _ _ _ g ow ey I =>
    obtain ⟨d', o', t'⟩ := Bg.turns (runsT_prog R pr g) big (prog_open I.prog) I.1
    rw [ey] at o'
    exact ⟨d', ow.trans o', t'⟩
  | wild pr _ _ _ _ g => exact Bg.turns R big (prog_open pr) g
/-- **A character that has come in stays in the port until one is fetched** -/
theorem Begun.stays (Bg : Begun cf N img p X u y t0) (Lo : Lone img u t0 q n t) (O : Obeys u q t n1 (r 0)) (Rn : Run u q (n + n1) r w) {i j : Nat} (le : i ≤ j) {w0 : List Trap.Io} (G : Got w0 (procs r i).port) : n + n1 + ent u (procs r) j < 2 ^ 64 → Got w0 (procs r j).port := by
  induction le with
  | refl => exact fun _ => G
  | @step m l ih =>
    intro big
    have := ent_mono (u := u) (b := procs r) (Nat.le_succ m)
    obtain ⟨d, ow, tu⟩ := Bg.port_step Lo O Rn (i := m) (by omega)
    exact ((ih (by omega)).own ow).turns tu
/-- the wire only grows -/
theorem Begun.grows (Bg : Begun cf N img p X u y t0) (Lo : Lone img u t0 q n t) (O : Obeys u q t n1 (r 0)) (Rn : Run u q (n + n1) r w) {i j : Nat} (le : i ≤ j) : n + n1 + ent u (procs r) j < 2 ^ 64 → ∃ s, (r j).x.p.port.wire = (r i).x.p.port.wire ++ s := by
  induction le with
  | refl => exact fun _ => ⟨[], (List.append_nil _).symm⟩
  | @step m l ih =>
    intro big
    have := ent_mono (u := u) (b := procs r) (Nat.le_succ m)
    obtain ⟨d, ow, tu⟩ := Bg.port_step Lo O Rn (i := m) (by omega)
    obtain ⟨s, e⟩ := ih (by omega)
    obtain ⟨s', e'⟩ := tu.wire
    exact ⟨s ++ s', by rw [show (r (m + 1)).x.p.port.wire = _ from e', ow.wire, ← List.append_assoc]; exact congrArg (· ++ s') e⟩
theorem Begun.reads (Bg : Begun cf N img p X u y t0) (Lo : Lone img u t0 q n t) (O : Obeys u q t n1 (r 0)) (Rn : Run u q (n + n1) r w) {i j : Nat} (le : i ≤ j) (big : n + n1 + ent u (procs r) j < 2 ^ 64) : read (r i).x.p.port.wire <+: read (r j).x.p.port.wire := by
  obtain ⟨s, e⟩ := Bg.grows Lo O Rn le big
  rw [e, read_app]; exact List.prefix_append _ _
/-- **What has been typed stays typed** -/
theorem Begun.typed_on (Bg : Begun cf N img p X u y t0) (Lo : Lone img u t0 q n t) (O : Obeys u q t n1 (r 0)) (Rn : Run u q (n + n1) r w) (Un : Unhurried (procs r)) {i j : Nat} (le : i ≤ j) : n + n1 + ent u (procs r) j < 2 ^ 64 → typed (procs r i).port <+: typed (procs r j).port := by
  induction le with
  | refl => exact fun _ => List.prefix_rfl
  | @step m l ih =>
    intro big
    have := ent_mono (u := u) (b := procs r) (Nat.le_succ m)
    obtain ⟨d, ow, tu⟩ := Bg.port_step Lo O Rn (i := m) (by omega)
    exact (ih (by omega)).trans (OneCpu.typed_step ow tu (Un m))

/-! ## Part 3. From one character to the next one -/
/-- **The program asks, and the port has a character**: then the program gets one, on every run on which devices interrupt it at most `D` times in a row, before `user` has been entered more than `D + 1` times; and nothing else has gone over the wire -/
theorem Begun.gets_char_ (Bg : Begun cf N img p X u y t0) (Lo : Lone img u t0 q n t) (O : Obeys u q t n1 (r 0)) (Rn : Run u q (n + n1) r w) (Ki : Kindly y (procs r)) {D : Nat} (Sd : Steady D w) {a : Nat} {v : Solo.View} (As : Asking v) : ∀ (f : Nat) {x : Nat}, (∀ m, a ≤ m → m < a + x → ¬ (w m = .op ∨ w m = .call)) → D - devs w a x ≤ f →
    Here u q (r (a + x)) → view (r (a + x)) = v → (r (a + x)).x.p.port.got.isSome = true → n + n1 + ent u (procs r) (a + x) + f + 1 < 2 ^ 64 →
    ∃ (j : Nat) (c : Fin 256), a + x < j ∧ Here u q (r j) ∧ ent u (procs r) j ≤ ent u (procs r) (a + x) + (D - devs w a x) + 1 ∧ (r j).x.p.port.wire = (r (a + x)).x.p.port.wire ++ [.inp c] ∧ Solo.Step v [.inp c] (view (r j)) := by
  intro f
  induction f with
  | zero | succ f ih =>
    intro x nc le h ev hg big
    subst ev
    have big0 : n + n1 + ent u (procs r) (a + x) < 2 ^ 64 := by omega
    obtain ⟨R, z, o, l, on_, es, St, wv⟩ := Bg.known Lo (Rn.obeys O big0) (by omega) h
    rw [← Nat.add_assoc] at R
    have fine := Lo.safe _ _ St
    have e1 : ent u (procs r) (a + x + 1) = ent u (procs r) (a + x) := by show _ + entries u (r (a + x)).x.p = _; rw [entries_none h.1]; rfl
    have M := Rn (a + x) big0
    generalize ew : w (a + x) = wi at M
    cases M with
    | other _ _ co => exact absurd h.2 (co h.1)
    | @device v w1 I =>
      have us : Usual (r (a + x)) (.irq v) := .inl ⟨v, rfl⟩
      have d1 : devs w a (x + 1) = devs w a x + 1 := by show _ + (if _ then 1 else 0) = _; rw [if_pos ew]
      have dK := Sd a (x + 1) fun m l1 l2 => by
        by_cases e : m = a + x
        · subst e; rw [ew]; simp
        · exact nc m l1 (by omega)
      obtain ⟨j, d, k, lj, ed, ld, P, ot, ⟨hj, _⟩ | ⟨_, a, _⟩⟩ := Bg.returns_ Rn Ki R I e1 w1 o fine.1 us (by omega)
      · obtain ⟨_, sv, _, so⟩ := Bg.resumed R I w1 z fine.1 us P (by omega) hj.1 hj.2
        have wj := (so o).2 ⟨v, rfl⟩
        obtain ⟨x2, rfl⟩ : ∃ x2, j = a + (x + 1 + x2) := ⟨j - a - x - 1, by omega⟩
        have d2 : devs w a (x + 1 + x2) = devs w a x + 1 := (devs_add (x + 1) x2 fun m l1 l2 => by rw [ot m (by omega) l2]; nofun).trans d1
        have gj : (r (a + (x + 1 + x2))).x.p.port.got.isSome = true := by
          obtain ⟨s, es, q⟩ := Bg.stays Lo O Rn (i := a + x) (j := a + (x + 1 + x2)) (by omega) (OneCpu.Got.start hg) (by omega)
          have es : (r (a + (x + 1 + x2))).x.p.port.wire = (r (a + x)).x.p.port.wire ++ s := es
          rw [wj] at es
          obtain rfl : s = [] := by have := congrArg List.length es; rw [List.length_append] at this; exact List.eq_nil_of_length_eq_zero (by omega)
          exact q.resolve_right fun ⟨_, _, m⟩ => by cases m
        first
          | omega
          | (obtain ⟨j, c, b1, b2, b3, b4, b5⟩ := ih (x := x + 1 + x2) (fun m l1 l2 => by
                by_cases e : m = a + x
                · subst e; rw [ew]; simp
                · by_cases e2 : m < a + x
                  · exact nc m l1 e2
                  · rw [ot m (by omega) l2]; simp) (by omega) hj (sv ⟨v, rfl⟩) gj (by omega)
             exact ⟨j, c, by omega, b2, by omega, by rw [b4, wj], b5⟩)
      · cases a
    | @op T any oo nx st ip pr w1 L e ex W D' =>
      obtain rfl := on_ T L
      rw [show (look (tables (r (a + x)).x.p) (r (a + x)).x.p).next = none from Solo.View.calls_next As.1] at e; cases e
    | @wild T pr w1 L no ncs _ =>
      obtain rfl := on_ T L
      exact absurd As.1 ncs
    | @call y1 T d pr w1 L cs g ow ey I =>
      obtain rfl := on_ T L
      obtain ⟨low, _⟩ : ((r (a + x)).x.p.ip + 2).toNat < 2 ^ 47 ∧ _ := by
        rcases fine.2 with ⟨_, _, e, _⟩ | h
        · rw [Solo.View.calls_next cs] at e; cases e
        · exact h.2
      have e8 : (r (a + x)).x.p.st.g rax = 8 := As.2
      have R1 := runsT_prog R pr g
      have w1' : Who u y1.x.p q := by rw [ey]; exact w1
      have o1 : Only u y1.x.p q := by rw [ey]; exact o
      have low1 : y1.x.p.ip.toNat < 2 ^ 47 := by rw [ey]; exact low
      have e8' : y1.x.p.st.g rax = 8 := by rw [ey]; exact e8
      have us : Usual y1 (.int 128) := .inr ⟨rfl, .inr (.inr (.inl e8'))⟩
      have lk : look (tables y1.x.p) y1.x.p = { view (r (a + x)) with ip := (view (r (a + x))).ip + 2 } := by rw [ey]; rfl
      have R2 : RunsT u t0 (n + n1 + ent u (procs r) (a + x + 1)) (r (a + x + 1)) := by rw [e1]; exact runsT_prog R1 I.prog I.1
      obtain ⟨j, d', k, lj, hh, ed, ld, P, _⟩ := Bg.reach Rn Ki R2 (by omega)
      have P' := P.imp (P' := Idle u (· = q)) fun _ _ h => h.elim
      rcases hh with h' | h' | h'
      · have ne : j ≠ a + x + 1 := fun e => by subst e; have := I.none; rw [this] at h'; cases h'
        obtain ⟨c, wc⟩ := Bg.heard R1 I e8' low1 (by rw [ey]; exact ow.got hg) P (by omega) h'
        have hw := (Bg.only_after R1 I us o1 P' (by omega) h').2
        obtain ⟨_, _, sa, _⟩ := Bg.resumed R1 I w1' (by rw [ey]; exact z) low1 us P' (by omega) h' hw
        obtain ⟨es', w', st, wj, nw⟩ := sa rfl _ cs lk
        obtain rfl := nw o1
        obtain ⟨xx, rfl⟩ := Solo.ask_step st As
        have ex : [Trap.Io.inp xx.toNat] = [.inp c.val] := by
          rw [wc, List.append_nil] at wj
          have wj := (List.append_cancel_left wj).symm
          by_cases lt : xx.toNat < 256
          · rwa [List.filterMap_cons_some (show onWire (.inp xx.toNat) = some (.inp xx.toNat) from if_pos lt)] at wj
          · rw [List.filterMap_cons_none (show onWire (.inp xx.toNat) = none from if_neg lt)] at wj; cases wj
        rw [ex] at st
        exact ⟨j, c, by omega, ⟨h', hw⟩, by omega, by rw [wc, ey]; exact congrArg (· ++ _) ow.wire, st⟩
      · have sp : Spares u y1.x.p (.int 128) q := .inr ⟨low1, .inr ⟨rfl, by rw [e8']; decide⟩⟩
        exact absurd h' (Bg.open_ R1 I ⟨w1'.1, w1'.2.1⟩ sp (P.imp fun _ _ h => h.elim) (by omega))
      · have := (Bg.halts_ R1 I o1 us P' (by omega) h').2.1
        rw [e8'] at this; exact absurd this (by decide)
/-- ... from the moment at which it asks -/
theorem Begun.gets_char (Bg : Begun cf N img p X u y t0) (Lo : Lone img u t0 q n t) (O : Obeys u q t n1 (r 0)) (Rn : Run u q (n + n1) r w) (Ki : Kindly y (procs r)) {D : Nat} (Sd : Steady D w) {a : Nat} (h : Here u q (r a)) (As : Asking (view (r a))) (hg : (r a).x.p.port.got.isSome = true) (big : n + n1 + ent u (procs r) a + D + 1 < 2 ^ 64) :
    ∃ (j : Nat) (c : Fin 256), a < j ∧ Here u q (r j) ∧ ent u (procs r) j ≤ ent u (procs r) a + D + 1 ∧ (r j).x.p.port.wire = (r a).x.p.port.wire ++ [.inp c] ∧ Solo.Step (view (r a)) [.inp c] (view (r j)) :=
  Bg.gets_char_ Lo O Rn Ki Sd As D (x := 0) (fun m l1 l2 => absurd l2 (by omega)) (Nat.sub_le _ _) h rfl hg big
/-- **From a moment `a` to the next question, in `j`**: then all that had been typed until `a` has been fetched; or the program runs, asks, and gets the last character of it -/
theorem Begun.next_char (Bg : Begun cf N img p X u y t0) (Lo : Lone img u t0 q n t) (O : Obeys u q t n1 (r 0)) (Rn : Run u q (n + n1) r w) (Ki : Kindly y (procs r)) (Un : Unhurried (procs r)) {D : Nat} (Sd : Steady D w) {a j : Nat} (le : a ≤ j) (big : n + n1 + ent u (procs r) j + D + 1 < 2 ^ 64)
    (h : Here u q (r j) ∧ Asking (view (r j)) ∨ Halted y (r j).x.p) :
    typed (r a).x.p.port <+: read (r j).x.p.port.wire ∨ Here u q (r j) ∧ Asking (view (r j)) ∧ ∃ (j2 : Nat) (c : Fin 256), j < j2 ∧ Here u q (r j2) ∧ ent u (procs r) j2 ≤ ent u (procs r) j + D + 1 ∧ (r j2).x.p.port.wire = (r j).x.p.port.wire ++ [.inp c] ∧ Solo.Step (view (r j)) [.inp c] (view (r j2)) ∧
      typed (r a).x.p.port = read (r j2).x.p.port.wire := by
  have m1 : typed (r a).x.p.port <+: typed (r j).x.p.port := Bg.typed_on Lo O Rn Un le (by omega)
  cases e : (r j).x.p.port.got with
  | none => rw [OneCpu.typed_none e] at m1; exact .inl m1
  | some c0 =>
    rcases h with ⟨h, As⟩ | h
    · by_cases ln : (typed (r a).x.p.port).length ≤ (read (r j).x.p.port.wire).length
      · exact .inl (List.prefix_of_prefix_length_le m1 OneCpu.read_typed ln)
      · right
        rw [OneCpu.typed_some e] at m1
        have m1 : typed (r a).x.p.port = read (r j).x.p.port.wire ++ [c0.val] := m1.eq_of_length_le (by rw [List.length_append]; show _ + 1 ≤ _; omega)
        obtain ⟨j2, c, l2, h2, en, wc, st⟩ := Bg.gets_char Lo O Rn Ki Sd h As (by rw [e]; rfl) big
        refine ⟨h, As, j2, c, l2, h2, en, wc, st, ?_⟩
        have m2 : typed (r a).x.p.port <+: typed (r j2).x.p.port := Bg.typed_on Lo O Rn Un (Nat.le_of_lt (Nat.lt_of_le_of_lt le l2)) (by omega)
        have er : read (r j2).x.p.port.wire = read (r j).x.p.port.wire ++ [c.val] := by rw [wc, OneCpu.read_inp]
        exact (List.prefix_of_prefix_length_le m2 OneCpu.read_typed (by rw [er, m1, List.length_append, List.length_append]; exact Nat.le_refl _)).eq_of_length (by rw [er, m1, List.length_append, List.length_append]; rfl)
    · have := h.2.1; rw [e] at this; cases this
/-- **All that has been typed until `a` is fetched**, and then the program asks again, or sleeps, and the kernel halts: on every run on which devices interrupt it at most `D` times in a row, if on the machine of `Solo.lean` it asks after at most `M` steps, from everywhere -/
theorem Begun.round_steady (Bg : Begun cf N img p X u y t0) (Lo : Lone img u t0 q n t) (O : Obeys u q t n1 (r 0)) (Rn : Run u q (n + n1) r w) (Ki : Kindly y (procs r)) (Un : Unhurried (procs r)) {D : Nat} (Sd : Steady D w) {M : Nat} (So : ∀ {es s}, Solo.Steps (Solo.first img) es s → Soon Asking M s)
    {a : Nat} (big : n + n1 + ent u (procs r) a + (2 * M + 1) * (D + 1) + 3 < 2 ^ 64) :
    ∃ j, a ≤ j ∧ ent u (procs r) j ≤ ent u (procs r) a + (2 * M + 1) * (D + 1) + 1 ∧ (Here u q (r j) ∧ Asking (view (r j)) ∨ Sleeps img y t.x.p.port.wire (r j)) ∧ typed (r a).x.p.port <+: read (r j).x.p.port.wire := by
  have eM : (2 * M + 1) * (D + 1) = M * (D + 1) + M * (D + 1) + (D + 1) := by rw [Nat.add_mul, Nat.two_mul, Nat.add_mul, Nat.one_mul]
  have go : ∀ {i}, Here u q (r i) → n + n1 + ent u (procs r) i + M * (D + 1) + 2 < 2 ^ 64 → ∃ j, i ≤ j ∧ ent u (procs r) j ≤ ent u (procs r) i + M * (D + 1) ∧ (Here u q (r j) ∧ Asking (view (r j)) ∨ Sleeps img y t.x.p.port.wire (r j)) := fun {i} h big => by
    obtain ⟨_, _, _, _, _, es, St, _⟩ := Bg.known Lo (Rn.obeys O (i := i) (by omega)) (by omega) h
    exact Bg.in_time_ Lo O Rn Ki Sd (So St) h rfl big
  obtain ⟨j1, l1, e1, h1⟩ : ∃ j, a ≤ j ∧ ent u (procs r) j ≤ ent u (procs r) a + 1 + M * (D + 1) ∧ (Here u q (r j) ∧ Asking (view (r j)) ∨ Sleeps img y t.x.p.port.wire (r j)) := by
    obtain ⟨j0, l0, e0, h | h⟩ := Bg.resumes Lo O Rn Ki (i := a) (by omega)
    · obtain ⟨j, l, e, b⟩ := go h (by omega); exact ⟨j, by omega, by omega, b⟩
    · exact ⟨j0, l0, by omega, .inr h⟩
  rcases Bg.next_char Lo O Rn Ki Un Sd l1 (by omega) (h1.imp id And.left) with g | ⟨_, _, j2, c, l2, h2, e2, _, _, g⟩
  · exact ⟨j1, l1, by omega, h1, g⟩
  · obtain ⟨j3, l3, e3, h3⟩ := go h2 (by omega)
    exact ⟨j3, by omega, by omega, h3, by rw [g]; exact Bg.reads Lo O Rn l3 (by omega)⟩
/-- **... with a slow timer**, from a moment at which it runs: `F` says how much the program has written when it asks, if it has read this; it asks after as many calls as it has still to write, and two; and `G` is a bound for what it has to write in the end -/
theorem Begun.round_slow (Bg : Begun cf N img p X u y t0) (Lo : Lone img u t0 q n t) (O : Obeys u q t n1 (r 0)) (Rn : Run u q (n + n1) r w) (Ki : Kindly y (procs r)) (Un : Unhurried (procs r)) {K : Nat} (Sl : Slow K w) {F : List Nat → Nat}
    (Du : ∀ {es s}, Solo.Steps (Solo.first img) es s → Due Asking (F (read es) - (written es).length + 2) s) (Al : ∀ {es s}, Solo.Steps (Solo.first img) es s → (written es).length ≤ F (read es) ∧ (Asking s → (written es).length = F (read es)) ∧ written (es.filterMap onWire) = written es)
    (Mo : ∀ {l l'}, l <+: l' → F l ≤ F l') {a G : Nat} (ha : Here u q (r a)) {v : List Trap.Io} (ev : (r a).x.p.port.wire = t.x.p.port.wire ++ v) (hG : F (read v ++ ((r a).x.p.port.got.map Fin.val).toList) ≤ G) (big : n + n1 + ent u (procs r) a + 3 * K + (G - (written v).length + 5) * (K + 1) + 2 < 2 ^ 64) :
    ∃ j, a ≤ j ∧ ent u (procs r) j ≤ ent u (procs r) a + 2 * K + (G - (written v).length + 5) * (K + 1) ∧ (Here u q (r j) ∧ Asking (view (r j)) ∨ Sleeps img y t.x.p.port.wire (r j)) ∧ typed (r a).x.p.port <+: read (r j).x.p.port.wire := by
  have rw_ : ∀ es : List Trap.Io, read (es.filterMap onWire) = read es := Solo.Hosted.read_wire
  have ty : typed (r a).x.p.port = read t.x.p.port.wire ++ (read v ++ ((r a).x.p.port.got.map Fin.val).toList) := by unfold typed; rw [ev, read_app, List.append_assoc]
  -- from a moment at which it runs to the next question
  have go : ∀ {i v'}, Here u q (r i) → (r i).x.p.port.wire = t.x.p.port.wire ++ v' → ∀ c, F (read v') - (written v').length + 2 ≤ c → n + n1 + ent u (procs r) i + K + c * (K + 1) + K + 2 < 2 ^ 64 → (written v').length ≤ F (read v') ∧ (Asking (view (r i)) → (written v').length = F (read v')) ∧
      ∃ j, i ≤ j ∧ ent u (procs r) j ≤ ent u (procs r) i + K + c * (K + 1) ∧ (Here u q (r j) ∧ Asking (view (r j)) ∨ Sleeps img y t.x.p.port.wire (r j)) := fun {i v'} h e c lc big => by
    obtain ⟨_, _, _, _, _, es, St, we⟩ := Bg.known Lo (Rn.obeys O (i := i) (by omega)) (by omega) h
    obtain rfl := List.append_cancel_left (e.symm.trans we)
    obtain ⟨a1, a2, a3⟩ := Al St
    rw [rw_, a3] at lc ⊢
    refine ⟨a1, a2, ?_⟩
    have d0 : devs w i 0 = 0 := rfl
    have := Bg.in_calls_ Lo O Rn Ki Sl ((Du St).more lc) (a := i) (x := 0) (fun m l1 l2 => absurd l2 (by omega)) h rfl (by rw [d0]; exact big)
    rw [d0] at this; exact this
  -- the number of calls until the first question, and from its answer to the next one
  have Fv : F (read v) ≤ G := Nat.le_trans (Mo (List.prefix_append _ _)) hG
  generalize e1 : F (read v) - (written v).length + 2 = c1 at *
  have cK : ∀ {c}, c + 3 ≤ G - (written v).length + 5 → c * (K + 1) + 3 * (K + 1) ≤ (G - (written v).length + 5) * (K + 1) := fun {c} h => by rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ h
  have k3 : 3 * (K + 1) = 3 * K + 3 := by omega
  have b1 := cK (c := c1) (by omega)
  obtain ⟨lw, _, j1, l1, n1', h1⟩ := go ha ev c1 (by omega) (by omega)
  rcases Bg.next_char Lo O Rn Ki Un Sl.steady l1 (by omega) (h1.imp id And.left) with g | ⟨hj, As, j2, c, l2, h2, n2, wc, st, g⟩
  · exact ⟨j1, l1, by omega, h1, g⟩
  · -- the last character, and what the program writes for it
    obtain ⟨s, es⟩ := Bg.grows Lo O Rn l1 (by omega)
    rw [ev, List.append_assoc] at es
    have aw : (written (v ++ s)).length = F (read (v ++ s)) := by
      obtain ⟨_, _, _, _, _, es', St, we⟩ := Bg.known Lo (Rn.obeys O (i := j1) (by omega)) (by omega) hj
      obtain ⟨_, a2, a3⟩ := Al St
      rw [List.append_cancel_left (es.symm.trans we), rw_, a3]; exact a2 As
    have e2' : (r j2).x.p.port.wire = t.x.p.port.wire ++ (v ++ s ++ [.inp c]) := by rw [wc, es, List.append_assoc]
    have rd : read (v ++ s ++ [.inp c]) = read v ++ ((r a).x.p.port.got.map Fin.val).toList := by
      rw [ty, e2', read_app] at g; exact (List.append_cancel_left g).symm
    have wr : written (v ++ s ++ [.inp c]) = written (v ++ s) := by rw [Solo.Parrot.written_app]; exact List.append_nil _
    have FT : F (read (v ++ s ++ [.inp c])) ≤ G := by rw [rd]; exact hG
    have lv : F (read v) ≤ F (read (v ++ s)) := Mo (by rw [read_app]; exact List.prefix_append _ _)
    have lT : F (read (v ++ s)) ≤ F (read (v ++ s ++ [.inp c])) := Mo (by rw [read_app (v ++ s)]; exact List.prefix_append _ _)
    generalize e2 : F (read (v ++ s ++ [.inp c])) - (written (v ++ s ++ [.inp c])).length + 2 = c2
    have both : c1 * (K + 1) + (K + 1) + c2 * (K + 1) ≤ (G - (written v).length + 5) * (K + 1) := by
      have : c1 + 1 + c2 ≤ G - (written v).length + 5 := by rw [wr] at e2; omega
      have := Nat.mul_le_mul_right (K + 1) this
      rwa [Nat.add_mul, Nat.add_mul, Nat.one_mul] at this
    obtain ⟨_, _, j3, l3, n3, h3⟩ := go h2 e2' c2 (by omega) (by omega)
    exact ⟨j3, by omega, by omega, h3, by rw [g]; exact Bg.reads Lo O Rn l3 (by omega)⟩
omit [End] in
/-- **A text that is typed is read to its end**: `B` is a bound for the time from any moment to one at which all that had been typed has been fetched, and `Q` what holds then -/
theorem Types.whole {x : List Nat} (Ty : Types x (procs r)) {Q : Nat → Prop} {B : Nat} (Qe : ∀ j, Q j → entries u (r j).x.p = 0)
    (Rd : ∀ a, n + ent u (procs r) a + B + 3 < 2 ^ 64 → ∃ j, a ≤ j ∧ ent u (procs r) j ≤ ent u (procs r) a + B ∧ Q j ∧ typed (r a).x.p.port <+: read (r j).x.p.port.wire) : ∀ (k : Nat) {a : Nat}, (typed (r 0).x.p.port ++ x).length ≤ (typed (r a).x.p.port).length + k → n + ent u (procs r) a + (k + 1) * B + 3 < 2 ^ 64 →
      ∃ j, a ≤ j ∧ ent u (procs r) j ≤ ent u (procs r) a + (k + 1) * B ∧ Q j ∧ read (r j).x.p.port.wire = typed (r 0).x.p.port ++ x := by
  intro k
  -- one round: to the end of the text, or to a moment at which more has been typed
  have one : ∀ {a : Nat}, n + ent u (procs r) a + B + 3 < 2 ^ 64 → ∃ j, a ≤ j ∧ ent u (procs r) j ≤ ent u (procs r) a + B ∧
      (Q j ∧ read (r j).x.p.port.wire = typed (r 0).x.p.port ++ x ∨ (typed (r a).x.p.port).length < (typed (r j).x.p.port).length ∧ (typed (r a).x.p.port).length < (typed (r 0).x.p.port ++ x).length) := fun {a} big => by
    obtain ⟨j, lj, ej, qj, g⟩ := Rd a big
    have pj : read (r j).x.p.port.wire <+: typed (r 0).x.p.port ++ x := OneCpu.read_typed.trans (Ty.1 j)
    by_cases d : read (r j).x.p.port.wire = typed (r 0).x.p.port ++ x
    · exact ⟨j, lj, ej, .inl ⟨qj, d⟩⟩
    · have l1 := g.length_le
      have l2 : (read (r j).x.p.port.wire).length < (typed (r 0).x.p.port ++ x).length := Nat.lt_of_le_of_ne pj.length_le fun e => d (pj.eq_of_length e)
      cases e : (r j).x.p.port.got with
      | some c => exact ⟨j, lj, ej, .inr ⟨by rw [OneCpu.typed_some e, List.length_append]; exact Nat.lt_succ_of_le l1, by omega⟩⟩
      | none =>
        have e1 : ent u (procs r) (j + 1) = ent u (procs r) j := by show _ + entries u (r j).x.p = _; rw [Qe j qj]; rfl
        have := (Ty.2 j e).resolve_left fun h => d (by rw [← OneCpu.typed_none e]; exact h)
        rw [show typed (procs r j).port = _ from OneCpu.typed_none e] at this
        exact ⟨j + 1, by omega, by omega, .inr ⟨Nat.lt_of_le_of_lt l1 this, by omega⟩⟩
  induction k with
  | zero =>
    intro a le big
    rw [Nat.zero_add, Nat.one_mul] at big ⊢
    obtain ⟨j, a1, a2, ⟨a3, a4⟩ | ⟨_, a3⟩⟩ := one (a := a) (by omega)
    · exact ⟨j, a1, a2, a3, a4⟩
    · omega
  | succ k ih =>
    intro a le big
    rw [Nat.succ_mul (k + 1) B] at big ⊢
    obtain ⟨j, a1, a2, ⟨a3, a4⟩ | ⟨a3, _⟩⟩ := one (a := a) (by omega)
    · exact ⟨j, a1, by omega, a3, a4⟩
    · obtain ⟨j2, b1, b2, b3, b4⟩ := ih (a := j) (by omega) (by omega)
      exact ⟨j2, by omega, by omega, b3, b4⟩
/-- ... on a run of a program that is alone -/
theorem Begun.whole (Bg : Begun cf N img p X u y t0) (Lo : Lone img u t0 q n t) (O : Obeys u q t n1 (r 0)) (Rn : Run u q (n + n1) r w) (Un : Unhurried (procs r)) {x : List Nat} (Ty : Types x (procs r)) {Q : Nat → Prop} {B : Nat} (Qe : ∀ j, Q j → entries u (r j).x.p = 0)
    (Rd : ∀ a, n + n1 + ent u (procs r) a + B + 3 < 2 ^ 64 → ∃ j, a ≤ j ∧ ent u (procs r) j ≤ ent u (procs r) a + B ∧ Q j ∧ typed (r a).x.p.port <+: read (r j).x.p.port.wire) : ∀ (k : Nat) {a : Nat}, (typed (r 0).x.p.port ++ x).length ≤ (typed (r a).x.p.port).length + k → n + n1 + ent u (procs r) a + (k + 1) * B + 3 < 2 ^ 64 →
      ∃ j, a ≤ j ∧ ent u (procs r) j ≤ ent u (procs r) a + (k + 1) * B ∧ Q j ∧ read (r j).x.p.port.wire = typed (r 0).x.p.port ++ x := Ty.whole Qe Rd
/-- while the kernel halts, or the program runs, the next step isn't one into `user` -/
theorem Begun.not_entering (Bg : Begun cf N img p X u y t0) {b : Proc} (h : b.prog.isSome ∨ Halted y b) : entries u b = 0 := by
  rcases h with h | h
  · exact entries_none h
  · obtain ⟨Ck, hi, B, _⟩ := Bg
    exact if_neg fun e => OneCpu.io_only B.user_ B.io (show 28 < 32 by decide) (h.2.2.symm.trans e.2)
/-- where the program is when it waits for a character: it runs, and is about to ask; or it sleeps, and the kernel halts -/
abbrev Waiting_ (img : Nat → Nat) (u : ULay) (y : PLay) (w0 : List Trap.Io) (q : Nat) (t : TFull) : Prop := Here u q t ∧ Asking (view t) ∨ Sleeps img y w0 t
/-- **Every text that is typed is read to its end**, in a bounded number of turns; the program asks after `M` steps at most -/
theorem Begun.text_steady (Bg : Begun cf N img p X u y t0) (Lo : Lone img u t0 q n t) (O : Obeys u q t n1 (r 0)) (Rn : Run u q (n + n1) r w) (Ki : Kindly y (procs r)) (Un : Unhurried (procs r)) {D : Nat} (Sd : Steady D w) {M : Nat} (So : ∀ {es s}, Solo.Steps (Solo.first img) es s → Soon Asking M s)
    {x : List Nat} (Ty : Types x (procs r)) (big : n + n1 + (x.length + 1) * ((2 * M + 1) * (D + 1) + 1) + 3 < 2 ^ 64) :
    ∃ j, ent u (procs r) j ≤ (x.length + 1) * ((2 * M + 1) * (D + 1) + 1) ∧ Waiting_ img u y t.x.p.port.wire q (r j) ∧ read (r j).x.p.port.wire = typed (r 0).x.p.port ++ x := by
  have z0 : ent u (procs r) 0 = 0 := rfl
  obtain ⟨j, _, a, b, c⟩ := Bg.whole Lo O Rn Un Ty (Q := fun j => Waiting_ img u y t.x.p.port.wire q (r j)) (B := (2 * M + 1) * (D + 1) + 1) (fun j h => Bg.not_entering (h.imp (·.1.1) (·.1)))
    (fun a big => by
      obtain ⟨j, b1, b2, b3, b4⟩ := Bg.round_steady Lo O Rn Ki Un Sd So (a := a) (by omega)
      exact ⟨j, b1, by omega, b3, b4⟩) x.length (a := 0) (by rw [List.length_append]; exact Nat.le_refl _) (by omega)
  exact ⟨j, by omega, b, c⟩
/-- **... with a slow timer**, if the program asks after as many calls as it has still to write, and two -/
theorem Begun.text_slow (Bg : Begun cf N img p X u y t0) (Lo : Lone img u t0 q n t) (O : Obeys u q t n1 (r 0)) (Rn : Run u q (n + n1) r w) (Ki : Kindly y (procs r)) (Un : Unhurried (procs r)) {K : Nat} (Sl : Slow K w) {F : List Nat → Nat}
    (Du : ∀ {es s}, Solo.Steps (Solo.first img) es s → Due Asking (F (read es) - (written es).length + 2) s) (Al : ∀ {es s}, Solo.Steps (Solo.first img) es s → (written es).length ≤ F (read es) ∧ (Asking s → (written es).length = F (read es)) ∧ written (es.filterMap onWire) = written es)
    (Mo : ∀ {l l'}, l <+: l' → F l ≤ F l') {x : List Nat} (Ty : Types x (procs r)) {G : Nat} {v : List Trap.Io} (ev : (r 0).x.p.port.wire = t.x.p.port.wire ++ v) (hG : F (read v ++ ((r 0).x.p.port.got.map Fin.val).toList ++ x) = G)
    (big : n + n1 + (x.length + 1) * (3 * K + (G + 5) * (K + 1) + 1) + 3 < 2 ^ 64) :
    ∃ j, ent u (procs r) j ≤ (x.length + 1) * (3 * K + (G + 5) * (K + 1) + 1) ∧ Waiting_ img u y t.x.p.port.wire q (r j) ∧ read (r j).x.p.port.wire = typed (r 0).x.p.port ++ x := by
  have z0 : ent u (procs r) 0 = 0 := rfl
  obtain ⟨j, _, a, b, c⟩ := Bg.whole Lo O Rn Un Ty (Q := fun j => Waiting_ img u y t.x.p.port.wire q (r j)) (B := 3 * K + (G + 5) * (K + 1) + 1) (fun j h => Bg.not_entering (h.imp (·.1.1) (·.1)))
    (fun a big => by
      obtain ⟨j0, l0, e0, h | h⟩ := Bg.resumes Lo O Rn Ki (i := a) (by omega)
      · obtain ⟨_, _, _, _, _, es, _, we⟩ := Bg.known Lo (Rn.obeys O (i := j0) (by omega)) (by omega) h
        have m := Bg.typed_on Lo O Rn Un l0 (by omega)
        have le : F (read (es.filterMap onWire) ++ ((r j0).x.p.port.got.map Fin.val).toList) ≤ G := by
          rw [← hG]
          refine Mo ?_
          have := Ty.1 j0
          unfold typed at this
          rw [show (procs r j0).port.wire = _ from we, show (procs r 0).port.wire = _ from ev, read_app, read_app, List.append_assoc, List.append_assoc, List.append_assoc] at this
          rw [List.append_assoc]
          exact (List.prefix_append_right_inj _).1 this
        have m1 : (G - (written (es.filterMap onWire)).length + 5) * (K + 1) ≤ (G + 5) * (K + 1) := Nat.mul_le_mul_right _ (by omega)
        obtain ⟨j, b1, b2, b3, b4⟩ := Bg.round_slow Lo O Rn Ki Un Sl Du Al Mo h we le (by omega)
        exact ⟨j, by omega, by omega, b3, m.trans b4⟩
      · have m := Bg.typed_on Lo O Rn Un l0 (by omega)
        rw [OneCpu.typed_none (show (procs r j0).port.got = none from h.1.2.1)] at m
        exact ⟨j0, l0, by omega, .inr h, m⟩) x.length (a := 0) (by rw [List.length_append]; exact Nat.le_refl _) (by omega)
  exact ⟨j, by omega, b, c⟩
end
end KernelRuns
#print axioms KernelRuns.Begun.heard
#print axioms KernelRuns.Begun.round_steady
#print axioms KernelRuns.Begun.round_slow
#print axioms KernelRuns.Begun.whole
#print axioms KernelRuns.Begun.text_steady
#print axioms KernelRuns.Begun.text_slow
