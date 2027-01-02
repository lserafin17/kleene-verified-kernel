-- SPDX-License-Identifier: LicenseRef-INRIA-CompCert
/-
  A program that does what its instructions say, on the kernel in the finished file: what it finds is the machine of `Solo.lean`.

  In all files before this one a program may do anything that the processor lets it do.  Here one process, `q`, runs a program whose instructions the processor executes one after the other (`Obeys`), while the others still do what they like.
  Between any two of its instructions it may be interrupted by devices; other programs run then, and the kernel, on bytes, with a processor that remembers translations.  None of that is in `Solo.lean`: there the program is alone, and a call of the kernel is one step.

  `Begun.solo`: whatever happens on the real machine, when the program runs its view (registers, address, flags, memory, rights) is one that it gets to by the steps of `Solo.lean`; and what it has written and read there is found on the wire of the serial port, in this order.
  So whatever is proved about the program on that small machine holds on the real one.  The program has to be `Solo.Safe`, which is a statement about the small machine too, and its window for messages must be closed when it begins.

    Part 1  before the first program does anything (`Dawn`)              Part 3  the theorem (`Begun.solo`); the wire at every moment (`Begun.wire_`)
    Part 2  the program's view, before and after (`Begun.resumed`)       Part 4  the first program (`Begun.first_view`); any program can always go on (`Begun.obeys_on`)

  Trusted here: `Obeys`, that is, that a processor executes the instruction that `Solo.View.next` finds, as `Machine.lean` says.
  This file depends on code under INRIA's non-commercial license (see ../README.md).
-/
import Arrives
import Solo
open Evaluate MIR.Cl MIR.Cl.KernelMain MIR.Calls.Paging MIR.Calls.Paging.Process
open CompCert4Lean CompCert4Lean.Common CompCert4Lean.Common.AST CompCert4Lean.Common.Events CompCert4Lean.Common.Memory CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Lib.Integers
open Machine Lower PlainCalls PlainWorld OutsideNums
open Trap.Entry (Cpu Event legal)
open Trap.Entry.UserCode (ULay Round Hist Called CStep Phase Along AlongN Idles entry)
open Trap.Entry.Port (PLay Call onWire Uart)
open Trap.Entry.Tlb (Uses)
open OneCpu (Proc XCode Go Act)
open TlbBytes (TFull TStep TLeads Held Current past now root)
open X86 (userO)
open MIR.Calls (upd)
open Solo (Map Leads look tables Did Within Fit Safe byteOf flagsOf viewOf viewOf_congr first wire_grows user_read user_canon sees_page view_put view_page)
set_option maxRecDepth 100000
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

/-! ## Part 1. Before the first program does anything -/
namespace KernelRuns
/-- **Before the first program does anything**: compiled code runs, and hasn't called anything; or it has called `user`, whose code leads to the state that `boot` has left -/
inductive Dawn (X : X86.PMem) (img : Nat → Nat) (u : ULay) (N top : Nat) (rd wr : Word → Bool) (sb : Values.block) (C : Values.block → ptrofs → Word) (cc : Machine.Code) (gate : Word → Option AST.external_function) (b0 : Proc) (b : Proc) : Prop
  | kern {t} : Kern X img u N top rd wr sb C cc gate b0 0 [] [] t b → Dawn X img u N top rd wr sb C cc gate b0 b
  | user {t b1 m1 s0 c} : Kern X img u N top rd wr sb C cc gate b0 0 [] [] t b1 → Trap.Boots 0 X (Trap.image 0 img) pc m1 → OneCpu.Inside u 0 X (Trap.image 0 img) pc m1 [] [] s0 b1.st.mem b c →
      Trap.Entry.UserCode.Lead u 0 (fun ph => ∃ s', ph = .code s0 s' ∧ s'.mode = .user ∧ Trap.Entry.Fine 0 X (Trap.image 0 img) s' m1) (.code s0 c) → b.port.wire = b1.port.wire → Dawn X img u N top rd wr sb C cc gate b0 b
/-- the program that runs goes on at another address: that is a step of the machine -/
theorem steps_over {t : TFull} {f : Word} (ef : t.x.p.prog = some f) (leg : legal f.toNat = true) (ip : Word) : ∃ t1, TStep t (some t1) ∧ t1.x.p = { t.x.p with ip := ip } := by
  obtain ⟨⟨⟨st, df, cr3, ip0, prog, port, idtr⟩, gdt, tss, pic1, pic2⟩, old⟩ := t
  cases ef
  exact ⟨_, .step (.mk (d := port) (Trap.Entry.Port.Own.refl _) (.comp (x := ⟨⟨st, df, cr3, ip0, some f, port, idtr⟩, gdt, tss, pic1, pic2⟩) (g := st.g) (ip := ip) (f' := f) rfl leg)), rfl⟩
theorem Passes.wire [End] {u : ULay} {P : Proc → Proc → Prop} {t1 t' : TFull} {n k : Nat} (Q : Passes u P t1 n k t') : ∃ w, t'.x.p.port.wire = t1.x.p.port.wire ++ w := by
  induction Q with
  | nil => exact ⟨[], (List.append_nil _).symm⟩
  | snoc _ _ g _ ih => obtain ⟨w, e⟩ := ih; obtain ⟨w', e'⟩ := wire_grows g; exact ⟨w ++ w', by rw [e', e, List.append_assoc]⟩

/-! ## Part 2. The view of a program, before and after -/
section
variable {cf : Config.CompilerConfig} {N : Nat} {img : Nat → Nat} {p : X86.Asm.program} {X : X86.PMem} {u : ULay} {y : PLay} {t0 t t1 t' : TFull} {n n' k' : Nat} {e : Event} {b b' : Proc} {m m' : Trap.Mach} {q : Nat}
variable [End]
/-- what a process finds: `Trap.sees`, as a function -/
abbrev found (m : Trap.Mach) (q : Nat) : Nat → X86.Acc → Option Nat := fun va a => Trap.sees 0 m q va a
/-- **The page tables of the program that runs are as `Solo.lean` needs them**, and the processor has no other translations -/
theorem Begun.fit (Bg : Begun cf N img p X u y t0) (R : RunsT u t0 n t) (big : n < 2 ^ 64) (h : t.x.p.prog.isSome) : Fit (tables t.x.p) ∧ (∀ T, Leads t T → T = tables t.x.p) ∧ ∀ {va a pa}, tables t.x.p va a = some pa → 16777216 ≤ pa ∧ pa < 17825792 := by
  obtain ⟨f, ef⟩ := Option.isSome_iff_exists.1 h
  obtain ⟨⟨m1, l, o, s0, c, w, s0', c', Hs, P, M, M', _⟩, C, _⟩ := Bg.later means_quiet R .nil big ef ef
  obtain ⟨_, m, F, _⟩ := OneCpu.user_known Hs M.user
  obtain ⟨own, m2, r, e1, G, S, e2⟩ := F.tabs M.user
  have ew : ∀ va a, X86.user (now t.x.p) (root t.x.p) va a = X86.user (phys X m2) (r + 4096) va a := fun va a => by
    rw [← e1, ← e2]; exact M.walks va a
  have own_ : ∀ {va : Word} {a pa}, tables t.x.p va a = some pa → ∃ g w, g < 256 ∧ own g = some ⟨r, 0, va.toNat / 4096 % 2 ^ 36, w⟩ ∧ pa = (g + 4096) * 4096 + va.toNat % 4096 := fun {va a pa} e => by
    obtain ⟨g, w, a1, a2, a3, _⟩ := G.user_own S ((ew _ _).symm.trans e)
    exact ⟨g, w, a1, a2, a3⟩
  refine ⟨⟨fun {va a pa} e => ?_, fun e => user_read e, fun {va va' pa} e e' => ?_⟩, fun T L => funext fun va => funext fun a => ?_, fun {va a pa} e => ?_⟩
  · obtain ⟨g, w, a1, _, rfl⟩ := own_ e; omega
  · obtain ⟨g, w, a1, a2, rfl⟩ := own_ e
    obtain ⟨g', w', b1, b2, b3⟩ := own_ e'
    have : g = g' := by omega
    subst this
    have q := congrArg (fun r => r.π) (Option.some.inj (a2.symm.trans b2))
    have q : va.toNat / 4096 % 2 ^ 36 = va'.toNat / 4096 % 2 ^ 36 := q
    have c1 := user_canon e; have c2 := user_canon e'
    unfold X86.canon at c1 c2
    have := va.isLt; have := va'.isLt
    exact BitVec.eq_of_toNat_eq (by omega)
  · obtain ⟨M, U, e⟩ := L va a
    rw [e]; exact C.user h M U _ _
  · obtain ⟨g, w, a1, _, rfl⟩ := own_ e; omega
/-- **The page tables stay**, whatever the program does -/
theorem Begun.within (Bg : Begun cf N img p X u y t0) (R : RunsT u t0 n t) (big : n < 2 ^ 64) (W : Within t t') : RunsT u t0 n t' ∧ tables t'.x.p = tables t.x.p := by
  induction W with
  | nil _ => exact ⟨R, rfl⟩
  | @snoc y1 z P g pr c ih =>
    obtain ⟨R1, e⟩ := ih
    have R2 := runsT_prog R1 P.prog g
    refine ⟨R2, Eq.trans (funext fun va => funext fun a => ?_) e⟩
    have C1 := (Bg.works n y1 R1 big).2.2.2.2
    have C2 := (Bg.works n z R2 big).2.2.2.2
    have old : z.old (now y1.x.p) := by
      have nl : ¬ TlbBytes.Loads y1.x.p := fun h => by have := P.prog; rw [h.1] at this; cases this
      generalize eo : some z = o at g
      cases g with
      | step => cases eo; exact .inr ⟨nl, C1.now_⟩
      | write => cases eo; exact .inr ⟨nl, C1.now_⟩
      | _ => cases eo
    -- the processor may still use the tables as they were before, and that leads where they lead now
    have := C2.user pr (fun _ => now y1.x.p) (fun _ => old) va.toNat a
    refine this.symm.trans ?_
    show userO (fun _ => now y1.x.p) (z.x.p.cr3.toNat / 4096) _ _ = _
    rw [c]; exact C1.user P.prog _ (fun _ => C1.now_) _ _
omit [End] in
/-- the program's view, in words of `Trap.lean` -/
theorem Shown.look (Sh : Shown u b m) (F : Fit (tables b)) (r : Trap.Running 0 m q) : look (tables b) b = viewOf m.r (found m q) := by
  have w := (Sh.runs q).2 r
  have e : ∀ va a, X86.uread (now b) (root b) va a = Trap.sees 0 m q va a := fun va a => by
    rw [← Sh.sees_ r.1]
    show X86.uread _ (b.cr3.toNat / 4096) va a = _
    rw [w.2.2, Nat.mul_div_cancel _ (by decide)]; rfl
  have g : b.st.g = fun i : Reg => W (m.r i.val) := funext fun i => by rw [← Sh.reg i]; exact (OneCpu.W_to _).symm
  have ip : b.ip = W (m.r 16) := by rw [← Sh.cpu (i := 16) (by decide)]; exact (OneCpu.W_to _).symm
  have fl : b.prog.getD 0 = W (m.r 17) := by rw [← Sh.cpu (i := 17) (by decide)]; exact (OneCpu.W_to _).symm
  rw [Solo.look_words F]
  unfold viewOf
  rw [g, ip, fl]
  simp only [e]
/-- **An interrupt, and what follows**, while the interrupted process doesn't run: `trap` has run once for it -/
theorem Begun.after (Bg : Begun cf N img p X u y t0) (R : RunsT u t0 n t) (I : Interrupted u t e t1) (Q : Passes u (Idle u (· = q)) t1 n' k' t') (big : n + n' < 2 ^ 64) (h' : t'.x.p.prog.isSome) :
    ∃ m o1 r1 m1 m' w, Shown u t.x.p m ∧ Trap.Reached 0 X (Trap.image 0 img) m ∧ m.c ≠ 0 ∧ Trap.Talks 0 m.h e.why m.r o1 r1 ∧ Trap.Step 0 { m with r := r1 } (.trap e.why) m1 ∧ Shown u t'.x.p m' ∧ Trap.Away 0 q m1 m' ∧ t'.x.p.port.wire = t.x.p.port.wire ++ (o1 ++ w).filterMap onWire ∧ (Trap.Sole 0 m1 q → w = [] ∧ Trap.Sole 0 m' q) := by
  obtain ⟨f, ef⟩ := Option.isSome_iff_exists.1 I.prog
  obtain ⟨f', ef'⟩ := Option.isSome_iff_exists.1 h'
  obtain ⟨⟨m1, l, o, s0, c, c1, w, s0', c', Hs, i, P, M, M', wi, _⟩, _, _⟩ := Bg.between means_idle R I Q big ef ef'
  obtain ⟨_, m, F, _⟩ := OneCpu.user_known Hs M.user
  obtain ⟨o1, r1, m2, m', w', T, st, F', A, e, so⟩ := Trap.Entry.UserCode.user_after Hs F i P.along M'.user
  exact ⟨m, o1, r1, m2, m', w', M.shown F ef, F.reached, F.user.1 M.user, T, st, M'.shown F' ef', A q rfl, by rw [wi, e], so q rfl⟩
/-- the interrupt is one that a program of `Solo.lean` has: by a device, or for one of the four services -/
def Usual (t : TFull) (e : Event) : Prop := (∃ v, e = .irq v) ∨ e = .int 128 ∧ (t.x.p.st.g rax = 1 ∨ t.x.p.st.g rax = 7 ∨ t.x.p.st.g rax = 8 ∨ t.x.p.st.g rax = 10)
/-- there is no process but `q` -/
def Only (u : ULay) (b : Proc) (q : Nat) : Prop := ∀ x, Present u b x → x = q
/-- **The program runs again**, after an interrupt by a device or a call.  In the first case its view is the same.  In the second, `s` is its view before `int 128`: then its view now is what one step of `Solo.lean` leaves, and what this step writes or reads is the first thing that has gone over the wire since; and nothing else has, if there is no other process -/
theorem Begun.resumed (Bg : Begun cf N img p X u y t0) (R : RunsT u t0 n t) (I : Interrupted u t e t1) (w : Who u t.x.p q) (z : winLen u t.x.p q = 0) (low : t.x.p.ip.toNat < 2 ^ 47) (ev : Usual t e)
    (Q : Passes u (Idle u (· = q)) t1 n' k' t') (big : n + n' < 2 ^ 64) (h' : t'.x.p.prog.isSome) (w' : Who u t'.x.p q) :
    winLen u t'.x.p q = 0 ∧ ((∃ v, e = .irq v) → look (tables t'.x.p) t'.x.p = look (tables t.x.p) t.x.p) ∧
    (e = .int 128 → ∀ s : Solo.View, s.calls → look (tables t.x.p) t.x.p = { s with ip := s.ip + 2 } → ∃ es w, Solo.Step s es (look (tables t'.x.p) t'.x.p) ∧ t'.x.p.port.wire = t.x.p.port.wire ++ es.filterMap onWire ++ w ∧ (Only u t.x.p q → w = [])) ∧
    (Only u t.x.p q → Only u t'.x.p q ∧ ((∃ v, e = .irq v) → t'.x.p.port.wire = t.x.p.port.wire)) := by
  obtain ⟨m, o1, r1, m1, m', wr, Sh, Rc, nz, T, st, Sh', A, we, so⟩ := Bg.after R I Q big h'
  have F := (Bg.fit R (by omega) I.prog).1
  have F' := (Bg.fit (Q.runs (runsT_prog R I.prog I.1)) big h').1
  have r := (Sh.runs q).1 w
  have r' := (Sh'.runs q).1 w'
  have lm : m.r 16 < 2 ^ 47 := by rw [← Sh.cpu (by decide)]; exact low
  have zm : Trap.len 0 m.h q = 0 := (Sh.len r.1.1).symm.trans z
  have look0 := Sh.look F r
  -- what is left to do, when it is known what `trap` has left for the program
  have fin : ∀ {m2 : Trap.Mach}, Trap.Reached 0 X (Trap.image 0 img) m2 → live 0 m2.h q → Trap.len 0 m2.h q = 0 → Trap.Away 0 q m2 m' → winLen u t'.x.p q = 0 ∧ look (tables t'.x.p) t'.x.p = viewOf (Trap.reg 0 m2 q) (found m2 q) := fun {m2} R2 l2 z2 A2 => by
    obtain ⟨z3, v⟩ := Trap.closed_undisturbed R2 l2 z2 A2
    obtain ⟨_, _, g, _⟩ := Trap.undisturbed R2 l2 A2
    refine ⟨(Sh'.len w.1).trans z3, (Sh'.look F' r').trans (viewOf_congr (fun i hi => ?_) v)⟩
    rw [← g i hi]; unfold Trap.reg; rw [if_pos r'.2]
  -- if it is the only process, it still is, and nobody else has written or read anything
  have alone : Only u t.x.p q → (e.why = 0 → m.r 0 ≠ 0) → wr = [] ∧ Only u t'.x.p q := fun h n => by
    have S1 : Trap.Sole 0 m1 q := Trap.Sole.step (s := { m with r := r1 }) (fun x l => h x ((Sh.there x).2 l)) (T.reached nz Rc) st fun e => by
      show r1 0 ≠ 0
      rw [T.reg (by decide)]; exact n (by injection e)
    obtain ⟨a, b⟩ := so S1
    exact ⟨a, fun x p => b x ((Sh'.there x).1 p)⟩
  have quiet : ∀ {why : Nat} {r1 : Nat → Nat} {o1 : List Trap.Io}, Trap.Talks 0 m.h why m.r o1 r1 → (why = 0 → m.r 0 ≠ 7 ∧ m.r 0 ≠ 8) → o1.filterMap onWire = [] := fun {why r1 o1} T n => by
    have a : Trap.asked why m.r = 256 := by
      unfold Trap.asked
      rw [if_neg fun h => (n h.1).1 h.2.1, if_neg fun h : Trap.Asks why m.r => (n h.1).2 h.2.1]
    cases T with
    | quiet => rfl
    | out h => omega
    | inp h => exact absurd h.2.1 (n h.1).2
    | rest => rfl
  have here : ∀ i, Trap.reg 0 m q i = m.r i := fun i => by unfold Trap.reg; rw [if_pos r.2]
  rcases ev with ⟨v, rfl⟩ | ⟨rfl, ra⟩
  · -- a device
    obtain rfl := T.same fun a => Trap.Entry.irq_ne v a.1
    obtain ⟨a, b⟩ := fin Rc r.1 zm (.cons st (.inr ⟨Trap.Entry.beat_irq v, lm⟩) A)
    refine ⟨a, fun _ => b.trans ((viewOf_congr (fun i _ => here i) fun _ _ => rfl).trans look0.symm), nofun, fun o => ?_⟩
    have nw : ∀ {P : Prop}, (Event.irq v).why = 0 → P := fun h => absurd h (Trap.Entry.irq_ne v)
    obtain ⟨a, b⟩ := alone o nw
    exact ⟨b, fun _ => by rw [we, a, List.append_nil, quiet T nw, List.append_nil]⟩
  · have ea : ∀ k : Nat, k < 2 ^ 64 → t.x.p.st.g rax = W k → m.r 0 = k := fun k h e => (Sh.reg rax).symm.trans (by rw [e]; exact OneCpu.W_nat h)
    have st : Trap.Step 0 { m with r := r1 } (.trap 0) m1 := st
    have T : Trap.Talks 0 m.h 0 m.r o1 r1 := T
    -- the program's registers and memory before the call
    have start : ∀ {s : Solo.View}, look (tables t.x.p) t.x.p = { s with ip := s.ip + 2 } → ∀ a : Nat, s.back (W a) = viewOf (upd m.r 0 a) (found m q) := fun {s} e a => by
      have := view_put (r := m.r) (S := found m q) (i := 0) (x := a)
      rw [← look0, e] at this; exact this
    have reg_ : ∀ {s : Solo.View}, look (tables t.x.p) t.x.p = { s with ip := s.ip + 2 } → s.st.g = t.x.p.st.g := fun {s} e => (congrArg (fun s : Solo.View => s.st.g) e).symm
    rcases ra with ra | ra | ra | ra
    · -- 1, a page
      have nr := ea 1 (by decide) ra
      obtain rfl := T.same fun a => by have := a.2.1; omega
      obtain ⟨l1, _, lt, g⟩ := Trap.call_returns Rc r lm (by omega) st
      have lt : Trap.reg 0 m1 q 0 < 100 := lt.resolve_right fun h => by omega
      obtain ⟨a1, a2, a3⟩ := Trap.maps_all Rc r lm st nr
      obtain ⟨a, b⟩ := fin (Rc.next st) l1 ((a3 q w.1).2.trans zm) A
      refine ⟨a, nofun, fun _ s cs e => ⟨[], (o1 ++ wr).filterMap onWire, ?_, by rw [List.filterMap_nil, List.append_nil]; exact we, fun o => by rw [(alone o fun _ => by omega).1, List.append_nil]; exact quiet T fun _ => by omega⟩, fun o => ⟨(alone o fun _ => by omega).2, nofun⟩⟩
      have g0 := reg_ e
      rw [b]
      by_cases ok : Trap.reg 0 m1 q 0 = 0
      · obtain ⟨b1, b2, b3⟩ := a1 ok
        have r5 : (s.st.g 5).toNat = m.r 5 := by rw [g0]; exact Sh.reg 5
        have r4 : (s.st.g 4).toNat = m.r 4 := by rw [g0]; exact Sh.reg 4
        have pg : (s.back 0).page ((s.st.g 5).toNat / 4096) (s.st.g 4 != 0) = viewOf (Trap.reg 0 m1 q) (found m1 q) := by
          rw [show s.back 0 = _ from start e 0, r5]
          refine (view_page (S' := found m1 q) fun va a => ?_).trans (viewOf_congr (fun i hi => ?_) fun _ _ => rfl)
          · have k : (s.st.g 4 != 0) = decide (m.r 4 ≠ 0) := by
              rw [← r4, Bool.eq_iff_iff]
              simp only [bne_iff_ne, decide_eq_true_eq]
              exact not_congr ⟨fun h => by rw [h]; rfl, fun h => BitVec.eq_of_toNat_eq h⟩
            show Trap.sees 0 m1 q va a = _
            rw [b3 va a, k]; simp only [decide_eq_false_iff_not, decide_eq_true_eq, Classical.not_not]
          · unfold upd; split
            · rename_i h; subst h; exact ok.symm
            · rename_i h; exact (g i (by omega) hi).symm
        rw [← pg]
        refine .page cs (by rw [g0]; exact ra) (by rw [r5]; exact b1) fun a ha => ?_
        have : s.rd a = (Trap.sees 0 m q a.toNat .read).isSome := congrFun (congrArg Solo.View.rd (e.symm.trans look0)) a
        rw [this]
        rw [sees_page (va := m.r 5) (by rw [ha, r5]) .read (b2 .read)]; rfl
      · refine cast (congrArg _ ?_) (Solo.Step.full (a := W (Trap.reg 0 m1 q 0)) cs (by rw [g0]; exact ra) (fun h => ok ?_) (by rw [OneCpu.W_nat (by omega)]; exact lt))
        · rw [start e]
          refine viewOf_congr (fun i hi => ?_) fun va a => (a2 ok va a).symm
          unfold upd; split
          · rename_i h; subst h; rfl
          · rename_i h; exact (g i (by omega) hi).symm
        · have := congrArg BitVec.toNat h; rwa [OneCpu.W_nat (by omega)] at this
    · -- 7, a character to write
      have nr := ea 7 (by decide) ra
      obtain rfl := T.same fun a => by have := a.2.1; omega
      obtain ⟨_, g0, _, K⟩ := Trap.call_writes Rc r lm st nr
      obtain ⟨l1, _, z1, v⟩ := K q r.1
      have g := (Trap.call_returns Rc r lm (by omega) st).2.2.2
      obtain ⟨a, b⟩ := fin (Rc.next st) l1 (z1.trans zm) A
      have ao : Trap.asked 0 m.r = m.r 5 % 256 := if_pos ⟨rfl, nr, lm⟩
      have eo : ∀ {r1 : Nat → Nat}, Trap.Talks 0 m.h 0 m.r o1 r1 → o1 = [.out (m.r 5 % 256)] := fun {r1} T => by
        have := Nat.mod_lt (m.r 5) (show 256 > 0 by decide)
        cases T with
        | quiet h => omega
        | out => rw [ao]
        | inp h => have := h.2.1; omega
        | rest h => have := h.2.1; omega
      refine ⟨a, nofun, fun _ s cs e => ⟨[.out (m.r 5 % 256)], _, ?_, by rw [we, eo T, List.filterMap_append, ← List.append_assoc], fun o => by rw [(alone o fun _ => by omega).1]; rfl⟩, fun o => ⟨(alone o fun _ => by omega).2, nofun⟩⟩
      have rg := reg_ e
      have r5 : (s.st.g 5).toNat = m.r 5 := by rw [rg]; exact Sh.reg 5
      have := Solo.Step.out cs (by rw [rg]; exact ra)
      rw [r5, show s.back 0 = _ from start e 0] at this
      rw [b]
      refine cast (congrArg _ (viewOf_congr (fun i hi => ?_) fun va a => (v va a).symm)) this
      unfold upd; split
      · rename_i h; subst h; exact g0.symm
      · rename_i h; exact (g i (by omega) hi).symm
    · -- 8, a character to read
      have nr := ea 8 (by decide) ra
      obtain ⟨x, rfl, _, g0, g5, g, _, K⟩ := Trap.call_reads Rc r lm nr T st
      obtain ⟨l1, _, z1, v⟩ := K q r.1
      have R1 := (T.reached nz Rc).next st
      obtain ⟨a, b⟩ := fin R1 l1 (z1.trans zm) A
      have lx : x < 2 ^ 64 := by cases T; assumption
      refine ⟨a, nofun, fun _ s cs e => ⟨[.inp x], _, ?_, by rw [we, List.filterMap_append, ← List.append_assoc], fun o => by rw [(alone o fun _ => by omega).1]; rfl⟩, fun o => ⟨(alone o fun _ => by omega).2, nofun⟩⟩
      have := Solo.Step.inp (W x) cs (by rw [reg_ e]; exact ra)
      rw [show s.back 0 = _ from start e 0, view_put, OneCpu.W_nat lx] at this
      rw [b]
      refine cast (congrArg _ (viewOf_congr (fun i hi => ?_) fun va a => (v va a).symm)) this
      unfold upd; split
      · rename_i h; subst h; exact g5.symm
      · split
        · rename_i h; subst h; exact g0.symm
        · rename_i h5 h0; exact (g i (by omega) hi h5).symm
    · -- 10, sleep
      have nr := ea 10 (by decide) ra
      obtain rfl := T.same fun a => by have := a.2.1; omega
      obtain ⟨le, _, g, _, K⟩ := Trap.call_naps Rc r lm st nr
      obtain ⟨l1, K⟩ := K q
      obtain ⟨_, _, z1, v⟩ := K r.1
      obtain ⟨a, b⟩ := fin (Rc.next st) (l1.2 r.1) (z1.trans zm) A
      refine ⟨a, nofun, fun _ s cs e => ⟨[], (o1 ++ wr).filterMap onWire, ?_, by rw [List.filterMap_nil, List.append_nil]; exact we, fun o => by rw [(alone o fun _ => by omega).1, List.append_nil]; exact quiet T fun _ => by omega⟩, fun o => ⟨(alone o fun _ => by omega).2, nofun⟩⟩
      have := Solo.Step.sleep (a := W (Trap.reg 0 m1 q 0)) cs (by rw [reg_ e]; exact ra) (by rw [OneCpu.W_nat (by omega)]; exact le)
      rw [start e] at this
      rw [b]
      refine cast (congrArg _ (viewOf_congr (fun i hi => ?_) fun va a => (v va a).symm)) this
      unfold upd; split
      · rename_i h; subst h; rfl
      · rename_i h; exact (g i (by omega) hi).symm

/-! ## Part 3. The theorem -/
open Classical in
/-- **A run on which the process `q` does what its instructions say**, from `t` on, where it runs; the number says how often `user` has been entered.  The kernel, the devices and all other programs do what they can do on this machine (`other`); `q` is interrupted by devices at any time (`device`).
    When `q` runs, the processor reads the bytes of its next instruction, wherever it has the translations from (`Leads`).  If they are one of the instructions of `Machine.lean`, that is what happens (`op`): the machine takes some steps, on which nobody else does anything, and has executed it then (`Did`).
    If they are `int 128`, the program is at the address behind it when it calls the kernel (`call`).  In all other cases nothing is known: the program can do whatever the machine allows (`wild`) -/
inductive Obeys (u : ULay) (q : Nat) (t : TFull) : Nat → TFull → Prop
  | nil : Obeys u q t 0 t
  | other {n y z} : Obeys u q t n y → ¬ Ended y.x.p → TStep y (some z) → (y.x.p.prog.isSome → ¬ Who u y.x.p q) → Obeys u q t (n + if y.x.p.prog = none ∧ y.x.p.ip = W (u.int.loc entry) then 1 else 0) z
  | device {n y z v} : Obeys u q t n y → Who u y.x.p q → Interrupted u y (.irq v) z → Obeys u q t n z
  | op {n y z T any o nx st ip} : Obeys u q t n y → y.x.p.prog.isSome → Who u y.x.p q → Leads y T → (look T y.x.p).next = some (o, nx) → exec ⟨(look T y.x.p).rd, (look T y.x.p).wr, any⟩ nx o (look T y.x.p).st = some (st, ip) →
      Within y z → Did T y.x.p st ip z.x.p → Obeys u q t n z
  | call {n y y1 z T d} : Obeys u q t n y → y.x.p.prog.isSome → Who u y.x.p q → Leads y T → (look T y.x.p).calls → TStep y (some y1) → Trap.Entry.Port.Own y.x.p.port d → y1.x.p = { y.x.p with ip := y.x.p.ip + 2, port := d } → Interrupted u y1 (.int 128) z → Obeys u q t n z
  | wild {n y z T} : Obeys u q t n y → y.x.p.prog.isSome → Who u y.x.p q → Leads y T → (∀ any o nx, (look T y.x.p).next = some (o, nx) → exec ⟨(look T y.x.p).rd, (look T y.x.p).wr, any⟩ nx o (look T y.x.p).st = none) → ¬ (look T y.x.p).calls → TStep y (some z) → Obeys u q t n z
/-- it is a run of the machine -/
theorem Obeys.runs (Bg : Begun cf N img p X u y t0) (R : RunsT u t0 n t) (O : Obeys u q t n' t') : n + n' < 2 ^ 64 → RunsT u t0 (n + n') t' := by
  induction O with
  | nil => exact fun _ => R
  | other _ ne g _ ih => intro big; rw [← Nat.add_assoc]; exact (ih (by omega)).snoc ne g
  | device _ _ I ih => exact fun big => runsT_prog (ih big) I.prog I.1
  | op _ _ _ _ _ _ W _ ih => exact fun big => (Bg.within (ih big) big W).1
  | call _ h _ _ _ g _ _ I ih => exact fun big => runsT_prog (runsT_prog (ih big) h g) I.prog I.1
  | wild _ h _ _ _ _ g ih => exact fun big => runsT_prog (ih big) h g
theorem Obeys.trans {t2 : TFull} (O : Obeys u q t n t1) (O2 : Obeys u q t1 n' t2) : Obeys u q t (n + n') t2 := by
  induction O2 with
  | nil => exact O
  | other _ a b c ih => rw [← Nat.add_assoc]; exact ih.other a b c
  | device _ a b ih => exact ih.device a b
  | op _ a b c d e f g ih => exact ih.op a b c d e f g
  | call _ a b c d e f g h ih => exact ih.call a b c d e f g h
  | wild _ a b c d e f ih => exact ih.wild a b c d e f
/-- while others run, it goes on -/
theorem Obeys.passes {k' : Nat} (O : Obeys u q t n t1) (P : Passes u (Idle u (· = q)) t1 n' k' t') : Obeys u q t (n + n') t' := by
  induction P with
  | nil => exact O
  | snoc _ ne g co ih => rw [← Nat.add_assoc]; exact ih.other ne g fun h => co h q rfl
/-- **Where the program is**, in the state `z`: it runs, and `Solo.lean` leads to its view, `es` has been written and read there, and is on the wire; or it has been interrupted, and nothing else has happened to it.  `w0`: the wire at the beginning; `O`: there was no other process then, and so there is none now, and nothing else on the wire -/
inductive State (u : ULay) (t0 : TFull) (q : Nat) (s0 : Solo.View) (w0 : List Trap.Io) (O : Prop) (n : Nat) (z : TFull) : Prop
  | runs {es w} : z.x.p.prog.isSome → Who u z.x.p q → winLen u z.x.p q = 0 → Solo.Steps s0 es (look (tables z.x.p) z.x.p) → z.x.p.port.wire = w0 ++ w → (es.filterMap onWire).Sublist w → (O → es.filterMap onWire = w ∧ Only u z.x.p q) → State u t0 q s0 w0 O n z
  | waits {es w y1 z1 e n1 n2 k s} : RunsT u t0 n1 y1 → Interrupted u y1 e z1 → Who u y1.x.p q → winLen u y1.x.p q = 0 → y1.x.p.ip.toNat < 2 ^ 47 → Usual y1 e → Passes u (Idle u (· = q)) z1 n2 k z → n1 + n2 = n → Solo.Steps s0 es s →
      ((∃ v, e = .irq v) ∧ look (tables y1.x.p) y1.x.p = s ∨ e = .int 128 ∧ s.calls ∧ look (tables y1.x.p) y1.x.p = { s with ip := s.ip + 2 }) → y1.x.p.port.wire = w0 ++ w → (es.filterMap onWire).Sublist w → (O → es.filterMap onWire = w ∧ Only u y1.x.p q) → State u t0 q s0 w0 O n z
/-- when the program gets the processor again, it is one step further -/
theorem State.settle (Bg : Begun cf N img p X u y t0) {s0 : Solo.View} {w0 : List Trap.Io} {O : Prop} {z : TFull} (S : State u t0 q s0 w0 O n z) (big : n < 2 ^ 64) (h : z.x.p.prog.isSome) (w : Who u z.x.p q) :
    ∃ es v, winLen u z.x.p q = 0 ∧ Solo.Steps s0 es (look (tables z.x.p) z.x.p) ∧ z.x.p.port.wire = w0 ++ v ∧ (es.filterMap onWire).Sublist v ∧ (O → es.filterMap onWire = v ∧ Only u z.x.p q) := by
  cases S with
  | runs _ _ a b c d f => exact ⟨_, _, a, b, c, d, f⟩
  | waits R I w1 cl low us Q en St h' c d so =>
    obtain ⟨a, b1, b2, b3⟩ := Bg.resumed R I w1 cl low us Q (by omega) h w
    rcases h' with ⟨v, e⟩ | ⟨rfl, cs, e⟩
    · obtain ⟨w2, e2⟩ := wire_grows I.1
      obtain ⟨w3, e3⟩ := Q.wire
      exact ⟨_, _, a, by rw [b1 v, e]; exact St, by rw [e3, e2, c, List.append_assoc, List.append_assoc], List.Sublist.trans d (List.sublist_append_left _ _), fun o => by
        obtain ⟨f1, f2⟩ := b3 (so o).2
        have f2 := f2 v
        rw [e3, e2, List.append_assoc] at f2
        rw [List.self_eq_append_right.1 f2.symm, List.append_nil]; exact ⟨(so o).1, f1⟩⟩
    · obtain ⟨es', w2, g, e2, e4⟩ := b2 rfl _ cs e
      refine ⟨_, _, a, St.snoc g, by rw [e2, c, List.append_assoc, List.append_assoc], ?_, fun o => by rw [e4 (so o).2, List.append_nil, List.filterMap_append, (so o).1]; exact ⟨rfl, (b3 (so o).2).1⟩⟩
      rw [List.filterMap_append, ← List.append_assoc]
      exact List.Sublist.trans (d.append (List.Sublist.refl _)) (List.sublist_append_left _ _)
/-- **An instruction of the program doesn't change the words of the kernel's structure**, but for those of the frames -/
theorem Begun.kwords (Bg : Begun cf N img p X u y t0) (R : RunsT u t0 n t) (big : n < 2 ^ 64) (h : t.x.p.prog.isSome) {st ip} (D : Did (tables t.x.p) t.x.p st ip t'.x.p) : ∀ i, i < 131479 → (i < 4 ∨ 131076 ≤ i) → kword u t'.x.p i = kword u t.x.p i := fun i li o => by
  obtain ⟨g1, _⟩ := OneCpu.geo u
  have k := OneCpu.kv_num
  refine OneCpu.rdN_congr 8 _ fun j lj => D.other _ fun va pa e x => ?_
  have := (Bg.fit R big h).2.2 e
  have := congrArg BitVec.toNat x
  rw [OneCpu.W_nat (by omega), OneCpu.W_nat (by omega)] at this
  omega
/-- **An instruction has been executed** for the program: it still runs, its window is as before, its view is what the instruction leaves, and nothing has gone over the wire -/
theorem Begun.executed (Bg : Begun cf N img p X u y t0) (R : RunsT u t0 n t) (big : n < 2 ^ 64) (h : t.x.p.prog.isSome) (w : Who u t.x.p q) {any o nx st ip} (e : exec ⟨(look (tables t.x.p) t.x.p).rd, (look (tables t.x.p) t.x.p).wr, any⟩ nx o (look (tables t.x.p) t.x.p).st = some (st, ip))
    (W : Within t t') (D : Did (tables t.x.p) t.x.p st ip t'.x.p) : Who u t'.x.p q ∧ winLen u t'.x.p q = winLen u t.x.p q ∧ look (tables t'.x.p) t'.x.p = { look (tables t.x.p) t.x.p with st := st, ip := ip } ∧ t'.x.p.port.wire = t.x.p.port.wire ∧ (Only u t.x.p q → Only u t'.x.p q) := by
  obtain ⟨F, only, range⟩ := Bg.fit R big h
  obtain ⟨R2, et⟩ := Bg.within R big W
  have lk := Solo.did_look D (fun va x => by obtain ⟨_, x⟩ := Option.isSome_iff_exists.1 x; rw [F.read x]; rfl) e
  obtain ⟨f, m, dd, ez, _, _, ow⟩ := D.rest
  -- the kernel's tables aren't in a program's memory
  have kw := Bg.kwords R big h D
  have := w.1
  exact ⟨⟨w.1, by rw [kw _ (by omega) (by omega)]; exact w.2.1, by rw [W.cr3, kw _ (by omega) (by omega)]; exact w.2.2⟩, kw _ (by omega) (by omega), by rw [et]; exact lk, by rw [ez]; exact ow.wire, fun h x p => h x ⟨p.1, by have := p.1; rw [← kw _ (by omega) (by omega)]; exact p.2⟩⟩
/-- where the program is, after any run on which it does what its instructions say -/
theorem Begun.state (Bg : Begun cf N img p X u y t0) (R : RunsT u t0 n t) (h : t.x.p.prog.isSome) (w : Who u t.x.p q) (z : winLen u t.x.p q = 0) (S : Safe (look (tables t.x.p) t.x.p)) (O : Obeys u q t n' t') :
    n + n' < 2 ^ 64 → State u t0 q (look (tables t.x.p) t.x.p) t.x.p.port.wire (Only u t.x.p q) (n + n') t' := by
  induction O with
  | nil => exact fun _ => .runs h w z .nil (List.append_nil _).symm (List.Sublist.refl _) fun o => ⟨rfl, o⟩
  | @other n1 y1 z1 O ne g co ih =>
    intro big
    have ih := ih (by omega)
    cases ih with
    | runs pr w1 => exact absurd w1 (co pr)
    | @waits _ _ _ _ _ _ n2 k _ R I w1 cl low us Q en St h' c d so =>
      exact .waits R I w1 cl low us (Q.snoc ne g fun pr q' e w' => co pr (e ▸ w')) (by omega) St h' c d so
  | @device n1 y1 z1 v O w1 I ih =>
    intro big
    have R1 := O.runs Bg R big
    obtain ⟨es, v, a, b, c, d, so⟩ := (ih big).settle Bg big I.prog w1
    exact .waits R1 I w1 a (S _ _ b).1 (.inl ⟨_, rfl⟩) .nil rfl b (.inl ⟨⟨_, rfl⟩, rfl⟩) c d so
  | @op n1 y1 z1 T any o nx st ip O pr w1 L e1 e2 W D ih =>
    intro big
    have R1 := O.runs Bg R big
    obtain ⟨es, v, a, b, c, d, so⟩ := (ih big).settle Bg big pr w1
    obtain rfl := (Bg.fit R1 big pr).2.1 T L
    obtain ⟨w2, a2, lk, we, on_⟩ := Bg.executed R1 big pr w1 e2 W D
    have b' := b.snoc (.op e1 e2)
    rw [← lk, List.append_nil] at b'
    exact .runs W.prog w2 (a2.trans a) b' (we.trans c) d fun o => ⟨(so o).1, on_ (so o).2⟩
  | @call n1 y1 y2 z1 T d O pr w1 L cs g ow e1 I ih =>
    intro big
    have R1 := O.runs Bg R big
    obtain ⟨es, v, a, b, c, d, so⟩ := (ih big).settle Bg big pr w1
    obtain rfl := (Bg.fit R1 big pr).2.1 T L
    have fine := S _ _ b
    have lk : look (tables y2.x.p) y2.x.p = { look (tables y1.x.p) y1.x.p with ip := y1.x.p.ip + 2 } := by rw [e1]; rfl
    have w2 : Who u y2.x.p q := by rw [e1]; exact w1
    have us : (y1.x.p.ip + 2).toNat < 2 ^ 47 ∧ (y1.x.p.st.g rax = 1 ∨ y1.x.p.st.g rax = 7 ∨ y1.x.p.st.g rax = 8 ∨ y1.x.p.st.g rax = 10) := by
      rcases fine.2 with ⟨o, nx, e, ex⟩ | h
      · rw [Solo.View.calls_next cs] at e; cases e
      · exact h.2
    exact .waits (runsT_prog R1 pr g) I w2 (by rw [e1]; exact a) (by rw [e1]; exact us.1) (.inr ⟨rfl, by rw [e1]; exact us.2⟩) .nil rfl b (.inr ⟨rfl, cs, lk⟩) (by rw [e1]; exact ow.wire.trans c) d fun o => ⟨(so o).1, by rw [e1]; exact (so o).2⟩
  | @wild n1 y1 z1 T O pr w1 L no nc g ih =>
    intro big
    have R1 := O.runs Bg R big
    obtain ⟨es, v, a, b, c, d, so⟩ := (ih big).settle Bg big pr w1
    obtain rfl := (Bg.fit R1 big pr).2.1 T L
    rcases (S _ _ b).2 with ⟨o, nx, e, ex⟩ | h
    · have := ex ⟨false, false, false, false⟩
      rw [no _ o nx e] at this; cases this
    · exact absurd h.1 nc
/-- **What a program is on the finished kernel.**  In `t` the process `q` runs, with its window for messages closed, and from its view on the program is safe, on the machine of `Solo.lean`.  Then, on every run on which it does what its instructions say, while other programs, the devices and the kernel do whatever they can do:
    there are steps of `Solo.lean` from this view on, in which `es` has been written and read, all of which has gone over the wire since `t`, in this order; and whenever the program runs, its view is the one to which they lead; and if there was no other process, then nothing else has gone over the wire -/
theorem Begun.solo (Bg : Begun cf N img p X u y t0) (R : RunsT u t0 n t) (h : t.x.p.prog.isSome) (w : Who u t.x.p q) (z : winLen u t.x.p q = 0) (S : Safe (look (tables t.x.p) t.x.p)) (O : Obeys u q t n' t') (big : n + n' < 2 ^ 64) :
    ∃ es s v, Solo.Steps (look (tables t.x.p) t.x.p) es s ∧ (t'.x.p.prog.isSome → Who u t'.x.p q → s = look (tables t'.x.p) t'.x.p ∧ (Only u t.x.p q → es.filterMap onWire = v)) ∧ t'.x.p.port.wire = t.x.p.port.wire ++ v ∧ (es.filterMap onWire).Sublist v := by
  have key := Bg.state R h w z S O
  by_cases r : t'.x.p.prog.isSome ∧ Who u t'.x.p q
  · obtain ⟨es, v, _, b, c, d, so⟩ := (key big).settle Bg big r.1 r.2
    exact ⟨es, _, v, b, fun _ _ => ⟨rfl, fun o => (so o).1⟩, c, d⟩
  · cases key big with
    | runs a b => exact absurd ⟨a, b⟩ r
    | waits _ I _ _ _ _ Q _ St _ c d _ =>
      obtain ⟨w2, e2⟩ := wire_grows I.1
      obtain ⟨w3, e3⟩ := Q.wire
      exact ⟨_, _, _, St, fun a b => absurd ⟨a, b⟩ r, by rw [e3, e2, c, List.append_assoc, List.append_assoc], List.Sublist.trans d (List.sublist_append_left _ _)⟩

/-- there is still no other process, when some program runs after the interrupt: so it is this one -/
theorem Begun.only_after (Bg : Begun cf N img p X u y t0) (R : RunsT u t0 n t) (I : Interrupted u t e t1) (ev : Usual t e) (o : Only u t.x.p q) (Q : Passes u (Idle u (· = q)) t1 n' k' t') (big : n + n' < 2 ^ 64) (h' : t'.x.p.prog.isSome) : Only u t'.x.p q ∧ Who u t'.x.p q := by
  obtain ⟨m, o1, r1, m1, m', wr, Sh, Rc, nz, T, st, Sh', A, we, so⟩ := Bg.after R I Q big h'
  have S1 : Trap.Sole 0 m1 q := Trap.Sole.step (s := { m with r := r1 }) (fun x l => o x ((Sh.there x).2 l)) (T.reached nz Rc) st fun x => by
    show r1 0 ≠ 0
    have e0 : (t.x.p.st.g rax).toNat = m.r 0 := Sh.reg rax
    rw [T.reg (by decide), ← e0]
    rcases ev with ⟨v, rfl⟩ | ⟨_, h | h | h | h⟩
    · exact absurd (by injection x) (Trap.Entry.irq_ne v)
    all_goals rw [h]; decide
  have o' : Only u t'.x.p q := fun x p => (so S1).2 x ((Sh'.there x).1 p)
  obtain ⟨x, w, _⟩ := Bg.serves.own (Q.runs (runsT_prog R I.prog I.1)) big h'
  obtain rfl := o' x ⟨w.1, w.2.1⟩
  exact ⟨o', w⟩
/-- `Idle` in the words of `Notices` -/
theorem Begun.elsewhere_ (Bg : Begun cf N img p X u y t0) (R : RunsT u t0 n t) (I : Interrupted u t e t1) (pr : Present u t.x.p q) (sp : Spares u t.x.p e q) (Q : Passes u (Idle u (· = q)) t1 n' k' t') : n + n' < 2 ^ 64 → Passes u (Elsewhere (topOf u t.x.p q)) t1 n' k' t' := by
  induction Q with
  | nil => exact fun _ => .nil
  | @snoc n1 k1 y1 z Q ne g co ih =>
    intro big
    have P := ih (by omega)
    refine P.snoc ne g fun h c => ?_
    obtain ⟨a, b⟩ := Bg.stays_ R I pr sp P (by omega) h
    exact co h q rfl (Bg.who_ (P.runs (runsT_prog R I.prog I.1)) (by omega) h a (c.trans b.symm))
/-- **The wire, at every moment**: if there was no other process at the beginning, then what has gone over the wire since is exactly what is written and read on some steps of `Solo.lean`, also while the kernel is at work for the program -/
theorem Begun.wire_ (Bg : Begun cf N img p X u y t0) (R : RunsT u t0 n t) (h : t.x.p.prog.isSome) (w : Who u t.x.p q) (z : winLen u t.x.p q = 0) (S : Safe (look (tables t.x.p) t.x.p)) (o : Only u t.x.p q) (O : Obeys u q t n' t') (big : n + n' + 1 < 2 ^ 64) :
    ∃ es s, Solo.Steps (look (tables t.x.p) t.x.p) es s ∧ t'.x.p.port.wire = t.x.p.port.wire ++ es.filterMap onWire := by
  cases Bg.state R h w z S O (by omega) with
  | runs _ _ _ St c _ so => exact ⟨_, _, St, by rw [c, (so o).1]⟩
  | @waits _ v1 y1 z1 e n1 n2 k s R1 I w1 cl low us Q en St h' c d so =>
    have sp : Spares u y1.x.p e q := .inr ⟨low, us.imp id fun ⟨a, b⟩ => ⟨a, by rcases b with b | b | b | b <;> rw [b] <;> decide⟩⟩
    -- from here the machine can get to the next program, and that is this one
    obtain ⟨n3, k3, t2, P, l3, x, _⟩ := Bg.next_ (O.runs Bg R (by omega)) (by omega)
    have P' : Passes u (Idle u (· = q)) t' n3 k3 t2 := P.imp fun _ _ h => h.elim
    have Q2 := Q.trans P'
    have h2 := x.resolve_right (Bg.open_ R1 I ⟨w1.1, w1.2.1⟩ sp (Bg.elsewhere_ R1 I ⟨w1.1, w1.2.1⟩ sp Q2 (by omega)) (by omega))
    obtain ⟨_, w2⟩ := Bg.only_after R1 I us (so o).2 Q2 (by omega) h2
    obtain ⟨es, s, v, St2, a, b, _⟩ := Bg.solo R h w z S (O.passes P') (by omega)
    -- until now a part of that has gone over the wire
    obtain ⟨w3, e3⟩ := P.wire
    obtain ⟨w4, e4⟩ := wire_grows I.1
    obtain ⟨w5, e5⟩ := Q.wire
    rw [e5, e4, c, List.append_assoc, List.append_assoc] at e3 ⊢
    rw [b, List.append_assoc] at e3
    have e3 := List.append_cancel_left e3
    obtain ⟨es', s', St', e'⟩ := St2.cut (f := onWire) (v := v1 ++ (w4 ++ w5)) (by rw [(a h2 w2).2 o]; exact ⟨w3, by rw [e3]; simp only [List.append_assoc]⟩)
    exact ⟨es', s', St', by rw [e']⟩

/-! ## Part 4. The first program; and any program can always go on -/
omit [End] in
theorem Shown.closed (Sh : Shown u b m) (r : Trap.Running 0 m q) (z : num m.h (0 + 131108 + q) = 0) : winLen u b q = 0 := (Sh.len r.1.1).trans z
section
variable {code : XCode} {top : Nat} {rd wr : Word → Bool} {sb : Values.block} {sym ent : AST.ident → Word} {C : Values.block → ptrofs → Word} {cc : Machine.Code} {gate : Word → Option AST.external_function} {m0 : mem} {adr0 : Values.block → Word} {b0 : Proc}
variable (Ck : Checks cf N img p) (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (A : BootedAt X u y code p N top rd wr sb sym ent C cc gate m0 adr0 b0)
include Ck hi A
/-- `Kern.enter` for the first call of `user`, with what `boot` has left -/
theorem Kern.enter_first {t} (K : Kern X img u N top rd wr sb C cc gate b0 0 [] [] t b) (h : gate b.ip = some userF) : ∃ m1 s0, Trap.Boots 0 X (Trap.image 0 img) pc m1 ∧ OneCpu.Inside u 0 X (Trap.image 0 img) pc m1 [] [] s0 b.st.mem b s0 ∧
    Trap.Entry.UserCode.Lead u 0 (fun ph => ∃ s', ph = .code s0 s' ∧ s'.mode = .user ∧ Trap.Entry.Fine 0 X (Trap.image 0 img) s' m1) (.code s0 s0) := by
  obtain ⟨U, law, D, g, S⟩ := K.world Ck hi A (Nat.zero_le _)
  obtain ⟨t1, s', q, H⟩ := gate_called A h S
  obtain ⟨r1, r2, r3⟩ := H.room A need_user
  have Cd : Called u (OneCpu.shown b X (heap img u b) (.kern entry)) := ⟨rfl, r3, by show u.lo + 88 ≤ (b.st.g 7).toNat; have r1 : u.lo + 96 ≤ (b.st.g 7).toNat + 8 := r1; omega, r2, K.calm.cr3⟩
  rcases q.which with ⟨_, k, rfl, _, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩
  · rw [H.rdi rfl] at q
    have g' := CRun.imp (fun _ _ _ _ x => x.1) (g.snoc (.world h ⟨q, H⟩))
    obtain ⟨⟨beh, b1, q1⟩, _⟩ := Ck.on_cpu A.ready A.own law hi g'
    obtain ⟨m1, B, Sf⟩ := sofar_of Ck law hi b1 q1
    obtain ⟨w', Td, ew, nz⟩ := Sofar.call (t := t) Sf
    have St := Td.story
    rw [K.calls_, K.ios_] at St
    generalize em : machOf X img w' _ = m2 at St
    generalize ev : events 0 [] = es at St
    generalize ([] : List Trap.Io) = os at St
    cases St with
    | cons => cases ev
    | nil =>
      have Bg : Trap.Entry.UserCode.Begins u 0 X (Trap.image 0 img) pc m1 (OneCpu.shown b X (heap img u b) (.kern entry)) := ⟨A.tab, by decide, B, Cd, rfl, by rw [← em]; exact (mach_congr (X := X) (w64 (b.st.g 4)) ew).1.symm, by rw [← em]; exact (u64n_w64 _).symm⟩
      exact ⟨m1, _, B, .start (.start Bg) (Kern.same K.tables _) rfl K.calm.prog ((A.gates _ _ h).1 rfl) rfl K.idt, Trap.Entry.UserCode.call_fine A.tab Cd rfl Bg.ready.1 Bg.h Bg.c Bg.ready.2⟩
  · injection e with _ e; exact absurd e (user_put ▸ id)
  · injection e with _ e; exact absurd e (user_get ▸ id)
  · injection e with _ e; exact absurd e (user_rest ▸ id)
theorem Dawn.go (D : Dawn X img u N top rd wr sb C cc gate b0 b) (pn : b.prog = none) (g : Go u code b (some b')) : Dawn X img u N top rd wr sb C cc gate b0 b' := by
  have inside : ∀ {t b1 m1 s0 c}, Kern X img u N top rd wr sb C cc gate b0 0 [] [] t b1 → Trap.Boots 0 X (Trap.image 0 img) pc m1 → OneCpu.Inside u 0 X (Trap.image 0 img) pc m1 [] [] s0 b1.st.mem b c →
      Trap.Entry.UserCode.Lead u 0 (fun ph => ∃ s', ph = .code s0 s' ∧ s'.mode = .user ∧ Trap.Entry.Fine 0 X (Trap.image 0 img) s' m1) (.code s0 c) → b.port.wire = b1.port.wire → Dawn X img u N top rd wr sb C cc gate b0 b' := fun {t b1 m1 s0 c} K B I L we => by
    have nu : c.mode ≠ .user := fun md => by have := (runs_iff I.there).2 md; rw [pn] at this; cases this
    have w' := (inside_wire A.user_ I g).trans we
    generalize e : Phase.code s0 c = ph at L
    cases L with
    | here Q => subst e; obtain ⟨_, e, md, _⟩ := Q; cases e; exact absurd md nu
    | step _ _ _ k =>
      cases e
      rcases I.go A.user_ g with ⟨c', g1, I'⟩ | ⟨c', g1, _⟩
      · exact .user K B I' (k _ g1) w'
      · have L' := k _ g1
        generalize e : Phase.back s0 c' = ph at L'
        cases L' with
        | here Q => obtain ⟨_, e', _⟩ := Q; rw [e'] at e; cases e
        | step => cases e
  cases D with
  | user K B I L we => exact inside K B I L we
  | kern K =>
    rcases K.next Ck hi A (Nat.zero_le _) with h | h
    · by_cases z : b.ip = stop
      · exact absurd g (ended_stops A.stop ⟨pn, z⟩)
      · obtain ⟨m1, s0, B, I, L⟩ := K.enter_first Ck hi A (K.first Ck hi A (Nat.zero_le _) h)
        exact inside K B I L rfl
    · exact .kern ((K.ran A h).2.2 b' g).1
theorem Paths.dawn {n' k'} (Q : Paths u code (fun _ _ => False) b0 n' k' b) : Dawn X img u N top rd wr sb C cc gate b0 b := by
  induction Q with
  | nil => obtain ⟨_, K⟩ := kern_start A; exact .kern K
  | @snoc _ _ y z _ g co ih =>
    cases e : y.prog with
    | none => exact ih.go Ck hi A e g
    | some _ => exact (co (by rw [e]; rfl)).elim
end
/-- **The first program, when it begins**: on every path from `t0` on, on which no program has done anything yet.  It is at 0x400000, with 0 in its registers, and finds the 16 pages of its image there, for reading and executing, and nothing else (`Solo.first`); no window is open; there is no other process; and nothing has gone over the wire -/
theorem Begun.first_view (Bg : Begun cf N img p X u y t0) (Q : Passes u Quiet t0 n' k' t) (big : n' < 2 ^ 64) (h : t.x.p.prog.isSome) : ∃ q, Who u t.x.p q ∧ winLen u t.x.p q = 0 ∧ look (tables t.x.p) t.x.p = first img ∧ Only u t.x.p q ∧ t.x.p.port.wire = t0.x.p.port.wire := by
  have R : RunsT u t0 n' t := by have := Q.runs .nil; rwa [Nat.zero_add] at this
  obtain ⟨F, _⟩ := Bg.fit R big h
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
      have Sh := M.shown Fn ef
      obtain ⟨_, q, r, _, fr, V⟩ := Trap.boot_runs Bo (by decide)
      refine ⟨q, (Sh.runs q).2 r, Sh.closed r (Trap.boot_closed Bo (by decide) r.1), (Sh.look F r).trans (viewOf_congr fr fun va a => V img (Trap.image_only hi).1 va a), fun x p => Trap.boot_sole Bo (by decide) r.1 x ((Sh.there x).1 p), we.trans (K.wire.trans (List.append_nil _))⟩
/-- **A program that can go on in `Solo.lean` can go on here**: from `t`, where it runs, there is a run on which it does what its instructions say, to a later moment at which it runs; and one step of `Solo.lean` has taken place.  So `Begun.solo` speaks about something, for every number of steps -/
theorem Begun.obeys_on (Bg : Begun cf N img p X u y t0) (R : RunsT u t0 n t) (h : t.x.p.prog.isSome) (w : Who u t.x.p q) (z : winLen u t.x.p q = 0) (S : (look (tables t.x.p) t.x.p).Fine) (big : n + 17 < 2 ^ 64) :
    ∃ n' t' es, Obeys u q t n' t' ∧ n' ≤ 17 ∧ t'.x.p.prog.isSome ∧ Who u t'.x.p q ∧ winLen u t'.x.p q = 0 ∧ Solo.Step (look (tables t.x.p) t.x.p) es (look (tables t'.x.p) t'.x.p) := by
  obtain ⟨F, _⟩ := Bg.fit R (by omega) h
  have C := (Bg.works n t R (by omega)).2.2.2.2
  have L : Leads t (tables t.x.p) := fun va a => ⟨fun _ => now t.x.p, fun _ => C.now_, (X86.userO_const _ _ _ _).symm⟩
  rcases S.2 with ⟨o, nx, e, ex⟩ | ⟨cs, low, nr⟩
  · obtain ⟨⟨st, ip⟩, ex⟩ := Option.isSome_iff_exists.1 (ex ⟨false, false, false, false⟩)
    obtain ⟨t', W, D⟩ := Solo.does F h (fun t1 W => (Bg.within R (by omega) W).2) ex
    obtain ⟨w2, a2, lk, _⟩ := Bg.executed R (by omega) h w ex W D
    exact ⟨0, t', [], .op .nil h w L e ex W D, by decide, W.prog, w2, a2.trans z, by rw [lk]; exact .op e ex⟩
  · -- the program gets behind `int 128`, calls the kernel, and there is a path on which it runs again
    obtain ⟨f, ef⟩ := Option.isSome_iff_exists.1 h
    have leg : legal f.toNat = true := by
      obtain ⟨⟨m1, l, o, s0, c, _, _, _, Hs, _, M, _, _⟩, _, _⟩ := Bg.later means_quiet R .nil (by omega) ef ef
      obtain ⟨_, m, Fn, _⟩ := OneCpu.user_known Hs M.user
      rw [M.fl]; exact Fn.leg M.user
    obtain ⟨t1, g, e1⟩ := steps_over ef leg (t.x.p.ip + 2)
    have R1 := runsT_prog R h g
    have h1 : t1.x.p.prog.isSome := by rw [e1]; exact h
    have w1 : Who u t1.x.p q := by rw [e1]; exact w
    have low1 : t1.x.p.ip.toNat < 2 ^ 47 := by rw [e1]; exact low
    have ra : t1.x.p.st.g rax = t.x.p.st.g rax := by rw [e1]
    have nr : t.x.p.st.g rax = 1 ∨ t.x.p.st.g rax = 7 ∨ t.x.p.st.g rax = 8 ∨ t.x.p.st.g rax = 10 := nr
    obtain ⟨t2, I⟩ := Bg.interrupts (e := .int 128) R1 (by omega) h1 (show 128 < 256 by decide) nofun
    obtain ⟨n', k', t', P, le, h', _, w'⟩ := Bg.comes.back R1 I ⟨w1.1, w1.2.1⟩ (.inr ⟨low1, .inr ⟨rfl, fun e => by rw [ra] at e; rw [e] at nr; revert nr; decide⟩⟩) big
    have P := P.imp (P' := Idle u (· = q)) fun _ _ h => h.2
    obtain ⟨a, _, b, _⟩ := Bg.resumed R1 I w1 (by rw [e1]; exact z) low1 (.inr ⟨rfl, by rw [ra]; exact nr⟩) P (by omega) h' w'
    obtain ⟨es, _, st, _, _⟩ := b rfl _ cs (by rw [e1]; rfl)
    have O : Obeys u q t (0 + n') t' := (Obeys.call .nil h w L cs g (Trap.Entry.Port.Own.refl _) e1 I).passes P
    rw [Nat.zero_add] at O
    exact ⟨n', t', es, O, le, h', w', a, st⟩
end
end KernelRuns
#print axioms KernelRuns.Begun.solo
#print axioms KernelRuns.Begun.wire_
#print axioms KernelRuns.Begun.first_view
#print axioms KernelRuns.Begun.obeys_on
