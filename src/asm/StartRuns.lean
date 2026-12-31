-- SPDX-License-Identifier: LicenseRef-INRIA-CompCert
/-
  The whole kernel on the machine of `StartUp.lean`, which finds the way into the kernel, at each interrupt, in tables in its memory.

  In `ByteRuns.lean` an interrupt leads to an address that the layout `u` names, on a stack that it names.  Here the processor reads both from the interrupt table and the task state segment, and `iretq` looks at the descriptors of its selectors.
  Nobody changes these tables, since they lie between the addresses where the code is (`Rom`); so every step is one of the other machine (`StartUp.step_same`), and all its theorems hold.

  `full_called`: for compiled kernels, from the last two instructions of the start-up code on.  `linked_starts`: at a linker's addresses, from the first instruction in long mode on.  For the running kernel see `KernelStarts.lean`.
  This file depends on code under INRIA's non-commercial license (see ../README.md).
-/
import KernelBytes
import StartUp
open Evaluate MIR.Cl MIR.Cl.KernelMain MIR.Calls.Paging MIR.Calls.Paging.Process
open CompCert4Lean CompCert4Lean.Common CompCert4Lean.Common.Memory
open CompCert4Lean.Lib.Integers
open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open Machine Lower PlainCalls PlainWorld OutsideNums
open Trap.Entry.UserCode (ULay entry)
open Trap.Entry.Port (PLay Call onWire)
open OneCpu (Proc XCode XOp Go)
open Decode (Has fetch)
open StartUp (Full Book Tabs Regs)
set_option maxRecDepth 100000
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace KernelRuns

/-! ## Part 1. Runs of this machine -/
open Classical in
/-- **A run** up to the end, and how often `user` has been entered in it.  Only this number depends on `u` -/
inductive RunsF [End] (u : ULay) (x : Full) : Nat → Full → Prop
  | nil : RunsF u x 0 x
  | snoc {n y z} : RunsF u x n y → ¬ Ended y.p → StartUp.Step y (some z) → RunsF u x (n + if y.p.prog = none ∧ y.p.ip = W (u.int.loc entry) then 1 else 0) z
/-- **What is proved of this machine**: word for word what `WorksB` in `ByteRuns.lean` says of the other one -/
def WorksF [End] (X : X86.PMem) (img : Nat → Nat) (u : ULay) (y : PLay) (x0 : Full) : Prop := ∀ n x, RunsF u x0 n x → n < 2 ^ 64 →
  (Ended x.p ∨ ¬ StartUp.Step x none ∧ ∃ x', StartUp.Step x (some x')) ∧ StartUp.Leads (fun x' => x'.p.prog.isSome ∨ Ended x'.p ∨ Waits y x'.p) x ∧
  (∀ f, x.p.prog = some f → ∃ m1 m w, Trap.Boots 0 X (Trap.image 0 img) pc m1 ∧ Trap.Talk 0 m1 m w ∧ Trap.Reached 0 X (Trap.image 0 img) m ∧ Visible X u x.p m ∧ x.p.port.wire = x0.p.port.wire ++ (w.map Prod.snd).filterMap onWire) ∧
  (Ended x.p → (x.p.st.g 0).setWidth 32 = 0 ∧ ∃ m1 m w, Trap.Boots 0 X (Trap.image 0 img) pc m1 ∧ Trap.Talk 0 m1 m w ∧ (∀ q, ¬ live 0 m.h q) ∧ nfree 0 m.h = 256 ∧ x.p.port.wire = x0.p.port.wire ++ (w.map Prod.snd).filterMap onWire)
/-- a way of the machine whose code is a list is a way of this one, as long as every step of this one is one of the other -/
theorem along_full {u : ULay} {code : XCode} {I Q : Proc → Prop} {R : Full → Prop} {b : Proc} (h : Along I u code Q b)
    (st : ∀ x : Full, I x.p → R x → ¬ Go u code x.p none → (∀ o, StartUp.Step x o → ∃ o', Go u code x.p o' ∧ o = o'.map x.with) ∧ ((∃ b', Go u code x.p (some b')) → ∃ y, StartUp.Step x (some y)))
    (kp : ∀ (x : Full) b', I x.p → R x → Go u code x.p (some b') → R (x.with b')) : ∀ x : Full, x.p = b → R x → StartUp.Leads (fun x' => Q x'.p ∧ R x') x := by
  induction h with
  | here q => intro x e r; subst e; exact .here ⟨q, r⟩
  | step j n e _ ih =>
    intro x e' r; subst e'
    obtain ⟨s1, s2⟩ := st x j r n
    refine .step (fun g => ?_) (s2 e) fun y g => ?_
    · obtain ⟨o', g', q⟩ := s1 _ g
      cases o' with
      | none => exact n g'
      | some _ => cases q
    · obtain ⟨o', g', q⟩ := s1 _ g
      cases o' with
      | none => cases q
      | some b' => cases q; exact ih b' g' _ rfl (kp x b' j r g')

/-! ## Part 2. The tables stay, so the machines are the same -/
section
variable {A : Book} {loc : Nat → Nat} {u : ULay} {K : Word → Prop} {m : Word → BitVec 8}
/-- the bytes `K` are as in the memory `m`, and the processor's registers for the tables are set -/
structure Kept (A : Book) (K : Word → Prop) (m : Word → BitVec 8) (x : Full) : Prop where
  same : ∀ a, K a → x.p.st.mem a = m a
  regs : Regs A x
/-- all four tables are among the bytes `K` -/
def Covers (A : Book) (K : Word → Prop) : Prop := ∀ a, (A.gdt ≤ a ∧ a < A.gdt + 56) ∨ (A.idt ≤ a ∧ a < A.idt + 4096) ∨ (A.tss ≤ a ∧ a < A.tss + 104) ∨ (A.idle ≤ a ∧ a < A.idle + 640) → K (W a)
theorem Kept.tabs {x : Full} (H : Kept A K m x) (Co : Covers A K) (T : Tabs A loc m) : Tabs A loc x.p.st.mem := by
  refine ⟨fun i v e h1 h2 => ?_, fun i v e => ?_, fun i v e => ?_, ?_, ?_⟩
  · exact (OneCpu.rdN_congr 8 _ fun j lj => H.same _ (Co _ (.inl (by omega)))).trans (T.gdt i v e h1 h2)
  · have l := (List.getElem?_eq_some_iff.1 e).1
    rw [StartUp.idt_len] at l
    exact (OneCpu.rdN_congr 8 _ fun j lj => H.same _ (Co _ (.inr (.inl (by omega))))).trans (T.idt i v e)
  · have l := (List.getElem?_eq_some_iff.1 e).1
    rw [StartUp.idle_len] at l
    exact (OneCpu.rdN_congr 8 _ fun j lj => H.same _ (Co _ (.inr (.inr (.inr (by omega)))))).trans (T.idle i v e)
  · exact (OneCpu.rdN_congr 8 _ fun j lj => H.same _ (Co _ (.inr (.inr (.inl (by omega)))))).trans T.top
  · exact (OneCpu.rdN_congr 2 _ fun j lj => H.same _ (Co _ (.inr (.inr (.inl (by omega)))))).trans T.ports
/-- what is known of the tables and of the layout -/
structure Fits (A : Book) (u : ULay) (K : Word → Prop) (m : Word → BitVec 8) : Prop where
  fine : A.Fine
  covers : Covers A K
  tabs : Tabs A u.int.loc m
  top : u.int.top = A.top
  wake : u.wake = A.wake
  main : u.main = (A.idt, 4095)
  idle : u.idle = (A.idle, 639)
theorem Fits.set (Fi : Fits A u K m) {x : Full} (H : Kept A K m x) (V : OneCpu.Free x.p) : StartUp.Set u x := StartUp.set_of Fi.fine H.regs (H.tabs Fi.covers Fi.tabs) V (fun _ => rfl) Fi.top Fi.wake Fi.main Fi.idle
/-- **One step**: if the kernel can reach its memory, and the bytes at rip are what the list `code` says, the machine does what the other one does -/
theorem Fits.go (Fi : Fits A u K m) {code : XCode} {x : Full} (H : Kept A K m x) (V : OneCpu.Free x.p) (ag : x.p.prog = none → ∀ r, code x.p.ip = some r → fetch x.p x.p.ip = some r) (n : ¬ Go u code x.p none) :
    (∀ o, StartUp.Step x o → ∃ o', Go u code x.p o' ∧ o = o'.map x.with) ∧ ((∃ b', Go u code x.p (some b')) → ∃ y, StartUp.Step x (some y)) := by
  have S := Fi.set H V
  have Su : ∀ d, StartUp.Set u (x.uart d) := fun _ => ⟨S.gates, S.wakes, S.top, S.segs, S.closed, S.irq, S.timer⟩
  have cd : x.p.prog = none → ∃ r, code x.p.ip = some r ∧ fetch x.p x.p.ip = some r := fun p => by
    cases c : code x.p.ip with
    | none => exact absurd (.mk (Trap.Entry.Port.Own.refl _) (.lost p c)) n
    | some r => exact ⟨r, rfl, ag p r c⟩
  have N : x.p.prog = none → x.next = none := fun p => by obtain ⟨r, _, f⟩ := cd p; exact StartUp.next_none f
  have eq : x.p.prog = none → code x.p.ip = fetch x.p x.p.ip := fun p => by obtain ⟨r, c, f⟩ := cd p; rw [c, f]
  -- a program runs only with the usual interrupt table, and the kernel waits only with the other one, or the other machine would fail
  have I : x.p.prog.isSome → x.p.idtr = u.mainT := fun p => Classical.byContradiction fun h => by
    obtain ⟨f, p⟩ := Option.isSome_iff_exists.1 p
    exact n (.mk (Trap.Entry.Port.Own.refl _) (.astray p h))
  have J : x.p.prog = none → StartUp.Waiting x.p → x.p.idtr = u.idleT := fun p ⟨a, w⟩ => Classical.byContradiction fun h => by
    have g : Go u code x.p _ := .mk (Trap.Entry.Port.Own.refl _) (.wait 0 0 0 p ((eq p).trans w))
    rw [show Proc.halt u x.p a 0 0 0 = none from if_neg fun q => h q.1] at g
    exact n g
  refine ⟨fun o g => ?_, fun ⟨b', g⟩ => StartUp.step_there Su N J ⟨b', Decode.go_same eq g⟩⟩
  obtain ⟨o', g', q⟩ := StartUp.step_same Su (fun _ => V) N I J g
  exact ⟨o', Decode.go_same (fun p => (eq p).symm) g', q⟩
end
section
variable [End] {cf : Config.CompilerConfig} {N : Nat} {img : Nat → Nat} {p : X86.Asm.program} {X : X86.PMem} {u : ULay} {y : PLay} {code : XCode} {top : Nat} {rd wr : Word → Bool} {sb : Values.block} {sym ent : AST.ident → Word} {C : Values.block → ptrofs → Word}
  {cc : Machine.Code} {gate : Word → Option AST.external_function} {m0 : mem} {adr0 : Values.block → Word} {x0 : Full} {K : Word → Prop} {A : Book} {m : Word → BitVec 8}
/-- **The kernel, from the first instruction of compiled code on, for ever**, with the tables in memory -/
theorem full_works (Ck : Checks cf N img p) (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (B : BootedAt X u y code p N top rd wr sb sym ent C cc gate m0 adr0 x0.p) (Rm : Rom u wr K) (F : Reads code K m) (Fi : Fits A u K m) (s0 : Kept A K m x0) : WorksF X img u y x0 := by
  have ag : ∀ x : Full, Mid X img u y N top rd wr sb C cc gate x0.p x.p → Kept A K m x → x.p.prog = none → ∀ r, code x.p.ip = some r → fetch x.p x.p.ip = some r := fun x M s _ r c => F x.p (M.free B.tab) s.same _ r c
  have go : ∀ x : Full, Mid X img u y N top rd wr sb C cc gate x0.p x.p → Kept A K m x → ¬ Go u code x.p none → _ := fun x M s n => Fi.go s (M.free B.tab) (ag x M s) n
  have kp : ∀ (x : Full) b', Mid X img u y N top rd wr sb C cc gate x0.p x.p → Kept A K m x → Go u code x.p (some b') → Kept A K m (x.with b') := fun x b' M s g => ⟨fun a k => (M.keeps Ck hi B Rm g a k).trans (s.same a k), ⟨s.regs.gdt, s.regs.tss, s.regs.pic1, s.regs.pic2⟩⟩
  have key : ∀ {n x}, RunsF u x0 n x → n ≤ 2 ^ 64 → Runs u code x0.p n x.p ∧ Kept A K m x := fun {n x} R => by
    induction R with
    | nil => exact fun _ => ⟨.nil, s0⟩
    | @snoc n y z _ ne g ih =>
      intro big
      obtain ⟨R, s⟩ := ih (by omega)
      have St := R.inv Ck hi B (by omega)
      have M := St.mid (by omega)
      rcases St.all Ck hi B big with E | ⟨nn, _, _⟩
      · exact absurd E ne
      · obtain ⟨o', g', q⟩ := (go y M s nn).1 _ g
        cases o' with
        | none => cases q
        | some b' => cases q; exact ⟨.snoc R g', kp y b' M s g'⟩
  intro n x R big
  obtain ⟨R, s⟩ := key R (Nat.le_of_lt big)
  have M := (R.inv Ck hi B (Nat.le_of_lt big)).mid (Nat.le_of_lt big)
  obtain ⟨w1, _, w3, w4⟩ := Ck.works hi ⟨top, rd, wr, sb, sym, ent, C, cc, gate, m0, adr0, B⟩ n x.p R big
  refine ⟨w1.imp id fun q => ?_, (along_full (R := Kept A K m) (back_along Ck hi B R (Nat.le_of_lt big)) go kp x rfl s).imp fun _ q => q.1, w3, w4⟩
  obtain ⟨no, e⟩ := q
  obtain ⟨s1, s2⟩ := go x M s no
  refine ⟨fun g => ?_, s2 e⟩
  obtain ⟨o', g', q⟩ := s1 _ g
  cases o' with
  | none => exact no g'
  | some _ => cases q
/-- **... and from the last two instructions of the start-up code on** -/
theorem full_called {a a1 : Word} (Ck : Checks cf N img p) (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (Q : WaitsAt X u y code p N top rd wr sb sym ent C cc gate m0 adr0 a a1 x0.p) (Rm : Rom u wr K) (F : Reads code K x0.p.st.mem) (Fi : Fits A u K x0.p.st.mem) (R : Regs A x0) :
    StartUp.Leads (fun x => WorksF X img u y x ∧ x.p.port.wire = x0.p.port.wire) x0 := by
  refine (along_full (R := Regs A) (called_at Q) (fun x U r n => ?_) (fun x b' _ r _ => ⟨r.gdt, r.tss, r.pic1, r.pic2⟩) x0 rfl R).imp fun x ⟨⟨B, w, U⟩, r⟩ => ⟨full_works Ck hi B Rm F Fi ⟨fun a k => U.2 a (Rm.wr a k), r⟩, w⟩
  exact Fi.go ⟨fun a k => U.2 a (Rm.wr a k), r⟩ U.1.free (fun _ r c => F x.p U.1.free (fun a k => U.2 a (Rm.wr a k)) _ r c) n
end

/-! ## Part 3. At a linker's addresses, from the first instruction in long mode on -/
/-- **The file is in memory, and the start-up code comes next**: `A`, `bt`: its addresses and bytes, `t`: the bytes of the kernel's code.
    The first instruction in long mode at its high address is next, the kernel's own page tables are in use and in memory, which contains the start-up code with its data, the kernel's code, and the kernel's structure with zeros and the image.  Nothing is said of the direction flag, other registers, or other memory -/
structure InFile (S : Spots) (A : Book) (bt : List (List Nat)) (t : List (Nat × List Nat)) (img : Nat → Nat) (x : Full) : Prop where
  begins : StartUp.Begins A S.us.at bt x
  text : Holds t x.p.st.mem
  zeros : ∀ c, c < 131463 → OneCpu.wd x.p.st.mem (kvA + 8 * c) = 0
  image : ∀ i, i < 8192 → OneCpu.wd x.p.st.mem (kvA + 8 * (131463 + i)) = img i
/-- **What is checked of the start-up code's addresses**: they fit to those of the kernel; the tables lie among the bytes that nobody writes, from `r.1` to `r.2`; and `ltr` doesn't write to the kernel's code -/
def Joins (S : Spots) (A : Book) (r : Nat × Nat) (t : List (Nat × List Nat)) : Prop :=
  A.top = S.int ∧ A.loc (StartUp.boot A).length = S.ss.1 ∧ (r.1 ≤ A.gdt ∧ A.gdt + 56 ≤ r.2) ∧ (r.1 ≤ A.idt ∧ A.idt + 4096 ≤ r.2) ∧ (r.1 ≤ A.tss ∧ A.tss + 104 ≤ r.2) ∧ (r.1 ≤ A.idle ∧ A.idle + 640 ≤ r.2) ∧ (S.main = A.idt ∧ S.idle = A.idle ∧ S.ps.at 29 = A.wake) ∧ (t.all fun e => decide (e.1 + e.2.length ≤ A.gdt) || decide (A.gdt + 56 ≤ e.1)) = true
instance (S A r t) : Decidable (Joins S A r t) := by unfold Joins; infer_instance
section
variable {cf : Config.CompilerConfig} {N : Nat} {img : Nat → Nat} {p : X86.Asm.program} {S : Spots} {x : Full} {A : Book} {bt : List (List Nat)}
theorem covers_of {A : Book} {r : Nat × Nat} (h1 : r.1 ≤ A.gdt ∧ A.gdt + 56 ≤ r.2) (h2 : r.1 ≤ A.idt ∧ A.idt + 4096 ≤ r.2) (h3 : r.1 ≤ A.tss ∧ A.tss + 104 ≤ r.2) (h4 : r.1 ≤ A.idle ∧ A.idle + 640 ≤ r.2) (h : r.2 < 2 ^ 64) : Covers A (Between r.1 r.2) := fun a q => by
  unfold Between; rw [OneCpu.W_nat (by omega)]; omega
/-- **What the start-up code leaves**, at the linker's addresses: compiled code is ready to be called, nobody writes to the bytes of the code, and the tables for interrupts are among these bytes -/
theorem linked_ready (ok : S.Fine N) (fa : @Fair S.stop p) (Ck : Checks cf N img p) (ld : Loads.loadable p = true) (F : Linked.fits S.T kvA (kvA + kvS) p = true) (G : S.gatesOK (posToNat (kid (L0 ()) 1)) p = true)
    (V : ∀ id v, (id, AST.globdef.Gvar v) ∈ p.prog_defs → v.gvar_init = (kernelV img).gvar_init) (hi : ∀ i, i < 8192 → img i < 2 ^ 64) {cs : List (Nat × Nat)} {r : Nat × Nat} (L : Low S N r) {t : List (Nat × List Nat)} (B : agree cs (S.items ok p) t = true)
    (R : tidy r t = true) (Af : A.Fine) (J : Joins S A r t) (H : InFile S A bt t img x) {y : Full} (D : StartUp.Done A S.us.at x y) :
    ∃ sb sym ent C cc gate m0 a a1, @WaitsAt S.stop (OneCpu.tabs y.p.st.mem) (S.u ok) (S.y ok) (S.code ok p) p N S.hi (Linked.okA S.hi N kvA (kvA + kvS)) (Linked.okA S.hi N kvA (kvA + kvS)) sb sym ent C cc gate m0 (Linked.adr S.T) a a1 y.p ∧
      Rom (S.u ok) (Linked.okA S.hi N kvA (kvA + kvS)) (Between r.1 r.2) ∧ Reads (S.code ok p) (Between r.1 r.2) y.p.st.mem ∧ Fits A (S.u ok) (Between r.1 r.2) y.p.st.mem := by
  letI := S.stop
  have kv := OneCpu.kv_num
  have pt : StartUp.ptab = KV + 16760832 := rfl
  have ka : kvA = KV + 16777184 := rfl
  obtain ⟨j1, j2, j3, j4, j5, j7, ⟨j8, j9, j10⟩, j6⟩ := J
  have o2 := ok.all; have o3 := ok.int
  have f1 := Af.gdt
  have r1 : r.2 ≤ StartUp.ptab := by have := L.2.1; omega
  have r3 : r.2 < 2 ^ 64 := by omega
  have out : ∀ z : Word, z.toNat < StartUp.ptab ∨ StartUp.ptab + 8 ≤ z.toNat → z.toNat ≠ A.gdt + 45 → y.p.st.mem z = x.p.st.mem z := fun z h1 h2 => by rw [D.mem]; exact StartUp.after_out Af h1 h2
  have far : ∀ a, kvA ≤ a → a + 8 < 2 ^ 64 → OneCpu.wd y.p.st.mem a = OneCpu.wd x.p.st.mem a := fun a h h' => OneCpu.rdN_congr 8 a fun j lj => out _ (by rw [OneCpu.W_nat (by omega)]; omega) (by rw [OneCpu.W_nat (by omega)]; omega)
  have T : Holds t y.p.st.mem := fun e m => by
    have q1 := List.all_eq_true.1 (tidy_in R) e m
    have q2 := List.all_eq_true.1 j6 e m
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at q1 q2
    exact StartUp.has_keep (H.text e m) (by omega) fun z h1 h2 => out z (by omega) (by omega)
  have St : Start S img y.p := ⟨D.ip.trans (congrArg W j2), D.prog, D.df, D.cr3, D.tab, fun c h => (far _ (by omega) (by omega)).trans (H.zeros c h), fun i h => (far _ (by omega) (by omega)).trans (H.image i h), D.idt.trans (by rw [← j8] <;> rfl)⟩
  obtain ⟨sb, sym, ent, C, cc, gate, m0, a, a1, Q⟩ := linked_waits_at ok fa Ck ld F G V hi St
  have Fi : Fits A (S.u ok) (Between r.1 r.2) y.p.st.mem := ⟨Af, covers_of j3 j4 j5 j7 r3, D.tabs, j1.symm, j10, by rw [← j8] <;> rfl, by rw [← j9] <;> rfl⟩
  exact ⟨sb, sym, ent, C, cc, gate, m0, a, a1, Q, L.rom ok, reads_of B (tidy_in R) T L.1 (StartUp.up r1), Fi⟩
/-- **A compiled kernel with its start-up code, at the linker's addresses** -/
theorem linked_starts (ok : S.Fine N) (fa : @Fair S.stop p) (Ck : Checks cf N img p) (ld : Loads.loadable p = true) (F : Linked.fits S.T kvA (kvA + kvS) p = true) (G : S.gatesOK (posToNat (kid (L0 ()) 1)) p = true)
    (V : ∀ id v, (id, AST.globdef.Gvar v) ∈ p.prog_defs → v.gvar_init = (kernelV img).gvar_init) (hi : ∀ i, i < 8192 → img i < 2 ^ 64) {cs : List (Nat × Nat)} {r : Nat × Nat} (L : Low S N r) {t : List (Nat × List Nat)} (B : agree cs (S.items ok p) t = true)
    (R : tidy r t = true) (Af : A.Fine) (Ab : StartUp.agree1 A bt = true) (J : Joins S A r t) (H : InFile S A bt t img x) :
    StartUp.Leads (fun x0 => @WorksF S.stop (OneCpu.tabs (StartUp.after A x.p.st.mem)) img (S.u ok) (S.y ok) x0 ∧ x0.p.port.wire = x.p.port.wire) x := by
  letI := S.stop
  have hl : ∀ i, S.us.at i < 2 ^ 64 := fun i => by have := ok.us.at i; have := OneCpu.kv_num; omega
  refine (StartUp.boots Af Ab hl H.begins).bind fun y D => ?_
  obtain ⟨sb, sym, ent, C, cc, gate, m0, a, a1, Q, Rm, Rd, Fi⟩ := linked_ready ok fa Ck ld F G V hi L B R Af J H D
  rw [← D.mem]
  exact (full_called Ck hi Q Rm Rd Fi D.regs).imp fun _ q => ⟨q.1, q.2.trans D.wire⟩
end
end KernelRuns
#print axioms KernelRuns.linked_starts
