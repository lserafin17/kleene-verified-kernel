-- SPDX-License-Identifier: LicenseRef-INRIA-CompCert
/-
  The whole kernel on a processor that remembers translations.

  In `StartRuns.lean` every access uses the page tables as they are in memory at this moment.  A real processor may use what they contained at any moment since CR3 was last written (`TlbBytes.lean`).  Here the kernel runs on such a processor: compiled code, which changes the page tables of programs on its way, `user`, `putc` and `getc`, programs, and the processor itself, when it reads the tables for interrupts.
  Nothing harmful is ever remembered (`Mid.held`): while compiled code runs, CR3 names the kernel's own page tables, which nobody changes; and while CR3 names those of a program, nobody changes any table.  So each step is one of the machine of `StartUp.lean`, and all its theorems hold.

  `Begun`: what is known when compiled code begins; `linked_begun`: the start-up code gets there.
  `tlb_works`, `tlb_called`: for compiled kernels.  `linked_tlb`: at a linker's addresses, from the first instruction at a high address on.  For the running kernel see `KernelTlb.lean`.
  This file depends on code under INRIA's non-commercial license (see ../README.md).
-/
import StartRuns
import TlbBytes
open Evaluate MIR.Cl MIR.Cl.KernelMain MIR.Calls.Paging MIR.Calls.Paging.Process
open CompCert4Lean CompCert4Lean.Common CompCert4Lean.Common.Memory
open CompCert4Lean.Lib.Integers
open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open Machine Lower PlainCalls PlainWorld OutsideNums
open Trap.Entry.UserCode (ULay entry)
open Trap.Entry.Port (PLay Call onWire)
open OneCpu (Proc XCode XOp Go Calm)
open Decode (Has fetch)
open StartUp (Full Book Tabs Regs)
open TlbBytes (TFull TStep TLeads Held Loads Current past now)
set_option maxRecDepth 100000
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace KernelRuns

/-! ## Part 1. Runs of this machine -/
open Classical in
/-- **A run** up to the end, and how often `user` has been entered in it -/
inductive RunsT [End] (u : ULay) (t : TFull) : Nat → TFull → Prop
  | nil : RunsT u t 0 t
  | snoc {n y z} : RunsT u t n y → ¬ Ended y.x.p → TStep y (some z) → RunsT u t (n + if y.x.p.prog = none ∧ y.x.p.ip = W (u.int.loc entry) then 1 else 0) z
/-- **What is proved of this machine**: what `WorksF` in `StartRuns.lean` says of the other one, word for word; and whatever the processor remembers is current -/
def WorksT [End] (X : X86.PMem) (img : Nat → Nat) (u : ULay) (y : PLay) (t0 : TFull) : Prop := ∀ n t, RunsT u t0 n t → n < 2 ^ 64 →
  (Ended t.x.p ∨ ¬ TStep t none ∧ ∃ t', TStep t (some t')) ∧ TLeads (fun t' => t'.x.p.prog.isSome ∨ Ended t'.x.p ∨ Waits y t'.x.p) t ∧
  (∀ f, t.x.p.prog = some f → ∃ m1 m w, Trap.Boots 0 X (Trap.image 0 img) pc m1 ∧ Trap.Talk 0 m1 m w ∧ Trap.Reached 0 X (Trap.image 0 img) m ∧ Visible X u t.x.p m ∧ t.x.p.port.wire = t0.x.p.port.wire ++ (w.map Prod.snd).filterMap onWire) ∧
  (Ended t.x.p → (t.x.p.st.g 0).setWidth 32 = 0 ∧ ∃ m1 m w, Trap.Boots 0 X (Trap.image 0 img) pc m1 ∧ Trap.Talk 0 m1 m w ∧ (∀ q, ¬ live 0 m.h q) ∧ nfree 0 m.h = 256 ∧ t.x.p.port.wire = t0.x.p.port.wire ++ (w.map Prod.snd).filterMap onWire) ∧
  Current t
/-- a way of the machine whose code is a list is a way of this one, as long as every step of this one is one of the other -/
theorem along_tlb {u : ULay} {code : XCode} {I Q : Proc → Prop} {R : TFull → Prop} {b : Proc} (h : Along I u code Q b)
    (st : ∀ t : TFull, I t.x.p → R t → ¬ Go u code t.x.p none → (∀ o, TStep t o → ∃ o', Go u code t.x.p o' ∧ o = o'.map fun b => t.to (t.x.with b)) ∧ ((∃ b', Go u code t.x.p (some b')) → ∃ y, TStep t (some y)))
    (kp : ∀ (t : TFull) b', I t.x.p → R t → Go u code t.x.p (some b') → I b' ∨ Q b' → R (t.to (t.x.with b'))) : ∀ t : TFull, t.x.p = b → R t → TLeads (fun t' => Q t'.x.p ∧ R t') t := by
  induction h with
  | here q => intro t e r; subst e; exact .here ⟨q, r⟩
  | step j n e a ih =>
    intro t e' r; subst e'
    obtain ⟨s1, s2⟩ := st t j r n
    refine .step (fun g => ?_) (s2 e) fun y g => ?_
    · obtain ⟨o', g', q⟩ := s1 _ g
      cases o' with
      | none => exact n g'
      | some _ => cases q
    · obtain ⟨o', g', q⟩ := s1 _ g
      cases o' with
      | none => cases q
      | some b' =>
        cases q
        have w : I b' ∨ Q b' := by
          cases a b' g' with
          | here q => exact .inr q
          | step i => exact .inl i
        exact ih b' g' _ rfl (kp t b' j r g' w)

/-! ## Part 2. Nothing harmful is remembered -/
section
variable {A : Book} {u : ULay} {K : Word → Prop} {m : Word → BitVec 8}
/-- **One step**: `Fits.go`, for a processor that remembers -/
theorem Fits.tlb (Fi : Fits A u K m) {code : XCode} {t : TFull} (H : Kept A K m t.x) (V : OneCpu.Free t.x.p) (ag : t.x.p.prog = none → ∀ r, code t.x.p.ip = some r → fetch t.x.p t.x.p.ip = some r) (Hd : Held t.x.p t.old) (U : t.x.p.prog.isSome → t.x.p.cr3.toNat ≠ Trap.Entry.kcr3)
    (n : ¬ Go u code t.x.p none) : (∀ o, TStep t o → ∃ o', Go u code t.x.p o' ∧ o = o'.map fun b => t.to (t.x.with b)) ∧ ((∃ b', Go u code t.x.p (some b')) → ∃ y, TStep t (some y)) := by
  obtain ⟨a, b⟩ := Fi.go H V ag n
  refine ⟨fun o g => ?_, fun e => (b e).elim fun y g => ⟨_, .step g⟩⟩
  obtain ⟨o1, g1, q1⟩ := TlbBytes.tstep_is Hd U g
  obtain ⟨o2, g2, q2⟩ := a _ g1
  exact ⟨o2, g2, by rw [q1, q2]; cases o2 <;> rfl⟩
end
section
variable [End] {cf : Config.CompilerConfig} {N : Nat} {img : Nat → Nat} {p : X86.Asm.program} {X : X86.PMem} {u : ULay} {y : PLay} {code : XCode} {top : Nat} {rd wr : Word → Bool} {sb : Values.block} {sym ent : AST.ident → Word} {C : Values.block → ptrofs → Word}
  {cc : Machine.Code} {gate : Word → Option AST.external_function} {m0 : mem} {adr0 : Values.block → Word} {b0 b : Proc} {K : Word → Prop} {A : Book} {m : Word → BitVec 8}
/-- **No step of the kernel or of a program leaves anything harmful to be remembered**, whoever makes it.  `L`: the instruction writes CR3 -/
theorem Mid.held (Ck : Checks cf N img p) (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (A : BootedAt X u y code p N top rd wr sb sym ent C cc gate m0 adr0 b0) (M : Mid X img u y N top rd wr sb C cc gate b0 b) {O : Trap.Entry.Tlb.Past} {L : Prop} (H : Held b O)
    (hL : ¬ L → b.prog = none → ∀ r k, code b.ip ≠ some (.cr3 r, k)) {b'} (g : Go u code b (some b')) : Held b' (past L O (now b')) := by
  have calm : Calm b' → Held b' (past L O (now b')) := fun C => TlbBytes.calm_held C.cr3 C.tab fun M h => (H.kern M h).1
  have inside : ∀ {m1 l o s0 mem1 c}, OneCpu.Inside u 0 X (Trap.image 0 img) pc m1 l o s0 mem1 b c → Held b' (past L O (now b')) := fun I => by
    obtain ⟨w, g⟩ := g
    rename_i d
    exact TlbBytes.inside_held (b := { b with port := d }) A.user_ (I.port d) ⟨H.kern, H.user⟩ hL g
  have io : ∀ {s0 w} {k : Call} {mem1 c}, Trap.Entry.Port.Roomy u (s0.g 7) → s0.cr3 = Trap.Entry.kcr3 → s0.X = X → OneCpu.Doing y u 0 s0 w k mem1 b c → Held b' (past L O (now b')) := fun {s0 w k mem1 c} on_ cr eX D => by
    obtain ⟨_, _, ⟨_, _, D'⟩ | ⟨_, _, D'⟩⟩ := D.go A.io (eX ▸ A.tab) cr on_ g
    · exact calm (D'.calm (eX ▸ A.tab) cr)
    · exact calm (D'.calm (eX ▸ A.tab) cr)
  cases M with
  | user K' big I => exact inside I
  | io K' big on_ D => exact io on_ K'.calm.cr3 rfl D
  | kern K' big =>
    rcases K'.next Ck hi A big with (z | h | h | h | h) | h
    · exact absurd g (ended_stops A.stop ⟨K'.calm.prog, z⟩)
    · obtain ⟨_, I, _⟩ := K'.enter Ck hi A big h
      exact inside I
    · obtain ⟨D, on_⟩ := K'.enter_io Ck hi A big (k := .put 0) (.inl ⟨h, rfl⟩)
      exact io on_ K'.calm.cr3 rfl D
    · obtain ⟨D, on_⟩ := K'.enter_io Ck hi A big (k := .get) (.inr (.inl ⟨h, rfl⟩))
      exact io on_ K'.calm.cr3 rfl D
    · obtain ⟨D, on_⟩ := K'.enter_io Ck hi A big (k := .rest) (.inr (.inr ⟨h, rfl⟩))
      exact io on_ K'.calm.cr3 rfl D
    · exact calm ((K'.ran A h).2.2 b' g).1.calm
omit [End] in
/-- while a program runs, CR3 names its own page tables -/
theorem Mid.runs (M : Mid X img u y N top rd wr sb C cc gate b0 b) (h : b.prog.isSome) : b.cr3.toNat ≠ Trap.Entry.kcr3 := by
  cases M with
  | user _ _ I => exact TlbBytes.Inside.runs I h
  | kern K' _ => rw [K'.calm.prog] at h; cases h
  | io _ _ _ D => rw [D.prog] at h; cases h

omit [End] in
/-- ... and the usual interrupt table is loaded -/
theorem Mid.usual (M : Mid X img u y N top rd wr sb C cc gate b0 b) (h : b.prog.isSome) : b.idtr = u.mainT := by
  cases M with
  | user _ _ I => exact I.idt
  | kern K' _ => rw [K'.calm.prog] at h; cases h
  | io _ _ _ D => rw [D.prog] at h; cases h

/-! ## Part 3. Main theorems -/
/-- **The kernel begins**, at the first instruction of compiled code, on a processor that remembers: what `BootedAt` says; the code is in memory, where nobody writes (`K`), and so are the tables for interrupts (`Fits`, `Kept`); and nothing harmful is remembered -/
inductive Begun (cf : Config.CompilerConfig) (N : Nat) (img : Nat → Nat) (p : X86.Asm.program) (X : X86.PMem) (u : ULay) (y : PLay) (t0 : TFull) : Prop
  | mk {code : XCode} {top rd wr sb sym ent C cc gate m0 adr0} {K : Word → Prop} {A : Book} {m : Word → BitVec 8} : Checks cf N img p → (∀ i, i < 8192 → img i < 2 ^ 64) → BootedAt X u y code p N top rd wr sb sym ent C cc gate m0 adr0 t0.x.p →
      Rom u wr K → Reads code K m → Fits A u K m → Kept A K m t0.x → Held t0.x.p t0.old → t0.old (now t0.x.p) → Begun cf N img p X u y t0
section
variable {t0 : TFull}
/-- **A step of this machine is one of the machine whose code is a list**, in every state that a run gets to -/
theorem tlb_go (Ck : Checks cf N img p) (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (B : BootedAt X u y code p N top rd wr sb sym ent C cc gate m0 adr0 t0.x.p) (Rm : Rom u wr K) (F : Reads code K m) (Fi : Fits A u K m)
    {n : Nat} {t : TFull} (R : Runs u code t0.x.p n t.x.p) (big : n ≤ 2 ^ 64) (s : Kept A K m t.x ∧ Held t.x.p t.old ∧ t.old (now t.x.p)) (nn : ¬ Go u code t.x.p none) :
    ((∀ o, TStep t o → ∃ o', Go u code t.x.p o' ∧ o = o'.map fun b => t.to (t.x.with b)) ∧ ((∃ b', Go u code t.x.p (some b')) → ∃ y, TStep t (some y))) ∧
    ∀ z, TStep t (some z) → Go u code t.x.p (some z.x.p) ∧ Kept A K m z.x ∧ Held z.x.p z.old ∧ z.old (now z.x.p) := by
  have M := (R.inv Ck hi B big).mid big
  have ag : t.x.p.prog = none → ∀ r, code t.x.p.ip = some r → fetch t.x.p t.x.p.ip = some r := fun _ r c => F t.x.p (M.free B.tab) s.1.same _ r c
  have k := Fi.tlb s.1 (M.free B.tab) ag s.2.1 M.runs nn
  refine ⟨k, fun z g => ?_⟩
  obtain ⟨o', g', q⟩ := k.1 _ g
  cases o' with
  | none => cases q
  | some b' =>
    cases q
    exact ⟨g', ⟨fun a k => (M.keeps Ck hi B Rm g' a k).trans (s.1.same a k), ⟨s.1.regs.gdt, s.1.regs.tss, s.1.regs.pic1, s.1.regs.pic2⟩⟩, M.held Ck hi B s.2.1 (fun nl q r k c => nl ⟨q, r, k, ag q _ c⟩) g', .inl rfl⟩
/-- so a run is a run of that machine -/
theorem tlb_runs (Ck : Checks cf N img p) (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (B : BootedAt X u y code p N top rd wr sb sym ent C cc gate m0 adr0 t0.x.p) (Rm : Rom u wr K) (F : Reads code K m) (Fi : Fits A u K m) (s0 : Kept A K m t0.x)
    (H0 : Held t0.x.p t0.old) (n0 : t0.old (now t0.x.p)) {n : Nat} {t : TFull} (R : RunsT u t0 n t) : n ≤ 2 ^ 64 → Runs u code t0.x.p n t.x.p ∧ Kept A K m t.x ∧ Held t.x.p t.old ∧ t.old (now t.x.p) := by
  induction R with
  | nil => exact fun _ => ⟨.nil, s0, H0, n0⟩
  | @snoc n y z _ ne g ih =>
    intro big
    obtain ⟨R, s⟩ := ih (by omega)
    rcases (R.inv Ck hi B (by omega)).all Ck hi B big with E | ⟨nn, _, _⟩
    · exact absurd E ne
    · obtain ⟨g', s'⟩ := (tlb_go Ck hi B Rm F Fi R (by omega) s nn).2 z g
      exact ⟨.snoc R g', s'⟩
end
/-- **The kernel, from the first instruction of compiled code on, for ever, on a processor that remembers translations** -/
theorem tlb_works {t0 : TFull} (Ck : Checks cf N img p) (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (B : BootedAt X u y code p N top rd wr sb sym ent C cc gate m0 adr0 t0.x.p) (Rm : Rom u wr K) (F : Reads code K m) (Fi : Fits A u K m) (s0 : Kept A K m t0.x)
    (H0 : Held t0.x.p t0.old) (n0 : t0.old (now t0.x.p)) : WorksT X img u y t0 := by
  have ag : ∀ t : TFull, Mid X img u y N top rd wr sb C cc gate t0.x.p t.x.p → Kept A K m t.x → t.x.p.prog = none → ∀ r, code t.x.p.ip = some r → fetch t.x.p t.x.p.ip = some r := fun t M s _ r c => F t.x.p (M.free B.tab) s.same _ r c
  have go : ∀ t : TFull, Mid X img u y N top rd wr sb C cc gate t0.x.p t.x.p → Kept A K m t.x ∧ Held t.x.p t.old ∧ t.old (now t.x.p) → ¬ Go u code t.x.p none → _ := fun t M s n => Fi.tlb s.1 (M.free B.tab) (ag t M s.1) s.2.1 M.runs n
  have kp : ∀ (t : TFull) b', Mid X img u y N top rd wr sb C cc gate t0.x.p t.x.p → Kept A K m t.x ∧ Held t.x.p t.old ∧ t.old (now t.x.p) → Go u code t.x.p (some b') → Kept A K m (t.x.with b') ∧ Held b' (past (Loads t.x.p) t.old (now b')) ∧ past (Loads t.x.p) t.old (now b') (now b') :=
    fun t b' M s g => ⟨⟨fun a k => (M.keeps Ck hi B Rm g a k).trans (s.1.same a k), ⟨s.1.regs.gdt, s.1.regs.tss, s.1.regs.pic1, s.1.regs.pic2⟩⟩, M.held Ck hi B s.2.1 (fun nl q r k c => nl ⟨q, r, k, ag t M s.1 q _ c⟩) g, .inl rfl⟩
  intro n t R big
  obtain ⟨R, s⟩ := tlb_runs Ck hi B Rm F Fi s0 H0 n0 R (Nat.le_of_lt big)
  have M := (R.inv Ck hi B (Nat.le_of_lt big)).mid (Nat.le_of_lt big)
  obtain ⟨w1, _, w3, w4⟩ := Ck.works hi ⟨top, rd, wr, sb, sym, ent, C, cc, gate, m0, adr0, B⟩ n t.x.p R big
  refine ⟨w1.imp id fun q => ?_, (along_tlb (R := fun t => Kept A K m t.x ∧ Held t.x.p t.old ∧ t.old (now t.x.p)) (back_along Ck hi B R (Nat.le_of_lt big)) go (fun t b' M s g _ => kp t b' M s g) t rfl s).imp fun _ q => q.1, w3, w4, s.2.1.current M.runs s.2.2⟩
  obtain ⟨no, e⟩ := q
  obtain ⟨s1, s2⟩ := go t M s no
  refine ⟨fun g => ?_, s2 e⟩
  obtain ⟨o', g', q⟩ := s1 _ g
  cases o' with
  | none => exact no g'
  | some _ => cases q
theorem Begun.works {t0 : TFull} (h : Begun cf N img p X u y t0) : WorksT X img u y t0 := by
  obtain ⟨Ck, hi, B, Rm, F, Fi, s, H, n⟩ := h; exact tlb_works Ck hi B Rm F Fi s H n
/-- the last two instructions of the start-up code get there -/
theorem called_begun {t0 : TFull} {a a1 : Word} (Ck : Checks cf N img p) (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (Q : WaitsAt X u y code p N top rd wr sb sym ent C cc gate m0 adr0 a a1 t0.x.p) (Rm : Rom u wr K) (F : Reads code K t0.x.p.st.mem) (Fi : Fits A u K t0.x.p.st.mem) (R : Regs A t0.x)
    (H0 : Held t0.x.p t0.old) (n0 : t0.old (now t0.x.p)) : TLeads (fun t => Begun cf N img p X u y t ∧ t.x.p.port.wire = t0.x.p.port.wire) t0 := by
  refine (along_tlb (R := fun t => Regs A t.x ∧ Held t.x.p t.old ∧ t.old (now t.x.p)) (called_at Q) (fun t U r n => ?_) (fun t b' U r _ w => ?_) t0 rfl ⟨R, H0, n0⟩).imp fun t ⟨⟨B, w, U⟩, r⟩ => ⟨.mk Ck hi B Rm F Fi ⟨fun a k => U.2 a (Rm.wr a k), r.1⟩ r.2.1 r.2.2, w⟩
  · exact Fi.tlb ⟨fun a k => U.2 a (Rm.wr a k), r.1⟩ U.1.free (fun _ r c => F t.x.p U.1.free (fun a k => U.2 a (Rm.wr a k)) _ r c) r.2.1 (fun h => by rw [U.1.prog] at h; cases h) n
  · have C' : Calm b' := w.elim (fun U => U.1) fun q => q.2.2.1
    exact ⟨⟨r.1.gdt, r.1.tss, r.1.pic1, r.1.pic2⟩, TlbBytes.calm_held C'.cr3 C'.tab fun M h => (r.2.1.kern M h).1, .inl rfl⟩
/-- **... and from the last two instructions of the start-up code on** -/
theorem tlb_called {t0 : TFull} {a a1 : Word} (Ck : Checks cf N img p) (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (Q : WaitsAt X u y code p N top rd wr sb sym ent C cc gate m0 adr0 a a1 t0.x.p) (Rm : Rom u wr K) (F : Reads code K t0.x.p.st.mem) (Fi : Fits A u K t0.x.p.st.mem) (R : Regs A t0.x)
    (H0 : Held t0.x.p t0.old) (n0 : t0.old (now t0.x.p)) : TLeads (fun t => WorksT X img u y t ∧ t.x.p.port.wire = t0.x.p.port.wire) t0 := (called_begun Ck hi Q Rm F Fi R H0 n0).imp fun _ q => ⟨q.1.works, q.2⟩
end
section
variable {cf : Config.CompilerConfig} {N : Nat} {img : Nat → Nat} {p : X86.Asm.program} {S : Spots} {x : Full} {A : Book} {bt : List (List Nat)}
/-- the start-up code gets to the first instruction of compiled code -/
theorem linked_begun (ok : S.Fine N) (fa : @Fair S.stop p) (Ck : Checks cf N img p) (ld : Loads.loadable p = true) (F : Linked.fits S.T kvA (kvA + kvS) p = true) (G : S.gatesOK (posToNat (kid (L0 ()) 1)) p = true)
    (V : ∀ id v, (id, AST.globdef.Gvar v) ∈ p.prog_defs → v.gvar_init = (kernelV img).gvar_init) (hi : ∀ i, i < 8192 → img i < 2 ^ 64) {cs : List (Nat × Nat)} {r : Nat × Nat} (L : Low S N r) {t : List (Nat × List Nat)} (B : agree cs (S.items ok p) t = true)
    (R : tidy r t = true) (Af : A.Fine) (Ab : StartUp.agree1 A bt = true) (J : Joins S A r t) (H : InFile S A bt t img x) {O : Trap.Entry.Tlb.Past} (nO : O (now x.p)) (tO : ∀ M, O M → KTab M) :
    TLeads (fun t0 => @Begun S.stop cf N img p (OneCpu.tabs (StartUp.after A x.p.st.mem)) (S.u ok) (S.y ok) t0 ∧ t0.x.p.port.wire = x.p.port.wire) ⟨x, O⟩ := by
  letI := S.stop
  have hl : ∀ i, S.us.at i < 2 ^ 64 := fun i => by have := ok.us.at i; have := OneCpu.kv_num; omega
  have H0 : Held x.p O := ⟨fun M h => ⟨tO M h, by rw [TlbBytes.root_own H.begins.cr3]; exact (tO M h).top⟩, .inl H.begins.cr3⟩
  refine (TlbBytes.along_leads (StartUp.boots_along Af Ab hl H.begins) (fun y D => ⟨D.prog, D.cr3, D.tab⟩) H0 nO).bind fun t ⟨D, H1, n1⟩ => ?_
  obtain ⟨sb, sym, ent, C, cc, gate, m0, a, a1, Q, Rm, Rd, Fi⟩ := linked_ready ok fa Ck ld F G V hi L B R Af J H D
  rw [← D.mem]
  exact (called_begun Ck hi Q Rm Rd Fi D.regs H1 n1).imp fun _ q => ⟨q.1, q.2.trans D.wire⟩
/-- **A compiled kernel with its start-up code, at the linker's addresses, on a processor that remembers translations.**  `O`: what memory was at the moments since CR3 was last written, this one among them.  Of these moments only one thing is asked: the kernel's own page tables were there -/
theorem linked_tlb (ok : S.Fine N) (fa : @Fair S.stop p) (Ck : Checks cf N img p) (ld : Loads.loadable p = true) (F : Linked.fits S.T kvA (kvA + kvS) p = true) (G : S.gatesOK (posToNat (kid (L0 ()) 1)) p = true)
    (V : ∀ id v, (id, AST.globdef.Gvar v) ∈ p.prog_defs → v.gvar_init = (kernelV img).gvar_init) (hi : ∀ i, i < 8192 → img i < 2 ^ 64) {cs : List (Nat × Nat)} {r : Nat × Nat} (L : Low S N r) {t : List (Nat × List Nat)} (B : agree cs (S.items ok p) t = true)
    (R : tidy r t = true) (Af : A.Fine) (Ab : StartUp.agree1 A bt = true) (J : Joins S A r t) (H : InFile S A bt t img x) {O : Trap.Entry.Tlb.Past} (nO : O (now x.p)) (tO : ∀ M, O M → KTab M) :
    TLeads (fun t0 => @WorksT S.stop (OneCpu.tabs (StartUp.after A x.p.st.mem)) img (S.u ok) (S.y ok) t0 ∧ t0.x.p.port.wire = x.p.port.wire) ⟨x, O⟩ :=
  (linked_begun ok fa Ck ld F G V hi L B R Af Ab J H nO tO).imp fun _ q => ⟨@Begun.works S.stop _ _ _ _ _ _ _ _ q.1, q.2⟩
end
end KernelRuns
#print axioms KernelRuns.tlb_works
#print axioms KernelRuns.linked_tlb
