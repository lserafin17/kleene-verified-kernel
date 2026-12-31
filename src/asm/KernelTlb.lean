-- SPDX-License-Identifier: LicenseRef-INRIA-CompCert
/-
  The running kernel in the finished file, from its first instruction on, on a processor that remembers translations.

  `kernel_remembers`: what `kernel_loaded` in KernelStarts.lean says, for a processor that at each access may use, at each level of the walk through the page tables, whatever the entry has contained at any moment since CR3 was last written.
  `tlb_starts`: the same from `start64` on, whatever the processor remembers then, if the kernel's own page tables were there at all these moments.  `Opt...`: the same with CompCert's optimizations.
  `kernel_confined`: besides, the processor lets the kernel reach nothing but its own gigabyte, whatever address it tries (SMEP and SMAP, and page tables without anything else).
  `WorksT.guarded`: at every moment the page tables let the kernel execute only its code, and write only to what isn't code, so that no step of the kernel can change its code.
  `WorksT.finds`: a program finds in its memory what `Trap.lean` says, wherever the processor has the translation from.

  What stays outside: see KernelStarts.lean; and that writing CR3 makes the processor forget all translations, if CR4 has neither PGE nor PCIDE (`long` says so).
  This file depends on code under INRIA's non-commercial license (see ../README.md).
-/
import KernelStarts
import TlbRuns
open Evaluate MIR.Cl MIR.Cl.KernelMain MIR.Calls.Paging MIR.Calls.Paging.Process
open CompCert4Lean CompCert4Lean.Common
open Machine PlainCalls
open OneCpu (Proc)
open StartUp (Full Book)
open TlbBytes (TFull TLeads now)
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option autoImplicit false
set_option linter.deprecated false
namespace KernelRuns
section
variable {img : Nat → Nat} {x : Full} {O : Trap.Entry.Tlb.Past}
/-- **The kernel in the finished file, from `start64` on, for ever, on a processor that remembers translations.**  `O`: what memory was at the moments since CR3 was last written, as far as page walks see it.  All that is asked of them: this moment is one of them, and the kernel's own page tables were always there -/
theorem tlb_starts (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (H : InFile spots book bootBytes text img x) (nO : O (now x.p)) (tO : ∀ M, O M → KTab M) :
    TLeads (fun t0 => @WorksT spots.stop (OneCpu.tabs (StartUp.after book x.p.st.mem)) img (spots.u spots_fine) (spots.y spots_fine) t0 ∧ t0.x.p.port.wire = x.p.port.wire) ⟨x, O⟩ :=
  linked_tlb (cs := consts) spots_fine (@kernel_fair spots.stop img) (kernel_checks img) (okR_ok (loadableR img) (asm_is img)) (okR_ok (fitsR img) (asm_is img)) (by rw [heart_is]; exact okR_ok (gatesR img) (asm_is img)) (kernel_vars img) hi rom_low (text_is img) text_tidy book_fine boot_is joins H nO tO
/-- ... and compiled with CompCert's optimizations -/
theorem Opt.tlb_starts (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (H : InFile Opt.spots Opt.book Opt.bootBytes Opt.text img x) (nO : O (now x.p)) (tO : ∀ M, O M → KTab M) :
    TLeads (fun t0 => @WorksT Opt.spots.stop (OneCpu.tabs (StartUp.after Opt.book x.p.st.mem)) img (Opt.spots.u Opt.spots_fine) (Opt.spots.y Opt.spots_fine) t0 ∧ t0.x.p.port.wire = x.p.port.wire) ⟨x, O⟩ :=
  linked_tlb (cs := Opt.consts) Opt.spots_fine (@Opt.kernel_fair Opt.spots.stop img) (Opt.kernel_checks img) (okR_ok (Opt.loadableR img) (Opt.asm_is img)) (okR_ok (Opt.fitsR img) (Opt.asm_is img)) (by rw [heart_is]; exact okR_ok (Opt.gatesR img) (Opt.asm_is img)) (Opt.kernel_vars img) hi Opt.rom_low (Opt.text_is img) Opt.text_tidy Opt.book_fine Opt.boot_is Opt.joins H nO tO
/-- from `start64` on, all the time the kernel is confined to its own memory (`Confined`) -/
theorem confined_starts (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (H : InFile spots book bootBytes text img x) (nO : O (now x.p)) (tO : ∀ M, O M → KTab M) :
    TLeads (fun t0 => (@WorksT spots.stop (OneCpu.tabs (StartUp.after book x.p.st.mem)) img (spots.u spots_fine) (spots.y spots_fine) t0 ∧ t0.x.p.port.wire = x.p.port.wire) ∧ ∀ n t, @RunsT spots.stop (spots.u spots_fine) t0 n t → n < 2 ^ 64 → Confined (spots.u spots_fine) t) ⟨x, O⟩ :=
  linked_confined (cs := consts) spots_fine (@kernel_fair spots.stop img) (kernel_checks img) (okR_ok (loadableR img) (asm_is img)) (okR_ok (fitsR img) (asm_is img)) (by rw [heart_is]; exact okR_ok (gatesR img) (asm_is img)) (kernel_vars img) hi rom_low (text_is img) text_tidy book_fine boot_is joins H nO tO
theorem Opt.confined_starts (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (H : InFile Opt.spots Opt.book Opt.bootBytes Opt.text img x) (nO : O (now x.p)) (tO : ∀ M, O M → KTab M) :
    TLeads (fun t0 => (@WorksT Opt.spots.stop (OneCpu.tabs (StartUp.after Opt.book x.p.st.mem)) img (Opt.spots.u Opt.spots_fine) (Opt.spots.y Opt.spots_fine) t0 ∧ t0.x.p.port.wire = x.p.port.wire) ∧ ∀ n t, @RunsT Opt.spots.stop (Opt.spots.u Opt.spots_fine) t0 n t → n < 2 ^ 64 → Confined (Opt.spots.u Opt.spots_fine) t) ⟨x, O⟩ :=
  linked_confined (cs := Opt.consts) Opt.spots_fine (@Opt.kernel_fair Opt.spots.stop img) (Opt.kernel_checks img) (okR_ok (Opt.loadableR img) (Opt.asm_is img)) (okR_ok (Opt.fitsR img) (Opt.asm_is img)) (by rw [heart_is]; exact okR_ok (Opt.gatesR img) (Opt.asm_is img)) (Opt.kernel_vars img) hi Opt.rom_low (Opt.text_is img) Opt.text_tidy Opt.book_fine Opt.boot_is Opt.joins H nO tO
end
/-- the memory at all moments of the first `n` steps after `s`, as far as page walks see it -/
def since (s : Early.State) (n : Nat) : Trap.Entry.Tlb.Past := fun M => ∃ k z, k ≤ n ∧ Early.run k s = some z ∧ M = now z.x.p
section
variable {img : Nat → Nat} {s : Early.State}
theorem since_tab {n : Nat} (T : KTab (now s.x.p)) : ∀ M, since s n M → KTab M := fun _ ⟨_, _, _, r, e⟩ => by
  rw [e]; show KTab (OneCpu.tabs _); rw [Early.run_mem r]; exact T
/-- **The kernel in the finished file, from its first instruction on, for ever, on a processor that remembers translations.**  The first fifteen instructions can be executed, and lead to a state with paging as the model of the page tables assumes (`long`), and with a CR4 that makes the processor forget at each write to CR3;
    from there, whatever the processor remembers from the time since the loader started the kernel, it gets, on every path, to a state from which all holds that `WorksT` says: nothing ever fails, whatever old entries of the page tables it uses; whenever a program runs, memory and registers show a state of the running system;
    a program always runs again, or the end comes, or the kernel waits for the port (`Waits`); at the end no process is left; and at every moment whatever the processor remembers is current -/
theorem kernel_remembers (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (H : AtEntry spots front book frontBytes bootBytes text img s) : ∃ s', Early.run 15 s = some s' ∧ s'.long ∧
    TLeads (fun t0 => @WorksT spots.stop (OneCpu.tabs (StartUp.after book s.x.p.st.mem)) img (spots.u spots_fine) (spots.y spots_fine) t0 ∧ t0.x.p.port.wire = s.x.p.port.wire) ⟨s'.x, since s 15⟩ := by
  obtain ⟨s', r, l, _, I, p, m⟩ := H.front_ front_fine book_fine front_is
  refine ⟨s', r, l, ?_⟩
  rw [← p, ← m]; exact tlb_starts hi I ⟨15, s', Nat.le_refl _, r, rfl⟩ (since_tab H.tab)
/-- ... and compiled with CompCert's optimizations -/
theorem Opt.kernel_remembers (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (H : AtEntry Opt.spots Opt.front Opt.book Opt.frontBytes Opt.bootBytes Opt.text img s) : ∃ s', Early.run 15 s = some s' ∧ s'.long ∧
    TLeads (fun t0 => @WorksT Opt.spots.stop (OneCpu.tabs (StartUp.after Opt.book s.x.p.st.mem)) img (Opt.spots.u Opt.spots_fine) (Opt.spots.y Opt.spots_fine) t0 ∧ t0.x.p.port.wire = s.x.p.port.wire) ⟨s'.x, since s 15⟩ := by
  obtain ⟨s', r, l, _, I, p, m⟩ := H.front_ Opt.front_fine Opt.book_fine Opt.front_is
  refine ⟨s', r, l, ?_⟩
  rw [← p, ← m]; exact Opt.tlb_starts hi I ⟨15, s', Nat.le_refl _, r, rfl⟩ (since_tab H.tab)
/-- **The kernel in the finished file is confined to its own memory, for ever**, by the processor and not only by its proof.  From the first instruction that the loader starts, on every path, it gets to a state from which all holds that `kernel_remembers` says, and `Confined`:
    whatever the next instruction is, at whatever address, and whatever old entries of the page tables the processor uses, the kernel can execute nothing but its own code, which it can't write; and while the flags DF and AC are 0, which they are but for the first 37 instructions after an interrupt, it can read and write nothing outside of its own gigabyte, in particular not at the addresses of a program.
    `long` says that SMEP and SMAP are switched on; for that the processor must have them -/
theorem kernel_confined (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (H : AtEntry spots front book frontBytes bootBytes text img s) : ∃ s', Early.run 15 s = some s' ∧ s'.long ∧
    TLeads (fun t0 => (@WorksT spots.stop (OneCpu.tabs (StartUp.after book s.x.p.st.mem)) img (spots.u spots_fine) (spots.y spots_fine) t0 ∧ t0.x.p.port.wire = s.x.p.port.wire) ∧ ∀ n t, @RunsT spots.stop (spots.u spots_fine) t0 n t → n < 2 ^ 64 → Confined (spots.u spots_fine) t) ⟨s'.x, since s 15⟩ := by
  obtain ⟨s', r, l, _, I, p, m⟩ := H.front_ front_fine book_fine front_is
  refine ⟨s', r, l, ?_⟩
  rw [← p, ← m]; exact confined_starts hi I ⟨15, s', Nat.le_refl _, r, rfl⟩ (since_tab H.tab)
/-- ... and compiled with CompCert's optimizations -/
theorem Opt.kernel_confined (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (H : AtEntry Opt.spots Opt.front Opt.book Opt.frontBytes Opt.bootBytes Opt.text img s) : ∃ s', Early.run 15 s = some s' ∧ s'.long ∧
    TLeads (fun t0 => (@WorksT Opt.spots.stop (OneCpu.tabs (StartUp.after Opt.book s.x.p.st.mem)) img (Opt.spots.u Opt.spots_fine) (Opt.spots.y Opt.spots_fine) t0 ∧ t0.x.p.port.wire = s.x.p.port.wire) ∧ ∀ n t, @RunsT Opt.spots.stop (Opt.spots.u Opt.spots_fine) t0 n t → n < 2 ^ 64 → Confined (Opt.spots.u Opt.spots_fine) t) ⟨s'.x, since s 15⟩ := by
  obtain ⟨s', r, l, _, I, p, m⟩ := H.front_ Opt.front_fine Opt.book_fine Opt.front_is
  refine ⟨s', r, l, ?_⟩
  rw [← p, ← m]; exact Opt.confined_starts hi I ⟨15, s', Nat.le_refl _, r, rfl⟩ (since_tab H.tab)
end
/-- **What a program finds in its memory** is what `Trap.lean` says (`Trap.sees`), whatever entries from the past the processor uses.  So the theorems there about isolation, given pages, pages given back, and the image hold for such a processor -/
theorem WorksT.finds [End] {X : X86.PMem} {img : Nat → Nat} {u : Trap.Entry.UserCode.ULay} {y : Trap.Entry.Port.PLay} {t0 t : TFull} {n : Nat} (Wo : WorksT X img u y t0) (R : RunsT u t0 n t) (big : n < 2 ^ 64) {f : Machine.Word} (h : t.x.p.prog = some f) :
    ∃ m, Trap.Reached 0 X (Trap.image 0 img) m ∧ Visible X u t.x.p m ∧ ∀ q, Trap.Running 0 m q → ∀ M, Trap.Entry.Tlb.Uses t.old M → ∀ va acc, Trap.Entry.Tlb.finds M (now t.x.p) (TlbBytes.root t.x.p) va acc = Trap.sees 0 m q va acc := by
  obtain ⟨_, _, w, _, c⟩ := Wo n t R big
  obtain ⟨_, m, _, _, _, r, V, _⟩ := w f h
  refine ⟨m, r, V, fun q ru M U va acc => ?_⟩
  rw [← V.sees ru va acc]
  unfold Trap.Entry.Tlb.finds
  rw [c.user (by rw [h]; rfl) M U va acc]; rfl
/-- **The page tables guard the kernel's code**, at every moment of such a run.  The kernel has the rights that `kmay` says and no others: it can read its whole gigabyte, write only behind the first two megabytes, and execute only in them; and the same with any old entries that the processor may use.
    So no step of the kernel changes a byte of the first two megabytes, where all of its code is, whatever the next instruction would be.  (That the kernel never tries it is what `WorksT` says: no step fails.  All this is about the kernel's own part of the addresses; for all others see `kernel_confined`) -/
theorem WorksT.guarded [End] {X : X86.PMem} {img : Nat → Nat} {u : Trap.Entry.UserCode.ULay} {y : Trap.Entry.Port.PLay} {t0 t : TFull} {n : Nat} (Wo : WorksT X img u y t0) (R : RunsT u t0 n t) (big : n < 2 ^ 64) :
    (∀ a, KV ≤ a → a < KV + 2 ^ 30 → ∀ acc, t.x.p.at (OneCpu.W a) acc = kmay (a - KV) acc) ∧
    (∀ M, Trap.Entry.Tlb.Uses t.old M → ∀ a, a < 2 ^ 30 → ∀ acc, X86.kernO M (TlbBytes.root t.x.p) (KV + a) acc = if kmay a acc then some a else none) ∧
    (t.x.p.prog = none → ∀ t', TlbBytes.TStep t (some t') → ∀ a : Machine.Word, KV ≤ a.toNat → a.toNat < KV + 2097152 → t'.x.p.st.mem a = t.x.p.st.mem a) :=
  have c := (Wo n t R big).2.2.2.2
  ⟨c.rights, c.kern, fun k _ g _ h h' => c.locked k g h h'⟩
end KernelRuns
#print axioms KernelRuns.kernel_remembers
#print axioms KernelRuns.Opt.kernel_remembers
#print axioms KernelRuns.kernel_confined
#print axioms KernelRuns.Opt.kernel_confined
#print axioms KernelRuns.WorksT.finds
#print axioms KernelRuns.WorksT.guarded
