-- SPDX-License-Identifier: LicenseRef-INRIA-CompCert
/-
  The running kernel in the finished file, from its first instruction on.

  `kernel_starts`: if the file is in memory, and the processor is at `start64`, with 64 bits and the kernel's own page tables in use, then the start-up code does its work, calls the kernel, and everything holds that `WorksF` says, for ever, on a machine that decodes the bytes in its memory and finds the way into the kernel, at each interrupt, in tables in its memory.
  `kernel_loaded`: the same from the state in which the loader leaves the processor, with 32 bits and without paging (Early.lean).  `Opt...`: the same with CompCert's optimizations.  `loaded_there`: there are such states, for every image.
  `Start` in KernelLinked.lean, which `kernel_bytes` assumes, is a theorem here.

  What stays outside: the loader; that `decode`, `decodeSys`, `Machine.exec` and the machines of OneCpu.lean, StartUp.lean and Early.lean say what the processor does; see `claude/start.md`.
  This file depends on code under INRIA's non-commercial license (see ../README.md).
-/
import StartRuns
import Early
open Evaluate MIR.Cl MIR.Cl.KernelMain MIR.Calls.Paging MIR.Calls.Paging.Process
open CompCert4Lean CompCert4Lean.Common
open Machine PlainCalls
open OneCpu (Proc)
open StartUp (Full Book)
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option autoImplicit false
set_option linter.deprecated false
namespace KernelRuns

/-! ## The checks -/
theorem book_fine : book.Fine := by decide +kernel
theorem Opt.book_fine : Opt.book.Fine := by decide +kernel
/-- the bytes in the file are the start-up code of StartUp.lean -/
theorem boot_is : StartUp.agree1 book bootBytes = true := by decide +kernel
theorem Opt.boot_is : StartUp.agree1 Opt.book Opt.bootBytes = true := by decide +kernel
theorem front_fine : front.Fine book := by decide +kernel
theorem Opt.front_fine : Opt.front.Fine Opt.book := by decide +kernel
theorem front_is : Early.agree32 front book frontBytes = true := by decide +kernel
theorem Opt.front_is : Early.agree32 Opt.front Opt.book Opt.frontBytes = true := by decide +kernel
theorem apart_text : (text.all fun e => decide (e.1 + e.2.length ≤ book.gdt) || decide (book.gdt + 56 ≤ e.1)) = true := by kernel_true
theorem Opt.apart_text : (Opt.text.all fun e => decide (e.1 + e.2.length ≤ Opt.book.gdt) || decide (Opt.book.gdt + 56 ≤ e.1)) = true := by kernel_true
theorem joins : Joins spots book rom text := ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, apart_text⟩
theorem Opt.joins : Joins Opt.spots Opt.book Opt.rom Opt.text := ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Opt.apart_text⟩

/-! ## The kernel in the file -/
section
variable {img : Nat → Nat} {x : Full}
/-- **The kernel in the finished file, from `start64` on, for ever**: if the file is in memory and the start-up code comes next, in long mode and with the kernel's own page tables, then the machine gets to a state from which all holds that `WorksF` says: nothing ever fails; whenever a program runs, memory and registers show a state of the running system; a program always runs again, or the end comes, or the kernel waits for the port (`Waits`); and at the end no process is left.
    The page tables are those in the file, without the entry for low addresses (`after`) -/
theorem kernel_starts (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (H : InFile spots book bootBytes text img x) :
    StartUp.Leads (fun x0 => @WorksF spots.stop (OneCpu.tabs (StartUp.after book x.p.st.mem)) img (spots.u spots_fine) (spots.y spots_fine) x0 ∧ x0.p.port.wire = x.p.port.wire) x :=
  linked_starts (cs := consts) spots_fine (@kernel_fair spots.stop img) (kernel_checks img) (okR_ok (loadableR img) (asm_is img)) (okR_ok (fitsR img) (asm_is img)) (by rw [heart_is]; exact okR_ok (gatesR img) (asm_is img)) (kernel_vars img) hi rom_low (text_is img) text_tidy book_fine boot_is joins H
/-- ... and compiled with CompCert's optimizations -/
theorem Opt.kernel_starts (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (H : InFile Opt.spots Opt.book Opt.bootBytes Opt.text img x) :
    StartUp.Leads (fun x0 => @WorksF Opt.spots.stop (OneCpu.tabs (StartUp.after Opt.book x.p.st.mem)) img (Opt.spots.u Opt.spots_fine) (Opt.spots.y Opt.spots_fine) x0 ∧ x0.p.port.wire = x.p.port.wire) x :=
  linked_starts (cs := Opt.consts) Opt.spots_fine (@Opt.kernel_fair Opt.spots.stop img) (Opt.kernel_checks img) (okR_ok (Opt.loadableR img) (Opt.asm_is img)) (okR_ok (Opt.fitsR img) (Opt.asm_is img)) (by rw [heart_is]; exact okR_ok (Opt.gatesR img) (Opt.asm_is img)) (Opt.kernel_vars img) hi Opt.rom_low (Opt.text_is img) Opt.text_tidy Opt.book_fine Opt.boot_is Opt.joins H
end

/-! ## From the loader on -/
/-- **The loader has done its work**: the processor is at the first instruction, with 32 bits and without paging, and the memory `m` contains what the file contains: the start-up code and its data (`F`, `ft`: the part with 32 bits; `A`, `bt`: the rest), the kernel's own page tables, the kernel's code `t`, and its structure with zeros and the image.  About registers, EFER, CR4, the descriptor tables, the interrupt controllers and other memory nothing is said -/
structure AtEntry (S : Spots) (F : Early.Front) (A : Book) (ft bt : List (List Nat)) (t : List (Nat × List Nat)) (img : Nat → Nat) (s : Early.State) : Prop where
  prog : s.x.p.prog = none
  ip : s.x.p.ip = OneCpu.W (Early.phys F.code)
  off : s.paged = false
  narrow : s.wide = false
  tab : KTab (OneCpu.tabs s.x.p.st.mem)
  front : ∀ i l, ft[i]? = some l → Decode.Has s.x.p.st.mem (F.loc i) l
  fdata : ∀ e ∈ F.data A, Decode.Has s.x.p.st.mem e.1 e.2
  code : StartUp.HasCode A bt s.x.p.st.mem
  data : ∀ e ∈ A.data S.us.at, Decode.Has s.x.p.st.mem e.1 e.2
  text : Holds t s.x.p.st.mem
  zeros : ∀ c, c < 131463 → OneCpu.wd s.x.p.st.mem (kvA + 8 * c) = 0
  image : ∀ i, i < 8192 → OneCpu.wd s.x.p.st.mem (kvA + 8 * (131463 + i)) = img i
/-- the first fifteen instructions lead to `start64`, with the file in memory as it was -/
theorem AtEntry.front_ {S F A ft bt t img} {s : Early.State} (Fi : Early.Front.Fine F A) (Af : A.Fine) (C : Early.agree32 F A ft = true) (H : AtEntry S F A ft bt t img s) : ∃ s', Early.run 15 s = some s' ∧ s'.long ∧ s'.wide = true ∧ InFile S A bt t img s'.x ∧ s'.x.p.port = s.x.p.port ∧ s'.x.p.st.mem = s.x.p.st.mem := by
  have g : Decode.Has s.x.p.st.mem A.gdt ((StartUp.gdtW A).flatMap (Decode.le 8)) := H.data (A.gdt, _) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  obtain ⟨s', r, R⟩ := Early.front_runs Fi Af C ⟨H.prog, H.ip, H.off, H.narrow, H.tab, H.front, H.fdata, g⟩
  refine ⟨s', r, R.long, R.wide, ⟨⟨R.prog, R.ip, R.cr3, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩, R.port, R.mem⟩ <;> rw [R.mem]
  · exact H.tab
  · exact H.code
  · exact H.data
  · exact H.text
  · exact H.zeros
  · exact H.image
section
variable {img : Nat → Nat} {s : Early.State}
/-- **The kernel in the finished file, from its first instruction on, for ever.**  The first fifteen instructions can be executed, and lead to a state with paging as the model of the page tables assumes (`long`); from there the machine gets, on every path, to a state from which all holds that `WorksF` says -/
theorem kernel_loaded (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (H : AtEntry spots front book frontBytes bootBytes text img s) : ∃ s', Early.run 15 s = some s' ∧ s'.long ∧
    StartUp.Leads (fun x0 => @WorksF spots.stop (OneCpu.tabs (StartUp.after book s.x.p.st.mem)) img (spots.u spots_fine) (spots.y spots_fine) x0 ∧ x0.p.port.wire = s.x.p.port.wire) s'.x := by
  obtain ⟨s', r, l, _, I, p, m⟩ := H.front_ front_fine book_fine front_is
  refine ⟨s', r, l, ?_⟩
  rw [← p, ← m]; exact kernel_starts hi I
/-- ... and compiled with CompCert's optimizations -/
theorem Opt.kernel_loaded (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (H : AtEntry Opt.spots Opt.front Opt.book Opt.frontBytes Opt.bootBytes Opt.text img s) : ∃ s', Early.run 15 s = some s' ∧ s'.long ∧
    StartUp.Leads (fun x0 => @WorksF Opt.spots.stop (OneCpu.tabs (StartUp.after Opt.book s.x.p.st.mem)) img (Opt.spots.u Opt.spots_fine) (Opt.spots.y Opt.spots_fine) x0 ∧ x0.p.port.wire = s.x.p.port.wire) s'.x := by
  obtain ⟨s', r, l, _, I, p, m⟩ := H.front_ Opt.front_fine Opt.book_fine Opt.front_is
  refine ⟨s', r, l, ?_⟩
  rw [← p, ← m]; exact Opt.kernel_starts hi I
end

/-! ## There are such states -/
/-- code as addresses with bytes -/
def codeOf (loc : Nat → Nat) (bt : List (List Nat)) : List (Nat × List Nat) := bt.zipIdx.map fun e => (loc e.2, e.1)
/-- a piece at its place in a list that is in the order of addresses -/
def putIn (e : Nat × List Nat) : List (Nat × List Nat) → List (Nat × List Nat)
  | [] => [e]
  | b :: l => if e.1 ≤ b.1 then e :: b :: l else b :: putIn e l
theorem put_mem {e x : Nat × List Nat} : ∀ {l : List (Nat × List Nat)}, x = e ∨ x ∈ l → x ∈ putIn e l
  | [], h => by rcases h with rfl | h; exact List.mem_cons_self; cases h
  | b :: l, h => by
    unfold putIn
    split
    · exact List.mem_cons.2 h
    · rcases h with h | h
      · exact List.mem_cons_of_mem _ (put_mem (.inl h))
      · rcases List.mem_cons.1 h with rfl | h
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (put_mem (.inr h))
theorem puts_mem {x : Nat × List Nat} {l : List (Nat × List Nat)} : ∀ {d : List (Nat × List Nat)}, x ∈ d ∨ x ∈ l → x ∈ d.foldr putIn l
  | [], h => h.elim (fun h => by cases h) id
  | e :: d, h => put_mem (by
    rcases h with h | h
    · rcases List.mem_cons.1 h with h | h
      · exact .inl h
      · exact .inr (puts_mem (.inl h))
    · exact .inr (puts_mem (.inr h)))
/-- **All bytes of the file that are asked for**, but for the page tables and the structure, in the order of their addresses -/
def fileOf (F : Early.Front) (A : Book) (loc : Nat → Nat) (ft bt : List (List Nat)) (t : List (Nat × List Nat)) : List (Nat × List Nat) := (F.data A ++ A.data loc).foldr putIn (codeOf F.loc ft ++ (codeOf A.loc bt ++ inOrder t))
/-- they don't overlap, are bytes, and lie in the kernel's gigabyte in front of the last entry of its top table -/
def neat (l : List (Nat × List Nat)) : Bool := chain l && l.all (fun e => e.2.all fun v => decide (v < 256)) && l.all fun e => decide (KV ≤ e.1) && decide (e.1 + e.2.length ≤ StartUp.ptab + 8)
theorem code_mem {loc : Nat → Nat} {bt : List (List Nat)} {i : Nat} {v : List Nat} (e : bt[i]? = some v) : (loc i, v) ∈ codeOf loc bt := List.mem_map.2 ⟨(v, i), List.mem_iff_getElem?.2 ⟨i, by rw [List.getElem?_zipIdx, e]; simp⟩, rfl⟩
theorem file_start {S : Spots} {F : Early.Front} {A : Book} {ft bt : List (List Nat)} {t : List (Nat × List Nat)} (n : neat (fileOf F A S.us.at ft bt t) = true) {img : Nat → Nat} (hi : ∀ i, i < 8192 → img i < 2 ^ 64) :
    ∃ s : Early.State, AtEntry S F A ft bt t img s ∧ s.x.p.port = ⟨true, none, []⟩ := by
  obtain ⟨b, H, pt⟩ := start_there S hi
  obtain ⟨l, el⟩ : ∃ l, l = fileOf F A S.us.at ft bt t := ⟨_, rfl⟩
  rw [← el] at n
  unfold neat at n
  rw [Bool.and_eq_true, Bool.and_eq_true] at n
  obtain ⟨⟨t1, t2⟩, t3⟩ := n
  have hold := with_holds b.st.mem t1 t2
  have kv := OneCpu.kv_num
  have ka : kvA = KV + 16777184 := rfl
  have pa : StartUp.ptab = KV + 16760832 := rfl
  have far : ∀ x : Word, StartUp.ptab + 8 ≤ x.toNat → withBytes l b.st.mem x = b.st.mem x := fun x h => with_far _ (r0 := KV) (r1 := StartUp.ptab + 8) (fun k => by have := k.2; omega) t3
  clear t1 t2 t3
  have wd : ∀ a, KV + 16760840 ≤ a → a + 8 < 2 ^ 64 → OneCpu.wd (withBytes l b.st.mem) a = OneCpu.wd b.st.mem a := fun a h h' => OneCpu.rdN_congr 8 a fun j lj => far _ (by rw [OneCpu.W_nat (by omega), pa]; omega)
  refine ⟨⟨⟨{ b with st := { b.st with mem := withBytes l b.st.mem }, ip := OneCpu.W (Early.phys F.code) }, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩⟩, 1, 0, 0, false⟩, ⟨H.prog, rfl, show Nat.testBit 1 31 = false by decide, rfl, StartUp.tab_first H.tab fun x h _ => far x h, fun i v e => ?_, fun e m => ?_, fun i v e => ?_, fun e m => ?_, fun e m => ?_, fun c h => ?_, fun i h => ?_⟩, pt⟩
  · exact hold (F.loc i, v) (by rw [el]; exact puts_mem (.inr (List.mem_append_left _ (code_mem e))))
  · exact hold e (by rw [el]; exact puts_mem (.inl (List.mem_append_left _ m)))
  · exact hold (A.loc i, v) (by rw [el]; exact puts_mem (.inr (List.mem_append_right _ (List.mem_append_left _ (code_mem e)))))
  · exact hold e (by rw [el]; exact puts_mem (.inl (List.mem_append_right _ m)))
  · exact hold e (by rw [el]; exact puts_mem (.inr (List.mem_append_right _ (List.mem_append_right _ (in_order m)))))
  · exact (wd (kvA + 8 * c) (by omega) (by omega)).trans (H.zeros c h)
  · exact (wd (kvA + 8 * (131463 + i)) (by omega) (by omega)).trans (H.image i h)
theorem file_neat : neat (fileOf front book spots.us.at frontBytes bootBytes text) = true := by kernel_true
theorem Opt.file_neat : neat (fileOf Opt.front Opt.book Opt.spots.us.at Opt.frontBytes Opt.bootBytes Opt.text) = true := by kernel_true
/-- **There are states as `kernel_loaded` asks for them**, for every image: the file can be in memory.  (`AtEntry.front_`: so there are those for `kernel_starts` too) -/
theorem loaded_there {img : Nat → Nat} (hi : ∀ i, i < 8192 → img i < 2 ^ 64) : ∃ s, AtEntry spots front book frontBytes bootBytes text img s ∧ s.x.p.port = ⟨true, none, []⟩ := file_start file_neat hi
theorem Opt.loaded_there {img : Nat → Nat} (hi : ∀ i, i < 8192 → img i < 2 ^ 64) : ∃ s, AtEntry Opt.spots Opt.front Opt.book Opt.frontBytes Opt.bootBytes Opt.text img s ∧ s.x.p.port = ⟨true, none, []⟩ := file_start Opt.file_neat hi
end KernelRuns
#print axioms KernelRuns.kernel_loaded
#print axioms KernelRuns.Opt.kernel_loaded
#print axioms KernelRuns.loaded_there
#print axioms KernelRuns.Opt.loaded_there
