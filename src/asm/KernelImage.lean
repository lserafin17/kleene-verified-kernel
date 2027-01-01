-- SPDX-License-Identifier: LicenseRef-INRIA-CompCert
/-
  The running kernel as it is in the finished file: the hypotheses of `KernelCalled.lean` about addresses hold for the addresses in `KernelSpots.lean`, which the assembler and the linker script have chosen.

  `kernel_image`: whenever the start-up code has got to its last two instructions, in a state as `Start` says (KernelLinked.lean), everything holds that `Works` says (KernelBoots.lean), for ever.  `Opt.kernel_image`: the same with CompCert's optimizations.
  The checks are run by Lean's kernel, for every image of the first program.  `start_there`: there are such states.

  What stays outside: that the bytes at these addresses are these instructions (compared: `asm/testing/places.py compare`), that the loader puts the file into memory, and that the start-up code before this point leaves a state as `Start` says.  The first and the last are theorems in KernelBytes.lean and KernelStarts.lean.
  This file depends on code under INRIA's non-commercial license (see ../README.md).
-/
import KernelSpots
open Evaluate MIR.Cl MIR.Cl.KernelMain MIR.Calls.Paging MIR.Calls.Paging.Process
open CompCert4Lean CompCert4Lean.Common CompCert4Lean.Backend
open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open Machine Lower PlainCalls
open OneCpu (Proc XCode)
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option autoImplicit false
set_option linter.deprecated false
namespace KernelRuns

/-! ## The checks -/
theorem spots_fine : spots.Fine 496 := by decide +kernel
theorem Opt.spots_fine : Opt.spots.Fine 464 := by decide +kernel
/-- the kernel's structure is number 68 of the program's names -/
theorem heart_is : posToNat (kid (L0 ()) 1) = 68 := by decide +kernel
theorem fitsR (img : Nat → Nat) : okR (Linked.fits spots.T kvA (kvA + kvS)) (X86.Asmgen.transf_program (L9 img)) = true := by kernel_true
theorem Opt.fitsR (img : Nat → Nat) : okR (Linked.fits Opt.spots.T kvA (kvA + kvS)) (X86.Asmgen.transf_program (L9 img)) = true := by kernel_true
theorem gatesR (img : Nat → Nat) : okR (spots.gatesOK 68) (X86.Asmgen.transf_program (L9 img)) = true := by kernel_true
theorem Opt.gatesR (img : Nat → Nat) : okR (Opt.spots.gatesOK 68) (X86.Asmgen.transf_program (L9 img)) = true := by kernel_true
/-- only the program's variables -/
def varsOf : Errors.res X86.Asm.program → Errors.res (RTL.program)
  | .OK p => .OK { prog_defs := p.prog_defs.filterMap fun d => match d.2 with | .Gvar v => some (d.1, .Gvar v) | _ => none, prog_public := [], prog_main := .xH }
  | .Error e => .Error e
literal VP := fun (img : Nat → Nat) => varsOf (X86.Asmgen.transf_program (L9 img)) at (fun _ => 0) with gv
literal Opt.VP := fun (img : Nat → Nat) => varsOf (X86.Asmgen.transf_program (Opt.L9 img)) at (fun _ => 0) with gv
theorem vars_are {r : Errors.res X86.Asm.program} {q : RTL.program} {p : X86.Asm.program} (h : varsOf r = .OK q) (e : r = .OK p) {id v} (m : (id, AST.globdef.Gvar v) ∈ p.prog_defs) : (id, AST.globdef.Gvar v) ∈ q.prog_defs := by
  subst e
  cases h
  exact List.mem_filterMap.2 ⟨_, m, rfl⟩
/-- the only variable of the compiled kernel is its structure, with the image -/
theorem kernel_vars (img : Nat → Nat) : ∀ id v, (id, AST.globdef.Gvar v) ∈ (kernelAsm img).prog_defs → v.gvar_init = (kernelV img).gvar_init := fun id v m => by
  have : (id, AST.globdef.Gvar v) ∈ (VP img).prog_defs := vars_are (VP.eq img) (asm_is img) m
  cases List.mem_singleton.1 this; rfl
theorem Opt.kernel_vars (img : Nat → Nat) : ∀ id v, (id, AST.globdef.Gvar v) ∈ (Opt.kernelAsm img).prog_defs → v.gvar_init = (kernelV img).gvar_init := fun id v m => by
  have : (id, AST.globdef.Gvar v) ∈ (Opt.VP img).prog_defs := vars_are (Opt.VP.eq img) (Opt.asm_is img) m
  cases List.mem_singleton.1 this; rfl

/-! ## The kernel in the file -/
section
variable {img : Nat → Nat} {b : Proc}
/-- **The kernel in the finished file, from the end of the start-up code on, for ever**: if the start-up code has got to its last two instructions, `lea` and `call`, in a state as `Start` says, and the instructions are those that `Spots.whole` lists, then the machine gets to a state from which all holds that `Works` says:
    nothing ever fails; whenever a program runs, memory and registers show a state of the running system; a program always runs again, or the end comes, or the kernel waits for the port (`Waits`); and at the end, behind this `call`, no process is left -/
theorem kernel_image (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (H : Start spots img b) :
    OneCpu.Leads (spots.u spots_fine) (spots.code spots_fine (kernelAsm img)) (fun b0 => @Works spots.stop (OneCpu.tabs b.st.mem) img (spots.u spots_fine) (spots.y spots_fine) (spots.code spots_fine (kernelAsm img)) b0 ∧ b0.port.wire = b.port.wire) b :=
  @kernel_called spots.stop _ _ _ _ _ img hi (linked_waits spots_fine (@kernel_fair spots.stop img) (kernel_checks img) (okR_ok (loadableR img) (asm_is img)) (okR_ok (fitsR img) (asm_is img)) (by rw [heart_is]; exact okR_ok (gatesR img) (asm_is img)) (kernel_vars img) hi H)
/-- ... and compiled with CompCert's optimizations -/
theorem Opt.kernel_image (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (H : Start Opt.spots img b) :
    OneCpu.Leads (Opt.spots.u Opt.spots_fine) (Opt.spots.code Opt.spots_fine (Opt.kernelAsm img)) (fun b0 => @Works Opt.spots.stop (OneCpu.tabs b.st.mem) img (Opt.spots.u Opt.spots_fine) (Opt.spots.y Opt.spots_fine) (Opt.spots.code Opt.spots_fine (Opt.kernelAsm img)) b0 ∧ b0.port.wire = b.port.wire) b :=
  @Opt.kernel_called Opt.spots.stop _ _ _ _ _ img hi (linked_waits Opt.spots_fine (@Opt.kernel_fair Opt.spots.stop img) (Opt.kernel_checks img) (okR_ok (Opt.loadableR img) (Opt.asm_is img)) (okR_ok (Opt.fitsR img) (Opt.asm_is img)) (by rw [heart_is]; exact okR_ok (Opt.gatesR img) (Opt.asm_is img)) (Opt.kernel_vars img) hi H)
end
/-- **There are states as `Start` asks for them**, for any table and any image -/
theorem start_there (S : Spots) {img : Nat → Nat} (hi : ∀ i, i < 8192 → img i < 2 ^ 64) : ∃ b, Start S img b ∧ b.port = ⟨true, none, []⟩ := by
  have kv := OneCpu.kv_num
  have ka : kvA = KV + 16777184 := rfl
  obtain ⟨G, eG⟩ : ∃ G : Nat → Nat, ∀ j, G j = if KV / 8 + 2095104 ≤ j ∧ j < KV / 8 + 2096640 then X2 (j - KV / 8) else if kvA / 8 + 131463 ≤ j ∧ j < kvA / 8 + 139655 then img (j - (kvA / 8 + 131463)) else 0 := ⟨_, fun _ => rfl⟩
  have lt : ∀ j, G j < 2 ^ 64 := fun j => by
    rw [eG]
    split
    · exact OneCpu.X2_lt _
    split
    · exact hi _ (by omega)
    · decide
  have at_ : ∀ j, j < 2 ^ 61 - 1 → OneCpu.wd (OneCpu.bytes G) (8 * j) = G j := fun j h => OneCpu.wd_bytes rfl (by omega) (lt j)
  have tk : ∀ k, 2095104 ≤ k → k < 2096640 → OneCpu.tabs (OneCpu.bytes G) k = X2 k := fun k h1 h2 => by
    unfold OneCpu.tabs
    rw [if_pos (by omega), show KV + 8 * k = 8 * (KV / 8 + k) by omega, at_ _ (by omega)]
    rw [eG, if_pos (by omega)]; exact congrArg X2 (by omega)
  refine ⟨⟨⟨fun _ => 0, ⟨false, false, false, false⟩, OneCpu.bytes G⟩, false, W Trap.Entry.kcr3, W S.ss.1, none, ⟨true, none, []⟩, ⟨W S.main, 4095⟩⟩, ⟨rfl, rfl, rfl, W_nat (by decide), ?_, fun c h => ?_, fun i h => ?_, rfl⟩, rfl⟩
  · exact ⟨(tk _ (by omega) (by omega)).trans tab2.top, (tk _ (by omega) (by omega)).trans tab2.l3, fun i h => (tk _ (by omega) (by omega)).trans (tab2.l2 i h), fun i hi n => (tk _ (by omega) (by omega)).trans (tab2.no3 i hi n), fun i hi n => (tk _ (by omega) (by omega)).trans (tab2.no4 i hi n)⟩
  · show OneCpu.wd (OneCpu.bytes G) _ = 0
    rw [show kvA + 8 * c = 8 * (kvA / 8 + c) by omega, at_ _ (by omega)]
    rw [eG, if_neg (by omega), if_neg (by omega)]
  · show OneCpu.wd (OneCpu.bytes G) _ = _
    rw [show kvA + 8 * (131463 + i) = 8 * (kvA / 8 + 131463 + i) by omega, at_ _ (by omega)]
    rw [eG, if_neg (by omega), if_pos (by omega)]; exact congrArg img (by omega)
end KernelRuns
#print axioms KernelRuns.kernel_image
#print axioms KernelRuns.Opt.kernel_image
#print axioms KernelRuns.start_there
