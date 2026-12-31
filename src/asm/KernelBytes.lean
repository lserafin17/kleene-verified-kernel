-- SPDX-License-Identifier: LicenseRef-INRIA-CompCert
/-
  The running kernel as the bytes in the finished file.

  `KernelImage.lean` is about a machine whose code is a list of instructions; that the bytes in the file are these instructions was compared with `objdump`.  Here the machine reads the bytes of its own memory and decodes them (`Decode.Step`), and that they are these instructions is a theorem.

  `kernel_bytes`: if the start-up code has got to its last two instructions, in a state as `Start` says, and memory contains the bytes `text`, everything holds that `WorksB` says, for ever.  `Opt.kernel_bytes`: the same with CompCert's optimizations.
  `text` is a list of addresses with bytes, the same for every image of the first program (`text_is`), so it can be printed and compared with the file, byte by byte (`testing/boot/places.py compare`).  An assembler in `Decode.lean` makes it from the compiled program; it isn't trusted, since Lean's kernel decodes what it makes (`textR`).
  `bytes_there`: there are such states.

  What stays outside: that the loader puts the file into memory, that the start-up code before this point leaves a state as `Start` says (a theorem in KernelStarts.lean), and that `decode` and `Machine.exec` say what the processor does.
  This file depends on code under INRIA's non-commercial license (see ../README.md).
-/
import KernelImage
import ByteRuns
open Evaluate MIR.Cl MIR.Cl.KernelMain MIR.Calls.Paging MIR.Calls.Paging.Process
open CompCert4Lean CompCert4Lean.Common
open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open Machine PlainCalls
open OneCpu (Proc)
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option autoImplicit false
set_option linter.deprecated false
namespace KernelRuns
/-- **Where the bytes of the code are**: from `r.1` to `r.2`, below the stacks, the word `ksp`, the kernel's own page tables and the structure -/
def Low (S : Spots) (N : Nat) (r : Nat × Nat) : Prop := KV ≤ r.1 ∧ r.2 + 96 ≤ S.int ∧ r.2 ≤ S.ksp ∧ r.2 ≤ S.lo ∧ r.2 + N + 16 ≤ S.hi
instance (S N r) : Decidable (Low S N r) := by unfold Low; infer_instance
/-- they are bytes that nobody writes -/
theorem Low.rom {S : Spots} {N : Nat} {r : Nat × Nat} (L : Low S N r) (ok : S.Fine N) : Rom (S.u ok) (Linked.okA S.hi N kvA (kvA + kvS)) (Between r.1 r.2) := by
  obtain ⟨l0, l1, l2, l3, l4⟩ := L
  have o2 := ok.all; have o3 := ok.int
  have ka : kvA = KV + 16777184 := rfl
  refine ⟨fun x k => decide_eq_false ?_, fun x k => ?_, fun x k => ?_, fun x k => ?_, fun x k => ?_⟩ <;> obtain ⟨k1, k2⟩ := k
  · omega
  · show x.toNat < kvA ∨ _; omega
  · show x.toNat < S.int - 96 ∨ _; omega
  · show x.toNat < S.ksp ∨ _; omega
  · show x.toNat < S.lo ∨ _; omega
/-- the bytes in the order of their addresses: the start-up code, with instructions 111 and 112 of the list, comes first -/
def inOrder (l : List (Nat × List Nat)) : List (Nat × List Nat) := (l.drop 111).take 2 ++ (l.take 111 ++ l.drop 113)
theorem in_order {l : List (Nat × List Nat)} {x} (h : x ∈ l) : x ∈ inOrder l := by
  have e : l = l.take 111 ++ ((l.drop 111).take 2 ++ l.drop 113) := by
    rw [show l.drop 113 = (l.drop 111).drop 2 by rw [List.drop_drop], List.take_append_drop, List.take_append_drop]
  rw [e] at h
  unfold inOrder
  simp only [List.mem_append] at h ⊢
  rcases h with h | h | h
  · exact .inr (.inl h)
  · exact .inl h
  · exact .inr (.inr h)
/-- they don't overlap, are bytes, and lie from `r.1` to `r.2` -/
def tidy (r : Nat × Nat) (l : List (Nat × List Nat)) : Bool := chain (inOrder l) && (inOrder l).all (fun e => e.2.all fun v => decide (v < 256)) && (inOrder l).all fun e => decide (r.1 ≤ e.1) && decide (e.1 + e.2.length ≤ r.2)
theorem tidy_in {r : Nat × Nat} {l : List (Nat × List Nat)} (t : tidy r l = true) : (l.all fun e => decide (r.1 ≤ e.1) && decide (e.1 + e.2.length ≤ r.2)) = true := by
  unfold tidy at t
  rw [Bool.and_eq_true] at t
  exact List.all_eq_true.2 fun e m => List.all_eq_true.1 t.2 e (in_order m)
section
variable {cf : Config.CompilerConfig} {N : Nat} {img : Nat → Nat} {p : X86.Asm.program} {S : Spots} {b : Proc}
/-- **A compiled kernel as bytes, at the linker's addresses** -/
theorem linked_bytes (ok : S.Fine N) (fa : @Fair S.stop p) (Ck : Checks cf N img p) (ld : Loads.loadable p = true) (F : Linked.fits S.T kvA (kvA + kvS) p = true) (G : S.gatesOK (posToNat (kid (L0 ()) 1)) p = true)
    (V : ∀ id v, (id, AST.globdef.Gvar v) ∈ p.prog_defs → v.gvar_init = (kernelV img).gvar_init) (hi : ∀ i, i < 8192 → img i < 2 ^ 64) {cs : List (Nat × Nat)} {r : Nat × Nat} (L : Low S N r) {t : List (Nat × List Nat)} (B : agree cs (S.items ok p) t = true)
    (R : tidy r t = true) (H : Start S img b) (T : Holds t b.st.mem) : LeadsB (S.u ok) (fun b0 => @WorksB S.stop (OneCpu.tabs b.st.mem) img (S.u ok) (S.y ok) b0 ∧ b0.port.wire = b.port.wire) b := by
  letI := S.stop
  obtain ⟨sb, sym, ent, C, cc, gate, m0, a, a1, Q⟩ := linked_waits_at ok fa Ck ld F G V hi H
  have o2 := ok.all; have o3 := ok.int
  exact bytes_called Ck hi Q (L.rom ok) (reads_of B (tidy_in R) T L.1 (by obtain ⟨_, l1, _⟩ := L; omega))
end

/-! ## The checks -/
theorem rom_low : Low spots 496 rom := by decide +kernel
theorem Opt.rom_low : Low Opt.spots 464 Opt.rom := by decide +kernel
open Lean Lean.Elab Lean.Elab.Command Lean.Meta in
/-- `bytes_literal t := e` works out `e` and defines `t` as the result, a list of numbers.  What it writes is checked by `textR`, not trusted -/
elab "bytes_literal " n:ident " := " e:term : command => liftTermElabM do
  let N := mkConst ``Nat; let L := mkApp (mkConst ``List [0]) N
  let P := mkApp2 (mkConst ``Prod [0, 0]) N L
  let e ← Term.elabTermEnsuringType e (mkApp (mkConst ``List [0]) P)
  Term.synthesizeSyntheticMVarsNoPostponing
  let l ← unsafe evalExpr (List (Nat × List Nat)) (mkApp (mkConst ``List [0]) P) (← instantiateMVars e)
  let list (T : Expr) (l : List Expr) := l.foldr (fun x r => mkApp3 (mkConst ``List.cons [0]) T x r) (mkApp (mkConst ``List.nil [0]) T)
  let v := list P (l.map fun x => mkApp4 (mkConst ``Prod.mk [0, 0]) N L (mkRawNatLit x.1) (list N (x.2.map mkRawNatLit)))
  addAndCompile (.defnDecl { name := (← getCurrNamespace) ++ n.getId, levelParams := [], type := mkApp (mkConst ``List [0]) P, value := v, hints := .abbrev, safety := .safe })
open Lean Lean.Elab Lean.Meta in
/-- `rfl`, run by the kernel -/
elab "kernel_rfl" : tactic => Tactic.closeMainGoalUsing `kernel_rfl fun type _ => do
  let type ← instantiateMVars type
  let some (T, a, _) := type.eq? | throwError "not an equation"
  let us := (← getLCtx).foldl (fun l d => if d.isImplementationDetail then l else l.push d.toExpr) #[]
  return mkAppN (mkConst (← mkAuxLemma [] (← mkForallFVars us type) (← mkLambdaFVars us (mkApp2 (mkConst ``Eq.refl [1]) T a)))) us
/-- what is checked for one image holds for all -/
theorem agree_bare {S : Spots} {N : Nat} {ok : S.Fine N} {cs : List (Nat × Nat)} {t : List (Nat × List Nat)} {r r' : Errors.res X86.Asm.program} {p q : X86.Asm.program} (h : bareR r = bareR r') (e : r = .OK p) (e' : r' = .OK q) (c : okR (fun p => agree cs (S.quick ok p) t) r' = true) : agree cs (S.items ok p) t = true := by
  subst e; subst e'
  rw [items_bare S ok (Errors.res.OK.inj h), ← quick_is]; exact c
/-- the bytes of the program that the compiler makes -/
def textBy (f : X86.Asm.program → List (Nat × List Nat)) : Errors.res X86.Asm.program → List (Nat × List Nat) | .OK p => f p | _ => []
-- **The bytes of the kernel's code**, those of each instruction and each constant with their address: a list of numbers, the same for every image
bytes_literal text := textBy (fun p => textOf consts (spots.items spots_fine p)) (X86.Asmgen.transf_program (L9 fun _ => 0))
bytes_literal Opt.text := textBy (fun p => textOf Opt.consts (Opt.spots.items Opt.spots_fine p)) (X86.Asmgen.transf_program (Opt.L9 fun _ => 0))
/-- **They are the instructions of the compiled program**, decoded by Lean's kernel -/
theorem textR : okR (fun p => agree consts (spots.quick spots_fine p) text) (X86.Asmgen.transf_program (L9 fun _ => 0)) = true := by kernel_true
theorem Opt.textR : okR (fun p => agree Opt.consts (Opt.spots.quick Opt.spots_fine p) Opt.text) (X86.Asmgen.transf_program (L9 fun _ => 0)) = true := by kernel_true
theorem bareR_same (img : Nat → Nat) : bareR (X86.Asmgen.transf_program (L9 img)) = bareR (X86.Asmgen.transf_program (L9 fun _ => 0)) := by kernel_rfl
theorem Opt.bareR_same (img : Nat → Nat) : bareR (X86.Asmgen.transf_program (L9 img)) = bareR (X86.Asmgen.transf_program (L9 fun _ => 0)) := by kernel_rfl
theorem text_is (img : Nat → Nat) : agree consts (spots.items spots_fine (kernelAsm img)) text = true := agree_bare (bareR_same img) (asm_is img) (asm_is _) textR
theorem Opt.text_is (img : Nat → Nat) : agree Opt.consts (Opt.spots.items Opt.spots_fine (Opt.kernelAsm img)) Opt.text = true := agree_bare (Opt.bareR_same img) (Opt.asm_is img) (Opt.asm_is _) Opt.textR
theorem text_tidy : tidy rom text = true := by kernel_true
theorem Opt.text_tidy : tidy Opt.rom Opt.text = true := by kernel_true

/-! ## The kernel in the file -/
section
variable {img : Nat → Nat} {b : Proc}
/-- **The kernel in the finished file, as bytes, for ever**: if the start-up code has got to its last two instructions in a state as `Start` says, and memory contains the bytes `text`, then the machine that executes the bytes in its memory gets to a state from which all holds that `WorksB` says:
    nothing ever fails; whenever a program runs, memory and registers show a state of the running system; a program always runs again, or the end comes, or the kernel waits for the port (`Waits`); and at the end, behind this `call`, no process is left -/
theorem kernel_bytes (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (H : Start spots img b) (T : Holds text b.st.mem) :
    LeadsB (spots.u spots_fine) (fun b0 => @WorksB spots.stop (OneCpu.tabs b.st.mem) img (spots.u spots_fine) (spots.y spots_fine) b0 ∧ b0.port.wire = b.port.wire) b :=
  linked_bytes (cs := consts) spots_fine (@kernel_fair spots.stop img) (kernel_checks img) (okR_ok (loadableR img) (asm_is img)) (okR_ok (fitsR img) (asm_is img)) (by rw [heart_is]; exact okR_ok (gatesR img) (asm_is img)) (kernel_vars img) hi rom_low (text_is img) text_tidy H T
/-- ... and compiled with CompCert's optimizations -/
theorem Opt.kernel_bytes (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (H : Start Opt.spots img b) (T : Holds Opt.text b.st.mem) :
    LeadsB (Opt.spots.u Opt.spots_fine) (fun b0 => @WorksB Opt.spots.stop (OneCpu.tabs b.st.mem) img (Opt.spots.u Opt.spots_fine) (Opt.spots.y Opt.spots_fine) b0 ∧ b0.port.wire = b.port.wire) b :=
  linked_bytes (cs := Opt.consts) Opt.spots_fine (@Opt.kernel_fair Opt.spots.stop img) (Opt.kernel_checks img) (okR_ok (Opt.loadableR img) (Opt.asm_is img)) (okR_ok (Opt.fitsR img) (Opt.asm_is img)) (by rw [heart_is]; exact okR_ok (Opt.gatesR img) (Opt.asm_is img)) (Opt.kernel_vars img) hi Opt.rom_low (Opt.text_is img) Opt.text_tidy H T
end
/-- **There are states with these bytes in memory as `Start` asks for them**, for any image -/
theorem bytes_start {S : Spots} {N : Nat} {r : Nat × Nat} {l : List (Nat × List Nat)} (ok : S.Fine N) (L : Low S N r) (t : tidy r l = true) {img : Nat → Nat} (hi : ∀ i, i < 8192 → img i < 2 ^ 64) : ∃ b, Start S img b ∧ Holds l b.st.mem ∧ b.port = ⟨true, none, []⟩ := by
  obtain ⟨b, H, pt⟩ := start_there S hi
  unfold tidy at t
  rw [Bool.and_eq_true, Bool.and_eq_true] at t
  obtain ⟨⟨t1, t2⟩, t3⟩ := t
  have hold := with_holds b.st.mem t1 t2
  have kv := OneCpu.kv_num
  have ka : kvA = KV + 16777184 := rfl
  have r1 : r.2 ≤ KV + 16760832 := by have := L.2.1; have := ok.all; have := ok.int; omega
  have far : ∀ x : Word, KV + 16760832 ≤ x.toNat → withBytes (inOrder l) b.st.mem x = b.st.mem x := fun x h => with_far _ (r0 := r.1) (r1 := r.2) (fun k => by have := k.2; omega) t3
  clear t1 t2 t3 L
  have wd : ∀ a, KV + 16760832 ≤ a → a + 8 < 2 ^ 64 → OneCpu.wd (withBytes (inOrder l) b.st.mem) a = OneCpu.wd b.st.mem a := fun a h h' => OneCpu.rdN_congr 8 a fun j lj => far _ (by rw [OneCpu.W_nat (by omega)]; omega)
  refine ⟨{ b with st := { b.st with mem := withBytes (inOrder l) b.st.mem } }, ⟨H.ip, H.prog, H.df, H.cr3, OneCpu.tab_keep H.tab fun x h _ => far x (by omega), fun c h => ?_, fun i h => ?_, H.idt⟩, fun x m => hold x (in_order m), pt⟩
  · exact (wd (kvA + 8 * c) (by omega) (by omega)).trans (H.zeros c h)
  · exact (wd (kvA + 8 * (131463 + i)) (by omega) (by omega)).trans (H.image i h)
theorem bytes_there {img : Nat → Nat} (hi : ∀ i, i < 8192 → img i < 2 ^ 64) : ∃ b, Start spots img b ∧ Holds text b.st.mem ∧ b.port = ⟨true, none, []⟩ := bytes_start spots_fine rom_low text_tidy hi
theorem Opt.bytes_there {img : Nat → Nat} (hi : ∀ i, i < 8192 → img i < 2 ^ 64) : ∃ b, Start Opt.spots img b ∧ Holds Opt.text b.st.mem ∧ b.port = ⟨true, none, []⟩ := bytes_start Opt.spots_fine Opt.rom_low Opt.text_tidy hi
end KernelRuns
#print axioms KernelRuns.kernel_bytes
#print axioms KernelRuns.Opt.kernel_bytes
#print axioms KernelRuns.bytes_there
#print axioms KernelRuns.Opt.bytes_there
