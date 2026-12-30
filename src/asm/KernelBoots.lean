-- SPDX-License-Identifier: LicenseRef-INRIA-CompCert
/-
  The start of `KernelOneCpu.lean` is possible, and its theorems for the running kernel.

  `can_boot` constructs, for every image of the first program, the memory with which the kernel begins, and says where everything is: compiled code from `KV + 2^28` on, the kernel's structure at the address where `user` has it, the stack of compiled code in the layout `ulay0`, the kernel's own page tables in frames 4092 to 4094, and the code of `user`, `putc`, `getc` and `rest` where `code0` has it.
  All of that is in the kernel's gigabyte.  Our linker script chooses other addresses, for which `KernelImage.lean` has the theorems; this shows that nothing impossible is asked.
  The address to which the kernel returns at its end (`stop`) may be any where the kernel has no instruction.

  Main theorems: `kernel_works` (`never_fails`, `comes_back`, `program_runs` and `at_the_end` together, for the running kernel with 496 bytes of stack), `kernel_boots` (its hypotheses can be met), and the same in the namespace `Opt` with CompCert's optimizations and 464 bytes.
  This file depends on code under INRIA's non-commercial license (see ../README.md).
-/
import KernelOneCpu
open Evaluate MIR.Cl MIR.Cl.KernelMain MIR.Calls.Paging MIR.Calls.Paging.Process
open CompCert4Lean CompCert4Lean.Common CompCert4Lean.Common.Memory CompCert4Lean.Common.Memtype CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Lib.Integers
open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.X86.Asm (instruction)
open Machine Lower PlainCalls PlainWorld OutsideNums
open Trap.Entry.UserCode (ulay0 entry)
open Trap.Entry.Port (play0 Call Uart)
open OneCpu (Proc XCode)
open Prototype (cfg optimizedCfg)
set_option maxRecDepth 100000
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace KernelRuns
/-- the program is small: fewer than 2^7 definitions, functions of fewer than 2^14 instructions, and variables of at most 1117240 bytes, the size of the kernel's structure with the image -/
def small (p : X86.Asm.program) : Bool := decide (p.prog_defs.length < 2 ^ 7) && p.prog_defs.all fun d => match d.2 with
  | .Gfun (.Internal f) => decide ((show List instruction from f.fn_code).length < 2 ^ 14)
  | .Gfun (.External _) => true
  | .Gvar v => decide (intOfZ (AST.init_data_list_size v.gvar_init) ≤ 1117240)
section
variable (p : X86.Asm.program)
/-- where functions begin -/
def baseK (b : Values.block) : Nat := match Genv.find_funct_ptr (Ge p) b with
  | some (.External ef) => if ours ef = true then (if ef = userF then ulay0.int.loc entry else if ef = putF then play0.loc (Call.put 0).start else if ef = getF then play0.loc Call.get.start else play0.loc Call.rest.start) else KV + 2 ^ 28
  | _ => KV + 2 ^ 28 + 2 ^ 16 * posToNat b
open Classical in
/-- where data are: the kernel's structure at its place, everything else behind the code -/
noncomputable def adrK (b : Values.block) : Word := if Genv.find_symbol (Ge p) heart = some b then W ulay0.int.kv else W (KV + 2 ^ 29 + 2 ^ 21 * posToNat b)
/-- what the processor may read and write for compiled code: its stack, the kernel's structure with the image, and the part for everything else -/
def okK (N : Nat) (a : Word) : Bool := decide (ulay0.hi ≤ a.toNat + N + 16 ∧ a.toNat < ulay0.hi ∨ ulay0.int.kv ≤ a.toNat ∧ a.toNat < ulay0.int.kv + 1117240 ∨ KV + 2 ^ 29 ≤ a.toNat ∧ a.toNat < KV + 2 ^ 30)
/-- the rest of the memory: the address where the kernel ends, in the uppermost word of its stack; the kernel's own page tables; and zeros -/
def restK [End] : Word → BitVec 8 := OneCpu.bytes fun j => if j = (ulay0.hi - 8) / 8 then stop.toNat else if KV / 8 + 2095104 ≤ j ∧ j < KV / 8 + 2096640 then X2 (j - KV / 8) else 0
end
/-- the whole code: `user`, `putc`, `getc` and `rest`; other instructions `ex`; and compiled code -/
def codeK (ex : XCode) (cc : Machine.Code) : XCode := fun a => match OneCpu.code0 a with | some x => some x | none => match ex a with | some x => some x | none => (cc a).map fun x => (.op x.1, x.2)
/-- the kernel's own code is in the first 16 megabytes -/
theorem code0_no {a : Word} (h : a.toNat < KV ∨ KV + 2 ^ 24 ≤ a.toNat) : OneCpu.code0 a = none := by
  have k := OneCpu.kv_num
  have e1 : (List.range 79).find? (fun q => W (ulay0.int.loc q) == a) = none := List.find?_eq_none.2 fun q _ e => by
    have e := congrArg BitVec.toNat (eq_of_beq e)
    have := ulay0.int.code q
    rw [W_nat (by omega)] at e; omega
  have e2 : (List.range 22).find? (fun q => W (play0.loc q) == a) = none := List.find?_eq_none.2 fun q _ e => by
    have e := congrArg BitVec.toNat (eq_of_beq e)
    have := play0.code q
    rw [W_nat (by omega)] at e; omega
  unfold OneCpu.code0
  rw [e1]; dsimp only; rw [e2]
theorem restK_word [End] {j : Nat} (h : j < 2 ^ 61 - 1) : OneCpu.wd restK (8 * j) = if j = (ulay0.hi - 8) / 8 then stop.toNat else if KV / 8 + 2095104 ≤ j ∧ j < KV / 8 + 2096640 then X2 (j - KV / 8) else 0 := OneCpu.wd_bytes rfl (by omega) (by
  split
  · exact stop.isLt
  split
  · show X2 _ < _; unfold X2; split; decide; split; decide; split <;> omega
  · decide)
section
variable {cf : Config.CompilerConfig} {N : Nat} {img : Nat → Nat} {p : X86.Asm.program}
/-- the four functions begin with an instruction -/
theorem code0_starts : OneCpu.code0 (W (ulay0.int.loc entry)) ≠ none ∧ OneCpu.code0 (W (play0.loc (Call.put 0).start)) ≠ none ∧ OneCpu.code0 (W (play0.loc Call.get.start)) ≠ none ∧ OneCpu.code0 (W (play0.loc Call.rest.start)) ≠ none := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨o, _, e⟩ := OneCpu.placed0.1 entry _ (List.getElem?_eq_getElem (by decide)); rw [e]; nofun
  · rw [OneCpu.placed0.2 (Call.put 0).start _ (List.getElem?_eq_getElem (by decide))]; nofun
  · rw [OneCpu.placed0.2 Call.get.start _ (List.getElem?_eq_getElem (by decide))]; nofun
  · rw [OneCpu.placed0.2 Call.rest.start _ (List.getElem?_eq_getElem (by decide))]; nofun
/-- **The start is possible** for a compiled kernel that passes the computed checks, whatever the address is to which it returns at its end, if no instruction of the kernel is there; and other instructions `ex` can be in memory too, where the kernel has none -/
theorem can_boot [End] {ex : XCode} (fex : ∀ a, ex a ≠ none → OneCpu.code0 a = none ∧ (a.toNat < KV + 2 ^ 28 ∨ KV + 2 ^ 29 ≤ a.toNat)) (exs : ex stop = none) (free0 : OneCpu.code0 stop = none) (free1 : stop.toNat < KV + 2 ^ 28 ∨ KV + 2 ^ 29 ≤ stop.toNat) (fa : Fair p) (Ck : Checks cf N img p) (ld : Loads.loadable p = true) (sm : small p = true) (hN : N ≤ 4096) :
    ∃ code b rd wr sb sym ent C cc gate m0 adr0, BootedAt X2 ulay0 play0 code p N ulay0.hi rd wr sb sym ent C cc gate m0 adr0 b ∧ b.port = ⟨true, none, []⟩ ∧ b.ip = W (baseK p sb) ∧ ∀ a x, ex a = some x → code a = some x := by
  obtain ⟨m0, hm⟩ := Loads.has_memory ld
  obtain ⟨sb, hs⟩ := Loads.main_there ld
  have kv := OneCpu.kv_num
  have hk : ulay0.int.kv = KV + 16777184 := (OneCpu.geo ulay0).kv
  have hh : ulay0.hi = KV + 2097152 + 65552 := rfl
  have hl : ulay0.lo = KV + 2097152 + 16 := rfl
  unfold small at sm
  rw [Bool.and_eq_true, decide_eq_true_eq] at sm
  obtain ⟨s1, s2⟩ := sm
  obtain ⟨nb, df⟩ := Loads.blocks hm
  have few : ∀ {b}, Mem.valid_block m0 b → posToNat b ≤ 2 ^ 7 := fun {b} v => by have v : posToNat b < posToNat m0.nextblock := v; omega
  have fn : ∀ {fb f}, Genv.find_funct_ptr (Ge p) fb = some f → posToNat fb ≤ 2 ^ 7 := fun hf => few (Genv.find_funct_ptr_not_fresh _ _ p _ _ m0 hm hf)
  have ib : ∀ {fb}, Loads.body p fb ≠ [] → posToNat fb ≤ 2 ^ 7 ∧ baseK p fb = KV + 2 ^ 28 + 2 ^ 16 * posToNat fb := fun {fb} ne => by
    unfold Loads.body at ne
    unfold baseK
    split at ne
    · next hf => rw [hf]; exact ⟨fn hf, rfl⟩
    · exact absurd rfl ne
  have eb : ∀ {b ef}, Genv.find_funct_ptr (Ge p) b = some (.External ef) → (ef = userF ∧ baseK p b = ulay0.int.loc entry) ∨ (ef = putF ∧ baseK p b = play0.loc (Call.put 0).start) ∨ (ef = getF ∧ baseK p b = play0.loc Call.get.start) ∨ (ef = restF ∧ baseK p b = play0.loc Call.rest.start) := fun {b ef} hf => by
    have o : ours ef = true := by
      obtain ⟨id, m⟩ := Genv.find_funct_ptr_inversion _ _ _ _ _ hf
      exact List.all_eq_true.1 Ck.ours _ m
    have e1 : putF ≠ userF := fun e => by injection e with _ e; exact put_user ▸ e
    have e2 : getF ≠ userF := fun e => by injection e with _ e; exact get_user ▸ e
    have e3 : getF ≠ putF := fun e => by injection e with _ e; exact get_put ▸ e
    have e4 : restF ≠ userF := fun e => by injection e with _ e; exact rest_user ▸ e
    have e5 : restF ≠ putF := fun e => by injection e with _ e; exact rest_put ▸ e
    have e6 : restF ≠ getF := fun e => by injection e with _ e; exact rest_get ▸ e
    unfold baseK
    rw [hf]; dsimp only; rw [if_pos o]
    rcases ours_is Ck.ours hf with rfl | rfl | rfl | rfl
    · exact .inl ⟨rfl, if_pos rfl⟩
    · exact .inr (.inl ⟨rfl, by rw [if_neg e1, if_pos rfl]⟩)
    · exact .inr (.inr (.inl ⟨rfl, by rw [if_neg e2, if_neg e3, if_pos rfl]⟩))
    · exact .inr (.inr (.inr ⟨rfl, by rw [if_neg e4, if_neg e5, if_neg e6]⟩))
  have el : ∀ {b ef}, Genv.find_funct_ptr (Ge p) b = some (.External ef) → KV ≤ baseK p b ∧ baseK p b < KV + 2 ^ 24 := fun {b ef} hf => by
    rcases eb hf with ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e]
    · have := ulay0.int.code entry; omega
    · have := play0.code (Call.put 0).start; omega
    · have := play0.code Call.get.start; omega
    · have := play0.code Call.rest.start; omega
  -- data
  have pm : ∀ {b} {o : _root_.Int} {q z}, Mem.perm m0 b (zOfInt o) q z → 0 ≤ o ∧ o < 1117240 ∧ posToNat b ≤ 2 ^ 7 ∧ (Genv.find_symbol (Ge p) heart = some b ∧ (adrK p b).toNat = KV + 16777184 ∨ Genv.find_symbol (Ge p) heart ≠ some b ∧ (adrK p b).toNat = KV + 2 ^ 29 + 2 ^ 21 * posToNat b) := fun {b o q z} h => by
    obtain ⟨_, _, a3, _⟩ := Loads.perms ld hm h
    have v : Mem.valid_block m0 b := Mem.perm_valid_block _ _ _ _ _ h
    have fw := few v
    refine ⟨a3, ?_, fw, ?_⟩
    · obtain ⟨g, e⟩ := df b v
      have G := Genv.init_mem_characterization_gen _ _ p m0 hm b g e
      obtain ⟨id, i⟩ := Genv.find_def_inversion _ _ p b g e
      cases g with
      | Gfun f =>
        have := congrArg intOfZ (G.2 _ _ _ h).1
        rw [intOfZ_zOfInt] at this
        have : o = 0 := this
        omega
      | Gvar w =>
        have c : intOfZ (zOfInt o) < intOfZ (AST.init_data_list_size w.gvar_init) := (G.2.1 _ _ _ h).1.2
        rw [intOfZ_zOfInt] at c
        have : intOfZ (AST.init_data_list_size w.gvar_init) ≤ 1117240 := of_decide_eq_true (List.all_eq_true.1 s2 _ i)
        omega
    · unfold adrK
      by_cases e : Genv.find_symbol (Ge p) heart = some b
      · rw [if_pos e, W_nat (by omega)]; exact .inl ⟨e, hk⟩
      · rw [if_neg e, W_nat (by omega)]; exact .inr ⟨e, rfl⟩
  have okz : ∀ q : Nat, (ulay0.hi : _root_.Int) - N - 16 ≤ q → q < ulay0.hi → okK N (W q) = true := fun q h1 h2 => decide_eq_true (by rw [W_nat (by omega)]; exact .inl (by omega))
  have back : rd8 restK (W (ulay0.hi - 8)) = stop := by
    refine BitVec.eq_of_toNat_eq ((rd8_nat _ _).symm.trans ?_)
    have := restK_word (j := (ulay0.hi - 8) / 8) (by omega)
    rw [if_pos rfl, show 8 * ((ulay0.hi - 8) / 8) = ulay0.hi - 8 by omega] at this
    exact this
  have P : Loads.Plan p sb (baseK p) (fun _ j => j) (adrK p) m0 ulay0.hi N (okK N) (okK N) (fun _ => 2 ^ 16) := by
    refine ⟨fun _ => rfl, fun fb ne => ⟨fun _ _ l _ => l, ?_⟩, fun b b' j j' n n' l l' e => ?_, fun b b' j ef n l hf e => ?_, fun b b' ef ef' hf hf' e => ?_, ⟨fun b j n l e => ?_, fun b ef hf e => ?_⟩, ⟨by omega, by omega, fun q h1 h2 => ⟨okz q h1 h2, okz q h1 h2⟩⟩, fun b o q z h => ?_, fun b o q z b' o' q' z' h h' e => ?_, fun b o h => ?_, fun b o h => ?_⟩
    · have le := Loads.size_small (p := p) (sb := sb) fb
      unfold Loads.body at ne le
      split at ne
      · next f hf =>
        obtain ⟨id, i⟩ := Genv.find_funct_ptr_inversion _ _ p _ _ hf
        have : (show List instruction from f.fn_code).length < 2 ^ 14 := of_decide_eq_true (List.all_eq_true.1 s2 _ i)
        rw [hf] at le
        exact Nat.le_trans le (Nat.le_of_lt (Nat.mul_lt_mul_of_pos_left this (by decide)))
      · exact absurd rfl ne
    · obtain ⟨a, a'⟩ := ib n; obtain ⟨c, c'⟩ := ib n'
      have := congrArg BitVec.toNat e
      rw [a', c', W_nat (by omega), W_nat (by omega)] at this
      exact ⟨posToNat_injective (by omega), by omega⟩
    · obtain ⟨a, a'⟩ := ib n; have c := el hf
      have := congrArg BitVec.toNat e
      rw [a', W_nat (by omega), W_nat (by omega)] at this
      omega
    · have g : ∀ x y : Word, x = y → x.toNat = y.toNat := fun _ _ e => congrArg _ e
      have k1 : W (ulay0.int.loc entry) ≠ W (play0.loc (Call.put 0).start) := by decide +kernel
      have k2 : W (ulay0.int.loc entry) ≠ W (play0.loc Call.get.start) := by decide +kernel
      have k3 : W (play0.loc (Call.put 0).start) ≠ W (play0.loc Call.get.start) := by decide +kernel
      have k4 : W (ulay0.int.loc entry) ≠ W (play0.loc Call.rest.start) := by decide +kernel
      have k5 : W (play0.loc (Call.put 0).start) ≠ W (play0.loc Call.rest.start) := by decide +kernel
      have k6 : W (play0.loc Call.get.start) ≠ W (play0.loc Call.rest.start) := by decide +kernel
      rcases eb hf with ⟨rfl, a⟩ | ⟨rfl, a⟩ | ⟨rfl, a⟩ | ⟨rfl, a⟩ <;> rcases eb hf' with ⟨rfl, a'⟩ | ⟨rfl, a'⟩ | ⟨rfl, a'⟩ | ⟨rfl, a'⟩ <;> rw [a, a'] at e <;>
        first | rfl | exact absurd e k1 | exact absurd e k2 | exact absurd e k3 | exact absurd e k4 | exact absurd e k5 | exact absurd e k6 | exact absurd e.symm k1 | exact absurd e.symm k2 | exact absurd e.symm k3 | exact absurd e.symm k4 | exact absurd e.symm k5 | exact absurd e.symm k6
    · obtain ⟨a, a'⟩ := ib n
      have := congrArg BitVec.toNat e
      rw [a', W_nat (by omega)] at this
      omega
    · rcases eb hf with ⟨_, a⟩ | ⟨_, a⟩ | ⟨_, a⟩ | ⟨_, a⟩ <;> rw [a] at e <;> rw [← e] at free0
      · exact code0_starts.1 free0
      · exact code0_starts.2.1 free0
      · exact code0_starts.2.2.1 free0
      · exact code0_starts.2.2.2 free0
    · obtain ⟨a1, a2, a3, a4⟩ := pm h
      rcases a4 with ⟨_, a4⟩ | ⟨_, a4⟩ <;> rw [a4] <;> refine ⟨a1, ?_, ?_, .inr ?_⟩ <;> omega
    · obtain ⟨a1, a2, a3, a4⟩ := pm h; obtain ⟨c1, c2, c3, c4⟩ := pm h'
      rcases a4 with ⟨a5, a4⟩ | ⟨a5, a4⟩ <;> rcases c4 with ⟨c5, c4⟩ | ⟨c5, c4⟩ <;> rw [a4, c4] at e
      · exact ⟨Option.some.inj (a5.symm.trans c5), by omega⟩
      · omega
      · omega
      · exact ⟨posToNat_injective (by omega), by omega⟩
    all_goals
      obtain ⟨a1, a2, a3, a4⟩ := pm h
      exact decide_eq_true (by
        have x := at_nat (adr := adrK p) (b := b) a1 (by rcases a4 with ⟨_, a4⟩ | ⟨_, a4⟩ <;> rw [a4] <;> omega)
        rcases a4 with ⟨_, a4⟩ | ⟨_, a4⟩ <;> rw [a4] at x
        · exact .inr (.inl (by omega))
        · exact .inr (.inr (by omega)))
  have R := Loads.load_plan Ck.covered ld hm hs P back fa
  have cs : ∀ {a}, Loads.code p sb (baseK p) (fun _ j => j) (adrK p) a ≠ none → KV + 2 ^ 28 ≤ a.toNat ∧ a.toNat + 16 ≤ KV + 2 ^ 29 := fun {a} h => by
    cases c : Loads.code p sb (baseK p) (fun _ j => j) (adrK p) a with
    | none => exact absurd c h
    | some x =>
      obtain ⟨b, j, a3, l, ne⟩ := Loads.code_at ld P c
      obtain ⟨a, a'⟩ := ib ne
      rw [a3, a', W_nat (by omega)]; omega
  -- the bytes of the page tables
  have far : ∀ q : Nat, KV + 16760832 ≤ q → q < KV + 16773120 → Loads.start m0 (adrK p) restK (W q) = restK (W q) := fun q h1 h2 => Loads.start_bg fun b o h e => by
    obtain ⟨a1, a2, a3, a4⟩ := pm h
    have e := congrArg BitVec.toNat e
    rw [W_nat (by omega)] at e
    have x := at_nat (adr := adrK p) (b := b) a1 (by rcases a4 with ⟨_, a4⟩ | ⟨_, a4⟩ <;> rw [a4] <;> omega)
    rcases a4 with ⟨_, a4⟩ | ⟨_, a4⟩ <;> rw [a4] at x <;> omega
  refine ⟨codeK ex (Loads.code p sb (baseK p) (fun _ j => j) (adrK p)), ⟨⟨fun r => if r = rsp then W (ulay0.hi - 8) else 0, ⟨false, false, false, false⟩, Loads.start m0 (adrK p) restK⟩, false, W Trap.Entry.kcr3, Loads.C p sb (baseK p) (fun _ j => j) sb Ptrofs.zero, none, ⟨true, none, []⟩⟩,
    okK N, okK N, sb, _, _, _, _, _, m0, adrK p, ⟨R, rfl, rfl, rfl, W_nat (by decide), tab2, fun k h1 h2 => ?_, ⟨fun a h => ?_, fun a h => ?_, fun a h => ?_⟩, fun a o n h => ?_, fun q i h => ?_, fun q i h => ?_, fun a ef h => ?_, fun a h => ?_, by omega, Nat.le_refl _, by decide, fun b h => if_pos h, ?_⟩, rfl, ?_, fun a x h => ?_⟩
  · refine (OneCpu.rdN_congr 8 (KV + 8 * k) fun j l => far _ (by omega) (by omega)).trans ?_
    rw [show KV + 8 * k = 8 * (KV / 8 + k) by omega]
    refine (restK_word (by omega)).trans ?_
    rw [if_neg (by omega), if_pos (by omega)]; exact congrArg _ (by omega)
  · have := of_decide_eq_true h; omega
  · have := of_decide_eq_true h; omega
  · obtain ⟨h1, h2⟩ := cs h; exact ⟨Nat.le_trans (Nat.le_add_right _ _) h1, Nat.le_trans h2 (Nat.add_le_add_left (by decide) _)⟩
  · have := cs (a := a) (by rw [h]; nofun)
    have ne : ex a = none := by
      cases q : ex a with
      | none => rfl
      | some x => have := (fex a (by rw [q]; nofun)).2; omega
    unfold codeK
    rw [code0_no (.inr (by omega))]; dsimp only; rw [ne]; dsimp only; rw [h]; rfl
  · obtain ⟨o, e, co⟩ := OneCpu.placed0.1 q i h
    exact ⟨o, e, by unfold codeK; rw [co]⟩
  · unfold codeK; rw [OneCpu.placed0.2 q i h]
  · obtain ⟨b, a1, hf⟩ := Loads.gate_no h
    rw [a1]
    have e1 : putF ≠ userF := fun e => by injection e with _ e; exact put_user ▸ e
    have e2 : getF ≠ userF := fun e => by injection e with _ e; exact get_user ▸ e
    have e3 : getF ≠ putF := fun e => by injection e with _ e; exact get_put ▸ e
    have e4 : restF ≠ userF := fun e => by injection e with _ e; exact rest_user ▸ e
    have e5 : restF ≠ putF := fun e => by injection e with _ e; exact rest_put ▸ e
    have e6 : restF ≠ getF := fun e => by injection e with _ e; exact rest_get ▸ e
    rcases eb hf with ⟨rfl, a⟩ | ⟨rfl, a⟩ | ⟨rfl, a⟩ | ⟨rfl, a⟩ <;> rw [a]
    · exact ⟨fun _ => rfl, fun e => absurd e.symm e1, fun e => absurd e.symm e2, fun e => absurd e.symm e4⟩
    · exact ⟨fun e => absurd e e1, fun _ => rfl, fun e => absurd e.symm e3, fun e => absurd e.symm e5⟩
    · exact ⟨fun e => absurd e e2, fun e => absurd e e3, fun _ => rfl, fun e => absurd e.symm e6⟩
    · exact ⟨fun e => absurd e e4, fun e => absurd e e5, fun e => absurd e e6, fun _ => rfl⟩
  · have := of_decide_eq_true h
    have ht : ulay0.int.top = Trap.Entry.lay0.top := rfl
    have hs : ulay0.ksp = KV + 2097152 := rfl
    have h3 : ulay0.int.top ≤ KV + 2097152 := by decide
    exact decide_eq_false (by omega)
  · unfold codeK
    rw [free0]
    dsimp only
    rw [exs]
    dsimp only
    rw [R.gates.stop.1]; rfl
  · have z0 : (bvp Ptrofs.zero).toNat = 0 := by rw [show bvp Ptrofs.zero = 0#64 from bv_zero (n := 64)]; rfl
    show Loads.C p sb (baseK p) (fun _ j => j) sb Ptrofs.zero = _
    unfold Loads.C Loads.before; rw [z0]; rfl
  · unfold codeK
    rw [(fex a (by rw [h]; nofun)).1]; dsimp only; rw [h]
/-- nothing else in memory -/
theorem can_boot0 [End] (free0 : OneCpu.code0 stop = none) (free1 : stop.toNat < KV + 2 ^ 28 ∨ KV + 2 ^ 29 ≤ stop.toNat) (fa : Fair p) (Ck : Checks cf N img p) (ld : Loads.loadable p = true) (sm : small p = true) (hN : N ≤ 4096) : ∃ code b, Booted X2 ulay0 play0 code p N b ∧ b.port = ⟨true, none, []⟩ := by
  obtain ⟨code, b, rd, wr, sb, sym, ent, C, cc, gate, m0, adr0, B, pt, _⟩ := can_boot (ex := fun _ => none) (fun a h => absurd rfl h) rfl free0 free1 fa Ck ld sm hN
  exact ⟨code, b, ⟨_, rd, wr, sb, sym, ent, C, cc, gate, m0, adr0, B⟩, pt⟩
end
theorem smallR (img : Nat → Nat) : okR small (X86.Asmgen.transf_program (L9 img)) = true := by kernel_true
theorem Opt.smallR (img : Nat → Nat) : okR small (X86.Asmgen.transf_program (L9 img)) = true := by kernel_true
theorem skewR (img : Nat → Nat) : okR skew (X86.Asmgen.transf_program (L9 img)) = true := by kernel_true
theorem Opt.skewR (img : Nat → Nat) : okR skew (X86.Asmgen.transf_program (L9 img)) = true := by kernel_true
/-- **The kernel may return to any address at its end**: the frame of its start function has 24 bytes -/
theorem kernel_fair [End] (img : Nat → Nat) : Fair (kernelAsm img) := .inr (okR_ok (skewR img) (asm_is img))
theorem Opt.kernel_fair [End] (img : Nat → Nat) : Fair (Opt.kernelAsm img) := .inr (okR_ok (Opt.skewR img) (Opt.asm_is img))
/-- **For every image, and every address `stop` where no instruction of the kernel is, there is a start**: memory, addresses and code as `Booted` asks for them, with `stop` on the stack as the address where the kernel ends -/
theorem kernel_boots [End] (img : Nat → Nat) (free0 : OneCpu.code0 stop = none) (free1 : stop.toNat < KV + 2 ^ 28 ∨ KV + 2 ^ 29 ≤ stop.toNat) : ∃ code b, Booted X2 ulay0 play0 code (kernelAsm img) 496 b ∧ b.port = ⟨true, none, []⟩ := can_boot0 free0 free1 (kernel_fair img) (kernel_checks img) (okR_ok (loadableR img) (asm_is img)) (okR_ok (smallR img) (asm_is img)) (by decide)
theorem Opt.kernel_boots [End] (img : Nat → Nat) (free0 : OneCpu.code0 stop = none) (free1 : stop.toNat < KV + 2 ^ 28 ∨ KV + 2 ^ 29 ≤ stop.toNat) : ∃ code b, Booted X2 ulay0 play0 code (Opt.kernelAsm img) 464 b ∧ b.port = ⟨true, none, []⟩ := can_boot0 free0 free1 (Opt.kernel_fair img) (Opt.kernel_checks img) (okR_ok (Opt.loadableR img) (Opt.asm_is img)) (okR_ok (Opt.smallR img) (Opt.asm_is img)) (by decide)

/-! ## The running kernel -/
/-- **What is proved of a machine that begins in the state `b0`**: after any run, in which `user` has been entered fewer than 2^64 times: it has come to its end, or no step can fail and there is a next one; a program runs again after finitely many steps, or the end comes, or the kernel waits for the port (`Waits`), with a character to write or because all programs sleep;
    if a program runs, the bytes show a state of the running system of `Trap.lean`, reached from `boot` by a history in which `w` is written and read, and that has gone over the wire; and at the end, when compiled code has returned to the address `stop` that was on the stack in `b0`, no process is left, and eax is 0 -/
def Works [End] (X : X86.PMem) (img : Nat → Nat) (u : Trap.Entry.UserCode.ULay) (y : Trap.Entry.Port.PLay) (code : XCode) (b0 : Proc) : Prop := ∀ n b, Runs u code b0 n b → n < 2 ^ 64 →
  (Ended b ∨ ¬ OneCpu.Go u code b none ∧ ∃ b', OneCpu.Go u code b (some b')) ∧ OneCpu.Leads u code (fun b' => b'.prog.isSome ∨ Ended b' ∨ Waits y b') b ∧
  (∀ f, b.prog = some f → ∃ m1 m w, Trap.Boots 0 X (Trap.image 0 img) pc m1 ∧ Trap.Talk 0 m1 m w ∧ Trap.Reached 0 X (Trap.image 0 img) m ∧ Visible X u b m ∧ b.port.wire = b0.port.wire ++ (w.map Prod.snd).filterMap Trap.Entry.Port.onWire) ∧
  (Ended b → (b.st.g 0).setWidth 32 = 0 ∧ ∃ m1 m w, Trap.Boots 0 X (Trap.image 0 img) pc m1 ∧ Trap.Talk 0 m1 m w ∧ (∀ q, ¬ live 0 m.h q) ∧ nfree 0 m.h = 256 ∧ b.port.wire = b0.port.wire ++ (w.map Prod.snd).filterMap Trap.Entry.Port.onWire)
section
variable {img : Nat → Nat} {X : X86.PMem} {u : Trap.Entry.UserCode.ULay} {y : Trap.Entry.Port.PLay} {code : XCode} {b0 : Proc}
theorem Checks.works [End] {cf N p} (Ck : Checks cf N img p) (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (B : Booted X u y code p N b0) : Works X img u y code b0 := fun n b R big =>
  ⟨never_fails Ck hi B R big, comes_back Ck hi B R (Nat.le_of_lt big), fun f h => program_runs Ck hi B R (Nat.le_of_lt big) h, at_the_end Ck hi B R (Nat.le_of_lt big)⟩
/-- **The running kernel, on one processor, from its first instruction on**, wherever it is loaded, for every image, with 496 bytes of stack -/
theorem kernel_works [End] (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (B : Booted X u y code (kernelAsm img) 496 b0) : Works X img u y code b0 := (kernel_checks img).works hi B
/-- ... and compiled with CompCert's optimizations, with 464 bytes -/
theorem Opt.kernel_works [End] (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (B : Booted X u y code (Opt.kernelAsm img) 464 b0) : Works X img u y code b0 := (Opt.kernel_checks img).works hi B
end
end KernelRuns
#print axioms KernelRuns.kernel_works
#print axioms KernelRuns.Opt.kernel_works
#print axioms KernelRuns.kernel_boots
#print axioms KernelRuns.Opt.kernel_boots
