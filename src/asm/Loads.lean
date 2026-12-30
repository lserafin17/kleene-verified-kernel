-- SPDX-License-Identifier: LicenseRef-INRIA-CompCert
/-
  Every compiled program can be loaded: there are addresses for its functions, its instructions, its data and its stack, and a state of the processor, for which all hypotheses of `on_ready` in `PlainWorld.lean` hold.

  `can_load` constructs them, for every program that passes two computed checks (`covered`, and `loadable`: it isn't too big, and labels exist).  Data are below 2^52, the stack ends at 2^59, and code is from 2^60 on, where the processor may not write.
  Real addresses are smaller and chosen by a linker; `can_load` is here to show that nothing impossible is asked.

  `Plan` says when a choice of addresses is possible, whoever makes it: `base` where each function begins, `off` how many bytes behind that each of its instructions is, `adr0` where data are.  `load_in`: then all hypotheses about code, data and external functions hold in every memory that contains the static data; `load_plan`: there is such a memory.
  `Linked.lean` uses this for the addresses in a finished file, where instructions have different lengths; `can_load` and `KernelBoots.lean` count one byte for each.

  This file depends on code under INRIA's non-commercial license (see ../README.md).
-/
import PlainWorld
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option autoImplicit false
set_option linter.deprecated false
namespace Loads
open CompCert4Lean CompCert4Lean.Lib CompCert4Lean.Lib.Integers CompCert4Lean.Common CompCert4Lean.Common.Values CompCert4Lean.Common.Memory CompCert4Lean.Common.Memtype
open CompCert4Lean.Common.Globalenvs
open CompCert4Lean.X86.Asm (instruction)
open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open Machine Lower PlainCalls PlainWorld

/-! ## The check -/
/-- the label to which an instruction jumps is in the function -/
def known (c : List instruction) : instruction → Bool
  | .Pjmp_l l | .Pjcc _ l => (X86.Asm.label_pos l .Z0 c).isSome
  | _ => true
/-- static data are zeros and 64-bit numbers, these at multiples of 8, and end before 2^32; `o` is where they begin -/
def data : Nat → List AST.init_data → Bool
  | o, [] => decide (o < 2 ^ 32)
  | o, .Init_space n :: l => data (o + (intOfZ n).toNat) l
  | o, .Init_int64 _ :: l => decide (o % 8 = 0) && data (o + 8) l
  | _, _ => false
theorem data_ok : ∀ {l : List AST.init_data} {o : Nat}, data o l = true → intOfZ (AST.init_data_list_size l) + o < 2 ^ 32 ∧ (∀ z, intOfZ z = o → Genv.init_data_list_aligned z l) ∧ ∀ i q, AST.init_data.Init_addrof i q ∉ l
  | [], o, h => ⟨by have := of_decide_eq_true h; show (0 : _root_.Int) + o < _; omega, fun _ _ => trivial, fun _ _ => nofun⟩
  | .Init_space n :: l, o, h => by
    obtain ⟨a, b, c⟩ := data_ok (show data (o + (intOfZ n).toNat) l = true from h)
    have e : intOfZ (AST.init_data_size (.Init_space n)) = (intOfZ n).toNat := by
      show intOfZ (ZArith.BinInt.Z.max n .Z0) = _
      have z : intOfZ .Z0 = 0 := rfl
      unfold ZArith.BinInt.Z.max; split <;> (simp only [z] at *; omega)
    refine ⟨?_, fun z hz => ⟨⟨z, intOfZ_injective (by rw [zmul]; show _ = 1 * intOfZ z; omega)⟩, b _ (by rw [zadd, e]; omega)⟩, fun i q m => by cases m with | tail _ m => exact c i q m⟩
    show intOfZ (ZArith.BinInt.Z.add _ (AST.init_data_list_size l)) + _ < _
    rw [zadd, e]; omega
  | .Init_int64 n :: l, o, h => by
    have h : (decide (o % 8 = 0) && data (o + 8) l) = true := h
    rw [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨a, b, c⟩ := data_ok h.2
    have e : intOfZ (AST.init_data_size (.Init_int64 n)) = 8 := rfl
    refine ⟨?_, fun z hz => ⟨⟨zOfInt (intOfZ z / 8), intOfZ_injective (by rw [zmul, intOfZ_zOfInt]; show _ = (8 : _root_.Int) * _; omega)⟩, b _ (by rw [zadd, e]; omega)⟩, fun i q m => by cases m with | tail _ m => exact c i q m⟩
    show intOfZ (ZArith.BinInt.Z.add _ (AST.init_data_list_size l)) + _ < _
    rw [zadd, e]; omega
  | .Init_int8 _ :: _, _, h | .Init_int16 _ :: _, _, h | .Init_int32 _ :: _, _, h | .Init_float32 _ :: _, _, h | .Init_float64 _ :: _, _, h | .Init_addrof _ _ :: _, _, h => by cases h
def okSize (d : AST.ident × AST.globdef X86.Asm.fundef Unit) : Bool := match d.2 with
  | .Gfun (.Internal f) => decide ((show List instruction from f.fn_code).length < 2 ^ 28) && (show List instruction from f.fn_code).all (known f.fn_code)
  | .Gfun (.External _) => true
  | .Gvar v => data 0 v.gvar_init
/-- **the program isn't too big, every label exists, and static data have the form that the printer covers** -/
def loadable (p : X86.Asm.program) : Bool := decide (p.prog_defs.length < 2 ^ 20) && p.prog_defs.all okSize && p.prog_defs.any fun d => decide (posToNat d.1 = posToNat p.prog_main)

/-! ## Blocks -/
theorem succ_nat (b : positive) : posToNat (PArith.BinPos.Pos.succ b) = posToNat b + 1 := PArith.BinPos.Pos.posToNat_succ b
/-- every block below the next one has a definition -/
theorem defs_all {F V : Type} : ∀ (l : List (AST.ident × AST.globdef F V)) (ge : Genv.t F V), (∀ b, posToNat b < posToNat ge.genv_next → ∃ g, Genv.find_def ge b = some g) →
    posToNat (Genv.add_globals ge l).genv_next = posToNat ge.genv_next + l.length ∧ ∀ b, posToNat b < posToNat (Genv.add_globals ge l).genv_next → ∃ g, Genv.find_def (Genv.add_globals ge l) b = some g
  | [], ge, h => ⟨rfl, h⟩
  | d :: l, ge, h => by
    have e : posToNat (Genv.add_global ge d).genv_next = posToNat ge.genv_next + 1 := succ_nat _
    have := defs_all l (Genv.add_global ge d) fun b k => by
      by_cases q : b = ge.genv_next
      · subst q; exact ⟨d.2, Maps.PTree.gss _ _ _⟩
      · have ne : posToNat b ≠ posToNat ge.genv_next := fun e => q (posToNat_injective e)
        obtain ⟨g, k⟩ := h b (by omega)
        exact ⟨g, (Maps.PTree.gso _ _ q).trans k⟩
    refine ⟨?_, this.2⟩
    rw [show Genv.add_globals ge (d :: l) = Genv.add_globals (Genv.add_global ge d) l from rfl, this.1, e, List.length_cons]; omega
section
variable {p : X86.Asm.program} {m0 : mem}
theorem blocks (hm : Genv.init_mem p = some m0) : posToNat m0.nextblock = 1 + p.prog_defs.length ∧ ∀ b, Mem.valid_block m0 b → ∃ g, Genv.find_def (Ge p) b = some g := by
  have a := defs_all p.prog_defs (Genv.empty_genv X86.Asm.fundef Unit p.prog_public) fun b h => absurd h (by have := posToNat_positive b; show ¬ _ < 1; omega)
  have e : (Ge p).genv_next = m0.nextblock := Genv.init_mem_genv_next _ _ p m0 hm
  rw [← e]
  exact ⟨a.1, fun b v => a.2 b (by have v : posToNat b < posToNat m0.nextblock := v; rw [← e] at v; exact v)⟩
/-- blocks are small, and begin at 0 -/
theorem perms (k : loadable p = true) (hm : Genv.init_mem p = some m0) {b} {o : _root_.Int} {q z} (h : Mem.perm m0 b (zOfInt o) q z) : 0 < posToNat b ∧ posToNat b ≤ 2 ^ 20 ∧ 0 ≤ o ∧ o < 2 ^ 32 := by
  unfold loadable at k
  simp only [Bool.and_eq_true, decide_eq_true_eq] at k
  obtain ⟨⟨k1, k2⟩, _⟩ := k
  obtain ⟨n, d⟩ := blocks hm
  have v : Mem.valid_block m0 b := Mem.perm_valid_block _ _ _ _ _ h
  have v' : posToNat b < posToNat m0.nextblock := v
  refine ⟨posToNat_positive b, by omega, ?_⟩
  obtain ⟨g, e⟩ := d b v
  have G := Genv.init_mem_characterization_gen _ _ p m0 hm b g e
  obtain ⟨id, i⟩ := Genv.find_def_inversion _ _ p b g e
  cases g with
  | Gfun f =>
    have := (G.2 _ _ _ h).1
    have := congrArg intOfZ this
    rw [intOfZ_zOfInt] at this
    have : o = 0 := this
    omega
  | Gvar w =>
    obtain ⟨⟨a, c⟩, _⟩ := G.2.1 _ _ _ h
    have a : 0 ≤ intOfZ (zOfInt o) := a
    have c : intOfZ (zOfInt o) < intOfZ (AST.init_data_list_size w.gvar_init) := c
    rw [intOfZ_zOfInt] at a c
    have := (data_ok (List.all_eq_true.1 k2 _ i : data 0 w.gvar_init = true)).1
    omega

/-! ## Addresses -/
variable (p) (sb : Values.block) (base : Values.block → Nat) (off : Values.block → Nat → Nat) (adr0 : Values.block → Word)
def body (fb : Values.block) : List instruction := match Genv.find_funct_ptr (Ge p) fb with | some (.Internal f) => f.fn_code | _ => []
/-- how many of the processor's instructions there are for one of CompCert's -/
def len (first : Bool) (i : instruction) : Nat := (((frame (fun _ => 0) first i).orElse fun _ => lower (fun _ => 0) (fun _ => some 0) i).getD []).length
def before (fb : Values.block) (k : Nat) : Nat := (((body p fb).take k).map (len (decide (fb = sb)))).sum
/-- all of a function's -/
def size (fb : Values.block) : Nat := before p sb fb (body p fb).length
/-- where instructions are: `base` says where each function begins, and `off` how many bytes behind that its instruction `j` is -/
def C (fb : Values.block) (o : ptrofs) : Word := W (base fb + off fb (before p sb fb (bvp o).toNat))
def sym (id : AST.ident) : Word := match Genv.find_symbol (Ge p) id with | some b => adr0 b | none => 0
def ent (id : AST.ident) : Word := match Genv.find_symbol (Ge p) id with | some b => C p sb base off b Ptrofs.zero | none => 0
def lab (fb : Values.block) (l : X86.Asm.label) : Option Word := (X86.Asm.label_pos l .Z0 (body p fb)).map fun q => C p sb base off fb (Ptrofs.repr q)
def ops (fb : Values.block) (i : instruction) : List Op := ((frame (ent p sb base off) (decide (fb = sb)) i).orElse fun _ => lower (sym p adr0) (lab p sb base off fb) i).getD []
/-- the instructions of a function -/
def flat (fb : Values.block) : List Op := (body p fb).flatMap (ops p sb base off adr0 fb)
open Classical in
noncomputable def code : Code := fun a => if h : ∃ x : Values.block × Nat, x.2 < (flat p sb base off adr0 x.1).length ∧ a = W (base x.1 + off x.1 x.2) then ((flat p sb base off adr0 (choose h).1)[(choose h).2]?).map fun o => (o, W (base (choose h).1 + off (choose h).1 ((choose h).2 + 1))) else none
open Classical in
noncomputable def gate : Word → Option AST.external_function := fun a => if h : ∃ x : Values.block × AST.external_function, a = W (base x.1) ∧ Genv.find_funct_ptr (Ge p) x.1 = some (.External x.2) then some (choose h).2 else none
/-- **A choice of addresses that is possible**: `base` for functions, each with `room` bytes for its instructions, which lie one behind the other as `off` says, and `adr0` for data; the stack is below `top`; and `rd` and `wr` say where the processor may read and write -/
structure Plan [End] (m0 : mem) (top N : Nat) (rd wr : Word → Bool) (room : Values.block → Nat) : Prop where
  zero : ∀ fb, off fb 0 = 0
  fits : ∀ fb, body p fb ≠ [] → (∀ i j, i < j → j ≤ size p sb fb → off fb i < off fb j) ∧ off fb (size p sb fb) ≤ room fb
  apart : ∀ b b' j j', body p b ≠ [] → body p b' ≠ [] → j < room b → j' < room b' → W (base b + j) = W (base b' + j') → b = b' ∧ j = j'
  outside : ∀ b b' j ef, body p b ≠ [] → j < room b → Genv.find_funct_ptr (Ge p) b' = some (.External ef) → W (base b + j) ≠ W (base b')
  gates : ∀ b b' ef ef', Genv.find_funct_ptr (Ge p) b = some (.External ef) → Genv.find_funct_ptr (Ge p) b' = some (.External ef') → W (base b) = W (base b') → ef = ef'
  stop : (∀ b j, body p b ≠ [] → j < room b → W (base b + j) ≠ End.stop) ∧ ∀ b ef, Genv.find_funct_ptr (Ge p) b = some (.External ef) → W (base b) ≠ End.stop
  zone : Zone rd wr top N
  inside : ∀ b (o : _root_.Int) q z, Mem.perm m0 b (zOfInt o) q z → 0 ≤ o ∧ 0 < (adr0 b).toNat + o ∧ (adr0 b).toNat + o + 1 < 2 ^ 64 ∧ ((adr0 b).toNat + o < (top : _root_.Int) - N - 16 ∨ (top : _root_.Int) ≤ (adr0 b).toNat + o)
  same : ∀ b (o : _root_.Int) q z b' (o' : _root_.Int) q' z', Mem.perm m0 b (zOfInt o) q z → Mem.perm m0 b' (zOfInt o') q' z' → (adr0 b).toNat + o = (adr0 b').toNat + o' → b = b' ∧ o = o'
  rd_ : ∀ b (o : _root_.Int), Mem.perm m0 b (zOfInt o) .Cur .Readable → rd (at_ adr0 b o) = true
  wr_ : ∀ b (o : _root_.Int), Mem.perm m0 b (zOfInt o) .Cur .Writable → wr (at_ adr0 b o) = true
variable {p} {sb} {base} {off} {adr0}
section
variable {top N : Nat} {rd wr : Word → Bool} {room : Values.block → Nat} {bg : Word → BitVec 8}
theorem flat_body {fb : Values.block} {j : Nat} (h : j < (flat p sb base off adr0 fb).length) : body p fb ≠ [] := fun e => by
  unfold flat at h; rw [e] at h; exact absurd h (Nat.not_lt_zero _)
theorem code_no {a : Word} {x} (h : code p sb base off adr0 a = some x) : ∃ fb j, a = W (base fb + off fb j) ∧ j < (flat p sb base off adr0 fb).length := by
  unfold code at h
  split at h
  · next e => exact ⟨_, _, e.choose_spec.2, e.choose_spec.1⟩
  · cases h
theorem gate_no {a : Word} {ef} (h : gate p base a = some ef) : ∃ b, a = W (base b) ∧ Genv.find_funct_ptr (Ge p) b = some (.External ef) := by
  unfold gate at h
  split at h
  · next e => cases h; exact ⟨_, e.choose_spec⟩
  · cases h
/-- the number of instructions doesn't depend on the addresses -/
theorem len_ops {fb : Values.block} {i : instruction} (k : known (body p fb) i = true) : (ops p sb base off adr0 fb i).length = len (decide (fb = sb)) i := by
  unfold ops len
  generalize decide (fb = sb) = d
  cases i <;> try rfl
  all_goals first
    | (cases d <;> rfl)
    | (unfold known at k; dsimp only at k; obtain ⟨q, e⟩ := Option.isSome_iff_exists.1 k
       simp only [PlainCalls.frame, lower, lab, e, Option.map_some, Option.orElse]; first | rfl | (cases Lower.cond _ <;> rfl))
    | (simp only [PlainCalls.frame, lower, Option.orElse]; cases Lower.cond _ <;> rfl)
theorem len_small (d : Bool) (i : instruction) : len d i ≤ 4 := by
  unfold len
  cases i <;> first
    | exact Nat.zero_le _
    | exact Nat.succ_le_succ (Nat.zero_le _)
    | (simp only [PlainCalls.frame, lower]; cases Lower.cond _ <;> simp; done)
    | (cases d <;> simp [PlainCalls.frame, lower]; done)
theorem sum_small (d : Bool) : ∀ l : List instruction, (l.map (len d)).sum ≤ 4 * l.length
  | [] => Nat.le_refl _
  | i :: l => by have := sum_small d l; have := len_small d i; simp only [List.map_cons, List.sum_cons, List.length_cons]; omega
theorem flat_len {fb : Values.block} : ∀ l : List instruction, (∀ i ∈ l, known (body p fb) i = true) → (l.flatMap (ops p sb base off adr0 fb)).length = (l.map (len (decide (fb = sb)))).sum
  | [], _ => rfl
  | i :: l, h => by rw [List.flatMap_cons, List.length_append, flat_len l fun x m => h x (List.mem_cons_of_mem _ m), len_ops (h i List.mem_cons_self)]; rfl
/-- the instructions of a function in the order of their addresses: there are as many as `size` says -/
theorem flat_size {fb : Values.block} (kn : ∀ i ∈ body p fb, known (body p fb) i = true) : (flat p sb base off adr0 fb).length = size p sb fb := by
  unfold flat size before; rw [List.take_length]; exact flat_len _ kn
theorem before_le (fb : Values.block) (k : Nat) : before p sb fb k ≤ size p sb fb := by
  unfold size before
  rw [List.take_length]
  conv => rhs; rw [← List.take_append_drop k (body p fb), List.map_append, List.sum_append]
  exact Nat.le_add_right _ _
theorem size_small (fb : Values.block) : size p sb fb ≤ 4 * (body p fb).length := by unfold size before; rw [List.take_length]; exact sum_small _ _
/-- all instructions of a function have room -/
theorem Plan.short [End] (P : Plan p sb base off adr0 m0 top N rd wr room) {fb : Values.block} (kn : ∀ i ∈ body p fb, known (body p fb) i = true) (ne : body p fb ≠ []) {j : Nat} (l : j < (flat p sb base off adr0 fb).length) : off fb j < room fb := by
  rw [flat_size kn] at l
  obtain ⟨a, b⟩ := P.fits fb ne
  exact Nat.lt_of_lt_of_le (a _ _ l (Nat.le_refl _)) b
theorem code_is [End] (P : Plan p sb base off adr0 m0 top N rd wr room) (kn : ∀ fb, ∀ i ∈ body p fb, known (body p fb) i = true) {fb : Values.block} {j : Nat} {o : Op} (e : (flat p sb base off adr0 fb)[j]? = some o) : code p sb base off adr0 (W (base fb + off fb j)) = some (o, W (base fb + off fb (j + 1))) := by
  have l := (List.getElem?_eq_some_iff.1 e).1
  have ex : ∃ x : Values.block × Nat, x.2 < (flat p sb base off adr0 x.1).length ∧ W (base fb + off fb j) = W (base x.1 + off x.1 x.2) := ⟨(fb, j), l, rfl⟩
  unfold code
  rw [dif_pos ex]
  obtain ⟨d, c⟩ := Classical.choose_spec ex
  have n := flat_body l; have n' := flat_body d
  obtain ⟨e1, e2⟩ := P.apart _ _ _ _ n n' (P.short (kn _) n l) (P.short (kn _) n' d) c
  rw [← e1] at e2 d ⊢
  have e3 : j = (Classical.choose ex).2 := by
    have g := (P.fits fb n).1
    rw [flat_size (kn _)] at l d
    rcases Nat.lt_trichotomy j (Classical.choose ex).2 with h | h | h
    · have := g _ _ h (Nat.le_of_lt d); omega
    · exact h
    · have := g _ _ h (Nat.le_of_lt l); omega
  rw [← e3, e]; rfl
theorem at_flat [End] (P : Plan p sb base off adr0 m0 top N rd wr room) (kn : ∀ fb, ∀ i ∈ body p fb, known (body p fb) i = true) {fb : Values.block} : ∀ (l pre post : List Op), flat p sb base off adr0 fb = pre ++ l ++ post → Machine.At (code p sb base off adr0) (W (base fb + off fb pre.length)) l (W (base fb + off fb (pre.length + l.length)))
  | [], _, _, _ => rfl
  | o :: l, pre, post, e => by
    refine ⟨_, code_is P kn (o := o) (by rw [e]; simp), ?_⟩
    have := at_flat P kn l (pre ++ [o]) post (by rw [e]; simp)
    rw [List.length_append, List.length_singleton] at this
    rw [show pre.length + (o :: l).length = pre.length + 1 + l.length by rw [List.length_cons]; omega]
    exact this
/-- a covered instruction is translated, if its label exists -/
theorem plain_known {ent sy : AST.ident → Word} {d : Bool} {la : X86.Asm.label → Option Word} {i : instruction} (pl : plain i = true) (kn : ∀ l, (i = .Pjmp_l l ∨ ∃ c, i = .Pjcc c l) → (la l).isSome) : PlainCalls.frame ent d i = none ∧ ∃ l, lower sy la i = some l := by
  cases i with
  | Pjmp_l l => obtain ⟨t, e⟩ := Option.isSome_iff_exists.1 (kn l (.inl rfl)); exact ⟨rfl, [.jmp t], by simp only [lower, e, Option.map_some]⟩
  | Pjcc c l =>
    obtain ⟨t, e⟩ := Option.isSome_iff_exists.1 (kn l (.inr ⟨c, rfl⟩))
    refine ⟨rfl, ?_⟩
    simp only [lower, e, Option.map_some]
    cases c <;> first | exact ⟨_, rfl⟩ | cases pl
  | Pcmov c => cases c <;> first | exact ⟨rfl, _, rfl⟩ | cases pl
  | Psetcc c => cases c <;> first | exact ⟨rfl, _, rfl⟩ | cases pl
  | _ => first | exact ⟨rfl, _, rfl⟩ | cases pl
/-- **the instructions lie where `C` says** -/
theorem at_ops [End] (P : Plan p sb base off adr0 m0 top N rd wr room) (kn : ∀ fb, ∀ i ∈ body p fb, known (body p fb) i = true) {fb : Values.block} {f : X86.Asm.function} {o : ptrofs} {i : instruction} (sm : (body p fb).length < 2 ^ 28) (hf : Genv.find_funct_ptr (Ge p) fb = some (.Internal f))
    (hi : X86.Asm.find_instr (Ptrofs.unsigned o) f.fn_code = some i) : Machine.At (code p sb base off adr0) (C p sb base off fb o) (ops p sb base off adr0 fb i) (C p sb base off fb (Ptrofs.add o Ptrofs.one)) := by
  have eb : body p fb = f.fn_code := by unfold body; rw [hf]
  have g : (body p fb)[(bvp o).toNat]? = some i := by rw [eb]; exact (Lower.Calls.find_nth _ _ _ (show intOfZ (Ptrofs.unsigned o) = _ from un_bv (n := 64) o)).symm.trans hi
  generalize ek : (bvp o).toNat = k at g
  obtain ⟨lt, gi⟩ := List.getElem?_eq_some_iff.1 g
  have nx : (bvp (Ptrofs.add o Ptrofs.one)).toNat = k + 1 := by rw [Lower.Calls.next_place o (k := k) (by rw [← ek]; simp), W_nat (by omega)]
  have tk : (body p fb).take (k + 1) = (body p fb).take k ++ [i] := by rw [List.take_add_one, g]; rfl
  have split : body p fb = (body p fb).take k ++ [i] ++ (body p fb).drop (k + 1) := by rw [← tk, List.take_append_drop]
  have l1 := flat_len (p := p) (sb := sb) (base := base) (off := off) (adr0 := adr0) (fb := fb) ((body p fb).take k) fun x m => kn fb x (List.mem_of_mem_take m)
  have := at_flat P kn (fb := fb) (ops p sb base off adr0 fb i) (((body p fb).take k).flatMap (ops p sb base off adr0 fb)) (((body p fb).drop (k + 1)).flatMap (ops p sb base off adr0 fb)) (by unfold flat; exact (congrArg (List.flatMap (ops p sb base off adr0 fb)) split).trans (by simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]))
  unfold C before
  rw [ek, nx, tk, List.map_append, List.sum_append, ← l1]
  rw [len_ops (kn fb i (List.mem_of_getElem? g))] at this
  simpa using this
end

/-! ## Memory -/
variable (p) in
/-- some byte that belongs to what is in memory -/
theorem some_byte (adr : Values.block → Word) (c : Memdata.memval) : ∃ y, Reads adr c y := by
  cases c with
  | Undef => exact ⟨0, trivial⟩
  | Byte b => exact ⟨_, rfl⟩
  | Fragment v q k =>
    have : ∃ x, Holds adr v x := by
      cases v with
      | Vundef => exact ⟨0, trivial⟩
      | Vint n => exact ⟨(bi n).setWidth 64, low _⟩
      | Vlong n => exact ⟨_, rfl⟩
      | Vfloat f => exact ⟨_, rfl⟩
      | Vsingle f => exact ⟨(bi (Floats.Float32.to_bits f)).setWidth 64, low _⟩
      | Vptr b o => exact ⟨_, rfl⟩
    obtain ⟨x, h⟩ := this
    exact ⟨_, x, h, rfl⟩
variable (m0) (adr0) in
open Classical in
/-- memory at the start: what the program begins with, and `bg` everywhere else -/
noncomputable def start (bg : Word → BitVec 8) : Word → BitVec 8 := fun a => if h : ∃ x : Values.block × _root_.Int, Mem.perm m0 x.1 (zOfInt x.2) .Cur .Readable ∧ a = at_ adr0 x.1 x.2 then choose (some_byte adr0 (cell m0 (choose h).1 (choose h).2)) else bg a
/-- pointers in it point to blocks that there are -/
theorem reads_same (hm : Genv.init_mem p = some m0) {adr : Values.block → Word} (e : ∀ b, Mem.valid_block m0 b → adr b = adr0 b) {b} {o : _root_.Int} (h : Mem.perm m0 b (zOfInt o) .Cur .Readable) {y} (r : Reads adr0 (cell m0 b o) y) : Reads adr (cell m0 b o) y := by
  have v : Mem.valid_block m0 b := Mem.perm_valid_block _ _ _ _ _ h
  have fi : ∀ {b}, Mem.valid_block m0 b → Mem.flat_inj m0.nextblock b = some (b, .Z0) := fun {b} v => by
    unfold Mem.flat_inj
    split
    · rfl
    · next n _ => exact absurd v n
  have J := (Genv.initmem_inject _ _ p m0 hm).mi_inj.mi_memval b (zOfInt o) b .Z0 (fi v) h
  obtain ⟨c', J⟩ : ∃ c', Memdata.memval_inject (Mem.flat_inj m0.nextblock) (cell m0 b o) c' := ⟨_, J⟩
  generalize cell m0 b o = c at J r
  cases J with
  | byte => exact r
  | undef => exact trivial
  | fragment v1 v2 q n i =>
    obtain ⟨x, h1, h2⟩ := r
    refine ⟨x, ?_, h2⟩
    cases i with
    | inject_ptr b1 _ b2 _ d g _ =>
      have : Mem.valid_block m0 b1 := by
        unfold Mem.flat_inj at g
        split at g
        · assumption
        · cases g
      show x = adr b1 + _
      rw [e b1 this]; exact h1
    | _ => exact h1
/-- it has a memory at the start -/
theorem has_memory (k : loadable p = true) : ∃ m0, Genv.init_mem p = some m0 := by
  refine Genv.init_mem_exists _ _ p fun id v i => ?_
  unfold loadable at k
  simp only [Bool.and_eq_true] at k
  obtain ⟨_, a, c⟩ := data_ok (List.all_eq_true.1 k.1.2 _ i : data 0 v.gvar_init = true)
  exact ⟨a _ rfl, fun i o m => absurd m (c i o)⟩
/-- where compiled code has nothing, memory is `bg` -/
theorem start_bg {bg : Word → BitVec 8} {a : Word} (h : ∀ b (o : _root_.Int), Mem.perm m0 b (zOfInt o) .Cur .Readable → a ≠ at_ adr0 b o) : start m0 adr0 bg a = bg a := by
  unfold start
  rw [dif_neg]
  rintro ⟨⟨b, o⟩, q, e⟩
  exact h b o q e
/-- what `loadable` says of single functions -/
theorem bodies (k : loadable p = true) : (∀ {fb f}, Genv.find_funct_ptr (Ge p) fb = some (.Internal f) → (body p fb).length < 2 ^ 28 ∧ ∀ i ∈ body p fb, known (body p fb) i = true) ∧ ∀ fb, ∀ i ∈ body p fb, known (body p fb) i = true := by
  have k' := k
  unfold loadable at k'
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at k'
  obtain ⟨⟨k1, k2⟩, _⟩ := k'
  have bd : ∀ {fb f}, Genv.find_funct_ptr (Ge p) fb = some (.Internal f) → (body p fb).length < 2 ^ 28 ∧ ∀ i ∈ body p fb, known (body p fb) i = true := fun {fb f} hf => by
    obtain ⟨id, i⟩ := Genv.find_funct_ptr_inversion _ _ p _ _ hf
    have := List.all_eq_true.1 k2 _ i
    unfold okSize at this
    dsimp only at this
    rw [Bool.and_eq_true, decide_eq_true_eq] at this
    rw [show body p fb = f.fn_code by unfold body; rw [hf]]; exact ⟨this.1, fun i m => List.all_eq_true.1 this.2 i m⟩
  have kn : ∀ fb, ∀ i ∈ body p fb, known (body p fb) i = true := fun fb i m => by
    cases hf : Genv.find_funct_ptr (Ge p) fb with
    | none => unfold body at m; rw [hf] at m; cases m
    | some f =>
      cases f with
      | External ef => unfold body at m; rw [hf] at m; cases m
      | Internal f => exact (bd hf).2 i m
  exact ⟨bd, kn⟩
section
variable {top N : Nat} {rd wr : Word → Bool} {room : Values.block → Nat}
theorem Plan.at_ [End] (P : Plan p sb base off adr0 m0 top N rd wr room) {adr : Values.block → Word} (e : ∀ b, Mem.valid_block m0 b → adr b = adr0 b) {b} {o : _root_.Int} {q z} (h : Mem.perm m0 b (zOfInt o) q z) : adr b = adr0 b ∧ ((Lower.at_ adr0 b o).toNat : _root_.Int) = (adr0 b).toNat + o := by
  have lo := P.zone.low; have hi := P.zone.high
  obtain ⟨a1, a2, a3, _⟩ := P.inside _ _ _ _ h
  exact ⟨e b (Mem.perm_valid_block _ _ _ _ _ h), at_nat a1 (by omega)⟩
/-- **If a program that passes the checks is in memory as planned**, with its static data at their addresses, then all holds that `Ready` asks about code, data and external functions; nothing is said about rsp and the stack -/
theorem load_in [End] (h : covered p = true) (k : loadable p = true) (hm : Genv.init_mem p = some m0) (P : Plan p sb base off adr0 m0 top N rd wr room) (fa : Fair p) {mm : Word → BitVec 8} (S : Same adr0 m0 mm) :
    (∀ adr, (∀ b, Mem.valid_block m0 b → adr b = adr0 b) → Loaded rd wr p sb top N (sym p adr0) (ent p sb base off) (C p sb base off) (code p sb base off adr0) adr) ∧
    (∀ adr, (∀ b, Mem.valid_block m0 b → adr b = adr0 b) → Inv rd wr adr top N [] m0 ∧ Same adr m0 mm) ∧ Gates (Ge p) (C p sb base off) (code p sb base off adr0) (gate p base) := by
  obtain ⟨bd, kn⟩ := bodies k
  have okd := @Plan.at_ _ _ _ _ _ _ _ _ _ _ _ _ P
  have z0 : (bvp Ptrofs.zero).toNat = 0 := by rw [show bvp Ptrofs.zero = 0#64 from bv_zero (n := 64)]; rfl
  have C0 : ∀ b, C p sb base off b Ptrofs.zero = W (base b) := fun b => by unfold C before; rw [z0]; exact congrArg W (congrArg (base b + ·) (P.zero b))
  refine ⟨fun adr e => ⟨P.zone, fa, fun id b q => ?_, fun id b q => ?_, fun fb f o i hf hi pl => ?_, fun fb f o i l hf hi q => ?_⟩, fun adr e => ⟨⟨⟨fun b o q => ?_, fun b o b' o' q q' g => ?_, fun b o q => ?_, fun b o q => ?_⟩, fun b o q h1 h2 => ?_, trivial, by show (0 : _root_.Int) ≤ N; omega, nofun⟩, fun b o q => ?_⟩, ⟨fun b ef hf => ?_, fun a ef g => ?_, ?_, ?_⟩⟩
  · unfold sym; rw [q]; exact (e b (Genv.find_symbol_not_fresh _ _ p _ _ m0 hm q)).symm
  · unfold ent; rw [q]
  · have eb : body p fb = f.fn_code := by unfold body; rw [hf]
    have el : labels (C p sb base off) fb f = lab p sb base off fb := by funext l; unfold labels lab; rw [eb]
    have a := at_ops (sb := sb) P kn (bd hf).1 hf hi
    have kn := kn fb i (by rw [eb]; exact StackBound.find_mem hi)
    rw [el]
    have := plain_known (ent := ent p sb base off) (d := decide (fb = sb)) (sy := sym p adr0) (la := lab p sb base off fb) pl fun l q => by
      have : (X86.Asm.label_pos l .Z0 (body p fb)).isSome = true := by rcases q with rfl | ⟨_, rfl⟩ <;> exact kn
      unfold lab; rw [Option.isSome_map]; exact this
    obtain ⟨a1, l, a2⟩ := this
    unfold ops at a
    rw [a1, a2] at a
    exact ⟨l, a2, a⟩
  · have a := at_ops (sb := sb) P kn (bd hf).1 hf hi
    unfold ops at a
    rw [q] at a; exact a
  · obtain ⟨a, _⟩ := okd e q; obtain ⟨a1, a2, a3, _⟩ := P.inside _ _ _ _ q; rw [a]; exact ⟨a1, a2, a3⟩
  · obtain ⟨a, _⟩ := okd e q; obtain ⟨a', _⟩ := okd e q'
    rw [a, a'] at g
    exact P.same _ _ _ _ _ _ _ _ q q' g
  · obtain ⟨a, _⟩ := okd e q; unfold at_; rw [a]; exact P.rd_ _ _ q
  · obtain ⟨a, _⟩ := okd e q; unfold at_; rw [a]; exact P.wr_ _ _ q
  · obtain ⟨a, _⟩ := okd e q; have := P.inside _ _ _ _ q; rw [a] at h1 h2; omega
  · have := S b o q
    unfold Lower.at_ at this ⊢
    rw [(okd e q).1]
    exact reads_same hm e q this
  · have ex : ∃ x : Values.block × AST.external_function, C p sb base off b Ptrofs.zero = W (base x.1) ∧ Genv.find_funct_ptr (Ge p) x.1 = some (.External x.2) := ⟨(b, ef), C0 b, hf⟩
    unfold gate
    rw [dif_pos ex]
    obtain ⟨c, d⟩ := Classical.choose_spec ex
    exact congrArg some (P.gates _ _ _ _ hf d ((C0 b).symm.trans c)).symm
  · cases c : code p sb base off adr0 a with
    | none => rfl
    | some x =>
      obtain ⟨fb, j, a3, a4⟩ := code_no c
      obtain ⟨b, b2, b3⟩ := gate_no g
      have n := flat_body a4
      exact absurd (a3.symm.trans b2) (P.outside _ _ _ _ n (P.short (kn _) n a4) b3)
  · cases c : code p sb base off adr0 stop with
    | none => rfl
    | some x =>
      obtain ⟨fb, j, a3, a4⟩ := code_no c
      have n := flat_body a4
      exact absurd a3.symm (P.stop.1 _ _ n (P.short (kn _) n a4))
  · cases c : gate p base stop with
    | none => rfl
    | some ef => obtain ⟨b, b2, b3⟩ := gate_no c; exact absurd b2.symm (P.stop.2 _ _ b3)
/-- **Every program that passes the checks can be loaded as planned**, so that all that is asked in `Ready` holds; `bg` is the rest of the memory, with the address `stop`, where the program ends, in the uppermost word of the stack -/
theorem load_plan [End] (h : covered p = true) (k : loadable p = true) (hm : Genv.init_mem p = some m0) (hs : Genv.find_symbol (Ge p) p.prog_main = some sb) {bg : Word → BitVec 8} (P : Plan p sb base off adr0 m0 top N rd wr room) (back : rd8 bg (W (top - 8)) = End.stop) (fa : Fair p) :
    Ready rd wr p sb top N (sym p adr0) (ent p sb base off) (C p sb base off) (code p sb base off adr0) (gate p base) m0 adr0 ⟨fun r => if r = rsp then W (top - 8) else 0, ⟨false, false, false, false⟩, start m0 adr0 bg⟩ := by
  have lo := P.zone.low; have hi := P.zone.high
  have okd := @Plan.at_ _ _ _ _ _ _ _ _ _ _ _ _ P
  have S : Same adr0 m0 (start m0 adr0 bg) := fun b o q => by
    have ex : ∃ x : Values.block × _root_.Int, Mem.perm m0 x.1 (zOfInt x.2) .Cur .Readable ∧ Lower.at_ adr0 b o = Lower.at_ adr0 x.1 x.2 := ⟨(b, o), q, rfl⟩
    have y := Classical.choose_spec (some_byte adr0 (cell m0 ex.choose.1 ex.choose.2))
    have st : start m0 adr0 bg (Lower.at_ adr0 b o) = Classical.choose (some_byte adr0 (cell m0 ex.choose.1 ex.choose.2)) := by unfold start; rw [dif_pos ex]
    rw [← st] at y
    obtain ⟨q', g⟩ := ex.choose_spec
    have a2 := (okd (adr := adr0) (fun _ _ => rfl) q).2
    have a2' := (okd (adr := adr0) (fun _ _ => rfl) q').2
    have g := congrArg BitVec.toNat g
    obtain ⟨e1, e2⟩ := P.same _ _ _ _ _ _ _ _ q q' (by omega)
    rw [← e1, ← e2] at y
    exact y
  obtain ⟨L, I, G⟩ := load_in h k hm P fa S
  refine ⟨hs, hm, L, I, G, ?_, ?_⟩
  · show (if rsp = rsp then W (top - 8) else 0).toNat = _
    rw [if_pos rfl, W_nat (by omega)]
  · show rd8 (start m0 adr0 bg) (if rsp = rsp then W (top - 8) else 0) = stop
    rw [if_pos rfl]
    refine Eq.trans ?_ back
    unfold rd8
    rw [show rdN (start m0 adr0 bg) 8 (W (top - 8)) = rdN bg 8 (W (top - 8)) from rdN_congr 8 _ fun j l => by
      rw [W_add, start_bg fun b o q e => ?_]
      obtain ⟨a1, a2, a3, a4⟩ := P.inside _ _ _ _ q
      have e := congrArg BitVec.toNat e
      have := (okd (adr := adr0) (fun _ _ => rfl) q).2
      rw [W_nat (by omega)] at e
      omega]
end
/-- the instructions are where a function has room -/
theorem code_at [End] (k : loadable p = true) {top N : Nat} {rd wr : Word → Bool} {room : Values.block → Nat} (P : Plan p sb base off adr0 m0 top N rd wr room) {a x} (c : code p sb base off adr0 a = some x) : ∃ fb j, a = W (base fb + j) ∧ j < room fb ∧ body p fb ≠ [] := by
  obtain ⟨fb, j, a3, a4⟩ := code_no c
  have n := flat_body a4
  exact ⟨fb, _, a3, P.short ((bodies k).2 _) n a4, n⟩
theorem main_there (k : loadable p = true) : ∃ sb, Genv.find_symbol (Ge p) p.prog_main = some sb := by
  unfold loadable at k
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at k
  obtain ⟨_, ⟨id, g⟩, i, ei⟩ := k
  have ei : id = p.prog_main := posToNat_injective ei
  subst ei
  exact Genv.find_symbol_exists _ _ p _ g i
/-- **Every program that passes the checks can be loaded**, with any stack of less than 2^58 bytes, so that all that is asked in `Ready` holds, with 0 as the address where it ends, and so that the processor may not write where the instructions are; all that the program may read is below 2^60 -/
theorem can_load {e : End} (e0 : e.stop = 0) (h : covered p = true) (k : loadable p = true) (hm : Genv.init_mem p = some m0) {N : Nat} (hN : N < 2 ^ 58) :
    ∃ (rd wr : Word → Bool) (sb : Values.block) (sym ent : AST.ident → Word) (C : Values.block → ptrofs → Word) (code : Code) (gate : Word → Option AST.external_function) (adr0 : Values.block → Word) (s : St),
      Ready rd wr p sb (2 ^ 59) N sym ent C code gate m0 adr0 s ∧ (∀ a x, code a = some x → wr a = false) ∧ ∀ a : Word, rd a = decide (a.toNat < 2 ^ 60) := by
  obtain ⟨sb, hs⟩ := main_there k
  have k' := k
  unfold loadable at k'
  simp only [Bool.and_eq_true, decide_eq_true_eq] at k'
  obtain ⟨⟨k1, k2⟩, _⟩ := k'
  obtain ⟨n, _⟩ := blocks hm
  have few : ∀ {b}, Mem.valid_block m0 b → posToNat b ≤ 2 ^ 20 := fun {b} v => by have v : posToNat b < posToNat m0.nextblock := v; omega
  have fn : ∀ {fb f}, Genv.find_funct_ptr (Ge p) fb = some f → posToNat fb ≤ 2 ^ 20 := fun hf => few (Genv.find_funct_ptr_not_fresh _ _ p _ _ m0 hm hf)
  have fb : ∀ {fb}, body p fb ≠ [] → posToNat fb ≤ 2 ^ 20 := fun {fb} ne => by
    unfold body at ne; split at ne
    · next hf => exact fn hf
    · exact absurd rfl ne
  let ok : Word → Bool := fun a => decide (a.toNat < 2 ^ 60)
  let base : Values.block → Nat := fun fb => 2 ^ 60 + 2 ^ 32 * posToNat fb
  let adr0 : Values.block → Word := fun b => W (2 ^ 32 * posToNat b)
  have inj : ∀ {b b' : Values.block} {j j' : Nat}, posToNat b ≤ 2 ^ 20 → posToNat b' ≤ 2 ^ 20 → j < 2 ^ 32 → j' < 2 ^ 32 → W (base b + j) = W (base b' + j') → b = b' ∧ j = j' := fun {b b' j j'} h h' l l' e => by
    have := congrArg BitVec.toNat e
    dsimp only [base] at this
    rw [W_nat (by omega), W_nat (by omega)] at this
    exact ⟨posToNat_injective (by omega), by omega⟩
  have pm : ∀ {b} {o : _root_.Int} {q z}, Mem.perm m0 b (zOfInt o) q z → (adr0 b).toNat = 2 ^ 32 * posToNat b ∧ 0 < posToNat b ∧ posToNat b ≤ 2 ^ 20 ∧ 0 ≤ o ∧ o < 2 ^ 32 := fun {b o q z} h => by
    obtain ⟨a1, a2, a3, a4⟩ := perms k hm h; exact ⟨W_nat (by omega), a1, a2, a3, a4⟩
  have P : Plan p sb base (fun _ j => j) adr0 m0 (2 ^ 59) N ok ok (fun _ => 2 ^ 32) := by
    refine ⟨fun _ => rfl, fun fb ne => ⟨fun _ _ l _ => l, ?_⟩, fun b b' j j' n n' l l' e => inj (fb n) (fb n') l l' e, fun b b' j ef n l hf e => ?_, fun b b' ef ef' hf hf' e => ?_, ⟨fun b j n l e => ?_, fun b ef hf e => ?_⟩, ⟨by omega, by decide, fun q h1 h2 => ?_⟩, fun b o q z h => ?_, fun b o q z b' o' q' z' h h' e => ?_, fun b o h => ?_, fun b o h => ?_⟩
    · unfold body at ne; split at ne
      · next f hf => have := ((bodies k).1 hf).1; have := size_small (p := p) (sb := sb) fb; omega
      · exact absurd rfl ne
    · obtain ⟨rfl, _⟩ := inj (j' := 0) (fb n) (fn hf) l (by decide) e
      exact n (by unfold body; rw [hf])
    · obtain ⟨rfl, _⟩ := inj (j := 0) (j' := 0) (fn hf) (fn hf') (by decide) (by decide) e
      cases hf.symm.trans hf'; rfl
    · rw [e0] at e
      have := congrArg BitVec.toNat e
      have := fb n
      dsimp only [base] at *
      rw [W_nat (by omega)] at *
      have : 2 ^ 60 + 2 ^ 32 * posToNat b + j = 0 := by assumption
      omega
    · rw [e0] at e
      have := congrArg BitVec.toNat e
      have := fn hf
      dsimp only [base] at *
      rw [W_nat (by omega)] at *
      have : 2 ^ 60 + 2 ^ 32 * posToNat b = 0 := by assumption
      omega
    · have : ok (W q) = true := decide_eq_true (by rw [W_nat (by omega)]; omega)
      exact ⟨this, this⟩
    · have := pm h; omega
    · have a := pm h; have a' := pm h'; exact ⟨posToNat_injective (by omega), by omega⟩
    all_goals
      have a := pm h
      exact decide_eq_true (by have := at_nat (adr := adr0) (b := b) a.2.2.2.1 (by omega); omega)
  refine ⟨ok, ok, sb, _, _, _, _, _, adr0, _, load_plan (bg := fun _ => 0) h k hm hs P (by rw [e0]; rfl) (.inl e0), fun a x q => ?_, fun _ => rfl⟩
  obtain ⟨b, j, a3, l, ne⟩ := code_at k P q
  have := congrArg BitVec.toNat a3
  have := fb ne
  dsimp only [base] at *
  rw [W_nat (by omega)] at *
  exact decide_eq_false (by omega)
end
end Loads
#print axioms Loads.load_plan
#print axioms Loads.can_load
