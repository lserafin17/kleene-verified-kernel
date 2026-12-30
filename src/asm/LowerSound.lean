-- SPDX-License-Identifier: LicenseRef-INRIA-CompCert
/-
  CompCert's assembly semantics is right about the instructions of `Machine.lean`.
  This file depends on code under INRIA's non-commercial license (see ../README.md).
-/
import LowerArith
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace Lower
open CompCert4Lean CompCert4Lean.Lib CompCert4Lean.Lib.Integers CompCert4Lean.Common CompCert4Lean.Common.Values CompCert4Lean.Common.Memory CompCert4Lean.Common.Memtype
open CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Common.Memdata (memval)
open CompCert4Lean.X86.Asm (instruction addrmode testcond ireg regset nextinstr nextinstr_nf)
open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open Machine
abbrev AGe := X86.Asm.genv
/-- **The processor has what compiled code has**, in the registers, the flags and in memory -/
structure Agree (adr : Values.block → Word) (rs : regset) (m : mem) (s : St) : Prop where
  regs : ∀ r, Holds adr (rs (.IR r)) (s.g (reg r))
  zf : Bit (rs (.CR .ZF)) s.fl.zf
  cf : Bit (rs (.CR .CF)) s.fl.cf
  sf : Bit (rs (.CR .SF)) s.fl.sf
  of : Bit (rs (.CR .OF)) s.fl.of
  same : Same adr m s.mem
section
variable {adr : Values.block → Word} {rs : regset} {m : mem} {s : St}
theorem reg_inj {a b : ireg} (h : reg a = reg b) : a = b := by revert h; cases a <;> cases b <;> decide
theorem Agree.set (A : Agree adr rs m s) {n : Nat} {z : BitVec n} {v d} (h : Holds adr v (z.setWidth 64)) : Agree adr (X86.Asm.Pregmap.set (.IR d) v rs) m (s.put (reg d) z) := by
  refine ⟨fun r => ?_, A.zf, A.cf, A.sf, A.of, A.same⟩
  unfold X86.Asm.Pregmap.set St.put
  dsimp only
  by_cases e : r = d
  · subst e; rw [if_pos rfl]; split
    · exact h
    · next n => exact absurd rfl n
  · rw [if_neg fun g => e (reg_inj g)]; split
    · next g => cases g; exact absurd rfl e
    · exact A.regs r
/-- a register gets another value for the number that is in it -/
theorem Agree.keep (A : Agree adr rs m s) {v d} (h : Holds adr v (s.g (reg d))) : Agree adr (X86.Asm.Pregmap.set (.IR d) v rs) m s := by
  have := A.set (z := s.g (reg d)) (d := d) (by rwa [same64])
  have e : s.put (reg d) (s.g (reg d)) = s := by
    unfold St.put
    rw [same64, show (fun q => if q = reg d then s.g (reg d) else s.g q) = s.g from funext fun q => by split; exact (‹q = _› ▸ rfl); rfl]
  rwa [e] at this
/-- only the last number that is written into a register counts -/
theorem put_put {n k : Nat} (s : St) (d : Reg) (x : BitVec n) (z : BitVec k) : (s.put d x).put d z = s.put d z := by
  unfold St.put; dsimp only
  exact congrArg (fun g => ({ s with g := g } : St)) (funext fun q => by split <;> rfl)
theorem Agree.next (A : Agree adr rs m s) : Agree adr (nextinstr rs) m s := ⟨A.regs, A.zf, A.cf, A.sf, A.of, A.same⟩
theorem Agree.mem_ (A : Agree adr rs m s) {m' mm} (S : Same adr m' mm) : Agree adr rs m' { s with mem := mm } := ⟨A.regs, A.zf, A.cf, A.sf, A.of, S⟩
/-- after most instructions CompCert says nothing about the flags -/
theorem Agree.nf (A : Agree adr rs m s) (f : Flags) : Agree adr (nextinstr_nf rs) m { s with fl := f } :=
  ⟨A.regs, bit_undef _, bit_undef _, bit_undef _, bit_undef _, A.same⟩
/-! ## Comparisons and conditions -/
variable {rd wr : Word → Bool}
theorem Agree.ints (A : Agree adr rs m s) {v w x y} (h : Holds adr v x) (k : Holds adr w y) : Agree adr (X86.Asm.compare_ints v w rs m) m { s with fl := subFlags (x.setWidth 32) (y.setWidth 32) } :=
  ⟨A.regs, c_cmpu h k (c := .Ceq) rfl, c_cmpu h k (c := .Clt) rfl, c_neg h k, c_over h k, A.same⟩
theorem Agree.longs (M : Map rd wr adr m) (A : Agree adr rs m s) {v w x y} (h : Holds adr v x) (k : Holds adr w y) : Agree adr (X86.Asm.compare_longs v w rs m) m { s with fl := subFlags (x.setWidth 64) (y.setWidth 64) } :=
  ⟨A.regs, c_cmplu M h k (c := .Ceq) rfl, c_cmplu M h k (c := .Clt) rfl, c_negl h k, c_overl h k, A.same⟩
def flag (r : X86.Asm.crbit) (rs : regset) : Option int := match rs (.CR r) with | .Vint v => some v | _ => none
/-- the conditions, spelled out with `flag` -/
def cval : testcond → regset → Option Bool
  | .Cond_e, rs => (flag .ZF rs).map fun n => Integers.Int.eq n Integers.Int.one
  | .Cond_ne, rs => (flag .ZF rs).map fun n => Integers.Int.eq n Integers.Int.zero
  | .Cond_b, rs => (flag .CF rs).map fun n => Integers.Int.eq n Integers.Int.one
  | .Cond_be, rs => match flag .CF rs, flag .ZF rs with | some c, some z => some (Integers.Int.eq c Integers.Int.one || Integers.Int.eq z Integers.Int.one) | _, _ => none
  | .Cond_ae, rs => (flag .CF rs).map fun n => Integers.Int.eq n Integers.Int.zero
  | .Cond_a, rs => match flag .CF rs, flag .ZF rs with | some c, some z => some (Integers.Int.eq c Integers.Int.zero && Integers.Int.eq z Integers.Int.zero) | _, _ => none
  | .Cond_l, rs => match flag .OF rs, flag .SF rs with | some o, some s => some (Integers.Int.eq (Integers.Int.xor o s) Integers.Int.one) | _, _ => none
  | .Cond_le, rs => match flag .OF rs, flag .SF rs, flag .ZF rs with | some o, some s, some z => some (Integers.Int.eq (Integers.Int.xor o s) Integers.Int.one || Integers.Int.eq z Integers.Int.one) | _, _, _ => none
  | .Cond_ge, rs => match flag .OF rs, flag .SF rs with | some o, some s => some (Integers.Int.eq (Integers.Int.xor o s) Integers.Int.zero) | _, _ => none
  | .Cond_g, rs => match flag .OF rs, flag .SF rs, flag .ZF rs with | some o, some s, some z => some (Integers.Int.eq (Integers.Int.xor o s) Integers.Int.zero && Integers.Int.eq z Integers.Int.zero) | _, _, _ => none
  | .Cond_p, rs => (flag .PF rs).map fun n => Integers.Int.eq n Integers.Int.one
  | .Cond_np, rs => (flag .PF rs).map fun n => Integers.Int.eq n Integers.Int.zero
theorem cval_eq (c rs) : X86.Asm.eval_testcond c rs = cval c rs := by cases c <;> rfl
theorem flag_is {r n b} (h : flag r rs = some n) (k : Bit (rs (.CR r)) b) : n = if b then Integers.Int.one else Integers.Int.zero := by
  unfold flag at h
  split at h
  · next e => cases h; have := k _ e; cases b <;> exact bv_inj (n := 32) this
  · cases h
/-- the number that a flag is -/
def fnum (b : Bool) : int := if b then Integers.Int.one else Integers.Int.zero
theorem eq_one (b) : Integers.Int.eq (fnum b) Integers.Int.one = b := by cases b <;> rfl
theorem eq_zero (b) : Integers.Int.eq (fnum b) Integers.Int.zero = !b := by cases b <;> rfl
theorem xor_one (a b) : Integers.Int.eq (Integers.Int.xor (fnum a) (fnum b)) Integers.Int.one = (b != a) := by
  refine (eq_bv (n := 32) _ _).trans ?_
  rw [show bv (n := 32) (Integers.Int.xor (fnum a) (fnum b)) = bi (fnum a) ^^^ bi (fnum b) from bv_xor (n := 32) _ _]
  cases a <;> cases b <;> rfl
theorem xor_zero (a b) : Integers.Int.eq (Integers.Int.xor (fnum a) (fnum b)) Integers.Int.zero = (b == a) := by
  refine (eq_bv (n := 32) _ _).trans ?_
  rw [show bv (n := 32) (Integers.Int.xor (fnum a) (fnum b)) = bi (fnum a) ^^^ bi (fnum b) from bv_xor (n := 32) _ _]
  cases a <;> cases b <;> rfl
/-- **A condition that has a value in CompCert's semantics is what the processor sees** -/
theorem cond_holds (A : Agree adr rs m s) {c c' b} (h : cond c = some c') (e : X86.Asm.eval_testcond c rs = some b) : c'.holds s.fl = b := by
  rw [cval_eq] at e
  have z : ∀ n, flag .ZF rs = some n → n = fnum s.fl.zf := fun n h => flag_is h A.zf
  have k : ∀ n, flag .CF rs = some n → n = fnum s.fl.cf := fun n h => flag_is h A.cf
  have f : ∀ n, flag .SF rs = some n → n = fnum s.fl.sf := fun n h => flag_is h A.sf
  have o : ∀ n, flag .OF rs = some n → n = fnum s.fl.of := fun n h => flag_is h A.of
  have one : ∀ {g : Option int} {q : int → Bool} {b x}, g.map q = some b → (∀ n, g = some n → n = fnum x) → q (fnum x) = b := fun h k => by
    obtain ⟨n, e1, e⟩ := Option.map_eq_some_iff.1 h; rw [← k n e1]; exact e
  cases c <;> cases h
  · exact (eq_one _).symm.trans (one e z)
  · exact (eq_zero _).symm.trans (one e z)
  · exact (eq_one _).symm.trans (one e k)
  · dsimp only [cval] at e; split at e
    · next e1 e2 => cases e; rw [k _ e1, z _ e2, eq_one, eq_one]; rfl
    · cases e
  · exact (eq_zero _).symm.trans (one e k)
  · dsimp only [cval] at e; split at e
    · next e1 e2 => cases e; rw [k _ e1, z _ e2, eq_zero, eq_zero, ← Bool.not_or]; rfl
    · cases e
  · dsimp only [cval] at e; split at e
    · next e1 e2 => cases e; rw [o _ e1, f _ e2, xor_one]; rfl
    · cases e
  · dsimp only [cval] at e; split at e
    · next e1 e2 e3 => cases e; rw [o _ e1, f _ e2, z _ e3, xor_one, eq_one]; rfl
    · cases e
  · dsimp only [cval] at e; split at e
    · next e1 e2 => cases e; rw [o _ e1, f _ e2, xor_zero]; rfl
    · cases e
  · dsimp only [cval] at e; split at e
    · next e1 e2 e3 => cases e; rw [o _ e1, f _ e2, z _ e3, xor_zero, eq_zero]; rfl
    · cases e
/-! ## Addresses -/
/-- the linker has put the symbols where the blocks are -/
def Linked (ge : AGe) (adr : Values.block → Word) (sym : AST.ident → Word) : Prop := ∀ id b, Genv.find_symbol ge id = some b → sym id = adr b
variable {ge : AGe} {sym : AST.ident → Word}
theorem h_symbol (K : Linked ge adr sym) (id o) : Holds adr (Genv.symbol_address ge id o) (sym id + bvp o) := by
  unfold Genv.symbol_address
  cases e : Genv.find_symbol ge id with
  | none => exact trivial
  | some b => rw [K id b e]; exact rfl
theorem h_addr64 (K : Linked ge adr sym) (A : Agree adr rs m s) (a) : Holds adr (X86.Asm.eval_addrmode64 ge a rs) ((addr sym a).at s) := by
  obtain ⟨b, i, c⟩ := a
  refine h_addl ?_ (h_addl ?_ ?_)
  · cases b with
    | none => exact bv_zero.symm
    | some r => exact A.regs r
  · cases i with
    | none => exact bv_zero.symm
    | some x =>
      obtain ⟨r, sc⟩ := x
      show Holds adr (match Coqlib.zeq sc (.Zpos .xH) with | .left _ => _ | .right _ => _) (s.g (reg r) * bl (Int64.repr sc))
      split
      · next e _ =>
        subst e
        rw [show bl (Int64.repr _) = 1#64 from rfl, BitVec.mul_one]; exact A.regs r
      · have := h_mull (A.regs r) (show Holds adr (.Vlong (Int64.repr sc)) _ from rfl)
        rwa [same64, same64, same64] at this
  · cases c with
    | inl n => exact rfl
    | inr x => exact h_symbol K _ _
/-- the lower half of a sum -/
theorem h_add' {v w x y} {z : Word} (h : Holds adr v x) (k : Holds adr w y) (e : z = x + y) : Holds adr (Val.add v w) z := by
  subst e
  cases v <;> cases w <;> first | exact trivial | skip
  show (x + y).setWidth 32 = _
  rw [BitVec.setWidth_add _ _ (by decide), show BitVec.setWidth 32 x = _ from h, show BitVec.setWidth 32 y = _ from k]
  exact (bv_add (n := 32) _ _).symm
theorem h_low {v w} {z : Word} (h : Holds adr (Val.add v w) z) : Holds adr (Val.add v w) ((z.setWidth 32).setWidth 64) := by
  cases v <;> cases w <;> first | exact trivial | exact (low _).trans h
/-- the lower half of a constant -/
theorem h_const (z : Z) : Holds adr (.Vint (Integers.Int.repr z)) (bl (Int64.repr z)) := by
  show (bl _).setWidth 32 = bi _
  refine Eq.trans (congrArg _ (bv_repr (n := 64) z)) (Eq.trans ?_ (bv_repr (n := 32) z).symm)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofInt, BitVec.toNat_ofInt]
  omega
theorem h_addr32 (K : Linked ge adr sym) (A : Agree adr rs m s) (a) : Holds adr (X86.Asm.eval_addrmode32 ge a rs) ((((addr sym a).at s).setWidth 32).setWidth 64) := by
  obtain ⟨b, i, c⟩ := a
  show Holds adr (Val.add _ _) _
  refine h_low (h_add' ?_ (h_add' ?_ ?_ rfl) rfl)
  · cases b with
    | none => exact rfl
    | some r => exact A.regs r
  · cases i with
    | none => exact rfl
    | some x =>
      obtain ⟨r, sc⟩ := x
      show Holds adr (match Coqlib.zeq sc (.Zpos .xH) with | .left _ => _ | .right _ => _) (s.g (reg r) * bl (Int64.repr sc))
      split
      · next e _ =>
        subst e
        rw [show bl (Int64.repr _) = 1#64 from rfl, BitVec.mul_one]; exact A.regs r
      · have h : Holds adr (X86.Asm.Pregmap.get (.IR r) rs) (s.g (reg r)) := A.regs r
        generalize X86.Asm.Pregmap.get (.IR r) rs = v at h ⊢
        cases v <;> first | exact trivial | skip
        show (_ * _ : Word).setWidth 32 = _
        rw [BitVec.setWidth_mul _ _ (by decide), show BitVec.setWidth 32 (s.g (reg r)) = _ from h, show BitVec.setWidth 32 (bl (Int64.repr sc)) = _ from h_const (adr := adr) sc]
        exact (bv_mul (n := 32) _ _).symm
  · cases c with
    | inl n => exact h_const n
    | inr x => exact h_symbol K _ _
/-! ## One instruction -/
/-- **Every way leads to `P`**, whatever the processor leaves in the flags where the model doesn't say it, and there is one: the processor can always go on until then -/
inductive Leads (rd wr : Word → Bool) (code : Code) (P : St × Word → Prop) : St × Word → Prop
  | here {x} : P x → Leads rd wr code P x
  | step {x} : (∃ y, Step rd wr code x y) → (∀ y, Step rd wr code x y → Leads rd wr code P y) → Leads rd wr code P x
theorem Leads.imp {code P Q x} (h : Leads rd wr code P x) (i : ∀ y, P y → Leads rd wr code Q y) : Leads rd wr code Q x := by
  induction h with
  | here p => exact i _ p
  | step a _ ih => exact .step a ih
theorem Leads.some {code P x} (h : Leads rd wr code P x) : ∃ y, Steps rd wr code x y ∧ P y := by
  induction h with
  | here p => exact ⟨_, .nil, p⟩
  | step a _ ih => obtain ⟨y, a⟩ := a; obtain ⟨z, b, p⟩ := ih y a; exact ⟨z, .cons a b, p⟩
theorem one {code P o n a} {s : St} (c : code a = some (o, n)) (h : ∀ any, ∃ y, exec ⟨rd, wr, any⟩ n o s = some y ∧ Leads rd wr code P y) : Leads rd wr code P (s, a) := by
  refine .step ?_ fun y g => ?_
  · obtain ⟨y, e, _⟩ := h ⟨false, false, false, false⟩; exact ⟨y, .go c e⟩
  · cases g with
    | go c' e => cases c.symm.trans c'; obtain ⟨y', e', q⟩ := h _; cases e.symm.trans e'; exact q
/-- **The state that belongs to compiled code's**: `C` says at which address each instruction of each function is -/
def At_ (C : Values.block → ptrofs → Word) (adr : Values.block → Word) (rs : regset) (m : mem) (x : St × Word) : Prop := Agree adr rs m x.1 ∧ ∃ fb o, rs .PC = .Vptr fb o ∧ x.2 = C fb o
/-- where the labels of a function are -/
def labels (C : Values.block → ptrofs → Word) (fb : Values.block) (f : X86.Asm.function) (l : X86.Asm.label) : Option Word := (X86.Asm.label_pos l .Z0 f.fn_code).map fun p => C fb (Ptrofs.repr p)
theorem imm_l (n : int) : Holds adr (.Vint n) (imm32 n) := low _
theorem imm_q (n : int64) : Holds adr (.Vlong n) (bl n) := rfl
theorem put_word {v} {z : Word} (h : Holds adr v z) : Holds adr v (z.setWidth 64) := by rwa [same64]
theorem h_31 {v x} (h : Holds adr v x) : Holds adr (Val.shr v (.Vint (Integers.Int.repr (ZArith.BinInt.Z.of_nat 31)))) (((x.setWidth 32).sshiftRight 31).setWidth 64) := h_shr (n := Integers.Int.repr (ZArith.BinInt.Z.of_nat 31)) h
theorem h_63 {v x} (h : Holds adr v x) : Holds adr (Val.shrl v (.Vint (Integers.Int.repr (ZArith.BinInt.Z.of_nat 63)))) (((x.setWidth 64).sshiftRight 63).setWidth 64) := h_shrl (n := Integers.Int.repr (ZArith.BinInt.Z.of_nat 63)) h
set_option hygiene false in
/-- an instruction that computes one value from registers, and leaves the flags -/
local macro "rr " t:term : tactic => `(tactic| (cases l; cases h; obtain ⟨_, c, rfl⟩ := at_code; exact ⟨one c fun any => ⟨_, rfl, .here ⟨(A.set $t).next, pn rfl⟩⟩, M⟩))
set_option hygiene false in
/-- ... or doesn't leave the flags -/
local macro "nf " t:term : tactic => `(tactic| (cases l; cases h; obtain ⟨_, c, rfl⟩ := at_code; exact ⟨one c fun any => ⟨_, rfl, .here ⟨(A.set $t).nf _, pn rfl⟩⟩, M⟩))
set_option hygiene false in
/-- two results, in rdx and rax -/
local macro "two " t:term ", " u:term : tactic => `(tactic| (cases l; cases h; obtain ⟨_, c, rfl⟩ := at_code; exact ⟨one c fun any => ⟨_, rfl, .here ⟨((A.set (d := .RDX) $t).set (d := .RAX) $u).nf _, pn rfl⟩⟩, M⟩))
set_option hygiene false in
/-- a load -/
local macro "ld " a:term ", " k:term ", " z:term ", " x:term : tactic => `(tactic| (
  cases l; obtain ⟨_, c, rfl⟩ := at_code
  simp only [X86.Asm.exec_instr] at h
  unfold X86.Asm.exec_load at h
  split at h
  · next v e =>
    cases h
    have ⟨p, q⟩ := loaded M A.same (show Chunk $k $z $x from trivial) e (h_addr64 K A $a)
    exact ⟨one c fun any => ⟨_, if_pos p, .here ⟨(A.set (put_word q)).nf _, pn rfl⟩⟩, M⟩
  · cases h))
set_option hygiene false in
/-- a store -/
local macro "st " a:term ", " r:term ", " k:term ", " z:term : tactic => `(tactic| (
  cases l; obtain ⟨_, c, rfl⟩ := at_code
  simp only [X86.Asm.exec_instr] at h
  unfold X86.Asm.exec_store at h
  split at h
  · next m2 e =>
    cases h
    have ⟨p, M', S'⟩ := stored M A.same (show Chunk $k $z false from trivial) e (h_addr64 K A $a) (R $r)
    exact ⟨one c fun any => ⟨_, if_pos p, .here ⟨(A.mem_ S').nf _, pn rfl⟩⟩, M'⟩
  · cases h))
set_option hygiene false in
/-- a shift by the number in cl -/
local macro "sc " f:term ", " g:term ", " t:term ", " w:term : tactic => `(tactic| nf (by_cl (f := $f) (g := fun j => (Sh.on $g ((s.g (reg d)).setWidth $w) j).setWidth 64) (R .RCX) (s_undef (by simp)).1 (s_undef (by simp)).2 fun n => $t (R d)))
set_option hygiene false in
/-- a division -/
local macro "dv " g:term ", " t:term ", " u:term : tactic => `(tactic| (
  cases l; obtain ⟨_, c, rfl⟩ := at_code
  simp only [X86.Asm.exec_instr] at h
  split at h
  · next a b k e1 e2 e3 =>
    split at h
    · next q r' e =>
      cases h
      have h1 : Holds adr _ (s.g rdx) := (R .RDX).is e1
      have h2 : Holds adr _ (s.g rax) := (R .RAX).is e2
      have h3 : Holds adr _ (s.g (reg r)) := (R r).is e3
      have d := $t $g e h1 h2 h3
      exact ⟨one c fun any => ⟨_, exec_div d, .here ⟨((A.set (d := .RDX) $u).set (d := .RAX) $u).nf _, pn rfl⟩⟩, M⟩
    · cases h
  · cases h))
theorem Holds.is {v w x} (h : Holds adr v x) (e : v = w) : Holds adr w x := e ▸ h
theorem setb_byte (x : Word) (b : Bool) : extend false ((x &&& ~~~255#64 ||| if b then 1#64 else 0#64).setWidth 8) = if b then 1#64 else 0#64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  unfold extend
  rw [if_neg (by decide), BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not]
  by_cases l : i < 8
  · have : (255#64).getLsbD i = true := by
      rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i <;> first | rfl | omega
    rw [this]; simp [l, hi]
  · have : (if b = true then 1#64 else 0#64).getLsbD i = false := by
      cases b
      · simp
      · rw [if_pos rfl, BitVec.getLsbD_one]; simp; omega
    rw [this]; simp [l]
/-- a jump to a label -/
theorem goto_at {C : Values.block → ptrofs → Word} {f fb o l t rs' m'} (A : Agree adr rs m s) (pc : rs .PC = .Vptr fb o) (h : X86.Asm.goto_label f l rs m = .Next rs' m') (e : labels C fb f l = some t) : m' = m ∧ At_ C adr rs' m (s, t) := by
  unfold X86.Asm.goto_label at h
  unfold labels at e
  cases p : X86.Asm.label_pos l .Z0 f.fn_code with
  | none => rw [p] at e; cases e
  | some k =>
    rw [p] at e; cases e
    rw [show X86.Asm.label_pos l _ f.fn_code = _ from p] at h
    dsimp only at h
    rw [show X86.Asm.Pregmap.get .PC rs = _ from pc] at h
    cases h
    exact ⟨rfl, ⟨A.regs, A.zf, A.cf, A.sf, A.of, A.same⟩, fb, _, rfl, rfl⟩
theorem exec_div {E : Env} {n w sg r p} (d : divOn sg (s.get w.bits rdx) (s.get w.bits rax) (s.get w.bits r) = some p) : exec E n (.div w sg r) s = some ({ (s.put rdx p.2).put rax p.1 with fl := E.any }, n) := by
  simp only [exec]; rw [d]
set_option hygiene false in
/-- a comparison -/
local macro "cmp " t:term : tactic => `(tactic| (cases l; cases h; obtain ⟨_, c, rfl⟩ := at_code; exact ⟨one c fun any => ⟨_, rfl, .here ⟨Agree.next $t, pn rfl⟩⟩, M⟩))
/-- `test` -/
theorem Agree.test32 (A : Agree adr rs m s) {v} {z z' : BitVec 32} (h : Holds adr v ((z &&& z').setWidth 64)) : Agree adr (X86.Asm.compare_ints v Vzero rs m) m { s with fl := andFlags z z' } := by
  have := A.ints h (show Holds adr Vzero (0 : Word) from rfl)
  rwa [low, show (0 : Word).setWidth 32 = 0#32 from rfl, and_flags (.inl rfl)] at this
theorem Agree.test64 (M : Map rd wr adr m) (A : Agree adr rs m s) {v} {z z' : BitVec 64} (h : Holds adr v ((z &&& z').setWidth 64)) : Agree adr (X86.Asm.compare_longs v (.Vlong Int64.zero) rs m) m { s with fl := andFlags z z' } := by
  have := A.longs M h (show Holds adr (.Vlong Int64.zero) (0 : Word) from rfl)
  simp only [BitVec.setWidth_eq] at this
  exact (congrArg (fun f => Agree adr _ m { s with fl := f }) (and_flags (.inr rfl) z z')).mp this
theorem h_bool {o : Option Bool} {b : Bool} (h : ∀ c, o = some c → b = c) : Holds adr (Val.of_optbool o) (if b then 1#64 else 0#64) := by
  cases o with
  | none => exact trivial
  | some c => cases h c rfl; cases b <;> exact rfl
set_option maxHeartbeats 4000000 in
/-- **Every covered instruction**: where CompCert's semantics gives an instruction a meaning, the processor's instructions for it do the same, whatever is in the registers and bytes about which CompCert's semantics says nothing.  They never access memory that they may not,
    never divide by 0, and end where compiled code goes on -/
theorem lowered {C : Values.block → ptrofs → Word} {code : Code} (M : Map rd wr adr m) (K : Linked ge adr sym) (A : Agree adr rs m s) {fb o f i ops rs' m'} (pc : rs .PC = .Vptr fb o)
    (h : X86.Asm.exec_instr ge f i rs m = .Next rs' m') (l : lower sym (labels C fb f) i = some ops) (at_code : Machine.At code (C fb o) ops (C fb (Ptrofs.add o Ptrofs.one))) :
    Leads rd wr code (At_ C adr rs' m') (s, C fb o) ∧ Map rd wr adr m' := by
  have R := A.regs
  have pn : ∀ {r : regset}, r .PC = rs .PC → ∃ fb' o', nextinstr r .PC = .Vptr fb' o' ∧ C fb (Ptrofs.add o Ptrofs.one) = C fb' o' := fun e => ⟨fb, _, congrArg (Val.offset_ptr · Ptrofs.one) (e.trans pc), rfl⟩
  cases i <;> simp only [lower] at l
  all_goals first | (cases l; done) | skip
  case Pmov_rr d r => rr (put_word (put_word (R r)))
  case Pmovl_ri d n => nf (h32 (low _))
  case Pmovq_ri d n => nf (put_word (put_word (imm_q n)))
  case Pmov_rs d id =>
    nf (put_word (put_word (by
      have := h_symbol K id Ptrofs.zero
      have z : bvp Ptrofs.zero = 0#64 := bv_zero (n := 64)
      rw [z, BitVec.add_zero] at this
      show Holds adr _ (0#64 + (0#64 + sym id))
      rwa [BitVec.zero_add, BitVec.zero_add])))
  case Pmovl_rm d a => ld a, .Mint32, .l, false
  case Pmovq_rm d a => ld a, .Mint64, .q, false
  case Pmov_rm_a d a => ld a, .Many64, .q, false
  case Pmovzb_rm d a => ld a, .Mint8unsigned, .b, false
  case Pmovsb_rm d a => ld a, .Mint8signed, .b, true
  case Pmovzw_rm d a => ld a, .Mint16unsigned, .w, false
  case Pmovsw_rm d a => ld a, .Mint16signed, .w, true
  case Pmovl_mr a r => st a, r, .Mint32, .l
  case Pmovq_mr a r => st a, r, .Mint64, .q
  case Pmov_mr_a a r => st a, r, .Many64, .q
  case Pmovb_mr a r => st a, r, .Mint8unsigned, .b
  case Pmovw_mr a r => st a, r, .Mint16unsigned, .w
  case Pmovzb_rr d r => rr (put_word (h_zero_ext 8 (by decide) (R r)))
  case Pmovsb_rr d r => rr (put_word (h_sign_ext 8 (by decide) (by decide) (R r)))
  case Pmovzw_rr d r => rr (put_word (h_zero_ext 16 (by decide) (R r)))
  case Pmovsw_rr d r => rr (put_word (h_sign_ext 16 (by decide) (by decide) (R r)))
  case Pmovzl_rr d r => rr (h_longofintu (R r))
  case Pmovsl_rr d r => rr (h_longofint (R r))
  case Pleal d a => rr (h_addr32 K A a)
  case Pleaq d a => rr (put_word (put_word (h_addr64 K A a)))
  case Pnegl d => nf (h_neg (R d))
  case Pnegq d => nf (h_negl (R d))
  case Pnotl d => nf (h_notint (R d))
  case Pnotq d => nf (h_notl (R d))
  case Paddl_ri d n => nf (h_add (R d) (imm_l n))
  case Paddq_ri d n => nf (by have := h_addl (R d) (imm_q (adr := adr) n); show Holds adr _ ((_ + _ : BitVec 64).setWidth 64); rwa [same64, St.get, same64])
  case Psubl_rr d r => nf (h_sub (R d) (R r))
  case Psubq_rr d r => nf (by have := h_subl (R d) (R r); show Holds adr _ ((_ - _ : BitVec 64).setWidth 64); rwa [same64, St.get, St.get, same64, same64])
  case Pimull_rr d r => nf (h_mul (R d) (R r))
  case Pimulq_rr d r => nf (h_mull (R d) (R r))
  case Pimull_ri d n => nf (h_mul (R d) (imm_l n))
  case Pimulq_ri d n => nf (h_mull (R d) (imm_q n))
  case Pimull_r r => two (h_mulhs (R .RAX) (R r)), (h_mullo true (R .RAX) (R r))
  case Pimulq_r r => two (h_mullhs (R .RAX) (R r)), (h_mulllo true (R .RAX) (R r))
  case Pmull_r r => two (h_mulhu (R .RAX) (R r)), (h_mullo false (R .RAX) (R r))
  case Pmulq_r r => two (h_mullhu (R .RAX) (R r)), (h_mulllo false (R .RAX) (R r))
  case Pcltd => nf (h_31 (R .RAX))
  case Pcqto => nf (h_63 (R .RAX))
  case Pdivl r => dv false, h_div32, (h32 rfl)
  case Pdivq r => dv false, h_div64, (h64 rfl)
  case Pidivl r => dv true, h_div32, (h32 rfl)
  case Pidivq r => dv true, h_div64, (h64 rfl)
  case Pandl_rr d r => nf (h_and (R d) (R r))
  case Pandq_rr d r => nf (h_andl (R d) (R r))
  case Pandl_ri d n => nf (h_and (R d) (imm_l n))
  case Pandq_ri d n => nf (h_andl (R d) (imm_q n))
  case Porl_rr d r => nf (h_or (R d) (R r))
  case Porq_rr d r => nf (h_orl (R d) (R r))
  case Porl_ri d n => nf (h_or (R d) (imm_l n))
  case Porq_ri d n => nf (h_orl (R d) (imm_q n))
  case Pxorl_r d => nf (by show Holds adr Vzero ((_ ^^^ _ : BitVec 32).setWidth 64); rw [BitVec.xor_self]; exact rfl)
  case Pxorq_r d => nf (by show Holds adr (.Vlong Int64.zero) ((_ ^^^ _ : BitVec 64).setWidth 64); rw [BitVec.xor_self]; exact rfl)
  case Pxorl_rr d r => nf (h_xor (R d) (R r))
  case Pxorq_rr d r => nf (h_xorl (R d) (R r))
  case Pxorl_ri d n => nf (h_xor (R d) (imm_l n))
  case Pxorq_ri d n => nf (h_xorl (R d) (imm_q n))
  case Psall_ri d n => nf (h_shl (R d))
  case Psalq_ri d n => nf (h_shll (R d))
  case Pshrl_ri d n => nf (h_shru (R d))
  case Pshrq_ri d n => nf (h_shrlu (R d))
  case Psarl_ri d n => nf (h_shr (R d))
  case Psarq_ri d n => nf (h_shrl (R d))
  case Prorl_ri d n => nf (h_ror (R d))
  case Prorq_ri d n => nf (h_rorl (R d))
  case Psall_rcl d => sc Val.shl, .shl, h_shl, 32
  case Psalq_rcl d => sc Val.shll, .shl, h_shll, 64
  case Pshrl_rcl d => sc Val.shru, .shr, h_shru, 32
  case Pshrq_rcl d => sc Val.shrlu, .shr, h_shrlu, 64
  case Psarl_rcl d => sc Val.shr, .sar, h_shr, 32
  case Psarq_rcl d => sc Val.shrl, .sar, h_shrl, 64
  case Pcmpl_rr a b => cmp (A.ints (R a) (R b))
  case Pcmpq_rr a b => cmp (A.longs M (R a) (R b))
  case Pcmpl_ri a n => cmp (A.ints (R a) (imm_l n))
  case Pcmpq_ri a n => cmp (A.longs M (R a) (imm_q n))
  case Ptestl_rr a b => cmp (A.test32 (h_and (R a) (R b)))
  case Ptestq_rr a b => cmp (A.test64 M (h_andl (R a) (R b)))
  case Ptestl_ri a n => cmp (A.test32 (h_and (R a) (imm_l n)))
  case Ptestq_ri a n => cmp (A.test64 M (h_andl (R a) (imm_q n)))
  case Pmovls_rr d => cases l; cases h; exact ⟨.here ⟨(A.keep (h_loword (R d))).next, by rw [show C fb o = _ from at_code]; exact pn rfl⟩, M⟩
  case Plabel => cases l; cases h; exact ⟨.here ⟨A.next, by rw [show C fb o = _ from at_code]; exact pn rfl⟩, M⟩
  case Pcmov c d r =>
    obtain ⟨c', ec, l⟩ := Option.map_eq_some_iff.1 l
    subst l; cases h; obtain ⟨_, k, rfl⟩ := at_code
    refine ⟨one k fun any => ⟨_, rfl, .here ⟨Agree.next ?_, pn rfl⟩⟩, M⟩
    cases e : X86.Asm.eval_testcond c rs with
    | none =>
      show Agree adr _ m (if _ then _ else _)
      by_cases q : c'.holds s.fl = true
      · rw [if_pos q]; exact A.set (v := .Vundef) trivial
      · rw [if_neg q]; exact A.keep (v := .Vundef) trivial
    | some b =>
      show Agree adr _ m (if _ then _ else _)
      rw [cond_holds A ec e]
      cases b
      · exact A.keep (R d)
      · exact A.set (put_word (R r))
  case Psetcc c d =>
    obtain ⟨c', ec, l⟩ := Option.map_eq_some_iff.1 l
    subst l; cases h; obtain ⟨n, k, _, k2, rfl⟩ := at_code
    refine ⟨one k fun any => ⟨_, rfl, one k2 fun any => ⟨_, rfl, .here ⟨Agree.next ?_, pn rfl⟩⟩⟩, M⟩
    show Agree adr _ m ((s.put (reg d) _).put (reg d) _)
    rw [put_put]
    refine A.set (put_word ?_)
    have e : (s.put (reg d) (s.g (reg d) &&& ~~~255#64 ||| if c'.holds s.fl then 1#64 else 0#64)).get (8 * Size.b.bytes) (reg d) = (s.g (reg d) &&& ~~~255#64 ||| if c'.holds s.fl then 1#64 else 0#64).setWidth 8 := by
      unfold St.get St.put; dsimp only; rw [if_pos rfl, same64]; rfl
    rw [e, setb_byte]
    exact h_bool fun b h => cond_holds A ec h
  case Pjmp_l t =>
    obtain ⟨a, ea, l⟩ := Option.map_eq_some_iff.1 l
    subst l; obtain ⟨_, k, _⟩ := at_code
    obtain ⟨rfl, q⟩ := goto_at A pc h ea
    exact ⟨one k fun any => ⟨_, rfl, .here q⟩, M⟩
  case Pjcc c t =>
    obtain ⟨c', ec, l⟩ := Option.bind_eq_some_iff.1 l
    obtain ⟨a, ea, l⟩ := Option.map_eq_some_iff.1 l
    subst l; obtain ⟨_, k, rfl⟩ := at_code
    simp only [X86.Asm.exec_instr] at h
    split at h
    · next e =>
      obtain ⟨rfl, q⟩ := goto_at A pc h ea
      exact ⟨one k fun any => ⟨_, rfl, .here (by rw [cond_holds A ec e]; exact q)⟩, M⟩
    · next e =>
      cases h
      exact ⟨one k fun any => ⟨_, rfl, .here (by rw [cond_holds A ec e]; exact ⟨A.next, pn rfl⟩)⟩, M⟩
    · cases h
end
/-! ## Runs of instructions -/
/-- the instructions that are covered; a check that can be computed -/
def plain (i : instruction) : Bool := (lower (fun _ => 0) (fun _ => some 0) i).isSome
/-- **The code in memory**: `code` has the instructions of each function at the addresses that `C` says, one behind the other, and every covered instruction has been translated.  (A label that doesn't exist would have been refused.) -/
def Laid (ge : AGe) (sym : AST.ident → Word) (C : Values.block → ptrofs → Word) (code : Code) : Prop :=
  ∀ fb f o i, Genv.find_funct_ptr ge fb = some (.Internal f) → X86.Asm.find_instr (Ptrofs.unsigned o) f.fn_code = some i → plain i = true →
    ∃ ops, lower sym (labels C fb f) i = some ops ∧ Machine.At code (C fb o) ops (C fb (Ptrofs.add o Ptrofs.one))
/-- the next instruction of compiled code is a covered one -/
def Here (ge : AGe) (rs : regset) : Prop := ∃ fb o f i, rs .PC = .Vptr fb o ∧ Genv.find_funct_ptr ge fb = some (.Internal f) ∧ X86.Asm.find_instr (Ptrofs.unsigned o) f.fn_code = some i ∧ plain i = true
/-- any number of steps of CompCert's semantics, all by covered instructions -/
inductive Run (cfg : Config.CompilerConfig) (xi : ExternalCalls.ExternalCalls) (ge : AGe) : X86.Asm.state → X86.Asm.state → Prop
  | nil {s} : Run cfg xi ge s s
  | cons {rs m t s1 s2} : Here ge rs → X86.Asm.step cfg xi ge (X86.Asm.state.State rs m) t s1 → Run cfg xi ge s1 s2 → Run cfg xi ge (X86.Asm.state.State rs m) s2
section
variable {adr : Values.block → Word} {rs : regset} {m : mem} {rd wr : Word → Bool} {ge : AGe} {sym : AST.ident → Word}
variable {cfg : Config.CompilerConfig} {xi : ExternalCalls.ExternalCalls} {C : Values.block → ptrofs → Word} {code : Code}
/-- **One step of CompCert's semantics, on the processor**: it shows no event, and from every state that belongs to the first, whatever the processor leaves in the flags, the processor gets to one that belongs to the second -/
theorem num_step (K : Linked ge adr sym) (L : Laid ge sym C code) (M : Map rd wr adr m) (H : Here ge rs) {t s1} (h : X86.Asm.step cfg xi ge (.State rs m) t s1) {x} (A : At_ C adr rs m x) :
    t = Events.E0 ∧ ∃ rs' m', s1 = .State rs' m' ∧ Leads rd wr code (At_ C adr rs' m') x ∧ Map rd wr adr m' := by
  obtain ⟨fb, o, f, i, e1, e2, e3, p⟩ := H
  obtain ⟨A, fb', o', e4, e5⟩ := A
  cases e1.symm.trans e4
  obtain ⟨s, a⟩ := x
  cases e5
  cases h with
  | exec_step_internal b ofs f' i' _ _ rs' m' h1 h2 h3 h4 =>
    cases e1.symm.trans h1; cases e2.symm.trans h2; cases e3.symm.trans h3
    obtain ⟨ops, l, c⟩ := L _ _ _ _ e2 e3 p
    exact ⟨rfl, _, _, rfl, lowered M K A e1 h4 l c⟩
  | exec_step_builtin b ofs f' ef args res _ _ vargs _ vres rs' m' h1 h2 h3 =>
    cases e1.symm.trans h1; cases e2.symm.trans h2; cases e3.symm.trans h3; cases p
  | exec_step_external b ef args res _ _ _ rs' m' h1 h2 => cases e1.symm.trans h1; cases e2.symm.trans h2
/-- **Any number of steps** -/
theorem num_run (K : Linked ge adr sym) (L : Laid ge sym C code) {s1 s2} (h : Run cfg xi ge s1 s2) : ∀ {rs m x}, s1 = .State rs m → Map rd wr adr m → At_ C adr rs m x → ∃ rs' m', s2 = .State rs' m' ∧ Leads rd wr code (At_ C adr rs' m') x ∧ Map rd wr adr m' := by
  induction h with
  | nil => intro rs m x e M A; exact ⟨rs, m, e, .here A, M⟩
  | cons H g _ ih =>
    intro rs m x e M A
    cases e
    obtain ⟨_, rs1, m1, e1, l1, M1⟩ := num_step K L M H g A
    -- where the run ends doesn't depend on the state of the processor
    obtain ⟨y, _, q⟩ := l1.some
    obtain ⟨rs2, m2, e2, _, M2⟩ := ih e1 M1 q
    refine ⟨rs2, m2, e2, l1.imp fun z q => ?_, M2⟩
    obtain ⟨_, _, e3, l, _⟩ := ih e1 M1 q
    cases e2.symm.trans e3; exact l
end
/-! ## An example -/
namespace Example
/-- `movq %rbx, (%rax); 1: jmp 1` -/
def f : X86.Asm.function := { fn_sig := AST.signature_main, fn_code := [.Pmovq_mr (.Addrmode (some .RAX) none (.inl .Z0)) .RBX, .Plabel .xH, .Pjmp_l .xH] }
def p : X86.Asm.program := { prog_defs := [(.xH, .Gfun (.Internal f))], prog_public := [], prog_main := .xH }
def ge : AGe := Genv.globalenv p
/-- 4 bytes for the first instruction, 2 for the jump -/
def C (_ : Values.block) (o : ptrofs) : Word := if o = Ptrofs.zero then 4096 else if o = Ptrofs.one ∨ o = Ptrofs.repr (.Zpos (.xO .xH)) then 4100 else 4102
def code : Code := fun a => if a = 4096 then some (.store .q ⟨some 0, none, 0⟩ 1, 4100) else if a = 4100 then some (.jmp 4100, 4102) else none
example : Genv.find_funct_ptr ge .xH = some (.Internal f) := rfl
/-- two blocks of memory: 1 byte for the function, 8 bytes for data -/
def m0 : mem := (Mem.alloc Mem.empty .Z0 (.Zpos .xH)).1
def m : mem := (Mem.alloc m0 .Z0 (.Zpos (.xO (.xO (.xO .xH))))).1
theorem undef_cell {z : Z} : Maps.ZMap.get z (Maps.ZMap.init memval.Undef) = .Undef := Maps.ZMap.gi_proof _ _ _
/-- where the two blocks are, and what may be touched -/
def adr (b : Values.block) : Word := if b = .xO .xH then 0x5000 else 0x2000
def ok (a : Word) : Bool := 0x2000 ≤ a.toNat ∧ a.toNat < 0x5008
theorem perms {b} {o : _root_.Int} {k q} (h : Mem.perm m b (zOfInt o) k q) : (b = .xH ∧ o = 0) ∨ (b = .xO .xH ∧ 0 ≤ o ∧ o < 8) := by
  have := Mem.perm_alloc_inv _ _ _ _ _ (show Mem.alloc m0 .Z0 (.Zpos (.xO (.xO (.xO .xH)))) = (m, .xO .xH) from rfl) _ _ _ _ h
  split at this
  · next e _ =>
    have a : 0 ≤ intOfZ (zOfInt o) := this.1
    have b : intOfZ (zOfInt o) < 8 := this.2
    rw [intOfZ_zOfInt] at a b
    exact .inr ⟨e, a, b⟩
  · have := Mem.perm_alloc_inv _ _ _ _ _ (show Mem.alloc Mem.empty .Z0 (.Zpos .xH) = (m0, .xH) from rfl) _ _ _ _ this
    split at this
    · next e _ =>
      have a : 0 ≤ intOfZ (zOfInt o) := this.1
      have b : intOfZ (zOfInt o) < 1 := this.2
      rw [intOfZ_zOfInt] at a b
      exact .inl ⟨e, by omega⟩
    · have := Mem.perm_valid_block _ _ _ _ _ this
      exact absurd this (Nat.not_lt.2 (posToNat_positive _))
theorem map : Map ok ok adr m := by
  have a1 : (adr .xH).toNat = 0x2000 := rfl
  have a2 : (adr (.xO .xH)).toNat = 0x5000 := rfl
  have fine : ∀ b (o : _root_.Int) q, Mem.perm m b (zOfInt o) .Cur q → ok (at_ adr b o) = true := fun b o q h => by
    have g : ((at_ adr b o).toNat : _root_.Int) = (adr b).toNat + o ∧ 0x2000 ≤ (adr b).toNat + o ∧ (adr b).toNat + o < 0x5008 := by
      rcases perms h with ⟨rfl, rfl⟩ | ⟨rfl, h1, h2⟩
      · exact ⟨at_nat (by omega) (by omega), by omega, by omega⟩
      · exact ⟨at_nat (by omega) (by omega), by omega, by omega⟩
    exact decide_eq_true (by omega)
  refine ⟨fun b o h => ?_, fun b o b' o' h h' e => ?_, fun b o => fine b o _, fun b o => fine b o _⟩
  · rcases perms h with ⟨rfl, rfl⟩ | ⟨rfl, h1, h2⟩ <;> omega
  · rcases perms h with ⟨rfl, rfl⟩ | ⟨rfl, h1, h2⟩ <;> rcases perms h' with ⟨rfl, rfl⟩ | ⟨rfl, h1', h2'⟩
    · exact ⟨rfl, rfl⟩
    · omega
    · omega
    · exact ⟨rfl, by omega⟩
theorem find_cons (z : Z) (a l) : X86.Asm.find_instr z (a :: l) = if intOfZ z = 0 then some a else X86.Asm.find_instr (ZArith.BinInt.Z.sub z (.Zpos .xH)) l := by
  show (match Coqlib.zeq z .Z0 with | .left _ => _ | .right _ => _) = _
  split
  · next e _ => subst e; rfl
  · next e _ => rw [if_neg fun h => e (by have := congrArg zOfInt h; rwa [zOfInt_intOfZ] at this)]; rfl
theorem laid {sym} : Laid ge sym C code := by
  intro fb g o i h1 h2 _
  obtain ⟨id, h⟩ := Genv.find_funct_ptr_inversion _ _ p fb _ h1
  cases List.mem_singleton.1 h
  have uo : intOfZ (Ptrofs.unsigned o) = ((bvp o).toNat : _root_.Int) := un_bv (n := 64) o
  have at_ : ∀ {k : ptrofs}, (bvp o).toNat = (bvp k).toNat → o = k := fun h => bv_inj (n := 64) (BitVec.eq_of_toNat_eq h)
  have h2 : X86.Asm.find_instr (Ptrofs.unsigned o) [_, _, _] = some i := h2
  rw [find_cons, find_cons, find_cons] at h2
  simp only [zsub, uo] at h2
  have one : intOfZ (.Zpos .xH) = 1 := rfl
  split at h2
  · obtain rfl : o = Ptrofs.zero := at_ (show _ = 0 by omega)
    cases h2; exact ⟨_, rfl, _, rfl, rfl⟩
  · split at h2
    · obtain rfl : o = Ptrofs.one := at_ (show _ = 1 by omega)
      cases h2; exact ⟨_, rfl, rfl⟩
    · split at h2
      · obtain rfl : o = Ptrofs.repr (.Zpos (.xO .xH)) := at_ (show _ = 2 by omega)
        cases h2; exact ⟨_, rfl, _, rfl, rfl⟩
      · cases h2
/-- the start: rax points to the 8 bytes, rbx is 7 -/
def rs : regset
  | .PC => .Vptr .xH Ptrofs.zero
  | .IR .RAX => .Vptr (.xO .xH) Ptrofs.zero
  | .IR .RBX => .Vlong (Int64.repr (.Zpos (.xI (.xI .xH))))
  | _ => .Vundef
theorem linked : Linked ge adr fun _ => 0x2000 := fun id b h => by
  have l : posToNat b < 2 := ge.genv_symb_range _ h
  unfold adr
  rw [if_neg fun e => by subst e; exact absurd l (by decide)]
/-- **Everything that is asked for is possible, and something is said**: on the processor, with 0x5000 in rax, 7 in rbx, and anything in the other registers and in memory, the first instruction of the example leads to a state in which the eight bytes at 0x5000 are the number 7,
    and the processor goes on at the jump -/
theorem sample (s : St) (h0 : s.g 0 = 0x5000) (h1 : s.g 1 = 7) : Leads ok ok code (fun x => rdN x.1.mem 8 0x5000 = 7 ∧ x.2 = 4100) (s, 4096) := by
  have v7 : bl (Int64.repr (.Zpos (.xI (.xI .xH)))) = 7 := rfl
  have full : ∀ (o : _root_.Int), 0 ≤ o → o < 8 → ∀ q, Mem.perm m (.xO .xH) (zOfInt o) .Cur q := fun o a b q =>
    Mem.perm_implies _ _ _ _ _ _ (Mem.perm_alloc_2 _ _ _ _ _ (show Mem.alloc m0 .Z0 (.Zpos (.xO (.xO (.xO .xH)))) = (m, .xO .xH) from rfl) (zOfInt o) .Cur
      ⟨by show 0 ≤ intOfZ (zOfInt o); rw [intOfZ_zOfInt]; exact a, by show intOfZ (zOfInt o) < 8; rw [intOfZ_zOfInt]; exact b⟩) (perm_order.perm_F_any _)
  have A : Agree adr rs m s := by
    refine ⟨fun r => ?_, bit_undef _, bit_undef _, bit_undef _, bit_undef _, fun b o h => ?_⟩
    · cases r <;> first | exact h0 | exact h1 | exact trivial
    · -- nothing has been written yet
      have : cell m b o = .Undef := by
        rcases perms h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact undef_cell (z := zOfInt o)
      rw [this]; exact trivial
  -- the store is possible for compiled code
  obtain ⟨m', st⟩ := Mem.valid_access_store m .Mint64 (.xO .xH) .Z0 (.Vlong (Int64.repr (.Zpos (.xI (.xI .xH))))) ⟨fun o h => by
    have a : 0 ≤ intOfZ o := h.1
    have b : intOfZ o < 8 := h.2
    have := full (intOfZ o) a b .Writable
    rwa [zOfInt_intOfZ] at this, .Z0, rfl⟩
  have ex : X86.Asm.exec_instr ge f (.Pmovq_mr (.Addrmode (some .RAX) none (.inl .Z0)) .RBX) rs m = .Next (nextinstr_nf rs) m' := by
    simp only [X86.Asm.exec_instr]
    unfold X86.Asm.exec_store
    have e : Mem.storev .Mint64 m (X86.Asm.eval_addrmode ge (.Addrmode (some .RAX) none (.inl .Z0)) rs) (X86.Asm.Pregmap.get (.IR .RBX) rs) = some m' := st
    rw [e]; rfl
  have ⟨l, M'⟩ := lowered (rd := ok) (wr := ok) (C := C) (code := code) map linked A (fb := .xH) (o := Ptrofs.zero) rfl ex rfl ⟨_, rfl, rfl⟩
  refine l.imp fun x ⟨A', fb, o, e1, e2⟩ => .here ⟨?_, ?_⟩
  · have ld := Mem.load_store_same _ _ _ _ _ _ st
    have := (loaded (v := .Vptr (.xO .xH) Ptrofs.zero) (x := 0x5000) M' A'.same (show Chunk .Mint64 .q false from trivial) ld rfl).2
    have : extend false (BitVec.ofNat 64 (rdN x.1.mem 8 0x5000)) = 7 := this
    have := congrArg BitVec.toNat this
    have l := rdN_lt x.1.mem 8 0x5000
    unfold extend at this
    rw [if_neg (by decide), BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_mod, Nat.mod_eq_of_lt l] at this
    exact this
  · cases e1; exact e2
end Example
#print axioms lowered
#print axioms num_step
#print axioms num_run
#print axioms Example.laid
#print axioms Example.sample
end Lower
