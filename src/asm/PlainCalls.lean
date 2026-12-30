-- SPDX-License-Identifier: LicenseRef-INRIA-CompCert
/-
  Calls, returns and frames as the compiler's printer writes them, on numbers: `call` pushes the address behind it, `ret` jumps to it, `sub` and `add` make and remove a frame.
  `LowerFrames.lean` had other instructions for them, because in CompCert's semantics a return address isn't the address of an instruction.  By `AnyReturn.lean` compiled code can't tell.
    Part 1  what the place for the return address shows
    Part 2  instructions
    Part 3  bytes that compiled code can't reach
    Part 4  each kind of step
    Part 5  who is called by whom
    Part 6  runs and whole programs: `plain_run`, `plain_ends`, `compiled_ends`
  This file depends on code under INRIA's non-commercial license (see ../README.md).
-/
import AnyReturn
import LowerFrames
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option autoImplicit false
namespace PlainCalls
open CompCert4Lean CompCert4Lean.Lib CompCert4Lean.Lib.Integers CompCert4Lean.Common CompCert4Lean.Common.Values CompCert4Lean.Common.Memory CompCert4Lean.Common.Memtype
open CompCert4Lean.Common.Globalenvs
open CompCert4Lean.X86.Asm (instruction regset)
open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open Machine Lower
open AnyReturn (Fr VSt VStep Now noflags)

/-! ## Part 1. What the place for the return address shows -/
/-- a number as a value -/
def num (x : Word) : val := .Vlong (Int64.repr (zOfInt x.toNat))
theorem bl_num (x : Word) : bl (Int64.repr (zOfInt x.toNat)) = x := (bv_int_repr (n := 64) _).trans (ofInt_nat x)
/-- `C` says where instructions are.  If the size of a frame is a multiple of 16, then CompCert has the return address where `call` has pushed the real one, and there compiled code sees this.  If not, `call` has pushed it 8 bytes higher, and in CompCert's place is whatever was there -/
def shows (C : Values.block → ptrofs → Word) (z : Z) : val → val
  | .Vptr fb o => if size z = intOfZ z then num (C fb o) else .Vundef
  | .Vlong n => if bl n = 0 then Vnullptr else .Vundef
  | _ => .Vundef
theorem shows_fine (C) : AnyReturn.Fine (shows C) := ⟨fun z v => by cases v <;> dsimp only [shows] <;> first | exact trivial | (split <;> exact trivial), fun z => rfl⟩
/-- **Where the program ends**: the address to which its first function returns.  In CompCert's semantics that is 0; here it is whatever address is on the stack at the start, for instance that of the instruction behind the `call` of the start-up code -/
class End where
  stop : Word
export End (stop)
/-- the word at `q` is the address of the place `p`: of an instruction, or `stop` if the program ends there -/
def RetAt [End] (C : Values.block → ptrofs → Word) (mm : Word → BitVec 8) (q : Nat) (p : val) : Prop := Place C stop p (rd8 mm (W q))
theorem holds_shown [End] {C adr z p x} (e : size z = intOfZ z) (nz : p ≠ Vnullptr) (h : Place C stop p x) : Holds adr (shows C z p) x := by
  cases p with
  | Vlong n =>
    dsimp only [shows]
    split
    · next e =>
      have : n = Int64.zero := bv_inj (n := 64) (Eq.trans e (bv_zero (n := 64)).symm)
      exact absurd (by rw [this]; rfl) nz
    · exact trivial
  | Vptr fb o => dsimp only [shows]; rw [if_pos e]; exact (h.1 _ _ rfl).trans (bl_num _).symm
  | _ => exact trivial
theorem place_shown [End] {C adr z p v x} (e : size z = intOfZ z) (zero : p = Vnullptr → stop = 0) (l : Val.lessdef (shows C z p) v) (h : Holds adr v x) : Place C stop p x := by
  constructor
  · rintro fb o rfl
    dsimp only [shows] at l; rw [if_pos e] at l
    cases l; exact Eq.trans h (bl_num _)
  · intro e
    subst e
    cases l; exact Eq.trans h (zero rfl).symm
/-- the frames as `LowerFrames.lean` has them -/
def fr (L : List Fr) : Frames := L.map fun e => (e.b, e.sz)
theorem used_fr : ∀ L : List Fr, used (fr L) = AnyReturn.used L
  | [] => rfl
  | e :: L => congrArg (size e.sz + ·) (used_fr L)
theorem last_fr (L : List Fr) : last (fr L) = AnyReturn.last L := by cases L <;> rfl

/-! ## Part 2. The instructions -/
/-- **What the printer writes** (`AsmPrint.lean`).  Only in the function with which the program begins it is different: CompCert's semantics has 0 there for the old rsp and for the return address.  If the size of its frame isn't a multiple of 16, the 0 for the return address isn't where `call` has pushed the real one, so that this one is still there at the end -/
def frame (ent : AST.ident → Word) (first : Bool) : instruction → Option (List Op)
  | .Pallocframe sz ra link => some (.bini .sub .q rsp (W (bytes sz) - 8) :: if first then [.imm .q rax 0, .store .q (sp_ (bvp link)) rax, .store .q (sp_ (bvp ra)) rax] else [.lea .q rax (sp_ (W (bytes sz))), .store .q (sp_ (bvp link)) rax])
  | .Pfreeframe sz _ _ => some [.bini .add .q rsp (W (bytes sz) - 8)]
  | .Pcall_s id _ => some [.call (ent id)]
  | .Pjmp_s id _ => some [.jmp (ent id)]
  | .Pret => some [.ret]
  | _ => none
/-- the instruction is covered, and a frame has the form that CompCert's frames have: a multiple of 8 bytes, the last 8 for the return address -/
def fits : instruction → Bool
  | .Pallocframe sz ra link => decide (0 < intOfZ sz) && decide (intOfZ sz % 8 = 0) && decide (((bvp ra).toNat : _root_.Int) + 8 = intOfZ sz) && decide ((bvp link).toNat + 8 ≤ (bvp ra).toNat)
  | .Pfreeframe sz ra _ => decide (((bvp ra).toNat : _root_.Int) + 8 = intOfZ sz)
  | .Pcall_s .. | .Pjmp_s .. | .Pret => true
  | i => plain i
section
variable {rd wr : Word → Bool} {code : Code} {P : St × Word → Prop} {a n : Word} {s : St}
theorem i_bini {o d x} (c : code a = some (.bini o .q d x, n)) (k : ∀ s' : St, s'.g d = o.on (s.g d) x → (∀ r, r ≠ d → s'.g r = s.g r) → s'.mem = s.mem → Leads rd wr code P (s', n)) : Leads rd wr code P (s, a) :=
  one c fun any => ⟨_, rfl, k _ (by simp [St.put, St.get, Width.bits]) (fun r h => by simp [St.put, h]) rfl⟩
theorem i_call {t} (c : code a = some (.call t, n)) (w : may wr 8 (s.g rsp - 8) = true) (k : ∀ s' : St, s'.g rsp = s.g rsp - 8 → (∀ r, r ≠ rsp → s'.g r = s.g r) → s'.fl = s.fl → s'.mem = wrN s.mem 8 (s.g rsp - 8) n.toNat → Leads rd wr code P (s', t)) : Leads rd wr code P (s, a) :=
  one c fun any => ⟨_, if_pos w, k _ (by simp [St.put]) (fun r h => by simp [St.put, h]) rfl rfl⟩
end
/-- reading what is there and writing it again changes nothing -/
theorem wr_back (mm : Word → BitVec 8) (n : Nat) (a : Word) : wrN mm n a (rdN mm n a) = mm := by
  funext x
  unfold wrN
  split
  · next l =>
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, show 2 ^ 8 = 256 from rfl, rd_byte mm n a _ l, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
  · rfl
/-- a store that the processor doesn't make, because what is there will do -/
theorem already {rd wr adr m m' mm v w a} (M : Map rd wr adr m) (S : Same adr m mm) (h : Mem.storev .Mint64 m v w = some m') (hv : Holds adr v a) (hw : Holds adr w (rd8 mm a)) : Map rd wr adr m' ∧ Same adr m' mm := by
  obtain ⟨_, M', S'⟩ := stored (c := .Mint64) (z := .q) (sx := false) M S trivial h hv hw
  have e : (rd8 mm a).toNat = rdN mm 8 a := (rd8_nat mm a).symm
  rw [show Size.q.bytes = 8 from rfl, e, wr_back] at S'
  exact ⟨M', S'⟩

/-! ## Part 3. Bytes that compiled code can't reach

Where a frame's size isn't a multiple of 16, the real return address lies behind it. -/
/-- those bytes -/
def beyond (top : Nat) : List Fr → Word → Bool
  | [], _ => false
  | e :: L, a => (decide (size e.sz ≠ intOfZ e.sz) && decide ((top : _root_.Int) - AnyReturn.used L - 8 ≤ a.toNat ∧ (a.toNat : _root_.Int) < top - AnyReturn.used L)) || beyond top L a
theorem beyond_low {top a} : ∀ {L : List Fr}, (∀ e ∈ fr L, 0 < intOfZ e.2) → beyond top L a = true → (top : _root_.Int) - AnyReturn.used L ≤ a.toNat
  | e :: L, p, h => by
    have p1 := p (e.b, e.sz) List.mem_cons_self
    have p1 : 0 < intOfZ e.sz := p1
    have s1 := size_ge e.sz
    have p2 : ∀ x ∈ fr L, 0 < intOfZ x.2 := fun x m => p x (List.mem_cons_of_mem _ m)
    have : AnyReturn.used (e :: L) = size e.sz + AnyReturn.used L := rfl
    unfold beyond at h
    rw [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
    rcases h with ⟨_, h⟩ | h
    · omega
    · have := beyond_low p2 h; omega
theorem beyond_not {adr : Values.block → Word} {top : Nat} : ∀ {L : List Fr}, (∀ e ∈ fr L, 0 < intOfZ e.2) → (∀ e ∈ fr L, intOfZ e.2 % 8 = 0) → Placed adr top (fr L) → ∀ {b z} {x : Word} {o : _root_.Int}, (b, z) ∈ fr L → 0 ≤ o → o < intOfZ z → (x.toNat : _root_.Int) = (adr b).toNat + o → beyond top L x = false
  | e :: L, p, q, P, b, z, x, o, m, h1, h2, hx => by
    have p1 : 0 < intOfZ e.sz := p (e.b, e.sz) List.mem_cons_self
    have q1 : intOfZ e.sz % 8 = 0 := q (e.b, e.sz) List.mem_cons_self
    have s1 := size_ge e.sz
    have p2 : ∀ x ∈ fr L, 0 < intOfZ x.2 := fun x m => p x (List.mem_cons_of_mem _ m)
    have q2 : ∀ x ∈ fr L, intOfZ x.2 % 8 = 0 := fun x m => q x (List.mem_cons_of_mem _ m)
    have P1 : ((adr e.b).toNat : _root_.Int) = top - used (fr (e :: L)) := P.1
    have u1 : used (fr (e :: L)) = size e.sz + used (fr L) := rfl
    have u2 := used_fr L
    unfold beyond
    rw [Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]
    cases m with
    | head =>
      constructor
      · by_cases g : size e.sz = intOfZ e.sz
        · exact .inl fun h => h g
        · refine .inr fun h => ?_; omega
      · cases g : beyond top L x with
        | false => rfl
        | true => have := beyond_low p2 g; omega
    | tail _ m =>
      have m : (_, z) ∈ fr L := m
      have := placed_in p2 P.2 m
      refine ⟨.inr fun h => by omega, beyond_not p2 q2 P.2 m h1 h2 hx⟩
/-- the processor does the same where it may write more -/
theorem exec_more {rd wr wr' : Word → Bool} {any nxt o s r} (h : ∀ a, wr' a = true → wr a = true) (e : exec ⟨rd, wr', any⟩ nxt o s = some r) : exec ⟨rd, wr, any⟩ nxt o s = some r := by
  have m : ∀ {n a}, may wr' n a = true → may wr n a = true := fun {n} => by
    induction n with
    | zero => exact fun _ => rfl
    | succ n ih => intro a g; unfold may at g ⊢; rw [Bool.and_eq_true] at g ⊢; exact ⟨h _ g.1, ih g.2⟩
  cases o <;> simp only [exec] at e ⊢ <;> first
    | exact e
    | (repeat' split at e) <;> first
      | (cases e; done)
      | (rw [if_pos (m ‹_›)]; exact e)
      | (rw [if_pos ‹_›, if_pos (m ‹_›)]; exact e)
      | (rw [if_pos ⟨And.left ‹_ ∧ _›, m (And.right ‹_ ∧ _›)⟩]; exact e)
/-- whether an instruction has a result doesn't depend on what it leaves in the flags -/
theorem exec_any {rd wr : Word → Bool} {any any' nxt o s r} (e : exec ⟨rd, wr, any⟩ nxt o s = some r) : ∃ r', exec ⟨rd, wr, any'⟩ nxt o s = some r' := by
  cases o <;> simp only [exec] at e ⊢ <;> first
    | exact ⟨_, rfl⟩
    | (repeat' split at e) <;> first
      | (cases e; done)
      | (rw [if_pos ‹_›]; exact ⟨_, rfl⟩)
      | (rw [if_pos ‹_›, if_pos ‹_›]; exact ⟨_, rfl⟩)
      | (simp_all; done)
theorem leads_more {rd wr wr' : Word → Bool} {code P x} (h : ∀ a, wr' a = true → wr a = true) (l : Leads rd wr' code P x) : Leads rd wr code P x := by
  induction l with
  | here p => exact .here p
  | step a _ ih =>
    obtain ⟨y, a⟩ := a
    refine .step ⟨y, ?_⟩ fun z g => ih z ?_
    · cases a with | go c e => exact .go c (exec_more h e)
    · cases a with
      | go c e =>
        cases g with
        | go c' e' =>
          cases c.symm.trans c'
          obtain ⟨z', e2⟩ := exec_any (any' := _) e
          cases (exec_more h e2).symm.trans e'
          exact .go c e2

/-! ## Part 4. Each kind of step -/
/-- the return addresses of all functions that have a frame.  Where compiled code can see the place, the frame's own `w` says what is there; where it can't, the bytes themselves say it.  Only the first frame returns to the end -/
def Backs [End] (C : Values.block → ptrofs → Word) (top : Nat) (mm : Word → BitVec 8) : List Fr → Prop
  | [] => True
  | e :: L => e.w = shows C e.sz e.p ∧ (size e.sz ≠ intOfZ e.sz → RetAt C mm ((top : _root_.Int) - AnyReturn.used L - 8).toNat e.p) ∧ (e.p = Vnullptr ↔ L = []) ∧ Backs C top mm L
/-- **The processor has what the machine of `AnyReturn.lean` has** -/
structure Num [End] (rd wr : Word → Bool) (C : Values.block → ptrofs → Word) (top N : Nat) (adr : Values.block → Word) (x : VSt) (s : St) : Prop where
  inv : Inv rd wr adr top N (fr x.L) x.m
  eight : ∀ e ∈ fr x.L, intOfZ e.2 % 8 = 0
  regs : ∀ r, r ≠ .RSP → Holds adr (x.rs (.IR r)) (s.g (reg r))
  sp : x.rs (.IR .RSP) = AnyReturn.last x.L
  rsp_ : ((s.g rsp).toNat : _root_.Int) = top - AnyReturn.used x.L - if x.t then 8 else 0
  zf : Bit (x.rs (.CR .ZF)) s.fl.zf
  cf : Bit (x.rs (.CR .CF)) s.fl.cf
  sf : Bit (x.rs (.CR .SF)) s.fl.sf
  of : Bit (x.rs (.CR .OF)) s.fl.of
  same : Same adr x.m s.mem
  backs : Backs C top s.mem x.L
  ra : x.t = true → RetAt C s.mem (s.g rsp).toNat (x.rs .RA) ∧ (x.rs .RA = Vnullptr ↔ x.L = [])
section
variable {rd wr : Word → Bool} {adr : Values.block → Word} {top N : Nat} {L : List Fr} {rs rs' : regset} {m m' : mem} {s : St} {t : Bool}
variable {ge : AGe} {sym : AST.ident → Word} {code : Code} {C : Values.block → ptrofs → Word} {f : X86.Asm.function} {fb : Values.block} {o : ptrofs}
theorem used_pos (I : Inv rd wr adr top N (fr L) m) : 0 ≤ AnyReturn.used L ∧ AnyReturn.used L ≤ N := by have := used_nonneg I.pos; have := I.fit; rw [used_fr] at *; exact ⟨by omega, by omega⟩
theorem ret_same [End] {mm mm' : Word → BitVec 8} {q p} (h : RetAt C mm q p) (e : rd8 mm' (W q) = rd8 mm (W q)) : RetAt C mm' q p := by unfold RetAt; rw [e]; exact h
/-- what happens below all these places doesn't change them -/
theorem backs_low [End] {mm mm' : Word → BitVec 8} (hi : top + 8 < 2 ^ 64) : ∀ {L : List Fr}, (∀ e ∈ fr L, 0 < intOfZ e.2) → AnyReturn.used L + 8 ≤ top → (∀ q : Nat, (top : _root_.Int) - AnyReturn.used L ≤ q → q + 8 ≤ top → rd8 mm' (W q) = rd8 mm (W q)) → Backs C top mm L → Backs C top mm' L
  | [], _, _, _, _ => trivial
  | e :: L, p, l, h, ⟨a, b, c, d⟩ => by
    have p1 : 0 < intOfZ e.sz := p (e.b, e.sz) List.mem_cons_self
    have s1 := size_ge e.sz
    have p2 : ∀ x ∈ fr L, 0 < intOfZ x.2 := fun x m => p x (List.mem_cons_of_mem _ m)
    have u : AnyReturn.used (e :: L) = size e.sz + AnyReturn.used L := rfl
    have u0 := used_nonneg p2
    rw [used_fr] at u0
    exact ⟨a, fun g => ret_same (b g) (h _ (by omega) (by omega)), c, backs_low hi p2 (by omega) (fun q l1 l2 => h q (by omega) l2) d⟩
/-- where the last frame is -/
def lastAt (adr : Values.block → Word) : List Fr → Word | [] => 0 | e :: _ => adr e.b
theorem holds_last (adr) (L : List Fr) : Holds adr (AnyReturn.last L) (lastAt adr L) := by
  cases L with
  | nil => rfl
  | cons e L => show adr e.b = adr e.b + bvp Ptrofs.zero; rw [show bvp Ptrofs.zero = 0#64 from bv_zero (n := 64), BitVec.add_zero]
/-- **`Pallocframe`** -/
theorem do_push [End] (Zn : Zone rd wr top N) (R : Num rd wr C top N adr ⟨true, L, rs, m⟩ s) {sz ra link} (n : Now ge rs fb o f (.Pallocframe sz ra link)) (ok : fits (.Pallocframe sz ra link) = true) (room : size sz + AnyReturn.used L ≤ N)
    (h : X86.Asm.exec_instr ge f (.Pallocframe sz ra link) (X86.Asm.Pregmap.set .RA (shows C sz (rs .RA)) rs) m = .Next rs' m') (pl : ((adr m.nextblock).toNat : _root_.Int) = top - (size sz + AnyReturn.used L)) {first : Bool} (fst : first = true ↔ L = [])
    {ent ops} (l : frame ent first (.Pallocframe sz ra link) = some ops) (c : Machine.At code (C fb o) ops (C fb (Ptrofs.add o Ptrofs.one))) :
    Leads rd wr code (fun y => Num rd wr C top N adr ⟨false, ⟨m.nextblock, sz, shows C sz (rs .RA), rs .RA⟩ :: L, noflags rs', m'⟩ y.1 ∧ Place C stop (noflags rs' .PC) y.2) (s, C fb o) := by
  cases l
  unfold fits at ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨pos, e8⟩, era⟩, elk⟩ := ok
  have I := R.inv
  obtain ⟨un, fit⟩ : 0 ≤ AnyReturn.used L ∧ AnyReturn.used L ≤ N := used_pos I
  have sg := size_ge sz
  have lo := Zn.low; have hi := Zn.high
  have bi := bytes_int pos
  have r0 : ((s.g rsp).toNat : _root_.Int) = top - AnyReturn.used L - 8 := R.rsp_
  obtain ⟨back, main⟩ := R.ra rfl
  have back : RetAt C s.mem (s.g rsp).toNat (rs .RA) := back
  have main : rs .RA = Vnullptr ↔ L = [] := main
  have u1 : used (fr (⟨m.nextblock, sz, shows C sz (rs .RA), rs .RA⟩ :: L)) = size sz + AnyReturn.used L := congrArg (size sz + ·) (used_fr L)
  have I0 : Inv rd wr adr top N (fr (⟨m.nextblock, sz, shows C sz (rs .RA), rs .RA⟩ :: L)) (Mem.alloc m .Z0 sz).1 := I.push Zn pos (by rw [show used ((m.nextblock, sz) :: fr L) = _ from u1]; exact room) (by rw [show used ((m.nextblock, sz) :: fr L) = _ from u1]; exact pl)
  have S0 := same_alloc R.same sz
  -- what CompCert's semantics does
  simp only [X86.Asm.exec_instr] at h
  split at h
  · cases h
  next m2 e2 =>
  split at h
  · cases h
  next m3 e3 =>
  cases h
  generalize eA : (adr m.nextblock).toNat = A at pl
  generalize e8' : (s.g rsp).toNat = t8 at r0 back
  have wA : adr m.nextblock = W A := word_of eA
  have w8 : s.g rsp = W t8 := word_of e8'
  have sum : W t8 + 8 = W A + W (bytes sz) := by rw [show (8 : Word) = W 8 from rfl, W_add, W_add]; congr 1; omega
  have hl : Holds adr (Val.offset_ptr (.Vptr m.nextblock Ptrofs.zero) link) (W A + bvp link) := by
    show W A + bvp link = adr m.nextblock + bvp (Ptrofs.add Ptrofs.zero link)
    rw [bvp_add, show bvp Ptrofs.zero = 0#64 from bv_zero (n := 64), BitVec.zero_add, wA]
  have hr : Holds adr (Val.offset_ptr (.Vptr m.nextblock Ptrofs.zero) ra) (W A + bvp ra) := by
    show W A + bvp ra = adr m.nextblock + bvp (Ptrofs.add Ptrofs.zero ra)
    rw [bvp_add, show bvp Ptrofs.zero = 0#64 from bv_zero (n := 64), BitVec.zero_add, wA]
  have aL : W A + bvp link = W (A + (bvp link).toNat) := by rw [← W_add]; congr 1; simp
  have aR : W A + bvp ra = W (A + (bvp ra).toNat) := by rw [← W_add]; congr 1; simp
  have hsp : rs (.IR .RSP) = AnyReturn.last L := R.sp
  -- the end is the same for both ways: `mm` is memory after the store of the link, `mm'` at the end
  have fin : ∀ (s' : St) (mm : Word → BitVec 8) (x : Word), Holds adr (rs (.IR .RSP)) x → (∀ r, r ≠ rax → r ≠ rsp → s'.g r = s.g r) → s'.g rax = x → s'.g rsp = W A → mm = wrN s.mem 8 (W A + bvp link) x.toNat →
      (∀ m2, Map rd wr adr m2 → Same adr m2 mm → ∀ m3, Mem.storev .Mint64 m2 (Val.offset_ptr (.Vptr m.nextblock Ptrofs.zero) ra) (shows C sz (rs .RA)) = some m3 → Map rd wr adr m3 ∧ Same adr m3 s'.mem) →
      (∀ q : Nat, (A : _root_.Int) + (if size sz = intOfZ sz then intOfZ sz else (bvp ra).toNat + 8) ≤ q → q + 8 ≤ top → rd8 s'.mem (W q) = rd8 mm (W q)) →
      Num rd wr C top N adr ⟨false, ⟨m.nextblock, sz, shows C sz (rs .RA), rs .RA⟩ :: L, noflags (X86.Asm.nextinstr (X86.Asm.Pregmap.set (.IR .RAX) (X86.Asm.Pregmap.get (.IR .RSP) (X86.Asm.Pregmap.set .RA (shows C sz (rs .RA)) rs)) (X86.Asm.Pregmap.set (.IR .RSP) (.Vptr m.nextblock Ptrofs.zero) (X86.Asm.Pregmap.set .RA (shows C sz (rs .RA)) rs)))), m'⟩ s' ∧
        Place C stop (noflags (X86.Asm.nextinstr (X86.Asm.Pregmap.set (.IR .RAX) (X86.Asm.Pregmap.get (.IR .RSP) (X86.Asm.Pregmap.set .RA (shows C sz (rs .RA)) rs)) (X86.Asm.Pregmap.set (.IR .RSP) (.Vptr m.nextblock Ptrofs.zero) (X86.Asm.Pregmap.set .RA (shows C sz (rs .RA)) rs)))) .PC) (C fb (Ptrofs.add o Ptrofs.one)) := by
    intro s' mm x hx ho hax hsp' hmm hra hq
    obtain ⟨_, M4, S4⟩ := stored (c := .Mint64) (z := .q) (sx := false) I0.map S0 trivial e2 hl hx
    obtain ⟨M5, S5⟩ := hra m2 M4 (by rw [hmm]; exact S4) m' e3
    have low : ∀ q : Nat, (A : _root_.Int) + (bvp ra).toNat ≤ q → q + 8 ≤ top → rd8 mm (W q) = rd8 s.mem (W q) := fun q h1 h2 => by
      rw [hmm, aL]; unfold rd8; rw [rd_wr_other (by omega) (by omega) (by omega)]
    refine ⟨⟨(I0.keep M4 fun b o p => (store_keeps e2).2).keep M5 fun b o p => (store_keeps e3).2, ?_, fun r nr => ?_, rfl, ?_, bit_undef _, bit_undef _, bit_undef _, bit_undef _, S5, ⟨rfl, fun g => ?_, main, ?_⟩, nofun⟩, ?_⟩
    · intro e m; cases m with | head => exact e8 | tail _ m => exact R.eight e m
    · have nn := reg_ne nr
      by_cases ea : r = .RAX
      · subst ea; exact (show s'.g rax = x from hax) ▸ hx
      · rw [ho _ (fun e => ea (reg_inj (b := .RAX) e)) nn]
        have : noflags (X86.Asm.nextinstr (X86.Asm.Pregmap.set (.IR .RAX) (X86.Asm.Pregmap.get (.IR .RSP) (X86.Asm.Pregmap.set .RA (shows C sz (rs .RA)) rs)) (X86.Asm.Pregmap.set (.IR .RSP) (.Vptr m.nextblock Ptrofs.zero) (X86.Asm.Pregmap.set .RA (shows C sz (rs .RA)) rs)))) (.IR r) = rs (.IR r) := by cases r <;> first | rfl | exact absurd rfl ea | exact absurd rfl nr
        exact (congrArg (Holds adr · _) this).mpr (R.regs r nr)
    · have u : AnyReturn.used (⟨m.nextblock, sz, shows C sz (rs .RA), rs .RA⟩ :: L) = size sz + AnyReturn.used L := rfl
      show ((s'.g rsp).toNat : _root_.Int) = _
      rw [hsp', W_nat (by omega), u]; simp only [Bool.false_eq_true, if_false]; omega
    · have e : ((top : _root_.Int) - AnyReturn.used L - 8).toNat = t8 := by omega
      dsimp only at g
      rw [e]
      exact ret_same back ((hq t8 (by rw [if_neg g]; omega) (by omega)).trans (low t8 (by omega) (by omega)))
    · refine backs_low hi (fun e m => I.pos e m) (by omega) (fun q h1 h2 => ?_) R.backs
      exact (hq q (by split <;> omega) h2).trans (low q (by omega) h2)
    · have : noflags (X86.Asm.nextinstr (X86.Asm.Pregmap.set (.IR .RAX) (X86.Asm.Pregmap.get (.IR .RSP) (X86.Asm.Pregmap.set .RA (shows C sz (rs .RA)) rs)) (X86.Asm.Pregmap.set (.IR .RSP) (.Vptr m.nextblock Ptrofs.zero) (X86.Asm.Pregmap.set .RA (shows C sz (rs .RA)) rs)))) .PC = .Vptr fb (Ptrofs.add o Ptrofs.one) := congrArg (Val.offset_ptr · Ptrofs.one) n.1
      exact ⟨fun fb' o' h => by cases this.symm.trans h; rfl, fun h => by cases this.symm.trans h⟩
  have may1 := stored (c := .Mint64) (z := .q) (sx := false) I0.map S0 trivial e2 hl (y := lastAt adr L) (hsp ▸ holds_last adr L : Holds adr (rs (.IR .RSP)) _)
  cases first with
  | false =>
    obtain ⟨n1, c1, n2, c2, n3, c3, rfl⟩ := c
    refine i_bini c1 fun s1 g1 o1 q1 => ?_
    have g1 : s1.g rsp = W A := by rw [g1, w8]; show W t8 - (W (bytes sz) - 8) = W A; bv_omega
    refine i_lea c2 fun s2 g2 o2 f2 q2 => ?_
    have h2 : s2.g rsp = W A := by rw [o2 _ (by decide), g1]
    have x3 : (sp_ (bvp link)).at s2 = W A + bvp link := by rw [sp_at, h2]
    refine i_store c3 (by rw [x3]; exact may1.1) (.here ?_)
    rw [x3]
    have hx : Holds adr (rs (.IR .RSP)) (s2.g rax) := by
      rw [hsp]
      cases L with
      | nil => exact absurd (fst.2 rfl) nofun
      | cons e L =>
        have p : ((adr e.b).toNat : _root_.Int) = top - used (fr (e :: L)) := I.placed.1
        rw [used_fr] at p
        show s2.g rax = adr e.b + bvp Ptrofs.zero
        rw [g2, sp_at, g1, show bvp Ptrofs.zero = 0#64 from bv_zero (n := 64), BitVec.add_zero, W_add]
        exact (word_of (by omega)).symm
    refine fin _ _ (s2.g rax) hx (fun r h h' => (o2 r h).trans (o1 r h')) rfl h2 (by rw [q2, q1]) (fun m2 M S m3 e => already M S e hr ?_) (fun q _ _ => rfl)
    by_cases al : size sz = intOfZ sz
    · refine holds_shown al (fun e => absurd (fst.2 (main.1 e)) nofun) ?_
      have : rd8 (wrN s2.mem 8 (W A + bvp link) (s2.g rax).toNat) (W A + bvp ra) = rd8 s.mem (W t8) := by
        rw [aL, aR, q2, q1, show A + (bvp ra).toNat = t8 by omega]; unfold rd8; rw [rd_wr_other (by omega) (by omega) (by omega)]
      rw [this]; exact back
    · have nz : rs .RA ≠ Vnullptr := fun e => absurd (fst.2 (main.1 e)) nofun
      generalize rs .RA = p at nz
      cases p with
      | Vptr fb o => dsimp only [shows]; rw [if_neg al]; exact trivial
      | Vlong n =>
        dsimp only [shows]; split
        · next e => exact absurd (congrArg val.Vlong (bv_inj (n := 64) (Eq.trans e (bv_zero (n := 64)).symm))) nz
        · exact trivial
      | _ => exact trivial
  | true =>
    have L0 := fst.1 rfl
    have ra0 := main.2 L0
    obtain ⟨n1, c1, n2, c2, n3, c3, n4, c4, rfl⟩ := c
    refine i_bini c1 fun s1 g1 o1 q1 => ?_
    have g1 : s1.g rsp = W A := by rw [g1, w8]; show W t8 - (W (bytes sz) - 8) = W A; bv_omega
    refine i_imm c2 fun s2 g2 o2 f2 q2 => ?_
    have h2 : s2.g rsp = W A := by rw [o2 _ (by decide), g1]
    have x3 : (sp_ (bvp link)).at s2 = W A + bvp link := by rw [sp_at, h2]
    refine i_store c3 (by rw [x3]; exact may1.1) ?_
    rw [x3]
    have x4 : (sp_ (bvp ra)).at ({ s2 with mem := wrN s2.mem 8 (W A + bvp link) (s2.g rax).toNat } : St) = W A + bvp ra := by rw [sp_at]; show s2.g rsp + _ = _; rw [h2]
    have hx : Holds adr (rs (.IR .RSP)) (s2.g rax) := by rw [hsp, L0]; exact g2
    have hw : Holds adr (shows C sz (rs .RA)) (s2.g rax) := by rw [ra0]; exact g2
    have M4 := stored (c := .Mint64) (z := .q) (sx := false) I0.map S0 trivial e2 hl hx
    refine i_store c4 (by rw [x4]; exact (stored (c := .Mint64) (z := .q) (sx := false) M4.2.1 M4.2.2 trivial e3 hr hw).1) (.here ?_)
    rw [x4]
    refine fin _ _ (s2.g rax) hx (fun r h h' => (o2 r h).trans (o1 r h')) rfl h2 rfl (fun m2 M S m3 e => (stored (c := .Mint64) (z := .q) (sx := false) M (by have S := S; rw [← q1, ← q2] at S; exact S) trivial e hr hw).2) (fun q h1 h2 => ?_)
    show rd8 (wrN _ 8 (W A + bvp ra) _) _ = _
    rw [aR]; unfold rd8; rw [rd_wr_other (by omega) (by omega) (by split at h1 <;> omega)]; dsimp only; rw [q2, q1]
/-- **`Pfreeframe`** -/
theorem do_pop [End] (Zn : Zone rd wr top N) {b sz w p} (R : Num rd wr C top N adr ⟨false, ⟨b, sz, w, p⟩ :: L, rs, m⟩ s) {ra link} (n : Now ge rs fb o f (.Pfreeframe sz ra link)) (ok : fits (.Pfreeframe sz ra link) = true)
    (h : X86.Asm.exec_instr ge f (.Pfreeframe sz ra link) rs m = .Next rs' m') (sh : Val.lessdef w (rs' .RA)) (sp : rs' (.IR .RSP) = AnyReturn.last L) (zero : p = Vnullptr → size sz = intOfZ sz → stop = 0)
    {ent first ops} (l : frame ent first (.Pfreeframe sz ra link) = some ops) (c : Machine.At code (C fb o) ops (C fb (Ptrofs.add o Ptrofs.one))) :
    Leads rd wr code (fun y => Num rd wr C top N adr ⟨true, L, noflags (X86.Asm.Pregmap.set .RA p rs'), m'⟩ y.1 ∧ Place C stop (noflags (X86.Asm.Pregmap.set .RA p rs') .PC) y.2) (s, C fb o) := by
  cases l
  have era : ((bvp ra).toNat : _root_.Int) + 8 = intOfZ sz := of_decide_eq_true ok
  have I := R.inv
  obtain ⟨un, fit⟩ : 0 ≤ AnyReturn.used (⟨b, sz, w, p⟩ :: L) ∧ AnyReturn.used (⟨b, sz, w, p⟩ :: L) ≤ N := used_pos I
  have u : AnyReturn.used (⟨b, sz, w, p⟩ :: L) = size sz + AnyReturn.used L := rfl
  have pos : 0 < intOfZ sz := I.pos (b, sz) List.mem_cons_self
  have sg := size_ge sz
  have lo := Zn.low; have hi := Zn.high
  have bi := bytes_int pos
  have r0 : ((s.g rsp).toNat : _root_.Int) = top - AnyReturn.used (⟨b, sz, w, p⟩ :: L) - 0 := R.rsp_
  have pl : ((adr b).toNat : _root_.Int) = top - used (fr (⟨b, sz, w, p⟩ :: L)) := I.placed.1
  rw [used_fr] at pl
  have un2 := used_nonneg (pos_tail I.pos)
  rw [show used (List.map (fun e : Fr => (e.b, e.sz)) L) = AnyReturn.used L from used_fr L] at un2
  have esp : rs (.IR .RSP) = .Vptr b Ptrofs.zero := R.sp
  simp only [X86.Asm.exec_instr] at h
  split at h
  · cases h
  next ra' e2 =>
  split at h
  · cases h
  next sp' e3 =>
  rw [show X86.Asm.Pregmap.get (.IR .RSP) rs = .Vptr b Ptrofs.zero from esp] at h e2
  dsimp only at h
  split at h
  · cases h
  next m2 e4 =>
  cases h
  generalize eA : (adr b).toNat = A at pl
  have wA : adr b = W A := word_of eA
  have gA : s.g rsp = W A := word_of (by omega)
  have hr : Holds adr (Val.offset_ptr (.Vptr b Ptrofs.zero) ra) (W A + bvp ra) := by
    show W A + bvp ra = adr b + bvp (Ptrofs.add Ptrofs.zero ra)
    rw [bvp_add, show bvp Ptrofs.zero = 0#64 from bv_zero (n := 64), BitVec.zero_add, wA]
  have aR : W A + bvp ra = W (A + (bvp ra).toNat) := by rw [← W_add]; congr 1; simp
  obtain ⟨_, t1⟩ := loaded (c := .Mint64) (z := .q) (sx := false) I.map R.same trivial e2 hr
  have t1 : Holds adr ra' (rd8 s.mem (W A + bvp ra)) := by
    have e : extend false (BitVec.ofNat (8 * Size.q.bytes) (rdN s.mem Size.q.bytes (W A + bvp ra))) = rd8 s.mem (W A + bvp ra) := BitVec.setWidth_eq _
    exact e ▸ t1
  obtain ⟨b1, b2, b3, b4⟩ := R.backs
  obtain ⟨t8, e8⟩ : ∃ t8 : Nat, (t8 : _root_.Int) = top - AnyReturn.used L - 8 := ⟨(top - AnyReturn.used L - 8).toNat, by omega⟩
  have there : RetAt C s.mem t8 p := by
    by_cases al : size sz = intOfZ sz
    · have b1 : w = shows C sz p := b1
      have := place_shown al (fun e => zero e al) (b1 ▸ sh) t1
      rw [aR, show A + (bvp ra).toNat = t8 by omega] at this; exact this
    · have := b2 al
      rwa [show ((top : _root_.Int) - AnyReturn.used L - 8).toNat = t8 by omega] at this
  obtain ⟨n1, c1, rfl⟩ := c
  refine i_bini c1 fun s1 g1 o1 q1 => .here ?_
  have g1 : s1.g rsp = W t8 := by
    rw [g1, gA]; show W A + (W (bytes sz) - 8) = W t8
    have : W A + W (bytes sz) = W t8 + 8 := by rw [show (8 : Word) = W 8 from rfl, W_add, W_add]; congr 1; omega
    bv_omega
  refine ⟨⟨I.pop e4, fun e m => R.eight e (List.mem_cons_of_mem _ m), fun r nr => ?_, sp, ?_, bit_undef _, bit_undef _, bit_undef _, bit_undef _, by rw [q1]; exact same_free R.same e4, by rw [q1]; exact b4, fun _ => ?_⟩, ?_⟩
  · rw [o1 _ (reg_ne nr)]
    have : noflags (X86.Asm.Pregmap.set .RA p (X86.Asm.nextinstr (X86.Asm.Pregmap.set (.IR .RSP) sp' (X86.Asm.Pregmap.set .RA ra' rs)))) (.IR r) = rs (.IR r) := by cases r <;> first | rfl | exact absurd rfl nr
    exact (congrArg (Holds adr · _) this).mpr (R.regs r nr)
  · show ((s1.g rsp).toNat : _root_.Int) = top - AnyReturn.used L - 8
    rw [g1, W_nat (by omega)]; omega
  · exact ⟨by rw [g1, W_nat (by omega), q1]; exact there, b3⟩
  · have : noflags (X86.Asm.Pregmap.set .RA p (X86.Asm.nextinstr (X86.Asm.Pregmap.set (.IR .RSP) sp' (X86.Asm.Pregmap.set .RA ra' rs)))) .PC = .Vptr fb (Ptrofs.add o Ptrofs.one) := congrArg (Val.offset_ptr · Ptrofs.one) n.1
    exact ⟨fun fb' o' h => by cases this.symm.trans h; rfl, fun h => by cases this.symm.trans h⟩
/-- **`call`** -/
theorem do_call [End] (Zn : Zone rd wr top N) (R : Num rd wr C top N adr ⟨false, L, rs, m⟩ s) (nl : L ≠ []) {id sg} (h : X86.Asm.exec_instr ge f (.Pcall_s id sg) rs m = .Next rs' m') (n : Now ge rs fb o f (.Pcall_s id sg))
    {ent first ops} (E : Entries ge C ent) (l : frame ent first (.Pcall_s id sg) = some ops) (c : Machine.At code (C fb o) ops (C fb (Ptrofs.add o Ptrofs.one))) :
    Leads rd wr code (fun y => Num rd wr C top N adr ⟨true, L, rs', m'⟩ y.1 ∧ Place C stop (rs' .PC) y.2) (s, C fb o) := by
  cases l; cases h
  have I := R.inv
  obtain ⟨un, fit⟩ : 0 ≤ AnyReturn.used L ∧ AnyReturn.used L ≤ N := used_pos I
  have lo := Zn.low; have hi := Zn.high
  have r0 : ((s.g rsp).toNat : _root_.Int) = top - AnyReturn.used L - 0 := R.rsp_
  generalize eT : (s.g rsp).toNat = T at r0
  have wT : s.g rsp = W T := word_of eT
  have a8 : W T - 8 = W (T - 8) := by have : W (T - 8) + 8 = W T := (W_add (T - 8) 8).trans (by congr 1; omega); rw [← this, BitVec.add_sub_cancel]
  have uf := used_fr L
  have free := fresh I (q := T - 8) (by omega) (by show ((T - 8 : Nat) : _root_.Int) + 8 ≤ top - used (fr L); omega)
  obtain ⟨n1, c1, rfl⟩ := c
  refine i_call c1 (by rw [wT, a8]; exact (Zn.may (by omega) (by omega)).2) fun s1 g1 o1 f1 q1 => .here ?_
  rw [wT, a8] at g1 q1
  have pc : rs .PC = .Vptr fb o := n.1
  have ra : X86.Asm.Pregmap.set .RA (Val.offset_ptr (X86.Asm.Pregmap.get .PC rs) Ptrofs.one) (X86.Asm.Pregmap.set .PC (Genv.symbol_address ge id Ptrofs.zero) rs) .RA = .Vptr fb (Ptrofs.add o Ptrofs.one) := by
    show Val.offset_ptr (rs .PC) Ptrofs.one = _; rw [pc]; rfl
  refine ⟨⟨I, R.eight, fun r nr => ?_, R.sp, ?_, f1 ▸ R.zf, f1 ▸ R.cf, f1 ▸ R.sf, f1 ▸ R.of, by rw [q1]; exact R.same.beside I.map (by omega) free, ?_, fun _ => ?_⟩, to_entry E id⟩
  · rw [o1 _ (reg_ne nr)]; exact R.regs r nr
  · show ((s1.g rsp).toNat : _root_.Int) = top - AnyReturn.used L - 8
    rw [g1, W_nat (by omega)]; omega
  · refine backs_low hi I.pos (show AnyReturn.used L + 8 ≤ top by omega) (fun q (h1 : (top : _root_.Int) - AnyReturn.used L ≤ q) h2 => ?_) R.backs
    rw [q1]; unfold rd8; rw [rd_wr_other (by omega) (by omega) (by omega)]
  · refine ⟨?_, fun e => absurd (ra.symm.trans e) nofun, fun e => absurd e nl⟩
    have v : rd8 s1.mem (W (s1.g rsp).toNat) = C fb (Ptrofs.add o Ptrofs.one) := by rw [g1, W_nat (by omega), q1]; exact rd8_same (by omega) _
    exact ⟨fun fb' o' h => by cases ra.symm.trans h; exact v, fun h => by cases ra.symm.trans h⟩
/-- a jump to another function, a call at the end of one -/
theorem do_tail [End] (R : Num rd wr C top N adr ⟨true, L, rs, m⟩ s) {id sg} (h : X86.Asm.exec_instr ge f (.Pjmp_s id sg) rs m = .Next rs' m')
    {ent first ops e} (E : Entries ge C ent) (l : frame ent first (.Pjmp_s id sg) = some ops) (c : Machine.At code (C fb o) ops e) :
    Leads rd wr code (fun y => Num rd wr C top N adr ⟨true, L, rs', m'⟩ y.1 ∧ Place C stop (rs' .PC) y.2) (s, C fb o) := by
  cases l; cases h
  obtain ⟨n1, c1, rfl⟩ := c
  exact i_jmp c1 (.here ⟨⟨R.inv, R.eight, R.regs, R.sp, R.rsp_, R.zf, R.cf, R.sf, R.of, R.same, R.backs, R.ra⟩, to_entry E id⟩)
/-- **`ret`** -/
theorem do_ret [End] (Zn : Zone rd wr top N) (R : Num rd wr C top N adr ⟨true, L, rs, m⟩ s) (h : X86.Asm.exec_instr ge f .Pret rs m = .Next rs' m')
    {ent first ops e} (l : frame ent first .Pret = some ops) (c : Machine.At code (C fb o) ops e) :
    Leads rd wr code (fun y => Num rd wr C top N adr ⟨false, L, rs', m'⟩ y.1 ∧ Place C stop (rs' .PC) y.2) (s, C fb o) := by
  cases l; cases h
  obtain ⟨un, fit⟩ : 0 ≤ AnyReturn.used L ∧ AnyReturn.used L ≤ N := used_pos R.inv
  have lo := Zn.low; have hi := Zn.high
  have r0 : ((s.g rsp).toNat : _root_.Int) = top - AnyReturn.used L - 8 := R.rsp_
  obtain ⟨back, _⟩ := R.ra rfl
  have back : RetAt C s.mem (s.g rsp).toNat (rs .RA) := back
  generalize e8 : (s.g rsp).toNat = t8 at r0 back
  have w8 : s.g rsp = W t8 := word_of e8
  obtain ⟨n1, c1, rfl⟩ := c
  refine i_ret c1 (by rw [w8]; exact (Zn.may (by omega) (by omega)).1) fun s1 g1 o1 f1 q1 => .here ?_
  refine ⟨⟨R.inv, R.eight, fun r nr => by rw [o1 _ (reg_ne nr)]; exact R.regs r nr, R.sp, ?_, f1 ▸ R.zf, f1 ▸ R.cf, f1 ▸ R.sf, f1 ▸ R.of, by rw [q1]; exact R.same, by rw [q1]; exact R.backs, nofun⟩, by rw [w8]; exact back⟩
  show ((s1.g rsp).toNat : _root_.Int) = top - AnyReturn.used L - 0
  rw [g1, w8, show W t8 + 8 = W (t8 + 8) from W_add t8 8, W_nat (by omega)]; omega
/-- the bytes behind the frames stay as long as compiled code does what CompCert's semantics allows -/
theorem backs_beyond [End] {mm mm' : Word → BitVec 8} (hi : top + 8 < 2 ^ 64) : ∀ {L : List Fr}, (∀ e ∈ fr L, 0 < intOfZ e.2) → AnyReturn.used L + 8 ≤ top → (∀ a, beyond top L a = true → mm' a = mm a) → Backs C top mm L → Backs C top mm' L
  | [], _, _, _, _ => trivial
  | e :: L, p, l, h, ⟨a, b, c, d⟩ => by
    have p1 : 0 < intOfZ e.sz := p (e.b, e.sz) List.mem_cons_self
    have s1 := size_ge e.sz
    have p2 : ∀ x ∈ fr L, 0 < intOfZ x.2 := fun x m => p x (List.mem_cons_of_mem _ m)
    have u : AnyReturn.used (e :: L) = size e.sz + AnyReturn.used L := rfl
    have u0 := used_nonneg p2
    rw [used_fr] at u0
    refine ⟨a, fun g => ret_same (b g) ?_, c, backs_beyond hi p2 (by omega) (fun a g => h a (by unfold beyond; rw [g, Bool.or_true])) d⟩
    unfold rd8
    refine congrArg _ (rdN_congr 8 _ fun j lj => h _ ?_)
    unfold beyond
    rw [W_add, W_nat (by omega), decide_eq_true g, decide_eq_true (by omega)]; rfl
/-- **The other instructions**, which are covered in `LowerSound.lean` -/
theorem do_plain [End] (Zn : Zone rd wr top N) (K : Linked ge adr sym) (R : Num rd wr C top N adr ⟨false, L, rs, m⟩ s) (nl : L ≠ []) (pc : rs .PC = .Vptr fb o) {i ops} (p : plain i = true)
    (h : X86.Asm.exec_instr ge f i rs m = .Next rs' m') (sp : rs' (.IR .RSP) = rs (.IR .RSP)) (l : lower sym (labels C fb f) i = some ops) (c : Machine.At code (C fb o) ops (C fb (Ptrofs.add o Ptrofs.one))) :
    Leads rd wr code (fun y => Num rd wr C top N adr ⟨false, L, rs', m'⟩ y.1 ∧ Place C stop (rs' .PC) y.2) (s, C fb o) := by
  cases L with
  | nil => exact absurd rfl nl
  | cons e L =>
    have I := R.inv
    obtain ⟨un, fit⟩ : 0 ≤ AnyReturn.used (e :: L) ∧ AnyReturn.used (e :: L) ≤ N := used_pos I
    have lo := Zn.low; have hi := Zn.high
    have r0 : ((s.g rsp).toNat : _root_.Int) = top - AnyReturn.used (e :: L) - 0 := R.rsp_
    have pl : ((adr e.b).toNat : _root_.Int) = top - used (fr (e :: L)) := I.placed.1
    rw [used_fr] at pl
    have z : bvp Ptrofs.zero = 0#64 := bv_zero (n := 64)
    have esp : rs (.IR .RSP) = .Vptr e.b Ptrofs.zero := R.sp
    have A : Agree adr rs m s := ⟨fun r => by
      by_cases e' : r = .RSP
      · subst e'
        rw [esp]
        show s.g rsp = adr e.b + bvp Ptrofs.zero
        rw [z, BitVec.add_zero]; exact BitVec.eq_of_toNat_eq (by omega)
      · exact R.regs r e', R.zf, R.cf, R.sf, R.of, R.same⟩
    -- compiled code can't reach the bytes behind the frames, so they may as well be read-only
    have M : Map rd (fun a => wr a && !beyond top (e :: L) a) adr m := ⟨I.map.inside, I.map.apart, I.map.rd, fun b o q => by
      have i := I.map.inside b o (perm_ne q)
      have a := at_nat (adr := adr) (b := b) i.1 (by omega)
      rw [I.map.wr b o q, Bool.true_and, Bool.not_eq_true']
      cases g : beyond top (e :: L) (at_ adr b o) with
      | false => rfl
      | true =>
        have g1 := beyond_low (L := e :: L) I.pos g
        have g2 : (at_ adr b o).toNat < top := by
          have : ∀ {L : List Fr} {a}, (∀ e ∈ fr L, 0 < intOfZ e.2) → beyond top L a = true → (a.toNat : _root_.Int) < top := by
            intro L a
            induction L with
            | nil => exact fun _ h => by cases h
            | cons e L ih =>
              intro p h
              have p2 : ∀ x ∈ fr L, 0 < intOfZ x.2 := fun x m => p x (List.mem_cons_of_mem _ m)
              have u0 := used_nonneg p2
              rw [used_fr] at u0
              unfold beyond at h
              rw [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
              rcases h with ⟨_, h⟩ | h
              · omega
              · exact ih p2 h
          have := this I.pos g; omega
        obtain ⟨z, h1, h2, h3⟩ := I.zone b o (perm_ne q) (by omega) (by omega)
        exact ((beyond_not I.pos R.eight I.placed h1 h2 h3 a).symm.trans g).symm⟩
    obtain ⟨q, M'⟩ := lowered M K A pc h l c
    have q := q.rom (rom := s.mem) fun _ _ => rfl
    refine (leads_more (fun a g => (Bool.and_eq_true _ _ ▸ g).1) q).imp fun y ⟨⟨A', fb', o', e1, e2⟩, ro⟩ => .here ⟨⟨I.keep ⟨M'.inside, M'.apart, M'.rd, fun b o q => (Bool.and_eq_true _ _ ▸ M'.wr b o q).1⟩ fun b o q => (plain_keeps p h).2, R.eight, fun r _ => A'.regs r, sp.trans R.sp, ?_, A'.zf, A'.cf, A'.sf, A'.of, A'.same, ?_, nofun⟩, ?_⟩
    · have g : Holds adr (rs' (.IR .RSP)) (y.1.g rsp) := A'.regs .RSP
      rw [sp, esp] at g
      have g : y.1.g rsp = adr e.b + bvp Ptrofs.zero := g
      show ((y.1.g rsp).toNat : _root_.Int) = top - AnyReturn.used (e :: L) - 0
      rw [g, z, BitVec.add_zero]; omega
    · exact backs_beyond hi I.pos (show AnyReturn.used (e :: L) + 8 ≤ top by omega) (fun a g => ro a (by dsimp only; rw [g]; simp)) R.backs
    · exact ⟨fun _ _ h => by cases e1.symm.trans h; exact e2, fun h => by cases e1.symm.trans h⟩
end

/-! ## Part 5. Who is called by whom

The function with which the program begins has the first frame, and nothing else has.  For that nobody may call it, and it may not end with a jump to another function. -/
def okI (main : AST.ident) (i : instruction) : Bool := fits i && match i with | .Pcall_s id _ | .Pjmp_s id _ => decide (posToNat id ≠ posToNat main) | _ => true
def noJump : instruction → Bool | .Pjmp_s .. => false | _ => true
def okD (main : AST.ident) (d : AST.ident × AST.globdef X86.Asm.fundef Unit) : Bool := match d.2 with
  | .Gfun (.Internal f) => (StackBound.body f).all (okI main) && (decide (posToNat d.1 ≠ posToNat main) || (StackBound.body f).all noJump)
  | _ => true
/-- **The computed check** on a program: every instruction is covered, frames have the form of CompCert's, nobody calls `main`, and it doesn't end with a jump -/
def covered (p : X86.Asm.program) : Bool := p.prog_defs.all (okD p.prog_main)
/-- **The computed check** that the program may end at any address: no frame of its first function has a size that is a multiple of 16.  Then the real return address is 8 bytes above CompCert's place for it, where compiled code can't reach -/
def skew (p : X86.Asm.program) : Bool := p.prog_defs.all fun d => match d.2 with
  | .Gfun (.Internal f) => decide (posToNat d.1 ≠ posToNat p.prog_main) || (StackBound.body f).all fun i => match i with | .Pfreeframe sz _ _ => decide (size sz ≠ intOfZ sz) | _ => true
  | _ => true
/-- the program ends at 0, or it may end anywhere -/
def Fair [End] (p : X86.Asm.program) : Prop := stop = 0 ∨ skew p = true
/-- the program has no external functions -/
def closed (p : X86.Asm.program) : Bool := p.prog_defs.all fun d => match d.2 with | .Gfun (.External _) => false | _ => true
section
variable {p : X86.Asm.program} {sb : Values.block}
abbrev Ge (p : X86.Asm.program) : AGe := Genv.globalenv p
theorem ok_instr (h : covered p = true) {fb f o i} (hf : Genv.find_funct_ptr (Ge p) fb = some (.Internal f)) (hi : X86.Asm.find_instr (Ptrofs.unsigned o) f.fn_code = some i) : okI p.prog_main i = true := by
  obtain ⟨id, m⟩ := Genv.find_funct_ptr_inversion _ _ _ _ _ hf
  have := List.all_eq_true.1 h _ m
  unfold okD at this
  dsimp only at this
  rw [Bool.and_eq_true] at this
  exact List.all_eq_true.1 this.1 _ (StackBound.find_mem hi)
theorem ok_fits (h : covered p = true) {fb f o i} (hf : Genv.find_funct_ptr (Ge p) fb = some (.Internal f)) (hi : X86.Asm.find_instr (Ptrofs.unsigned o) f.fn_code = some i) : fits i = true := by
  have := ok_instr h hf hi; unfold okI at this; rw [Bool.and_eq_true] at this; exact this.1
theorem ok_main (h : covered p = true) {fb f o i} (hs : Genv.find_symbol (Ge p) p.prog_main = some fb) (hf : Genv.find_funct_ptr (Ge p) fb = some (.Internal f)) (hi : X86.Asm.find_instr (Ptrofs.unsigned o) f.fn_code = some i) : noJump i = true := by
  have := List.all_eq_true.1 h _ (StackBound.in_defs hs hf)
  unfold okD at this
  dsimp only at this
  rw [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at this
  exact List.all_eq_true.1 (this.2.resolve_left fun n => n rfl) _ (StackBound.find_mem hi)
theorem Fair.zero [End] (h : Fair p) {fb f o sz ra link} (hs : Genv.find_symbol (Ge p) p.prog_main = some fb) (hf : Genv.find_funct_ptr (Ge p) fb = some (.Internal f)) (hi : X86.Asm.find_instr (Ptrofs.unsigned o) f.fn_code = some (.Pfreeframe sz ra link)) (al : size sz = intOfZ sz) : stop = 0 := by
  rcases h with h | h
  · exact h
  · have := List.all_eq_true.1 h _ (StackBound.in_defs hs hf)
    dsimp only at this
    rw [Bool.or_eq_true, decide_eq_true_eq] at this
    exact absurd al (of_decide_eq_true (List.all_eq_true.1 (this.resolve_left fun n => n rfl) _ (StackBound.find_mem hi)))
/-- if `v` is a place in a function, then in `main` if and only if `n` is 1 -/
def Fun (sb : Values.block) (n : Nat) (v : val) : Prop := ∀ fb o, v = .Vptr fb o → (fb = sb ↔ n = 1)
def Frames_ (sb : Values.block) : List Fr → Prop
  | [] => True
  | e :: L => Fun sb L.length e.p ∧ Frames_ sb L
/-- the function that runs has or gets the `n`-th frame; it is `main` if and only if `n` is 1; and so for all callers -/
structure Who (sb : Values.block) (x : VSt) : Prop where
  here : Fun sb (x.L.length + if x.t then 1 else 0) (x.rs .PC)
  ra : x.t = true → Fun sb x.L.length (x.rs .RA)
  frames : Frames_ sb x.L
theorem Fun.step {n v k} (h : Fun sb n v) : Fun sb n (Val.offset_ptr v k) := by
  intro fb o e
  cases v <;> cases e
  exact h _ _ rfl
/-- a covered instruction stays in its function -/
theorem plain_pc {ge f i rs m rs' m' fb o} (pc : rs .PC = .Vptr fb o) (p : plain i = true) (h : X86.Asm.exec_instr ge f i rs m = .Next rs' m') : ∃ o', rs' .PC = .Vptr fb o' := by
  have nx : ∀ {r : regset}, r .PC = rs .PC → ∃ o', X86.Asm.nextinstr r .PC = .Vptr fb o' := fun e => ⟨_, congrArg (Val.offset_ptr · Ptrofs.one) (e.trans pc)⟩
  have nf : ∀ {r : regset}, r .PC = rs .PC → ∃ o', X86.Asm.nextinstr_nf r .PC = .Vptr fb o' := fun e => ⟨_, congrArg (Val.offset_ptr · Ptrofs.one) (e.trans pc)⟩
  have gt : ∀ {l} {r : regset}, r .PC = rs .PC → X86.Asm.goto_label f l r m = .Next rs' m' → ∃ o', rs' .PC = .Vptr fb o' := fun {l r} e h => by
    unfold X86.Asm.goto_label at h
    rw [show X86.Asm.Pregmap.get .PC r = .Vptr fb o from e.trans pc] at h
    split at h
    · cases h
    · cases h; exact ⟨_, rfl⟩
  have ld : ∀ {c a d}, X86.Asm.exec_load ge c m a rs (.IR d) = .Next rs' m' → ∃ o', rs' .PC = .Vptr fb o' := fun h => by
    unfold X86.Asm.exec_load at h
    split at h <;> cases h; exact nf rfl
  have st : ∀ {c a r l}, X86.Asm.undef_regs l rs .PC = rs .PC → X86.Asm.exec_store ge c m a rs r l = .Next rs' m' → ∃ o', rs' .PC = .Vptr fb o' := fun e h => by
    unfold X86.Asm.exec_store at h
    split at h <;> cases h; exact nf e
  cases i <;> try (cases p; done)
  all_goals simp only [X86.Asm.exec_instr] at h
  all_goals first
    | (cases h; exact nx rfl)
    | (cases h; exact nf rfl)
    | exact ld h
    | exact st rfl h
    | exact gt rfl h
    | (repeat' first | exact gt rfl h | split at h) <;> first
      | (cases h; done)
      | (cases h; exact nx rfl)
      | (cases h; exact nf rfl)
variable {cfg : Config.CompilerConfig} {xi : ExternalCalls.ExternalCalls} {ext : AST.external_function → _root_.Int} {sh : Z → val → val} {N : Nat}
/-- no external function is called now -/
def Inside (ge : AGe) (x : VSt) : Prop := ∀ b ef, x.rs .PC = .Vptr b Ptrofs.zero → Genv.find_funct_ptr ge b ≠ some (.External ef)
/-- the kinds of steps that there are in a covered program -/
theorem kinds (h : covered p = true) {fb f o i a b} (hf : Genv.find_funct_ptr (Ge p) fb = some (.Internal f)) (hi : X86.Asm.find_instr (Ptrofs.unsigned o) f.fn_code = some i) (md : AnyReturn.mode i = some (a, b)) :
    (plain i = true ∧ a = false ∧ b = false) ∨ (∃ id sg, i = .Pcall_s id sg ∧ a = false ∧ b = true ∧ id ≠ p.prog_main) ∨ (∃ id sg, i = .Pjmp_s id sg ∧ a = true ∧ b = true ∧ id ≠ p.prog_main) ∨ (i = .Pret ∧ a = true ∧ b = false) := by
  have k := ok_instr h hf hi
  unfold okI at k
  rw [Bool.and_eq_true] at k
  obtain ⟨k1, k2⟩ := k
  cases i with
  | Pcall_s id sg => cases md; exact .inr (.inl ⟨id, sg, rfl, rfl, rfl, fun e => of_decide_eq_true k2 (e ▸ rfl)⟩)
  | Pjmp_s id sg => cases md; exact .inr (.inr (.inl ⟨id, sg, rfl, rfl, rfl, fun e => of_decide_eq_true k2 (e ▸ rfl)⟩))
  | Pret => cases md; exact .inr (.inr (.inr ⟨rfl, rfl, rfl⟩))
  | Pallocframe | Pfreeframe => cases md
  | Pcall_r | Pjmp_r => cases k1
  | _ => cases md; exact .inl ⟨k1, rfl, rfl⟩
theorem not_main (hs : Genv.find_symbol (Ge p) p.prog_main = some sb) {id n} (h : id ≠ p.prog_main) (hn : n ≠ 1) : Fun sb n (Genv.symbol_address (Ge p) id Ptrofs.zero) := by
  unfold Genv.symbol_address
  split
  · next b e => intro fb o q; cases q; exact ⟨fun g => absurd (Genv.genv_vars_inj _ _ _ (g ▸ e) hs) h, fun g => absurd g hn⟩
  · exact fun _ _ q => by cases q
/-- **This stays true** -/
theorem who_step (h : covered p = true) (hs : Genv.find_symbol (Ge p) p.prog_main = some sb) {x t y} (g : VStep cfg xi ext sh N (Ge p) x t y) (I : Inside (Ge p) x) (w : Who sb x) : Who sb y := by
  cases g with
  | @go a b L rs m t rs' m' fb o f i n md nl st sp =>
    have st' : ∃ rs1 m1, X86.Asm.state.State rs' m' = .State rs1 m1 ∧ X86.Asm.exec_instr (Ge p) f i rs m = .Next rs1 m1 := by
      obtain ⟨n1, n2, n3⟩ := n
      cases st with
      | exec_step_internal b' ofs f' i' _ _ _ _ h1 h2 h3 h4 => cases n1.symm.trans h1; cases n2.symm.trans h2; cases n3.symm.trans h3; exact ⟨_, _, rfl, h4⟩
      | exec_step_builtin b' ofs f' ef args res _ _ vargs _ vres _ _ h1 h2 h3 => cases n1.symm.trans h1; cases n2.symm.trans h2; cases n3.symm.trans h3; exact absurd (ok_fits h n2 n3) nofun
      | exec_step_external b' ef args res _ _ _ _ _ h1 h2 => cases n1.symm.trans h1; cases n2.symm.trans h2
    obtain ⟨_, _, e, st⟩ := st'
    cases e
    rcases kinds h n.2.1 n.2.2 md with ⟨pl, rfl, rfl⟩ | ⟨id, sg, rfl, rfl, rfl, ne⟩ | ⟨id, sg, rfl, rfl, rfl, ne⟩ | ⟨rfl, rfl, rfl⟩
    · obtain ⟨o', e⟩ := plain_pc n.1 pl st
      exact ⟨fun fb' o1 q => by cases e.symm.trans q; exact w.here _ _ n.1, nofun, w.frames⟩
    · cases st
      have : 0 < L.length := List.length_pos_iff.2 (nl rfl)
      exact ⟨not_main hs ne (by show L.length + 1 ≠ 1; omega), fun _ => w.here.step, w.frames⟩
    · cases st
      refine ⟨not_main hs ne fun e => ?_, w.ra, w.frames⟩
      have := (w.here _ _ n.1).2 e
      subst this
      exact absurd (ok_main h hs n.2.1 n.2.2) nofun
    · cases st; exact ⟨w.ra rfl, nofun, w.frames⟩
  | @push L rs m rs' m' fb o f sz ra link n room st =>
    have pc : noflags rs' .PC = .Vptr fb (Ptrofs.add o Ptrofs.one) := by
      simp only [X86.Asm.exec_instr] at st
      split at st
      · cases st
      split at st
      · cases st
      cases st; exact congrArg (Val.offset_ptr · Ptrofs.one) n.1
    exact ⟨fun fb' o1 q => by cases pc.symm.trans q; exact w.here _ _ n.1, nofun, w.ra rfl, w.frames⟩
  | @pop b sz w' p' L rs m rs' m' fb o f ra link n st l sp =>
    have pc : noflags (X86.Asm.Pregmap.set .RA p' rs') .PC = .Vptr fb (Ptrofs.add o Ptrofs.one) := by
      simp only [X86.Asm.exec_instr] at st
      split at st
      · cases st
      split at st
      · cases st
      split at st
      · split at st
        · cases st
        cases st; exact congrArg (Val.offset_ptr · Ptrofs.one) n.1
      · cases st
    exact ⟨fun fb' o1 q => by cases pc.symm.trans q; exact w.here _ _ n.1, fun _ => w.frames.1, w.frames.2⟩
  | ext h1 h2 => exact absurd h2 (I _ _ h1)

/-! ## Part 6. Runs and whole programs -/
/-- steps of the machine of `AnyReturn.lean` that show nothing and call no external function -/
inductive VRun (cfg : Config.CompilerConfig) (xi : ExternalCalls.ExternalCalls) (ext : AST.external_function → _root_.Int) (sh : Z → val → val) (N : Nat) (ge : AGe) : VSt → VSt → Prop
  | nil {x} : VRun cfg xi ext sh N ge x x
  | cons {x y z} : VStep cfg xi ext sh N ge x Events.E0 y → Inside ge x → VRun cfg xi ext sh N ge y z → VRun cfg xi ext sh N ge x z
/-- **What is in the processor's memory**, and where: the part for the stack; functions and data at the addresses that the instructions name; and each function's instructions.  `fair`: the program ends at 0, or its first function has no frame whose size is a multiple of 16 -/
structure Loaded [End] (rd wr : Word → Bool) (p : X86.Asm.program) (sb : Values.block) (top N : Nat) (sym ent : AST.ident → Word) (C : Values.block → ptrofs → Word) (code : Code) (adr : Values.block → Word) : Prop where
  zone : Zone rd wr top N
  fair : Fair p
  linked : Linked (Ge p) adr sym
  entries : Entries (Ge p) C ent
  laid : Laid (Ge p) sym C code
  frames : ∀ fb f o i ops, Genv.find_funct_ptr (Ge p) fb = some (.Internal f) → X86.Asm.find_instr (Ptrofs.unsigned o) f.fn_code = some i → frame ent (decide (fb = sb)) i = some ops → Machine.At code (C fb o) ops (C fb (Ptrofs.add o Ptrofs.one))
/-- the processor is where compiled code is, and has what it has -/
def Is [End] (rd wr : Word → Bool) (C : Values.block → ptrofs → Word) (top N : Nat) (adr : Values.block → Word) (x : VSt) (y : St × Word) : Prop := Num rd wr C top N adr x y.1 ∧ Place C stop (x.rs .PC) y.2
/-- a new frame is where the processor puts it -/
def Fits (adr : Values.block → Word) (top : Nat) (x y : VSt) : Prop := y.L.length = x.L.length + 1 → ((adr x.m.nextblock).toNat : _root_.Int) = top - AnyReturn.used y.L
variable {rd wr : Word → Bool} {adr : Values.block → Word} {top : Nat} {sym ent : AST.ident → Word} {C : Values.block → ptrofs → Word} {code : Code}
/-- a step inside the program is one of CompCert's `exec_instr` -/
theorem inside_step {ge : AGe} {rs : regset} {m t rs' m' fb o f i} (n : AnyReturn.Now ge rs fb o f i) (nb : ∀ ef a r, i ≠ .Pbuiltin ef a r) (h : X86.Asm.step cfg xi ge (.State rs m) t (.State rs' m')) : X86.Asm.exec_instr ge f i rs m = .Next rs' m' := by
  obtain ⟨n1, n2, n3⟩ := n
  cases h with
  | exec_step_internal b' ofs f' i' _ _ _ _ h1 h2 h3 h4 => cases n1.symm.trans h1; cases n2.symm.trans h2; cases n3.symm.trans h3; exact h4
  | exec_step_builtin b' ofs f' ef args res _ _ vargs _ vres _ _ h1 h2 h3 => cases n1.symm.trans h1; cases n2.symm.trans h2; cases n3.symm.trans h3; exact absurd rfl (nb _ _ _)
  | exec_step_external b' ef args res _ _ _ _ _ h1 h2 => cases n1.symm.trans h1; cases n2.symm.trans h2
theorem no_builtin {i} (h : fits i = true) : ∀ ef a r, i ≠ .Pbuiltin ef a r := by rintro ef a r rfl; cases h
/-- **One step**, whatever it is -/
theorem step_num [End] (h : covered p = true) (hs : Genv.find_symbol (Ge p) p.prog_main = some sb) (B : Loaded rd wr p sb top N sym ent C code adr) {x y} (g : VStep cfg xi ext (shows C) N (Ge p) x Events.E0 y) (I : Inside (Ge p) x) (w : Who sb x) (F : Fits adr top x y) {st} (R : Is rd wr C top N adr x st) : Leads rd wr code (Is rd wr C top N adr y) st := by
  obtain ⟨R, P⟩ := R
  obtain ⟨s, a⟩ := st
  cases g with
  | @go a' b L rs m _ rs' m' fb o f i n md nl st sp =>
    have k := ok_fits h n.2.1 n.2.2
    have e := inside_step n (no_builtin k) st
    cases P.1 _ _ n.1
    rcases kinds h n.2.1 n.2.2 md with ⟨pl, rfl, rfl⟩ | ⟨id, sg, rfl, rfl, rfl, ne⟩ | ⟨id, sg, rfl, rfl, rfl, ne⟩ | ⟨rfl, rfl, rfl⟩
    · obtain ⟨ops, l, c⟩ := B.laid _ _ _ _ n.2.1 n.2.2 pl
      exact do_plain B.zone B.linked R (nl rfl) n.1 pl e sp l c
    · exact do_call (first := decide (fb = sb)) B.zone R (nl rfl) e n B.entries rfl (B.frames _ _ _ _ _ n.2.1 n.2.2 rfl)
    · exact do_tail (first := decide (fb = sb)) R e B.entries rfl (B.frames _ _ _ _ _ n.2.1 n.2.2 rfl)
    · exact do_ret (ent := ent) (first := decide (fb = sb)) B.zone R e rfl (B.frames _ _ _ _ _ n.2.1 n.2.2 rfl)
  | @push L rs m rs' m' fb o f sz ra link n room st =>
    cases P.1 _ _ n.1
    have wh := w.here _ _ n.1
    have fst : decide (fb = sb) = true ↔ L = [] := by
      rw [decide_eq_true_eq, wh, ← List.length_eq_zero_iff]
      show L.length + 1 = 1 ↔ _
      omega
    exact do_push (ent := ent) B.zone R n (ok_fits h n.2.1 n.2.2) room st (F rfl) fst rfl (B.frames _ _ _ _ _ n.2.1 n.2.2 rfl)
  | @pop b sz w' p' L rs m rs' m' fb o f ra link n st l sp =>
    cases P.1 _ _ n.1
    have wh := w.here _ _ n.1
    have zero : p' = Vnullptr → size sz = intOfZ sz → stop = 0 := fun e al => by
      have L0 : L = [] := R.backs.2.2.1.1 e
      subst L0
      cases wh.2 rfl
      exact B.fair.zero hs n.2.1 n.2.2 al
    exact do_pop (ent := ent) (first := decide (fb = sb)) B.zone R n (ok_fits h n.2.1 n.2.2) st l sp zero rfl (B.frames _ _ _ _ _ n.2.1 n.2.2 rfl)
  | ext h1 h2 => exact absurd h2 (I _ _ h1)
/-- blocks that there are stay -/
theorem step_blocks (h : covered p = true) {x y} (g : VStep cfg xi ext sh N (Ge p) x Events.E0 y) (I : Inside (Ge p) x) : (y.m.nextblock = x.m.nextblock ∧ ¬ y.L.length = x.L.length + 1) ∨
    (∃ sz w v, y.m.nextblock = (Mem.alloc x.m .Z0 sz).1.nextblock ∧ y.L = ⟨x.m.nextblock, sz, w, v⟩ :: x.L ∧ AnyReturn.used y.L ≤ N) := by
  cases g with
  | @go a' b L rs m _ rs' m' fb o f i n md nl st sp =>
    have k := ok_fits h n.2.1 n.2.2
    have e := inside_step n (no_builtin k) st
    refine .inl ⟨?_, fun h => Nat.succ_ne_self _ h.symm⟩
    rcases kinds h n.2.1 n.2.2 md with ⟨pl, _⟩ | ⟨id, sg, rfl, _⟩ | ⟨id, sg, rfl, _⟩ | ⟨rfl, _⟩
    · exact (plain_keeps pl e).1
    all_goals cases e; rfl
  | push n room st =>
    refine .inr ⟨_, _, _, ?_, rfl, room⟩
    simp only [X86.Asm.exec_instr] at st
    split at st
    · cases st
    next m2 e2 =>
    split at st
    · cases st
    next m3 e3 =>
    cases st
    exact (store_keeps e3).1.trans (store_keeps e2).1
  | pop n st =>
    refine .inl ⟨?_, by simp only [List.length_cons]; omega⟩
    simp only [X86.Asm.exec_instr] at st
    split at st
    · cases st
    split at st
    · cases st
    split at st
    · split at st
      · cases st
      next m2 e4 => cases st; exact Mem.nextblock_free _ _ _ _ _ e4
    · cases st
  | ext h1 h2 => exact absurd h2 (I _ _ h1)
/-- no frame is empty -/
theorem step_pos (h : covered p = true) {x y} (g : VStep cfg xi ext sh N (Ge p) x Events.E0 y) (q : ∀ e ∈ fr x.L, 0 < intOfZ e.2) : ∀ e ∈ fr y.L, 0 < intOfZ e.2 := by
  cases g with
  | go | ext => exact q
  | push n =>
    have k := ok_fits h n.2.1 n.2.2
    unfold fits at k
    simp only [Bool.and_eq_true, decide_eq_true_eq] at k
    intro e m
    cases m with
    | head => exact k.1.1.1
    | tail _ m => exact q e m
  | pop => exact fun e m => q e (List.mem_cons_of_mem _ m)
/-- a run whose frames are where the processor puts them -/
inductive Placed_ (cfg : Config.CompilerConfig) (xi : ExternalCalls.ExternalCalls) (ext : AST.external_function → _root_.Int) (sh : Z → val → val) (N : Nat) (ge : AGe) (adr : Values.block → Word) (top : Nat) : VSt → VSt → Prop
  | nil {x} : Placed_ cfg xi ext sh N ge adr top x x
  | cons {x y z} : VStep cfg xi ext sh N ge x Events.E0 y → Inside ge x → Fits adr top x y → Placed_ cfg xi ext sh N ge adr top y z → Placed_ cfg xi ext sh N ge adr top x z
/-- **Every frame of a run can have the address at which the processor puts it**, as in `LowerFrames.lean` -/
theorem place_frames (h : covered p = true) (Zn : Zone rd wr top N) {x y} (g : VRun cfg xi ext sh N (Ge p) x y) : (∀ e ∈ fr x.L, 0 < intOfZ e.2) → ∀ adr0 : Values.block → Word, ∃ adr, (∀ b, Mem.valid_block x.m b → adr b = adr0 b) ∧ Placed_ cfg xi ext sh N (Ge p) adr top x y := by
  induction g with
  | nil => exact fun _ adr0 => ⟨adr0, fun _ _ => rfl, .nil⟩
  | @cons x y z a I _ ih =>
    intro q adr0
    have q := step_pos h a q
    have big := used_nonneg q
    rw [used_fr] at big
    rcases step_blocks h a I with ⟨e, ne⟩ | ⟨sz, w, v, e, eL, fit⟩
    · obtain ⟨adr, h1, h2⟩ := ih q adr0
      exact ⟨adr, fun b v => h1 b (by unfold Mem.valid_block at v ⊢; rw [e]; exact v), .cons a I (fun l => absurd l ne) h2⟩
    · have r : Mem.alloc x.m .Z0 sz = ((Mem.alloc x.m .Z0 sz).1, x.m.nextblock) := rfl
      have lo := Zn.low; have hi := Zn.high
      obtain ⟨adr, h1, h2⟩ := ih q fun b => if b = x.m.nextblock then W (top - AnyReturn.used y.L).toNat else adr0 b
      refine ⟨adr, fun b v => ?_, .cons a I (fun _ => ?_) h2⟩
      · rw [h1 b (by have := Mem.valid_block_alloc _ _ _ _ _ r b v; unfold Mem.valid_block at this ⊢; rw [e]; exact this)]
        exact if_neg fun h => by subst h; exact Mem.fresh_block_alloc _ _ _ _ _ r v
      · rw [h1 _ (by have := Mem.valid_new_block _ _ _ _ _ r; unfold Mem.valid_block at this ⊢; rw [e]; exact this), if_pos rfl, W_nat (by omega)]; omega
/-- **Compiled code on the processor, with the printer's calls, returns and frames.**  If the machine of `AnyReturn.lean` goes from `x` to `y`, then the processor goes from every state that belongs to `x` to one that belongs to `y`, whatever it leaves in the flags where the model doesn't say it.
    `adr0` says where the blocks of `x` are; where later frames are, no hypothesis says -/
theorem plain_run [End] (h : covered p = true) (hs : Genv.find_symbol (Ge p) p.prog_main = some sb) {x y} (g : VRun cfg xi ext (shows C) N (Ge p) x y) (Zn : Zone rd wr top N) (q : ∀ e ∈ fr x.L, 0 < intOfZ e.2) (w : Who sb x) (adr0 : Values.block → Word) {st}
    (B : ∀ adr, (∀ b, Mem.valid_block x.m b → adr b = adr0 b) → Loaded rd wr p sb top N sym ent C code adr ∧ Is rd wr C top N adr x st) :
    ∃ adr, (∀ b, Mem.valid_block x.m b → adr b = adr0 b) ∧ Leads rd wr code (Is rd wr C top N adr y) st := by
  obtain ⟨adr, h1, h2⟩ := place_frames h Zn g q adr0
  obtain ⟨b, i⟩ := B adr h1
  refine ⟨adr, h1, ?_⟩
  clear B g h1 q
  induction h2 generalizing st with
  | nil => exact .here i
  | cons a I F _ ih => exact (step_num h hs b a I w F i).imp fun _ i' => ih (who_step h hs a I w) i'
/-- **A whole program.**  It begins at its first function with nothing on the stack but the return address `stop`.  If the machine of `AnyReturn.lean` ends with the exit code `r`, then the processor gets to the address `stop` with `r` in eax -/
theorem plain_ends [End] (h : covered p = true) (hs : Genv.find_symbol (Ge p) p.prog_main = some sb) {m0 y r} (g : VRun cfg xi ext (shows C) N (Ge p) ⟨true, [], X86.Asm.initial_regset p, m0⟩ y) (l0 : y.L = []) (fin : X86.Asm.final_state (.State y.rs y.m) r) (Zn : Zone rd wr top N) (adr0 : Values.block → Word) {s : St}
    (B : ∀ adr, (∀ b, Mem.valid_block m0 b → adr b = adr0 b) → Loaded rd wr p sb top N sym ent C code adr ∧ Inv rd wr adr top N [] m0 ∧ Same adr m0 s.mem) (sp : (s.g rsp).toNat = top - 8) (z : rd8 s.mem (s.g rsp) = stop) :
    Leads rd wr code (fun y => y.2 = stop ∧ (y.1.g rax).setWidth 32 = bi r) (s, C sb Ptrofs.zero) := by
  have lo := Zn.low
  have pc : X86.Asm.initial_regset p .PC = .Vptr sb Ptrofs.zero := by
    show Genv.symbol_address _ _ _ = _
    unfold Genv.symbol_address; rw [hs]
  obtain ⟨adr, _, l⟩ := plain_run (st := (s, C sb Ptrofs.zero)) h hs g Zn nofun ⟨fun fb o e => by cases pc.symm.trans e; exact ⟨fun _ => rfl, fun _ => rfl⟩, fun _ _ _ e => (by cases e), trivial⟩ adr0 fun adr e => by
    obtain ⟨b1, i, sm⟩ := B adr e
    refine ⟨b1, ⟨i, nofun, fun r nr => ?_, rfl, ?_, bit_undef _, bit_undef _, bit_undef _, bit_undef _, sm, trivial, fun _ => ⟨?_, fun _ => rfl, fun _ => rfl⟩⟩, ?_⟩
    · cases r <;> first | exact trivial | exact absurd rfl nr
    · show ((s.g rsp).toNat : _root_.Int) = (top : _root_.Int) - 0 - 8
      omega
    · show Place C stop Vnullptr (rd8 s.mem (W (s.g rsp).toNat))
      rw [show W (s.g rsp).toNat = s.g rsp by simp, z]
      exact ⟨fun _ _ e => (by cases e), fun _ => rfl⟩
    · exact ⟨fun fb o h => by cases pc.symm.trans h; rfl, fun h => by cases pc.symm.trans h⟩
  cases y with
  | mk t L rs m =>
    cases fin with
    | final_state_intro _ _ _ h1 h2 =>
      exact l.imp fun y ⟨R, P⟩ => .here ⟨P.2 h1, by have : Holds adr (rs (.IR .RAX)) _ := R.regs .RAX (by decide); rw [show rs (.IR .RAX) = .Vint r from h2] at this; exact this⟩
theorem all_inside (h : closed p = true) (x : VSt) : Inside (Ge p) x := fun b ef _ hf => by
  obtain ⟨id, m⟩ := Genv.find_funct_ptr_inversion _ _ _ _ _ hf
  exact absurd (List.all_eq_true.1 h _ m) nofun
theorem run_of_star (h : closed p = true) {x t y} (g : Smallstep.star (VStep cfg xi ext sh N) (Ge p) x t y) : t = Events.E0 → VRun cfg xi ext sh N (Ge p) x y := by
  induction g with
  | star_refl => exact fun _ => .nil
  | star_step _ _ _ _ _ _ a _ e ih => intro e'; subst e'; obtain ⟨rfl, rfl⟩ := StackBound.app_nil e; exact .cons a (all_inside h _) (ih rfl)
/-- **From Clight to the processor.**  If a Clight program ends with the exit code `r`, and the compiler makes `p` of it, then the processor gets to the end with `r` in eax, with the instructions that the printer writes.
    The four checks are computed on `p`: every function has room on the stack; nothing but the two instructions for frames writes to rsp; every instruction is covered; and no function is external -/
theorem compiled_ends [End] {complete : Bool} {sel : Backend.Selection.SelectionOracle} {inl : Backend.Inlining.InliningConfig} {ra : Backend.Allocation.RegallocOracle} {en : Backend.Linearize.EnumerationService} {cp : Cfrontend.Clight.program} {c : AST.ident → _root_.Int}
    (K : Driver.Compiler.transf_clight2_program complete cfg sel inl ra en cp = .OK p) (k1 : StackBound.check c ext N p = true) (k2 : AnyReturn.stills p = true) (k3 : covered p = true) (k4 : closed p = true)
    {r} (T : Behaviors.program_behaves (Cfrontend.Clight.semantics2 xi cp) (.Terminates Events.E0 r)) (hs : Genv.find_symbol (Ge p) p.prog_main = some sb) {m0} (hm : Genv.init_mem p = some m0) (Zn : Zone rd wr top N) (adr0 : Values.block → Word) {s : St}
    (B : ∀ adr, (∀ b, Mem.valid_block m0 b → adr b = adr0 b) → Loaded rd wr p sb top N sym ent C code adr ∧ Inv rd wr adr top N [] m0 ∧ Same adr m0 s.mem) (sp : (s.g rsp).toNat = top - 8) (z : rd8 s.mem (s.g rsp) = stop) :
    Leads rd wr code (fun y => y.2 = stop ∧ (y.1.g rax).setWidth 32 = bi r) (s, C sb Ptrofs.zero) := by
  obtain ⟨b, hb, e⟩ := Behaviors.forward_simulation_behavior_improves _ _ (AnyReturn.any_forward (xi := xi) (shows_fine C) K k1 k2) _ T
  rcases e with rfl | ⟨t, e, _⟩
  · cases hb with
    | program_runs x _ i hb =>
      obtain ⟨m, hm', rfl⟩ := i
      cases hm.symm.trans hm'
      cases hb with
      | state_terminates _ y _ g f => exact plain_ends k3 hs (run_of_star k4 g rfl) f.2.1 f.2.2 Zn adr0 B sp z
  · cases e

/-! ## Part 7. Two examples -/
/-! The machine of `AnyReturn.lean`, computed.  Values are compared if they are 64-bit numbers or pointers. -/
def veq : val → val → Bool
  | .Vlong a, .Vlong b => bl a == bl b
  | .Vptr b o, .Vptr b' o' => decide (posToNat b = posToNat b') && bvp o == bvp o'
  | _, _ => false
theorem veq_eq {v w} (h : veq v w = true) : v = w := by
  cases v <;> cases w <;> first
    | (cases h; done)
    | exact congrArg val.Vlong (bv_inj (n := 64) (eq_of_beq h))
    | (unfold veq at h; rw [Bool.and_eq_true] at h; obtain ⟨a, b⟩ := h; rw [posToNat_injective (of_decide_eq_true a), bv_inj (n := 64) (eq_of_beq b)])
def undef : val → Bool | .Vundef => true | _ => false
def next (sh : Z → val → val) (N : Nat) (ge : AGe) (x : VSt) : Option VSt := match x.rs .PC with
  | .Vptr fb o => match Genv.find_funct_ptr ge fb with
    | some (.Internal f) => match X86.Asm.find_instr (Ptrofs.unsigned o) f.fn_code with
      | some (.Pallocframe sz ra link) => match x.t, X86.Asm.exec_instr ge f (.Pallocframe sz ra link) (X86.Asm.Pregmap.set .RA (sh sz (x.rs .RA)) x.rs) x.m with
        | true, .Next rs' m' => if size sz + AnyReturn.used x.L ≤ N then some ⟨false, ⟨x.m.nextblock, sz, sh sz (x.rs .RA), x.rs .RA⟩ :: x.L, noflags rs', m'⟩ else none
        | _, _ => none
      | some (.Pfreeframe sz ra link) => match x.t, x.L, X86.Asm.exec_instr ge f (.Pfreeframe sz ra link) x.rs x.m with
        | false, ⟨b, s, w, p⟩ :: L, .Next rs' m' => if decide (intOfZ s = intOfZ sz) && (undef w || veq w (rs' .RA)) && veq (rs' (.IR .RSP)) (AnyReturn.last L) then some ⟨true, L, noflags (X86.Asm.Pregmap.set .RA p rs'), m'⟩ else none
        | _, _, _ => none
      | some i => match AnyReturn.mode i, X86.Asm.exec_instr ge f i x.rs x.m with
        | some (a, b), .Next rs' m' => if x.t == a && (a || !x.L.isEmpty) && veq (rs' (.IR .RSP)) (x.rs (.IR .RSP)) then some ⟨b, x.L, rs', m'⟩ else none
        | _, _ => none
      | none => none
    | _ => none
  | _ => none
theorem next_step {ge : AGe} {x y : VSt} (h : next sh N ge x = some y) : VStep cfg xi ext sh N ge x Events.E0 y := by
  obtain ⟨t, L, rs, m⟩ := x
  unfold next at h
  split at h
  · next fb o pc =>
    split at h
    · next f hf =>
      split at h
      · next sz ra link hi =>
        split at h
        · next rs' m' ht e =>
          cases (show t = true from ht)
          split at h
          · next r => cases h; exact .push ⟨pc, hf, hi⟩ r e
          · cases h
        · cases h
      · next sz ra link hi =>
        split at h
        · next b s w p L' rs' m' ht hl e =>
          cases (show t = false from ht); cases (show L = _ from hl)
          split at h
          · next r =>
            rw [Bool.and_eq_true, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at r
            obtain ⟨⟨r1, r2⟩, r3⟩ := r
            have : s = sz := by have := congrArg zOfInt r1; rwa [zOfInt_intOfZ, zOfInt_intOfZ] at this
            subst this
            cases h
            refine .pop ⟨pc, hf, hi⟩ e ?_ (veq_eq r3)
            rcases r2 with r2 | r2
            · cases w <;> first | exact .lessdef_undef _ | cases r2
            · rw [veq_eq r2]; exact .lessdef_refl _
          · cases h
        · cases h
      · next i _ _ hi =>
        split at h
        · next a b rs' m' md e =>
          split at h
          · next r =>
            rw [Bool.and_eq_true, Bool.and_eq_true, Bool.or_eq_true] at r
            obtain ⟨⟨r1, r2⟩, r3⟩ := r
            cases h
            cases (show t = a from eq_of_beq r1)
            exact .go ⟨pc, hf, hi⟩ md (fun e1 nl => by subst nl e1; rcases r2 with r2 | r2 <;> cases r2) (.exec_step_internal fb o f i _ _ _ _ pc hf hi e) (veq_eq r3)
          · cases h
        · cases h
      · cases h
    · cases h
  · cases h
def nexts (sh : Z → val → val) (N : Nat) (ge : AGe) : Nat → VSt → Option VSt
  | 0, x => some x
  | n + 1, x => (next sh N ge x).bind (nexts sh N ge n)
/-- the machine is at the end, with the exit code `r` -/
def ended (r : int) (x : Option VSt) : Bool := match x with
  | some x => x.L.isEmpty && veq (x.rs .PC) Vnullptr && (match x.rs (.IR .RAX) with | .Vint n => bi n == bi r | _ => false)
  | none => false
theorem computed {n x r} (c : closed p = true) (h : ended r (nexts sh N (Ge p) n x) = true) : ∃ y, VRun cfg xi ext sh N (Ge p) x y ∧ y.L = [] ∧ X86.Asm.final_state (.State y.rs y.m) r := by
  induction n generalizing x with
  | zero =>
    refine ⟨x, .nil, ?_⟩
    unfold nexts ended at h
    dsimp only at h
    rw [Bool.and_eq_true, Bool.and_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    refine ⟨List.isEmpty_iff.1 h1, .final_state_intro _ _ _ (veq_eq h2) ?_⟩
    split at h3
    · next n e => exact Eq.trans e (congrArg val.Vint (bv_inj (n := 32) (eq_of_beq h3)))
    · cases h3
  | succ n ih =>
    unfold nexts at h
    cases e : next sh N (Ge p) x with
    | none => rw [e] at h; cases h
    | some y => rw [e] at h; obtain ⟨z, a, b⟩ := ih h; exact ⟨z, .cons (next_step e) (all_inside c _) a, b⟩
end
namespace Seven
/-! `main` calls `g`, which returns 7.  The frame of `main` has 16 bytes; that of `g` has 24, so there the real return address lies 8 bytes above the place that CompCert has for it -/
abbrev z8 : ptrofs := Ptrofs.repr (.Zpos (.xO (.xO (.xO .xH))))
abbrev z16 : Z := .Zpos (.xO (.xO (.xO (.xO .xH))))
abbrev z24 : Z := .Zpos (.xO (.xO (.xO (.xI .xH))))
abbrev p16 : ptrofs := Ptrofs.repr z16
abbrev b1 : Values.block := .xH
abbrev b2 : Values.block := .xO .xH
abbrev b3 : Values.block := .xI .xH
abbrev b4 : Values.block := .xO (.xO .xH)
abbrev seven : int := Integers.Int.repr (.Zpos (.xI (.xI .xH)))
abbrev f1 : X86.Asm.function := { fn_sig := AST.signature_main, fn_code := [.Pallocframe z16 z8 Ptrofs.zero, .Pcall_s b2 AST.signature_main, .Pfreeframe z16 z8 Ptrofs.zero, .Pret] }
abbrev f2 : X86.Asm.function := { fn_sig := AST.signature_main, fn_code := [.Pallocframe z24 p16 Ptrofs.zero, .Pmovl_ri .RAX seven, .Pfreeframe z24 p16 Ptrofs.zero, .Pret] }
def p : X86.Asm.program := { prog_defs := [(b1, .Gfun (.Internal f1)), (b2, .Gfun (.Internal f2))], prog_public := [], prog_main := b1 }
def ge : AGe := Genv.globalenv p
def m0 : mem := (Genv.init_mem p).getD Mem.empty
theorem m0_is : Genv.init_mem p = some m0 := rfl
theorem checked : covered p = true ∧ closed p = true ∧ AnyReturn.stills p = true := ⟨rfl, rfl, rfl⟩
/-! 64 bytes for frames below 0x10000, the code of `main` at 0x1000 and that of `g` at 0x1400, 64 addresses for each instruction -/
def C (fb : Values.block) (o : ptrofs) : Word := (if fb = b1 then 0x1000 else 0x1400) + 64 * bvp o
theorem run {cfg xi ext} : ∃ y, VRun cfg xi ext (shows C) 64 ge ⟨true, [], X86.Asm.initial_regset p, m0⟩ y ∧ y.L = [] ∧ X86.Asm.final_state (.State y.rs y.m) seven :=
  computed (n := 8) (x := ⟨true, [], X86.Asm.initial_regset p, m0⟩) checked.2.1 (by decide +kernel)
def adr0 (b : Values.block) : Word := if b = b1 then 16 else 32
def wr (a : Word) : Bool := decide (a.toNat < 0x1000) || decide (0xffb0 ≤ a.toNat ∧ a.toNat < 0x10000)
def sym (id : AST.ident) : Word := adr0 id
def ent (id : AST.ident) : Word := C id Ptrofs.zero
def opsAt (fb : Values.block) (k : Nat) : List Op := match (show List instruction from (if fb = b1 then f1 else f2).fn_code)[k]? with
  | some i => ((frame ent (decide (fb = b1)) i).orElse fun _ => lower sym (fun _ => none) i).getD []
  | none => []
def code (a : Word) : Option (Op × Word) :=
  if 0x1000 ≤ a.toNat ∧ a.toNat < 0x1100 then Lower.Calls.put a.toNat (opsAt b1 ((a.toNat - 0x1000) / 64)) (BitVec.ofNat 64 (a.toNat / 64 * 64 + 64))
  else if 0x1400 ≤ a.toNat ∧ a.toNat < 0x1500 then Lower.Calls.put a.toNat (opsAt b2 ((a.toNat - 0x1400) / 64)) (BitVec.ofNat 64 (a.toNat / 64 * 64 + 64))
  else none
theorem places {fb f o i} (h1 : Genv.find_funct_ptr ge fb = some (.Internal f)) (h2 : X86.Asm.find_instr (Ptrofs.unsigned o) f.fn_code = some i) :
    ∃ k : Nat, k < 4 ∧ bvp o = BitVec.ofNat 64 k ∧ (show List instruction from f.fn_code)[k]? = some i ∧ ((fb = b1 ∧ f = f1) ∨ (fb = b2 ∧ f = f2)) := by
  have w : (fb = b1 ∧ f = f1) ∨ (fb = b2 ∧ f = f2) := by
    have l : posToNat fb < 3 := ge.genv_defs_range _ ((Genv.find_funct_ptr_iff _ _ ge fb _).1 h1)
    match fb, l, h1 with
    | .xH, _, h1 => cases h1; exact .inl ⟨rfl, rfl⟩
    | .xO .xH, _, h1 => cases h1; exact .inr ⟨rfl, rfl⟩
    | .xI q, l, _ => have := posToNat_positive q; simp only [posToNat] at l; omega
    | .xO (.xI q), l, _ => have := posToNat_positive q; simp only [posToNat] at l; omega
    | .xO (.xO q), l, _ => have := posToNat_positive q; simp only [posToNat] at l; omega
  have h2 := (Lower.Calls.find_nth _ _ _ (show intOfZ (Ptrofs.unsigned o) = _ from un_bv (n := 64) o)).symm.trans h2
  have len : f.fn_code.length = 4 := by rcases w with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
  have := (List.getElem?_eq_some_iff.1 h2).1
  exact ⟨(bvp o).toNat, by have : (bvp o).toNat < _ := this; omega, by simp, h2, w⟩
theorem code_at : ∀ fb k, k < 4 → (fb = b1 ∨ fb = b2) → Machine.At code ((if fb = b1 then 0x1000 else 0x1400) + 64 * BitVec.ofNat 64 k) (opsAt fb k) ((if fb = b1 then 0x1000 else 0x1400) + 64 * BitVec.ofNat 64 (k + 1)) := by
  intro fb k l h
  rcases h with rfl | rfl <;> match k, l with
    | 0, _ => first | exact ⟨_, rfl, _, rfl, _, rfl, _, rfl, rfl⟩ | exact ⟨_, rfl, _, rfl, _, rfl, rfl⟩
    | 1, _ | 2, _ | 3, _ => exact ⟨_, rfl, rfl⟩
theorem zone : Zone wr wr 0x10000 64 := ⟨by decide, by decide, fun p h1 h2 => by
  have e : (W p).toNat = p := W_nat (by omega)
  have : wr (W p) = true := by unfold wr; rw [e, decide_eq_true (by omega : 0xffb0 ≤ p ∧ p < 0x10000), Bool.or_true]
  exact ⟨this, this⟩⟩
/-- the frame of `main` has 16 bytes, a multiple of 16, so this program has to end at 0 -/
local instance : End := ⟨0⟩
theorem loaded {adr : Values.block → Word} (h : ∀ b, Mem.valid_block m0 b → adr b = adr0 b) : Loaded wr wr p b1 0x10000 64 sym ent C code adr := by
  have in_ : ∀ {id b}, Genv.find_symbol ge id = some b → b = b1 ∧ id = b1 ∨ b = b2 ∧ id = b2 := fun {id b} e => by
    match id, e with
    | .xH, e => cases e; exact .inl ⟨rfl, rfl⟩
    | .xO .xH, e => cases e; exact .inr ⟨rfl, rfl⟩
    | .xI .xH, e | .xI (.xI _), e | .xI (.xO _), e | .xO (.xI _), e | .xO (.xO _), e => cases e
  have old : ∀ b, b = b1 ∨ b = b2 → Mem.valid_block m0 b := fun b h => by rcases h with rfl | rfl <;> first | exact (by decide : 1 < 3) | exact (by decide : 2 < 3)
  refine ⟨zone, .inl rfl, fun id b e => ?_, fun id b e => ?_, fun fb f o i h1 h2 h3 => ?_, fun fb f o i ops h1 h2 h3 => ?_⟩
  · rcases in_ e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact (h _ (old _ (by simp))).symm
  · rcases in_ e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  · obtain ⟨k, l, e, g, w⟩ := places h1 h2
    have c := code_at fb k l (w.imp And.left And.left)
    unfold C; rw [Lower.Calls.next_place o e, e]
    rcases w with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> match k, l with
      | 0, _ | 1, _ | 2, _ | 3, _ => cases g; first | (cases h3; done) | exact ⟨_, rfl, c⟩
  · obtain ⟨k, l, e, g, w⟩ := places h1 h2
    have c := code_at fb k l (w.imp And.left And.left)
    unfold C; rw [Lower.Calls.next_place o e, e]
    rcases w with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> match k, l with
      | 0, _ | 1, _ | 2, _ | 3, _ => cases g; first | (cases h3; done) | (cases h3; exact c)
/-- `m0` is the memory of the example in `LowerFrames.lean`: one byte for each function -/
theorem same_start : m0 = Lower.Calls.m0 := rfl
theorem inv {adr : Values.block → Word} (h : ∀ b, Mem.valid_block m0 b → adr b = adr0 b) : Inv wr wr adr 0x10000 64 [] m0 := by
  have I := Lower.Calls.inv h
  refine ⟨⟨I.map.inside, I.map.apart, fun b o q => ?_, I.map.wr⟩, I.zone, I.placed, I.fit, I.pos⟩
  obtain ⟨w, rfl⟩ := Lower.Calls.perms q
  have v : Mem.valid_block m0 b := by rcases w with rfl | rfl <;> first | exact (by decide : 1 < 3) | exact (by decide : 2 < 3)
  unfold at_; rw [h b v]
  rcases w with rfl | rfl <;> decide
/-- **The example on the processor**: it begins at `main` with rsp = 0xfff8, eight zero bytes there, and anything in the other registers and elsewhere in memory; and it gets to the address 0, with 7 in eax -/
theorem seven_plain (cfg : Config.CompilerConfig) (xi : ExternalCalls.ExternalCalls) (s : St) (sp : s.g rsp = 0xfff8) (z : rd8 s.mem 0xfff8 = 0) : Leads wr wr code (fun y => y.2 = 0 ∧ (y.1.g rax).setWidth 32 = 7#32) (s, 0x1000) := by
  obtain ⟨y, g, l, f⟩ := run (cfg := cfg) (xi := xi) (ext := fun _ => 0)
  refine plain_ends (p := p) checked.1 (sb := b1) rfl g l f zone adr0 (fun adr h => ⟨loaded h, inv h, fun b o q => ?_⟩) (by rw [sp]; rfl) (by rw [sp]; exact z)
  have : cell m0 b o = .Undef := by obtain ⟨rfl | rfl, _⟩ := Lower.Calls.perms q <;> exact Example.undef_cell (z := zOfInt o)
  rw [this]; exact trivial
end Seven
/-! ### A program that looks at its return address

Not every assembly program is like the compiler's.  This one passes the same checks, but `g` returns what it finds in the place for its return address, so it ends with whatever number is shown there.  `any_iff` in `AnyReturn.lean` therefore needs its hypothesis that the compiler has made the program. -/
namespace Peek
open Seven (z8 z16 b1 b2 f1)
abbrev g : X86.Asm.function := { fn_sig := AST.signature_main, fn_code := [.Pallocframe z16 z8 Ptrofs.zero, .Pmovl_rm .RAX (.Addrmode (some .RSP) none (.inl (.Zpos (.xO (.xO (.xO .xH)))))), .Pfreeframe z16 z8 Ptrofs.zero, .Pret] }
def p : X86.Asm.program := { prog_defs := [(b1, .Gfun (.Internal f1)), (b2, .Gfun (.Internal g))], prog_public := [], prog_main := b1 }
/-- the number `k` in place of every return address -/
def sh (k : Word) (_ : Z) : val → val
  | .Vptr _ _ => num k
  | .Vlong n => if bl n = 0 then Vnullptr else .Vundef
  | _ => .Vundef
theorem fine (k) : AnyReturn.Fine (sh k) := ⟨fun z v => by cases v <;> dsimp only [sh] <;> first | exact trivial | (split <;> exact trivial), fun z => rfl⟩
theorem checked : covered p = true ∧ closed p = true ∧ AnyReturn.stills p = true := ⟨rfl, rfl, rfl⟩
def m0 : mem := (Genv.init_mem p).getD Mem.empty
abbrev x0 : VSt := ⟨true, [], X86.Asm.initial_regset p, m0⟩
/-- **It ends with 5 if 5 is shown, and with 7 if 7 is shown** -/
theorem tells {cfg xi ext} : (∃ y, VRun cfg xi ext (sh 5) 64 (Ge p) x0 y ∧ y.L = [] ∧ X86.Asm.final_state (.State y.rs y.m) (Integers.Int.repr (.Zpos (.xI (.xO .xH))))) ∧
    ∃ y, VRun cfg xi ext (sh 7) 64 (Ge p) x0 y ∧ y.L = [] ∧ X86.Asm.final_state (.State y.rs y.m) (Integers.Int.repr (.Zpos (.xI (.xI .xH)))) :=
  ⟨computed (n := 8) checked.2.1 (by decide +kernel), computed (n := 8) checked.2.1 (by decide +kernel)⟩
end Peek
end PlainCalls
#print axioms PlainCalls.plain_run
#print axioms PlainCalls.plain_ends
#print axioms PlainCalls.compiled_ends
#print axioms PlainCalls.Seven.seven_plain
#print axioms PlainCalls.Peek.tells
