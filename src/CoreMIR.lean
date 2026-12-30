-- SPDX-License-Identifier: Apache-2.0
/-
  Core MIR: a small model of Rust's MIR, interpreted in the Kleene algebra of FailKAT.lean.

    Part 1  syntax and an executable, ordinary small-step semantics (no algebra)
    Part 2  the same programs as elements of the KAT with faults, ∗ and h_x
    Part 3  adequacy: every execution of Part 1 is accounted for in Part 2
    Part 4  verification conditions, proved sound THROUGH the algebra
    Part 5  locality of every program, hence a frame theorem for MIR executions

  Main theorems: progress, adequacy, vc_sound, mir_sound, mir_infinite, mir_frame.
-/
import FailKAT
open FailKAT
namespace MIR
set_option linter.unusedVariables false

/-! ## Part 1. Syntax and operational semantics -/

/-- an observable event: external function, arguments, returned value -/
abbrev Ev := String × List Int × Int
inductive Val
  | int (n : Int) | bool (b : Bool) | ptr (a : Nat) | pair (a b : Val) | unit
  | uninit
  | lbl (l : Option Nat)      -- used only by the program counter in Part 2
  | hist (w : List Ev)        -- used only by the event history in Part 2
  deriving DecidableEq, Repr, Inhabited

structure ITy where
  sg : Bool
  bits : Nat
  deriving DecidableEq, Repr
def ITy.min (t : ITy) : Int := if t.sg then -(2 ^ (t.bits - 1) : Nat) else 0
def ITy.max (t : ITy) : Int := if t.sg then (2 ^ (t.bits - 1) : Nat) - 1 else (2 ^ t.bits : Nat) - 1
def ITy.In (t : ITy) (n : Int) : Prop := t.min ≤ n ∧ n ≤ t.max
instance (t n) : Decidable (ITy.In t n) := inferInstanceAs (Decidable (_ ∧ _))
def ITy.wrap (t : ITy) (n : Int) : Int :=
  let r := n % (2 ^ t.bits : Nat)
  if t.sg ∧ r > t.max then r - (2 ^ t.bits : Nat) else r
/-- the bits of `n` in this type, as a natural number (two's complement) -/
def ITy.pat (t : ITy) (n : Int) : Nat := (n % (2 ^ t.bits : Nat)).toNat
/-- shift amounts are reduced modulo the number of bits, as MIR's Shl and Shr do -/
def ITy.amt (t : ITy) (n : Int) : Nat := (n % t.bits).toNat
abbrev u8 : ITy := ⟨false, 8⟩
abbrev u16 : ITy := ⟨false, 16⟩
abbrev u32 : ITy := ⟨false, 32⟩
abbrev u64 : ITy := ⟨false, 64⟩
abbrev usize : ITy := ⟨false, 64⟩
abbrev i8 : ITy := ⟨true, 8⟩
abbrev i16 : ITy := ⟨true, 16⟩
abbrev i32 : ITy := ⟨true, 32⟩
abbrev i64 : ITy := ⟨true, 64⟩
abbrev isize : ITy := ⟨true, 64⟩

/-- operands; `move x` is treated as `copy x` (see the notes) -/
inductive Opnd
  | copy (x : Nat)
  | fld (x : Nat) (second : Bool)   -- `x.0`, `x.1`
  | const (v : Val)
  | vfld (x : Nat) (d : Int) (i : Nat)   -- `(x as V).i`, where `V` is the variant with discriminant `d`
  deriving Repr
inductive Op | add | sub | mul | div | rem | eq | ne | lt | le | gt | ge | and | or | xor | shl | shr
  deriving Repr, DecidableEq
inductive Rv
  | use (o : Opnd)
  | bin (op : Op) (t : ITy) (a b : Opnd)     -- wraps on overflow, as MIR's Add/Sub/Mul do
  | ovf (op : Op) (t : ITy) (a b : Opnd)     -- AddWithOverflow etc.
  | not (o : Opnd)
  | cast (t : ITy) (o : Opnd)                -- IntToInt
  | load (p : Nat)                           -- `copy (*p)`
  | elem (p : Nat) (i : Opnd) (n : Nat)      -- `&raw mut (*p)[i]`, where `*p` is an array of length `n`
  | elemK (p : Nat) (i : Opnd) (n k : Nat)   -- the same if each element takes `k` cells: structures, arrays
  | field (p : Nat) (k : Nat)                -- `&raw mut (*p).f`, where field `f` starts at cell `k` of `*p`
  | mk (d : Int) (os : List Opnd)            -- `V(os)`, where `V` is the variant with discriminant `d`
  | disc (x : Nat)                           -- `discriminant(x)`
  deriving Repr
inductive Stmt
  | set (x : Nat) (r : Rv)
  | store (p : Nat) (o : Opnd)               -- `(*p) = o`
  | dead (x : Nat)                           -- StorageLive / StorageDead
  deriving Repr
inductive Term
  | goto (l : Nat)
  | switch (o : Opnd) (ts : List (Int × Nat)) (other : Option Nat)
  | ret
  | assert (o : Opnd) (expected : Bool) (l : Nat)
  | call (f : String) (args : List Opnd) (d : Nat) (t : Option ITy) (l : Nat) -- external
  | unreachable
  deriving Repr
abbrev Block := List Stmt × Term
abbrev Prog := List Block
abbrev Loc' := Nat → Val

def up {V : Type} [DecidableEq V] (s : V → Val) (x : V) (v : Val) : V → Val :=
  fun y => if y = x then v else s y
def hset (h : Heap Val) (a : Nat) (v : Val) : Heap Val := fun m => if m = .ptr a then some v else h m

/-! Values of enums: the discriminant and the fields of the variant.  A structure or tuple that is
held by value counts as an enum with one variant, whose discriminant is 0. -/
def tup : List Val → Val
  | [] => .unit | v :: vs => .pair v (tup vs)
def agg (d : Int) (vs : List Val) : Val := .pair (.int d) (tup vs)
def nthV : Val → Nat → Option Val
  | .pair v _, 0 => some v | .pair _ w, i + 1 => nthV w i | _, _ => none

/-- `none` means undefined behaviour, here and below -/
def evO (s : Loc') : Opnd → Option Val
  | .copy x => match s x with | .uninit => none | v => some v
  | .fld x b => match s x with | .pair u v => some (if b then v else u) | _ => none
  | .const v => some v
  -- reading a field of a variant that isn't the present one is undefined
  | .vfld x d i => match s x with | .pair (.int d') w => if d' = d then nthV w i else none | _ => none
def evL (s : Loc') : List Opnd → Option (List Val)
  | [] => some []
  | o :: os => (evO s o).bind fun v => (evL s os).map (v :: ·)
def toInt : Val → Option Int
  | .int n => some n | .bool b => some (if b then 1 else 0) | _ => none
def arith (op : Op) (m n : Int) : Option Int :=
  match op with | .add => some (m + n) | .sub => some (m - n) | .mul => some (m * n) | _ => none
def evBin (op : Op) (t : ITy) : Val → Val → Option Val
  | .int m, .int n =>
    match op with
    | .add => some (.int (t.wrap (m + n))) | .sub => some (.int (t.wrap (m - n)))
    | .mul => some (.int (t.wrap (m * n)))
    | .div => if n = 0 ∨ ¬ t.In (m.tdiv n) then none else some (.int (m.tdiv n))
    | .rem => if n = 0 ∨ ¬ t.In (m.tdiv n) then none else some (.int (m.tmod n))
    | .eq => some (.bool (m = n)) | .ne => some (.bool (m ≠ n))
    | .lt => some (.bool (m < n)) | .le => some (.bool (m ≤ n))
    | .gt => some (.bool (m > n)) | .ge => some (.bool (m ≥ n))
    | .and => some (.int (t.wrap (t.pat m &&& t.pat n : Nat)))
    | .or => some (.int (t.wrap (t.pat m ||| t.pat n : Nat)))
    | .xor => some (.int (t.wrap (t.pat m ^^^ t.pat n : Nat)))
    -- the amount may have another integer type; a right shift of a signed number keeps the sign
    | .shl => some (.int (t.wrap (m * (2 ^ t.amt n : Nat))))
    | .shr => some (.int (m / (2 ^ t.amt n : Nat)))
  | .bool a, .bool b =>
    match op with
    | .and => some (.bool (a && b)) | .or => some (.bool (a || b)) | .xor => some (.bool (a ^^ b))
    | .eq => some (.bool (a = b)) | .ne => some (.bool (a ≠ b)) | _ => none
  | .ptr a, .ptr b =>
    match op with | .eq => some (.bool (a = b)) | .ne => some (.bool (a ≠ b)) | _ => none
  | _, _ => none
def evOvf (op : Op) (t : ITy) : Val → Val → Option Val
  | .int m, .int n => (arith op m n).map fun r => .pair (.int (t.wrap r)) (.bool (¬ t.In r))
  | _, _ => none
def evR (h : Heap Val) (s : Loc') : Rv → Option Val
  | .use o => evO s o
  | .bin op t a b => (evO s a).bind fun u => (evO s b).bind fun v => evBin op t u v
  | .ovf op t a b => (evO s a).bind fun u => (evO s b).bind fun v => evOvf op t u v
  | .not o => match evO s o with | some (.bool b) => some (.bool !b) | _ => none
  | .cast t o => (evO s o).bind fun v => (toInt v).map fun n => .int (t.wrap n)
  | .load p =>
    match s p with
    | .ptr a => match h (.ptr a) with | some .uninit => none | v => v
    | _ => none
  -- element `i` of the array at address `a` is the cell `a + i`; out of bounds is undefined
  | .elem p i n =>
    match s p, evO s i with
    | .ptr a, some (.int k) => if 0 ≤ k ∧ k < n then some (.ptr (a + k.toNat)) else none
    | _, _ => none
  -- elements of `c` cells each: element `i` starts at `a + i * c`
  | .elemK p i n c =>
    match s p, evO s i with
    | .ptr a, some (.int k) => if 0 ≤ k ∧ k < n then some (.ptr (a + k.toNat * c)) else none
    | _, _ => none
  -- a structure occupies consecutive cells, field after field
  | .field p k => match s p with | .ptr a => some (.ptr (a + k)) | _ => none
  | .mk d os => (evL s os).map (agg d)
  | .disc x => match s x with | .pair (.int d) _ => some (.int d) | _ => none
/-- for elements of one cell the two ways to index an array agree -/
theorem elemK_one (h : Heap Val) (s : Loc') (p i n) : evR h s (.elemK p i n 1) = evR h s (.elem p i n) := by
  simp only [evR, Nat.mul_one]
def stepS : Stmt → Heap Val → Loc' → Option (Heap Val × Loc')
  | .set x r, h, s => (evR h s r).map fun v => (h, up s x v)
  | .store p o, h, s =>
    match s p with
    | .ptr a => (h (.ptr a)).bind fun _ => (evO s o).map fun v => (hset h a v, s)
    | _ => none
  | .dead x, h, s => some (h, up s x .uninit)

inductive TRes
  | go (l : Option Nat)
  | panic | ub
  | ext (f : String) (vs : List Int) (d : Nat) (t : Option ITy) (l : Nat)
def pick (n : Int) : List (Int × Nat) → Option Nat → Option Nat
  | [], o => o
  | (m, l) :: ts, o => if n = m then some l else pick n ts o
def evArgs (s : Loc') : List Opnd → Option (List Int)
  | [] => some []
  | o :: os => (evO s o).bind fun v => (toInt v).bind fun n => (evArgs s os).map (n :: ·)
def stepT (s : Loc') : Term → TRes
  | .goto l => .go (some l)
  | .switch o ts other =>
    match (evO s o).bind toInt with
    | some n => match pick n ts other with | some l => .go (some l) | none => .ub
    | none => .ub
  | .ret => .go none
  | .assert o e l =>
    match evO s o with | some (.bool b) => if b = e then .go (some l) else .panic | _ => .ub
  | .call f as d t l => match evArgs s as with | some vs => .ext f vs d t l | none => .ub
  | .unreachable => .ub
/-- values the environment may return: anything of the declared type -/
def IsRet : Option ITy → Val → Int → Prop
  | none, v, n => v = .unit ∧ n = 0
  | some t, v, n => v = .int n ∧ t.In n

inductive Cfg
  | run (ss : List Stmt) (t : Term) (h : Heap Val) (s : Loc')
  | done (h : Heap Val) (s : Loc')
  | panic
  | ub
def enter (P : Prog) (l : Option Nat) (h : Heap Val) (s : Loc') : Cfg :=
  match l with
  | none => .done h s
  | some l => match P[l]? with | some b => .run b.1 b.2 h s | none => .ub

/-- **Small-step semantics.** One statement or terminator at a time, labelled with events. -/
inductive Step (P : Prog) : Cfg → List Ev → Cfg → Prop
  | stmt {st ss t h s h' s'} : stepS st h s = some (h', s') →
      Step P (.run (st :: ss) t h s) [] (.run ss t h' s')
  | stmtUB {st ss t h s} : stepS st h s = none → Step P (.run (st :: ss) t h s) [] .ub
  | go {t h s l} : stepT s t = .go l → Step P (.run [] t h s) [] (enter P l h s)
  | panic {t h s} : stepT s t = .panic → Step P (.run [] t h s) [] .panic
  | ub {t h s} : stepT s t = .ub → Step P (.run [] t h s) [] .ub
  | ext {t h s f vs d ty l v n} : stepT s t = .ext f vs d ty l → IsRet ty v n →
      Step P (.run [] t h s) [(f, vs, n)] (enter P (some l) h (up s d v))
/-- finite executions, with the events they produce -/
inductive Runs (P : Prog) : Cfg → List Ev → Cfg → Prop
  | refl c : Runs P c [] c
  | snoc {c w c' e c''} : Runs P c w c' → Step P c' e c'' → Runs P c (w ++ e) c''

theorem ret_exists (t : Option ITy) : ∃ v n, IsRet t v n := by
  cases t with
  | none => exact ⟨_, _, rfl, rfl⟩
  | some t =>
    refine ⟨_, 0, rfl, ?_, ?_⟩
    · have a : (0 : Int) < ((2 ^ (t.bits - 1) : Nat) : Int) :=
        Int.ofNat_lt.2 (Nat.two_pow_pos (t.bits - 1))
      unfold ITy.min; split
      · exact Int.neg_nonpos_of_nonneg (Int.le_of_lt a)
      · exact Int.le_refl _
    · have a : (0 : Int) < ((2 ^ (t.bits - 1) : Nat) : Int) :=
        Int.ofNat_lt.2 (Nat.two_pow_pos (t.bits - 1))
      have b : (0 : Int) < ((2 ^ t.bits : Nat) : Int) := Int.ofNat_lt.2 (Nat.two_pow_pos t.bits)
      unfold ITy.max; split
      · exact Int.le_sub_one_of_lt a
      · exact Int.le_sub_one_of_lt b
/-- **Progress**: a running program is never silently stuck. -/
theorem progress (P : Prog) (ss t h s) : ∃ e c, Step P (.run ss t h s) e c := by
  cases ss with
  | cons st ss =>
    cases e : stepS st h s with
    | none => exact ⟨_, _, .stmtUB e⟩
    | some p => exact ⟨_, _, .stmt e⟩
  | nil =>
    cases e : stepT s t with
    | go l => exact ⟨_, _, .go e⟩
    | panic => exact ⟨_, _, .panic e⟩
    | ub => exact ⟨_, _, .ub e⟩
    | ext f vs d ty l => obtain ⟨v, n, r⟩ := ret_exists ty; exact ⟨_, _, .ext e r⟩

/-- an interpreter, for testing: `inp` supplies the results of external calls -/
def exec (P : Prog) : Nat → List Int → Cfg → List Ev → Cfg × List Ev
  | 0, _, c, w => (c, w)
  | k + 1, inp, .run (st :: ss) t h s, w =>
    match stepS st h s with
    | some (h', s') => exec P k inp (.run ss t h' s') w | none => (.ub, w)
  | k + 1, inp, .run [] t h s, w =>
    match stepT s t with
    | .go l => exec P k inp (enter P l h s) w
    | .panic => (.panic, w) | .ub => (.ub, w)
    | .ext f vs d none l => exec P k inp (enter P (some l) h (up s d .unit)) (w ++ [(f, vs, 0)])
    | .ext f vs d (some ty) l =>
      match inp with
      | [] => (.run [] t h s, w)
      | n :: inp => exec P k inp (enter P (some l) h (up s d (.int n))) (w ++ [(f, vs, n)])
  | _ + 1, _, c, w => (c, w)

/-! ## Part 2. Programs as elements of the algebra -/

inductive Flt | ub | panic
  deriving DecidableEq
/-- algebraic variables: MIR locals, the program counter, and the history of events -/
inductive V | loc (x : Nat) | pc | hist
  deriving DecidableEq
abbrev A := HS Flt V Val
abbrev R := Rel A
/-- the MIR locals of a store -/
def lc (s : V → Val) : Loc' := fun x => s (.loc x)
def hi (s : V → Val) : List Ev := match s .hist with | .hist w => w | _ => []

/-- the shape of every MIR instruction: steps, undefined behaviour, panic -/
def act (Rs : Heap Val → (V → Val) → Heap Val → (V → Val) → Prop)
    (U : Heap Val → (V → Val) → Prop) (Pn : (V → Val) → Prop) : R := fun a b =>
  (a.1.1 = none ∧ b.1.1 = none ∧ Rs a.1.2 a.2 b.1.2 b.2) ∨
  (a.1.1 = none ∧ U a.1.2 a.2 ∧ b = ((some .ub, a.1.2), a.2)) ∨
  (a.1.1 = none ∧ Pn a.2 ∧ b = ((some .panic, a.1.2), a.2)) ∨
  (a.1.1 ≠ none ∧ b = a)

def semS (st : Stmt) : R :=
  act (fun h s h' s' => stepS st h (lc s) = some (h', lc s') ∧ s' .pc = s .pc ∧ s' .hist = s .hist)
    (fun h s => stepS st h (lc s) = none) (fun _ => False)
def semT (t : Term) : R :=
  act (fun h s h' s' => h' = h ∧
      ((∃ l, stepT (lc s) t = .go l ∧ s' = up s .pc (.lbl l)) ∨
       (∃ f vs d ty l v n, stepT (lc s) t = .ext f vs d ty l ∧ IsRet ty v n ∧
          s' = up (up (up s (.loc d) v) .hist (.hist (hi s ++ [(f, vs, n)]))) .pc (.lbl (some l)))))
    (fun _ s => stepT (lc s) t = .ub) (fun s => stepT (lc s) t = .panic)
def semB : List Stmt → Term → R
  | [], t => semT t
  | st :: ss, t => semS st * semB ss t
/-- "the program counter is l" -/
def at_ (l : Nat) : A → Prop := fun a => a.2 .pc = .lbl (some l)
/-- "the program counter is a missing block" (i or beyond) -/
def beyond (i : Nat) : A → Prop := fun a => ∃ l, i ≤ l ∧ a.2 .pc = .lbl (some l)
abbrev G1 (q : A → Prop) : R := lift (FailKAT.K R) (J q)
/-- one block step: `Σ_l [pc = l] · block_l`, with undefined behaviour for a missing block -/
def semP : Nat → Prog → R
  | i, [] => G1 (beyond i) * act (fun _ _ _ _ => False) (fun _ _ => True) (fun _ => False)
  | i, b :: P => G1 (at_ i) * semB b.1 b.2 + semP (i + 1) P
/-- **The meaning of a program in the algebra**: iterate the block step. -/
def sem (P : Prog) : R := FailKAT.star (semP 0 P)

/-! ## Part 3. Adequacy -/

theorem mul_iff {S : Type} (p q : Rel S) (a b : S) :
    (letI := relKAT S; (p * q) a b) ↔ ∃ m, p a m ∧ q m b := Iff.rfl
theorem act_ok {Rs U Pn} {a b : A} (h : act Rs U Pn a b) (o : a.1.1 = none) :
    (b.1.1 = none ∧ Rs a.1.2 a.2 b.1.2 b.2) ∨ (U a.1.2 a.2 ∧ b = ((some .ub, a.1.2), a.2)) ∨
      (Pn a.2 ∧ b = ((some .panic, a.1.2), a.2)) := by
  rcases h with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨n, _⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr h)
  · exact (n o).elim
theorem act_flt {Rs U Pn} (a : A) (n : a.1.1 ≠ none) : act Rs U Pn a a := .inr (.inr (.inr ⟨n, rfl⟩))
/-- running a guarded program from an ok state -/
theorem G1_intro {q : A → Prop} {p : R} {a b : A} (o : a.1.1 = none) (hq : q a) (h : p a b) :
    (G1 q * p : R) a b := ⟨a, .inr ⟨a, ⟨rfl, o⟩, rfl, hq⟩, h⟩
theorem G1_elim {q : A → Prop} {p : R} {a b : A} (h : (G1 q * p : R) a b) :
    p a b ∧ (a.1.1 = none → q a) := by
  obtain ⟨m, x | ⟨m', ⟨e, o⟩, e', hq⟩, h⟩ := h
  · obtain ⟨e, n⟩ := x; subst e; exact ⟨h, fun o => (n o).elim⟩
  · subst e; subst e'; exact ⟨h, fun _ => hq⟩

theorem semP_block : ∀ (P : Prog) (i l : Nat) (b : Block) (a a' : A), P[l]? = some b →
    a.1.1 = none → at_ (i + l) a → semB b.1 b.2 a a' → semP i P a a'
  | [], _, _, _, _, _, h, _, _, _ => by simp at h
  | b0 :: P, i, 0, b, a, a', h, o, p, s => by
      simp at h; subst h; exact .inl (G1_intro o p s)
  | b0 :: P, i, l + 1, b, a, a', h, o, p, s => .inr (semP_block P (i + 1) l b a a' (by simpa using h) o
      (by rw [show i + 1 + l = i + (l + 1) by omega]; exact p) s)
theorem semP_missing : ∀ (P : Prog) (i l : Nat) (a : A), P[l]? = none →
    a.1.1 = none → at_ (i + l) a → semP i P a ((some .ub, a.1.2), a.2)
  | [], i, l, a, _, o, p => G1_intro o ⟨i + l, by omega, p⟩ (.inr (.inl ⟨o, trivial, rfl⟩))
  | b0 :: P, i, 0, a, h, o, p => by simp at h
  | b0 :: P, i, l + 1, a, h, o, p => .inr (semP_missing P (i + 1) l a (by simpa using h) o
      (by rw [show i + 1 + l = i + (l + 1) by omega]; exact p))

/-- straight-line code -/
def semL : List Stmt → R
  | [] => fun a b => a = b
  | st :: ss => semS st * semL ss
theorem semL_snoc : ∀ (ss : List Stmt) (st : Stmt) (a m b : A), semL ss a m → semS st m b →
    semL (ss ++ [st]) a b
  | [], st, a, m, b, h, g => by have h : a = m := h; subst h; exact ⟨b, g, rfl⟩
  | s :: ss, st, a, m, b, ⟨n, h, h'⟩, g => ⟨n, h, semL_snoc ss st n m b h' g⟩
theorem semB_split : ∀ (ss r : List Stmt) (t : Term) (a m b : A), semL ss a m → semB r t m b →
    semB (ss ++ r) t a b
  | [], r, t, a, m, b, h, g => by have h : a = m := h; subst h; exact g
  | s :: ss, r, t, a, m, b, ⟨n, h, h'⟩, g => ⟨n, h, semB_split ss r t n m b h' g⟩

theorem run_snoc {P : Prog} {a b c : A} (h : sem P a b) (g : semP 0 P b c) : sem P a c := RTC.snoc h g

/-- an algebraic state for given heap, locals, program counter and history -/
def mk (h : Heap Val) (s : Loc') (l : Val) (w : Val) : A :=
  ((none, h), fun | .loc x => s x | .pc => l | .hist => w)
theorem lc_mk (h s l w) : lc (mk h s l w).2 = s := rfl
theorem mk_eta (a : A) (o : a.1.1 = none) : a = mk a.1.2 (lc a.2) (a.2 .pc) (a.2 .hist) :=
  Prod.ext (Prod.ext o rfl) (funext fun v => by cases v <;> rfl)

/-- `c`, reached with events `w`, is accounted for by algebraic runs from `a`. -/
inductive Rep (P : Prog) (a : A) (w : List Ev) : Cfg → Prop
  /-- inside a block: some block start `b` was reached with the same events -/
  | run {b m : A} {l pre rest t} : sem P a b → b.1.1 = none → hi b.2 = hi a.2 ++ w →
      b.2 .pc = .lbl (some l) → P[l]? = some (pre ++ rest, t) → semL pre b m → m.1.1 = none →
      m.2 .hist = b.2 .hist → Rep P a w (.run rest t m.1.2 (lc m.2))
  | done {b : A} : sem P a b → b.1.1 = none → hi b.2 = hi a.2 ++ w → b.2 .pc = .lbl none →
      Rep P a w (.done b.1.2 (lc b.2))
  /-- a fault: it happened after a block start `b` with the same events -/
  | panic {b b' : A} : sem P a b → b.1.1 = none → (∃ l, b.2 .pc = .lbl l) → hi b.2 = hi a.2 ++ w →
      sem P a b' → b'.1.1 = some .panic → Rep P a w .panic
  | ub {b b' : A} : sem P a b → b.1.1 = none → (∃ l, b.2 .pc = .lbl l) → hi b.2 = hi a.2 ++ w →
      sem P a b' → b'.1.1 = some .ub → Rep P a w .ub

theorem rep_enter {P : Prog} {a b : A} {w} {l : Option Nat} (r : sem P a b) (o : b.1.1 = none)
    (hw : hi b.2 = hi a.2 ++ w) (p : b.2 .pc = .lbl l) : Rep P a w (enter P l b.1.2 (lc b.2)) := by
  cases l with
  | none => exact .done r o hw p
  | some l =>
    cases e : P[l]? with
    | some blk => simp only [enter, e]; exact .run (pre := []) (m := b) r o hw p (by simpa using e) rfl o rfl
    | none =>
      simp only [enter, e]
      exact .ub r o ⟨_, p⟩ hw (run_snoc r (semP_missing P 0 l b e o (by simpa [at_] using p))) rfl

theorem hi_eq {s s' : V → Val} (h : s .hist = s' .hist) : hi s = hi s' := by unfold hi; rw [h]

/-- **Adequacy.** Every finite execution, stopped at any point, is accounted for. -/
theorem adequacy {P : Prog} {a : A} {l : Option Nat} (o : a.1.1 = none) (p : a.2 .pc = .lbl l)
    {w c} (H : Runs P (enter P l a.1.2 (lc a.2)) w c) : Rep P a w c := by
  generalize h0 : enter P l a.1.2 (lc a.2) = c0 at H
  induction H with
  | refl => subst h0; exact rep_enter (.refl a) o (by simp) p
  | @snoc w c' e c'' _ st ih =>
    cases ih with
    | done => cases st
    | panic => cases st
    | ub => cases st
    | @run b m l pre rest t r ob hw pb hP hL om hh =>
      cases st with
      | @stmt st ss _ _ _ h' s' e =>
        rw [List.append_nil]
        let m' := mk h' s' (m.2 .pc) (m.2 .hist)
        have g : semS st m m' := .inl ⟨om, rfl, e, rfl, rfl⟩
        exact .run (m := m') (pre := pre ++ [st]) (rest := ss) r ob hw pb (by simpa using hP)
          (semL_snoc _ _ _ _ _ hL g) rfl hh
      | @stmtUB st ss _ _ _ e =>
        rw [List.append_nil]
        refine .ub r ob ⟨_, pb⟩ hw (run_snoc r (semP_block P 0 l _ b ((some .ub, m.1.2), m.2) hP ob
          (by simpa [at_] using pb) ?_)) rfl
        let x : A := ((some .ub, m.1.2), m.2)
        have nx : x.1.1 ≠ none := nofun
        have : ∀ (ss : List Stmt) (t : Term), semB ss t x x := by
          intro ss t; induction ss with
          | nil => show semT t x x; unfold semT; exact act_flt x nx
          | cons _ _ i => exact ⟨x, act_flt x nx, i⟩
        exact semB_split _ _ _ _ m _ hL ⟨_, .inr (.inl ⟨om, e, rfl⟩), this _ _⟩
      | @go _ _ _ l' e =>
        rw [List.append_nil]
        let m' : A := ((none, m.1.2), up m.2 .pc (.lbl l'))
        have g : semT t m m' := .inl ⟨om, rfl, rfl, .inl ⟨l', e, rfl⟩⟩
        have r' := run_snoc r (semP_block P 0 l _ b m' hP ob (by simpa [at_] using pb)
          (semB_split _ _ _ _ m _ hL g))
        exact rep_enter (b := m') r' rfl ((hi_eq (s := m'.2) (s' := b.2) hh).trans hw) rfl
      | @panic _ _ _ e =>
        rw [List.append_nil]
        exact .panic r ob ⟨_, pb⟩ hw (run_snoc r (semP_block P 0 l _ b ((some .panic, m.1.2), m.2) hP ob
          (by simpa [at_] using pb) (semB_split _ _ _ _ m _ hL (.inr (.inr (.inl ⟨om, e, rfl⟩)))))) rfl
      | @ub _ _ _ e =>
        rw [List.append_nil]
        exact .ub r ob ⟨_, pb⟩ hw (run_snoc r (semP_block P 0 l _ b ((some .ub, m.1.2), m.2) hP ob
          (by simpa [at_] using pb) (semB_split _ _ _ _ m _ hL (.inr (.inl ⟨om, e, rfl⟩))))) rfl
      | @ext _ _ _ f vs d ty l' v n e hr =>
        let m' : A := ((none, m.1.2),
          up (up (up m.2 (.loc d) v) .hist (.hist (hi m.2 ++ [(f, vs, n)]))) .pc (.lbl (some l')))
        have g : semT t m m' := .inl ⟨om, rfl, rfl, .inr ⟨f, vs, d, ty, l', v, n, e, hr, rfl⟩⟩
        have r' := run_snoc r (semP_block P 0 l _ b m' hP ob (by simpa [at_] using pb)
          (semB_split _ _ _ _ m _ hL g))
        have k : hi m'.2 = hi a.2 ++ (w ++ [(f, vs, n)]) := by
          show hi m.2 ++ [(f, vs, n)] = _
          rw [hi_eq hh, hw, List.append_assoc]
        have := rep_enter (b := m') (l := some l') r' rfl k rfl
        have q : lc m'.2 = up (lc m.2) d v := funext fun x => by
          by_cases hx : x = d <;> simp [m', up, lc, hx]
        rw [q] at this; exact this

/-! ## Part 4. Verification conditions -/

/-- annotation: for each label (`none` = after return), a condition on heap, locals, events -/
abbrev Ann := Option Nat → Heap Val → Loc' → List Ev → Prop
/-- weakest precondition of a block; `G` says whether panics are tolerated -/
def wpB (G : Prop) (I : Ann) : List Stmt → Term → Heap Val → Loc' → List Ev → Prop
  | [], t, h, s, w =>
    match stepT s t with
    | .go l => I l h s w
    | .panic => G
    | .ub => False
    | .ext f vs d ty l => ∀ v n, IsRet ty v n → I (some l) h (up s d v) (w ++ [(f, vs, n)])
  | st :: ss, t, h, s, w =>
    match stepS st h s with
    | some (h', s') => wpB G I ss t h' s' w
    | none => False
/-- the verification condition: each block re-establishes the annotation -/
def VC (G : Prop) (P : Prog) (I : Ann) : Prop :=
  ∀ l h s w, I (some l) h s w →
    match P[l]? with | some b => wpB G I b.1 b.2 h s w | none => False

def tolG (G : Prop) : A → Prop := tol fun e => e = .panic ∧ G
/-- the annotation as a test of the algebra -/
def inv (I : Ann) : A → Prop := fun a =>
  a.1.1 = none ∧ ∃ l, a.2 .pc = .lbl l ∧ I l a.1.2 (lc a.2) (hi a.2)
def wpT (G : Prop) (I : Ann) (ss : List Stmt) (t : Term) : A → Prop := fun a =>
  a.1.1 = none ∧ wpB G I ss t a.1.2 (lc a.2) (hi a.2)

theorem triple_seq {M B X : Type} [TOps B] [SepKAT M B X] {g b m e : B} {p q : M}
    (hg : (J g : M) ≼ flt (FailKAT.K M)) (hq : flt (FailKAT.K M) * q = flt (FailKAT.K M))
    (h1 : Triple g b p m) (h2 : Triple g m q e) : Triple g b (p * q) e := by
  have k : (J (TOps.or m g) : M) ≼ J (SepKAT.box q (TOps.or e g)) :=
    J_or_le (box_le.2 h2) (fault_box hg hq (J_or_r _ _))
  have := box_mono p k
  exact box_le.1 (box_seq p q (TOps.or e g) ▸ le_trans (box_le.2 h1) this)
theorem triple_choice {M B X : Type} [TOps B] [SepKAT M B X] {g b e : B} {p q : M}
    (h1 : Triple g b p e) (h2 : Triple g b q e) : Triple g b (p + q) e := by
  unfold Triple at *; rw [mul_add, add_mul, h1, h2, z_add]
/-- the invariant rule for a control-flow graph, from the star rule of the algebra -/
theorem triple_star {M B X : Type} [TOps B] [SepKAT M B X] {g b : B} {p : M}
    (hg : (J g : M) ≼ flt (FailKAT.K M)) (hp : flt (FailKAT.K M) * p = flt (FailKAT.K M))
    (h : Triple g b p b) : Triple g b (FailKAT.star p) b := by
  have k : (J (TOps.or b g) : M) * p * J (TOps.neg (TOps.or b g)) = 0 :=
    box_le.1 (J_or_le (box_le.2 h) (fault_box hg hp (J_or_r _ _)))
  exact box_le.1 (le_trans (J_or_l _ _) (box_le.2 (inv_star k)))

theorem act_prog {Rs U Pn} : flt (FailKAT.K R) * act Rs U Pn = flt (FailKAT.K R) :=
  rel_ext fun a b => by
    constructor
    · rintro ⟨_, ⟨rfl, n⟩, h⟩
      rcases h with ⟨o, _⟩ | ⟨o, _⟩ | ⟨o, _⟩ | ⟨_, e⟩
      · exact (n o).elim
      · exact (n o).elim
      · exact (n o).elim
      · exact ⟨e.symm, n⟩
    · rintro ⟨rfl, n⟩; exact ⟨a, ⟨rfl, n⟩, act_flt a n⟩
theorem mul_prog {p q : R} (hp : flt (FailKAT.K R) * p = flt (FailKAT.K R))
    (hq : flt (FailKAT.K R) * q = flt (FailKAT.K R)) :
    flt (FailKAT.K R) * (p * q) = flt (FailKAT.K R) := by rw [← FailKAT.mul_assoc, hp, hq]
theorem semB_prog : ∀ ss t, flt (FailKAT.K R) * semB ss t = flt (FailKAT.K R)
  | [], t => by show flt (FailKAT.K R) * semT t = _; unfold semT; exact act_prog
  | _ :: ss, t => mul_prog (by unfold semS; exact act_prog) (semB_prog ss t)
theorem semP_prog : ∀ i P, flt (FailKAT.K R) * semP i P = flt (FailKAT.K R)
  | _, [] => mul_prog (flt_lift _ _) act_prog
  | i, b :: P => by
      show flt (FailKAT.K R) * (G1 (at_ i) * semB b.1 b.2 + semP (i + 1) P) = _
      rw [FailKAT.mul_add, mul_prog (flt_lift _ _) (semB_prog _ _), semP_prog, FailKAT.add_idem]

theorem tolG_flt (G : Prop) : (J (tolG G) : R) ≼ flt (FailKAT.K R) := tol_flt _
theorem triple_S (G I st ss t) : Triple (tolG G) (wpT G I (st :: ss) t) (semS st) (wpT G I ss t) :=
  triple_model fun a a' ⟨o, h⟩ g => by
    unfold wpB at h
    rcases act_ok g o with ⟨o', e, _, hh⟩ | ⟨e, _⟩ | ⟨f, _⟩
    · rw [e] at h; left; refine ⟨o', ?_⟩; rw [hi_eq hh]; exact h
    · rw [e] at h; exact h.elim
    · exact f.elim
theorem triple_T (G I t) : Triple (tolG G) (wpT G I [] t) (semT t) (inv I) :=
  triple_model fun a a' ⟨o, h⟩ g => by
    unfold wpB at h
    rcases act_ok g o with ⟨o', eh, ⟨l, e, es⟩ | ⟨f, vs, d, ty, l, v, n, e, hr, es⟩⟩ | ⟨e, _⟩ | ⟨e, ea⟩
    · rw [e] at h; left
      refine ⟨o', l, by rw [es]; rfl, ?_⟩
      rw [eh, es]; exact h
    · rw [e] at h; left
      refine ⟨o', some l, by rw [es]; rfl, ?_⟩
      have q : lc a'.2 = up (lc a.2) d v := funext fun x => by rw [es]; simp [up, lc]
      have k : hi a'.2 = hi a.2 ++ [(f, vs, n)] := by rw [es]; rfl
      rw [eh, q, k]; exact h v n hr
    · rw [e] at h; exact h.elim
    · rw [e] at h; right; rw [ea]; exact ⟨.panic, rfl, rfl, h⟩
/-- blocks: by the sequencing rule of the algebra -/
theorem triple_B (G I) : ∀ ss t, Triple (tolG G) (wpT G I ss t) (semB ss t) (inv I)
  | [], t => triple_T G I t
  | st :: ss, t => triple_seq (tolG_flt G) (semB_prog ss t) (triple_S G I st ss t) (triple_B G I ss t)
theorem triple_guard {g b q e : A → Prop} {p : R} (h : Triple g (fun a => b a ∧ q a) p e)
    (hb : ∀ a, b a → a.1.1 = none) : Triple g b (G1 q * p) e :=
  triple_model fun a a' ha r => by
    obtain ⟨r, hq⟩ := G1_elim r
    have z := congrFun (congrFun h a) a'
    exact Classical.byContradiction fun n =>
      Eq.mp z ⟨a', ⟨a, ⟨rfl, ha, hq (hb a ha)⟩, r⟩, rfl, n⟩
theorem triple_P (G I) : ∀ (P : Prog) (i : Nat),
    (∀ l h s w, I (some (i + l)) h s w →
      match P[l]? with | some b => wpB G I b.1 b.2 h s w | none => False) →
    (Triple (tolG G) (inv I) (semP i P) (inv I))
  | [], i, vc => triple_guard (triple_model fun a a' ⟨⟨o, l, p, h⟩, l', hl, p'⟩ _ => by
      rw [p] at p'; cases p'
      have := vc (l' - i) _ _ _ (by rw [show i + (l' - i) = l' by omega]; exact h)
      simp at this) (fun a h => h.1)
  | b :: P, i, vc => by
      -- only labels from i on are covered here, so split the invariant at the counter
      refine triple_choice (triple_guard ?_ fun a h => h.1) (triple_P G I P (i + 1) fun l h s w q => ?_)
      · have := triple_B G I b.1 b.2
        refine triple_model fun a a' ⟨⟨o, l, p, h⟩, p'⟩ r => ?_
        rw [show a.2 .pc = _ from p'] at p; cases p
        have v := vc 0 _ _ _ h
        simp at v
        have z := congrFun (congrFun this a) a'
        exact Classical.byContradiction fun n => Eq.mp z ⟨a', ⟨a, ⟨rfl, o, v⟩, r⟩, rfl, n⟩
      · have := vc (l + 1) h s w (by rw [show i + (l + 1) = i + 1 + l by omega]; exact q)
        simpa using this
/-- **Soundness of the verification condition, in the algebra.** -/
theorem vc_sound {G : Prop} {P : Prog} {I : Ann} (vc : VC G P I) :
    Triple (tolG G) (inv I) (sem P) (inv I) :=
  triple_star (tolG_flt G) (semP_prog 0 P)
    (triple_P G I P 0 fun l h s w q => vc l h s w (by simpa using q))

/-- what a triple says about individual states -/
theorem triple_use {g b e : A → Prop} {p : R} (h : Triple g b p e) {a a' : A} (ha : b a)
    (r : p a a') : e a' ∨ g a' := Classical.byContradiction fun n =>
  Eq.mp (congrFun (congrFun h a) a') ⟨a', ⟨a, ⟨rfl, ha⟩, r⟩, rfl, n⟩

/-- what we conclude about a configuration reached with events `w` -/
structure Good (G : Prop) (I : Ann) (w : List Ev) (c : Cfg) : Prop where
  noUB : c ≠ .ub
  panics : c = .panic → G
  post : ∀ h s, c = .done h s → I none h s w
  /-- some annotation held after exactly these events: gives trace properties -/
  events : ∃ l h s, I l h s w

/-- from a statement about algebraic runs to one about executions -/
theorem good_of {G : Prop} {P : Prog} {I : Ann} {l h s}
    (T : ∀ b, sem P (mk h s (.lbl l) (.hist [])) b → inv I b ∨ tolG G b)
    {w c} (H : Runs P (enter P l h s) w c) : Good G I w c := by
  let a : A := mk h s (.lbl l) (.hist [])
  have R := adequacy (P := P) (a := a) (l := l) rfl rfl H
  have ok : ∀ b, sem P a b → b.1.1 = none → hi b.2 = hi a.2 ++ w →
      ∃ l, b.2 .pc = .lbl l ∧ I l b.1.2 (lc b.2) w := fun b r o hw => by
    rcases T b r with ⟨_, l, p, q⟩ | ⟨e, x, _⟩
    · rw [hw] at q; exact ⟨l, p, q⟩
    · rw [o] at x; cases x
  have bad : ∀ b f, sem P a b → b.1.1 = some f → f = .panic ∧ G := fun b f r x => by
    rcases T b r with ⟨o, _⟩ | ⟨e, y, z⟩
    · rw [x] at o; cases o
    · rw [x] at y; cases y; exact z
  cases R with
  | run r o hw =>
    obtain ⟨l, _, q⟩ := ok _ r o hw
    exact ⟨nofun, nofun, nofun, _, _, _, q⟩
  | done r o hw p =>
    obtain ⟨l, p', q⟩ := ok _ r o hw
    rw [p] at p'; cases p'
    exact ⟨nofun, nofun, fun h s e => by cases e; exact q, _, _, _, q⟩
  | panic r o _ hw r' f =>
    obtain ⟨l, _, q⟩ := ok _ r o hw
    exact ⟨nofun, fun _ => (bad _ _ r' f).2, nofun, _, _, _, q⟩
  | ub r o _ hw r' f => exact absurd (bad _ _ r' f).1 nofun

/-- **Main theorem.** If the verification condition holds, then every execution of the program,
    stopped at any point, is free of undefined behaviour, panics only if allowed, satisfies
    the postcondition if it has returned, and has events allowed by the annotation. -/
theorem mir_sound {G : Prop} {P : Prog} {I : Ann} (vc : VC G P I) {l h s} (pre : I l h s [])
    {w c} (H : Runs P (enter P l h s) w c) : Good G I w c :=
  good_of (fun b r => triple_use (vc_sound vc) (a := mk h s (.lbl l) (.hist [])) ⟨rfl, l, rfl, pre⟩ r) H

/-- an infinite execution -/
structure InfRun (P : Prog) (c0 : Cfg) where
  c : Nat → Cfg
  e : Nat → List Ev
  start : c 0 = c0
  step : ∀ n, Step P (c n) (e n) (c (n + 1))
/-- the events of the first `n` steps -/
def InfRun.events {P c0} (r : InfRun P c0) : Nat → List Ev
  | 0 => []
  | n + 1 => r.events n ++ r.e n
/-- **Programs that never terminate**: the same guarantees at every moment of an infinite run. -/
theorem mir_infinite {G : Prop} {P : Prog} {I : Ann} (vc : VC G P I) {l h s} (pre : I l h s [])
    (r : InfRun P (enter P l h s)) (n : Nat) : Good G I (r.events n) (r.c n) := by
  refine mir_sound vc pre ?_
  induction n with
  | zero => rw [r.start]; exact .refl _
  | succ n i => exact .snoc i (r.step n)

/-! ## Part 5. Locality, and the frame theorem for MIR -/

theorem evR_frame {h1 h2 h : Heap Val} (j : Join h1 h2 h) {s : Loc'} {rv : Rv} {v : Val}
    (e : evR h1 s rv = some v) : evR h s rv = some v := by
  cases rv with
  | load p =>
    simp only [evR] at e ⊢
    split at e
    · rename_i a ha
      have n : h1 (.ptr a) ≠ none := fun n => by rw [n] at e; cases e
      rw [(j.left n).2]; exact e
    · cases e
  | _ => exact e
theorem hset_eq (h : Heap Val) (a v) : hset h a v = hupd h (.ptr a) (some v) :=
  funext fun m => by
    by_cases e : m = .ptr a
    · subst e; rw [hupd_same]; exact if_pos rfl
    · rw [hupd_ne _ _ e]; exact if_neg e
/-- a statement that is safe on part of the heap does the same on the whole heap -/
theorem stepS_frame {h1 h2 h h1' : Heap Val} (j : Join h1 h2 h) {st : Stmt} {s s' : Loc'}
    (e : stepS st h1 s = some (h1', s')) : ∃ h', Join h1' h2 h' ∧ stepS st h s = some (h', s') := by
  cases st with
  | set x rv =>
    simp only [stepS, Option.map_eq_some_iff] at e ⊢
    obtain ⟨v, ev, e⟩ := e
    cases e; exact ⟨h, j, v, evR_frame j ev, rfl⟩
  | dead x => simp only [stepS] at e ⊢; cases e; exact ⟨h, j, rfl⟩
  | store p o =>
    simp only [stepS] at e ⊢
    split at e
    · rename_i a ha
      simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at e
      obtain ⟨u, eu, v, ev, e⟩ := e
      have n : h1 (.ptr a) ≠ none := fun n => by rw [n] at eu; cases eu
      cases e
      refine ⟨hset h a v, ?_, ?_⟩
      · rw [hset_eq, hset_eq]; exact j.upd _ (j.left n).1
      · simp [(j.left n).2, eu, ev]
    · cases e

/-- the algebraic variables an instruction may change -/
def modS : Stmt → List V
  | .set x _ => [.loc x] | .dead x => [.loc x] | .store _ _ => []
def modT : Term → List V
  | .call _ _ d _ _ => [.loc d, .pc, .hist] | _ => [.pc]
def modB : List Stmt → Term → List V
  | [], t => modT t | st :: ss, t => modS st ++ modB ss t
def modP : Prog → List V
  | [] => [] | b :: P => modB b.1 b.2 ++ modP P

theorem loc_act {G : Flt → Prop} (hG : ¬ G .ub) {Rs U Pn} {W : List V}
    (safe : ∀ {h1 h2 h : Heap Val} {s}, Join h1 h2 h → U h s → U h1 s)
    (step : ∀ {h1 h2 h h' : Heap Val} {s s'}, Join h1 h2 h → ¬ U h1 s → Rs h s h' s' →
      ∃ h1', Join h1' h2 h' ∧ Rs h1 s h1' s')
    (mod : ∀ {h h' : Heap Val} {s s'}, Rs h s h' s' → ∀ y, y ∉ W → s y = s' y) :
    Loc (tol G) W (act Rs U Pn : R) where
  prog := act_prog
  frame b r hb hr := by
    refine rel_le.2 ?_
    rintro a _ ⟨rfl, o, h1, h2, j, w, q⟩
    have hb' : ∀ a, b a → a.1.1 = none := fun a p => (rel_le.1 hb a a ⟨rfl, p⟩).2
    have safe1 : ¬ U h1 a.2 := fun f => by
      rcases w ((some .ub, h1), a.2) (.inr (.inl ⟨rfl, f, rfl⟩)) with p | ⟨e, p, g⟩
      · cases hb' _ p
      · cases p; exact hG g
    refine ⟨rfl, fun b' st => ?_⟩
    rcases act_ok st o with ⟨o', rr⟩ | ⟨f, _⟩ | ⟨f, e⟩
    · obtain ⟨h1', j', r'⟩ := step j safe1 rr
      left
      refine ⟨o', h1', h2, j', ?_, indep_model hr (a := ((none, h2), a.2)) ⟨rfl, ?_⟩ q⟩
      · rcases w ((none, h1'), b'.2) (.inl ⟨rfl, rfl, r'⟩) with p | ⟨e, p, _⟩
        · exact p
        · cases p
      · intro y hy; exact mod rr y hy
    · exact (safe1 (safe j f)).elim
    · right
      rcases w ((some .panic, h1), a.2) (.inr (.inr (.inl ⟨rfl, f, rfl⟩))) with p | ⟨x, p, g⟩
      · cases hb' _ p
      · cases p; rw [e]; exact ⟨_, rfl, g⟩

variable {G' : Flt → Prop} (hG : ¬ G' .ub)
include hG
theorem loc_S (st : Stmt) : Loc (tol G') (modS st) (semS st) :=
  loc_act hG
    (fun {h1 h2 h s} j f => by
      cases e : stepS st h1 (lc s) with
      | none => rfl
      | some p => obtain ⟨h', _, e'⟩ := stepS_frame j e; rw [e'] at f; cases f)
    (fun {h1 h2 h h' s s'} j n ⟨e, p, q⟩ => by
      cases e1 : stepS st h1 (lc s) with
      | none => exact (n e1).elim
      | some x =>
        obtain ⟨h1', s1⟩ := x
        obtain ⟨h'', j', e'⟩ := stepS_frame j e1
        rw [e'] at e; cases e; exact ⟨h1', j', rfl, p, q⟩)
    (fun {h h' s s'} ⟨e, p, q⟩ y hy => by
      cases y with
      | pc => exact p.symm
      | hist => exact q.symm
      | loc y =>
        have key : lc s' y = lc s y := by
          cases st with
          | set x rv =>
            simp only [stepS, Option.map_eq_some_iff] at e; obtain ⟨v, _, e⟩ := e
            have e : up (lc s) x v = lc s' := congrArg Prod.snd e
            rw [← e]; exact if_neg fun c => hy (by simp [modS, c])
          | dead x =>
            simp only [stepS] at e
            have e : up (lc s) x .uninit = lc s' := congrArg Prod.snd (Option.some.inj e)
            rw [← e]; exact if_neg fun c => hy (by simp [modS, c])
          | store p o =>
            simp only [stepS] at e
            split at e
            · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at e
              obtain ⟨_, _, _, _, e⟩ := e
              have e : lc s = lc s' := congrArg Prod.snd e
              rw [e]
            · cases e
        exact key.symm)
theorem loc_T (t : Term) : Loc (tol G') (modT t) (semT t) :=
  loc_act hG (fun _ f => f)
    (fun {h1 h2 h h' s s'} j _ ⟨e, r⟩ => ⟨h1, by rw [e]; exact j, rfl, r⟩)
    (fun {h h' s s'} ⟨_, r⟩ y hy => by
      rcases r with ⟨l, e, es⟩ | ⟨f, vs, d, ty, l, v, n, e, _, es⟩
      · rw [es]
        refine (if_neg fun c => hy ?_).symm
        cases t <;> simp [modT, c]
      · have ht : modT t = [.loc d, .pc, .hist] := by
          cases t <;> simp only [stepT] at e <;> (repeat' split at e) <;> simp_all [modT]
        rw [ht] at hy
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hy
        rw [es]; simp [up, hy.1, hy.2.1, hy.2.2])
theorem loc_B : ∀ ss t, Loc (tol G') (modB ss t) (semB ss t)
  | [], t => loc_T hG t
  | st :: ss, t => (loc_S hG st).seq (tol_flt G') (loc_B ss t)
theorem loc_P : ∀ i P, Loc (tol G') (modP P) (semP i P)
  | i, [] => (((Loc.guard (tol_flt G') (pure_model fun s => ∃ l, i ≤ l ∧ s .pc = .lbl (some l))).seq
      (tol_flt G') (loc_act (W := []) hG (fun _ _ => trivial) (fun _ _ f => f.elim)
        (fun f => f.elim))).wider (by simp))
  | i, b :: P => (((Loc.guard (tol_flt G') (pure_model fun s => s .pc = .lbl (some i))).seq
      (tol_flt G') (loc_B hG b.1 b.2)).choice (loc_P (i + 1) P)).wider (by simp [modP])
/-- **Every Core MIR program is local**, changing only the variables it assigns. -/
theorem loc_sem (P : Prog) : Loc (tol G') (modP P) (sem P) := (loc_P hG 0 P).star (tol_flt G')
omit hG

/-- **Frame theorem for MIR.** Verify a program on just the memory it uses (`h1`); then in any
    larger memory `h1 ⊎ h2` it behaves the same and leaves `h2` untouched. -/
theorem mir_frame {G : Prop} {P : Prog} {I : Ann} (vc : VC G P I) {l h1 h2 h s}
    (j : Join h1 h2 h) (pre : I l h1 s []) {w c} (H : Runs P (enter P l h s) w c) :
    Good G (fun l h s w => ∃ h1, Join h1 h2 h ∧ I l h1 s w) w c := by
  let r : A → Prop := fun a => a.1.1 = none ∧ a.1.2 = h2
  have hr : Indep R (modP P) r := fun x _ => congrArg _ (test_eq fun a =>
    ⟨fun ⟨m, g, p, q⟩ => ⟨(congrArg Prod.fst g.1).trans p, (congrArg Prod.snd g.1).trans q⟩,
     fun p => ⟨a, ⟨rfl, fun _ _ => rfl⟩, p⟩⟩)
  have T : Triple (tolG G) (hSep (inv I) r) (sem P) (hSep (inv I) r) :=
    frame_rule (loc_sem (G' := fun e => e = .panic ∧ G) (fun h => nomatch h.1) P)
      (rel_le.2 fun _ _ ⟨h, o, _⟩ => ⟨h, o⟩) hr (vc_sound vc)
  refine good_of (fun b rn => ?_) H
  rcases triple_use T (a := mk h s (.lbl l) (.hist []))
    ⟨rfl, h1, h2, j, ⟨rfl, l, rfl, pre⟩, rfl, rfl⟩ rn with ⟨o, k1, k2, j', ⟨_, l', p, q⟩, _, e⟩ | g
  · have e : k2 = h2 := e
    subst e; exact .inl ⟨o, l', p, k1, j', q⟩
  · exact .inr g

#print axioms progress
#print axioms adequacy
#print axioms vc_sound
#print axioms mir_sound
#print axioms mir_infinite
#print axioms loc_sem
#print axioms mir_frame
end MIR
