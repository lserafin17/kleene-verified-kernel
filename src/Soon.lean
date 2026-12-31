-- SPDX-License-Identifier: Apache-2.0
/-
  How long a program takes on the machine of `Solo.lean`, until it is where one wants it.

  `Solo.lean` and `Hosted.lean` say that a program does nothing wrong, and `Answers.lean` that it can get to its next question.  Here is what happens on every run: whatever the kernel answers, whatever is typed, and whatever the processor leaves in the flags, the program has been at such a place after at most so many steps.

    Part 1  `Soon P n s`: from `s`, after at most `n` steps, whatever they are, there has been a state with `P`.  `Due P c s`: after finitely many steps, `c` of them calls of the kernel at most.  The second gives the first for some number (`Due.soon`), since from each state there are finitely many next ones
    Part 2  the 34 bytes of `Parrot.lean`: after at most six steps it asks for a character (`Parrot.soon`), and then it has written all that it has read (`Parrot.asked`)
    Part 3  compiled programs behind `crt` (`Hosted.lean`): from everywhere the next question for a character comes, after at most as many calls as there are characters that it still has to write, and two (`Hosts.due`)

  One thing is asked of the kernel, that it gives a page to a program that asks for one (`Given`); for a program that is alone this is proved in `asm/InTime.lean`, which connects all of this with the kernel in the finished file.
-/
import Answers
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option autoImplicit false
set_option linter.deprecated false
namespace Solo
open Machine (Word Reg Flags St Op Env exec may)
open MIR.Calls.Paging.Process.Trap (Io)
open OneCpu (W)

/-! ## Part 1. After at most so many steps -/
/-- in the step from `s` to `s'` the kernel hasn't refused a page -/
def Given (s s' : View) : Prop := s.calls → s.st.g 0 = 1 → s'.st.g 0 = 0
/-- **The program asks for a page only once**, or rather only as long as it has none but those of its image, and at an address in the lower half where it has none -/
def Modest (s0 : View) : Prop := ∀ es s, Steps s0 es s → s.calls → s.st.g 0 = 1 → (s.st.g 5).toNat < 2 ^ 47 ∧ s.rd (s.st.g 5) = false ∧ s.rd = s0.rd
/-- **From `s`, after at most `n` steps there has been a state with `P`**, whatever these steps are, if the kernel refuses no page -/
inductive Soon (P : View → Prop) : Nat → View → Prop
  | here {n s} : P s → Soon P n s
  | step {n s} : (∀ e s', Step s e s' → Given s s' → Soon P n s') → Soon P (n + 1) s
/-- **From `s`, after finitely many steps there has been a state with `P`**, whatever these steps are, and at most `c` of them are calls of the kernel -/
inductive Due (P : View → Prop) : Nat → View → Prop
  | here {c s} : P s → Due P c s
  | op {c s} : ¬ s.calls → (∀ e s', Step s e s' → Due P c s') → Due P c s
  | call {c s} : s.calls → (∀ e s', Step s e s' → Given s s' → Due P c s') → Due P (c + 1) s
section
variable {P Q : View → Prop} {n m c d : Nat} {s : View}
theorem Soon.more (h : Soon P n s) : ∀ {m}, n ≤ m → Soon P m s := by
  induction h with
  | here p => exact fun _ => .here p
  | step _ ih => intro m l; obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩; exact .step fun e s' g v => ih e s' g v (by omega)
theorem Due.more (h : Due P c s) : ∀ {d}, c ≤ d → Due P d s := by
  induction h with
  | here p => exact fun _ => .here p
  | op a _ ih => exact fun l => .op a fun e s' g => ih e s' g l
  | call a _ ih => intro d l; obtain ⟨d, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩; exact .call a fun e s' g v => ih e s' g v (by omega)
/-- finitely many numbers have a bound -/
theorem most (N : Nat) (f : Nat → Nat) : ∃ m, ∀ i, i < N → f i ≤ m := by
  induction N with
  | zero => exact ⟨0, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ N ih =>
    obtain ⟨m, h⟩ := ih
    refine ⟨m + f N, fun i l => ?_⟩
    by_cases e : i = N
    · subst e; omega
    · have := h i (by omega); omega
theorem most_word (f : Word → Nat) : ∃ m, ∀ a, f a ≤ m := by
  obtain ⟨m, h⟩ := most (2 ^ 64) fun i => f (W i)
  exact ⟨m, fun a => by have := h a.toNat a.isLt; rwa [OneCpu.W_to] at this⟩
theorem most_flags (f : Flags → Nat) : ∃ m, ∀ a, f a ≤ m := by
  refine ⟨[true, false].foldl (fun k z => [true, false].foldl (fun k c => [true, false].foldl (fun k s => [true, false].foldl (fun k o => k + f ⟨z, c, s, o⟩) k) k) k) 0, fun ⟨z, c, s, o⟩ => ?_⟩
  cases z <;> cases c <;> cases s <;> cases o <;> simp only [List.foldl] <;> omega
/-- **There are finitely many next states**: if from each of them it takes a number of steps, there is one number for all of them -/
theorem Soon.all (h : ∀ e s', Step s e s' → Given s s' → ∃ n, Soon P n s') : ∃ n, Soon P n s := by
  open Classical in
  -- a next state is known from the flags or from the answer
  let to : Flags → Word → Nat → Option View := fun any a k =>
    if k = 0 then s.next.bind fun r => (exec ⟨s.rd, s.wr, any⟩ r.2 r.1 s.st).map fun y => { s with st := y.1, ip := y.2 }
    else if k = 1 then some (s.back a) else if k = 2 then some { s.back 0 with st := (s.back 0).st.put 5 a }
    else some ((s.back 0).page ((s.st.g 5).toNat / 4096) (s.st.g 4 != 0))
  have cov : ∀ e s', Step s e s' → ∃ any a k, k < 4 ∧ to any a k = some s' := fun e s' g => by
    cases g with
    | @op any o n st ip x y => exact ⟨any, 0, 0, by decide, by show (s.next.bind _) = _; rw [x, Option.bind_some, y]; rfl⟩
    | out => exact ⟨⟨false, false, false, false⟩, 0, 1, by decide, rfl⟩
    | inp x => exact ⟨⟨false, false, false, false⟩, x, 2, by decide, rfl⟩
    | @sleep a => exact ⟨⟨false, false, false, false⟩, a, 1, by decide, rfl⟩
    | page => exact ⟨⟨false, false, false, false⟩, 0, 3, by decide, rfl⟩
    | @full a => exact ⟨⟨false, false, false, false⟩, a, 1, by decide, rfl⟩
  let num : Flags → Word → Nat → Nat := fun any a k => match to any a k with
    | some s' => if q : ∃ n, Soon P n s' then q.choose else 0
    | none => 0
  obtain ⟨m1, h1⟩ := most_flags fun any => (most_word fun a => (most 4 (num any a)).choose).choose
  refine ⟨m1 + 1, .step fun e s' g v => ?_⟩
  obtain ⟨any, a, k, lk, et⟩ := cov e s' g
  have q := h e s' g v
  have en : num any a k = q.choose := by show (match to any a k with | some s' => _ | none => _) = _; rw [et]; exact dif_pos q
  have b1 := (most 4 (num any a)).choose_spec k lk
  have b2 := (most_word fun a => (most 4 (num any a)).choose).choose_spec a
  have b3 := h1 any
  exact q.choose_spec.more (by rw [← en]; omega)
/-- **So there is a number of steps** -/
theorem Due.soon (h : Due P c s) : ∃ n, Soon P n s := by
  induction h with
  | here p => exact ⟨0, .here p⟩
  | op _ _ ih => exact Soon.all fun e s' g _ => ih e s' g
  | call _ _ ih => exact Soon.all ih
/-- that is about something: on every run there is such a state, or the run is shorter -/
theorem Soon.meets {l : List Io} {s' : View} (h : Soon P n s) (f : Nat → View) (f0 : f 0 = s) (g : ∀ i, i < n → ∃ e, Step (f i) e (f (i + 1)) ∧ Given (f i) (f (i + 1))) : ∃ i, i ≤ n ∧ P (f i) := by
  induction h generalizing f with
  | here p => exact ⟨0, Nat.zero_le _, f0 ▸ p⟩
  | @step n s _ ih =>
    subst f0
    obtain ⟨e, a, b⟩ := g 0 (Nat.succ_pos _)
    obtain ⟨i, l, p⟩ := ih e _ a b (fun i => f (i + 1)) rfl fun i l => g (i + 1) (Nat.succ_lt_succ l)
    exact ⟨i + 1, Nat.succ_le_succ l, p⟩
end
/-- **The program is about to ask for a character** -/
def Asking (s : View) : Prop := s.calls ∧ s.st.g 0 = 8
/-- **The program is about to sleep** -/
def Dozing (s : View) : Prop := s.calls ∧ s.st.g 0 = 10

/-! ## Part 2. The program of `Parrot.lean` -/
namespace Parrot
/-- **After at most six steps it asks for a character**, from every state that it gets to -/
theorem Inv.soon {es : List Io} {s : View} (I : Inv es s) : Soon Asking 6 s := by
  -- from each place in the code
  have at5 : ∀ {n es s}, Inv es s → s.ip = W (base + 5) → s.st.g 0 = 8 → Soon Asking n s := fun I e g => .here ⟨I.1.calls e rfl rfl, g⟩
  have at0 : ∀ {es s}, Inv es s → s.ip = W (base + 0) → Soon Asking 1 s := fun {es s} I e => .step fun e' s' g _ => by
    have I' := I.step g
    obtain ⟨rfl, _, _, _, x, rfl⟩ := g.known ((ins I.1).1 e)
    cases x; exact at5 I' rfl rfl
  have at23 : ∀ {es s}, Inv es s → s.ip = W (base + 23) → Soon Asking 2 s := fun {es s} I e => .step fun e' s' g _ => by
    have I' := I.step g
    obtain ⟨rfl, _, _, _, x, rfl⟩ := g.known ((ins I.1).2.2.2.2.1 e)
    cases x; exact at0 I' rfl
  have at32 : ∀ {es s}, Inv es s → s.ip = W (base + 32) → Soon Asking 2 s := fun {es s} I e => .step fun e' s' g _ => by
    have I' := I.step g
    obtain ⟨rfl, _, _, _, x, rfl⟩ := g.known ((ins I.1).2.2.2.2.2.2 e)
    cases x; exact at0 I' rfl
  have at21 : ∀ {es s}, Inv es s → s.ip = W (base + 21) → s.st.g 0 = 7 → Soon Asking 3 s := fun {es s} I e a => .step fun e' s' g _ => by
    have I' := I.step g
    obtain ⟨x1, _⟩ := call_step g (I.1.calls e rfl rfl) (by rw [a]; decide)
    exact at23 I' (by rw [x1, e]; exact OneCpu.W_add _ 2)
  have at30 : ∀ {es s}, Inv es s → s.ip = W (base + 30) → s.st.g 0 = 10 → Soon Asking 3 s := fun {es s} I e a => .step fun e' s' g _ => by
    have I' := I.step g
    obtain ⟨x1, _⟩ := call_step g (I.1.calls e rfl rfl) (by rw [a]; decide)
    exact at32 I' (by rw [x1, e]; exact OneCpu.W_add _ 2)
  have at16 : ∀ {es s}, Inv es s → s.ip = W (base + 16) → Soon Asking 4 s := fun {es s} I e => .step fun e' s' g _ => by
    have I' := I.step g
    obtain ⟨rfl, _, _, _, x, rfl⟩ := g.known ((ins I.1).2.2.2.1 e)
    cases x; exact at21 I' rfl rfl
  have at25 : ∀ {es s}, Inv es s → s.ip = W (base + 25) → Soon Asking 4 s := fun {es s} I e => .step fun e' s' g _ => by
    have I' := I.step g
    obtain ⟨rfl, _, _, _, x, rfl⟩ := g.known ((ins I.1).2.2.2.2.2.1 e)
    cases x; exact at30 I' rfl rfl
  have at14 : ∀ {es s}, Inv es s → s.ip = W (base + 14) → Soon Asking 5 s := fun {es s} I e => .step fun e' s' g _ => by
    have I' := I.step g
    obtain ⟨rfl, _, _, _, x, rfl⟩ := g.known ((ins I.1).2.2.1 e)
    cases x
    by_cases c : Machine.Cond.a.holds s.st.fl = true
    · exact at25 I' (if_pos c)
    · exact at16 I' (if_neg c)
  have at7 : ∀ {es s}, Inv es s → s.ip = W (base + 7) → Soon Asking 6 s := fun {es s} I e => .step fun e' s' g _ => by
    have I' := I.step g
    obtain ⟨rfl, _, _, _, x, rfl⟩ := g.known ((ins I.1).2.1 e)
    cases x; exact at14 I' rfl
  have I0 := I
  obtain ⟨C, k, ip, h⟩ := I
  rcases h with ⟨k, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨k, _⟩
  · rcases k with rfl | ⟨rfl, a⟩ | rfl | rfl | ⟨rfl, a⟩ | rfl
    · exact (at0 I0 ip).more (by decide)
    · exact at5 I0 ip a
    · exact (at23 I0 ip).more (by decide)
    · exact (at25 I0 ip).more (by decide)
    · exact (at30 I0 ip a).more (by decide)
    · exact (at32 I0 ip).more (by decide)
  · exact at7 I0 ip
  · exact (at14 I0 ip).more (by decide)
  · rcases k with rfl | ⟨rfl, a⟩
    · exact (at16 I0 ip).more (by decide)
    · exact (at21 I0 ip a).more (by decide)
/-- **When it asks or goes to sleep, it has written all that it has read** -/
theorem Inv.asked {es : List Io} {s : View} (I : Inv es s) (a : Asking s ∨ Dozing s) : read es = written es := by
  obtain ⟨C, k, ip, h⟩ := I
  obtain ⟨i0, i7, i14, i16, i23, i25, i32⟩ := ins C
  have no : ∀ {o n}, s.next = some (o, n) → False := fun e => by rw [View.calls_next (a.elim And.left And.left)] at e; cases e
  rcases h with ⟨_, r⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl | ⟨rfl, b⟩, _⟩
  · exact r
  · exact (no (i7 ip)).elim
  · exact (no (i14 ip)).elim
  · exact (no (i16 ip)).elim
  · rcases a with a | a <;> rw [a.2] at b <;> cases b
section
variable {s0 s : View} {es : List Io}
theorem soon (C : Code s0 base bytes) (h : s0.ip = W base) (g : Steps s0 es s) : Soon Asking 6 s := (inv C h g).soon
/-- it never asks for a page -/
theorem modest (C : Code s0 base bytes) (h : s0.ip = W base) : Modest s0 := fun es s g c g0 => by
  obtain ⟨C', k, ip, h⟩ := inv C h g
  obtain ⟨i0, i7, i14, i16, i23, i25, i32⟩ := ins C'
  have no : ∀ {o n}, s.next = some (o, n) → False := fun e => by rw [View.calls_next c] at e; cases e
  exfalso
  rcases h with ⟨rfl | ⟨rfl, a⟩ | rfl | rfl | ⟨rfl, a⟩ | rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl | ⟨rfl, a⟩, _⟩ <;> first | exact no (i0 ip) | exact no (i7 ip) | exact no (i14 ip) | exact no (i16 ip) | exact no (i23 ip) | exact no (i25 ip) | exact no (i32 ip) | (rw [g0] at a; exact absurd a (by decide))
/-- ... on the wire too, where only characters are seen -/
theorem asked (C : Code s0 base bytes) (h : s0.ip = W base) (g : Steps s0 es s) (a : Asking s ∨ Dozing s) : read (es.filterMap MIR.Calls.Paging.Process.Trap.Entry.Port.onWire) = written (es.filterMap MIR.Calls.Paging.Process.Trap.Entry.Port.onWire) := by
  have e := (inv C h g).asked a
  have lt : ∀ c, c ∈ read es → c < 256 := fun c m => by
    obtain ⟨x, _, h⟩ := List.mem_filterMap.1 m
    cases x with
    | inp x => dsimp only at h; split at h <;> cases h; assumption
    | _ => cases h
  rw [Hosted.read_wire, Hosted.written_wire, ← e]
  exact (List.map_id _).symm.trans (List.map_congr_left fun c m => (Nat.mod_eq_of_lt (lt c m)).symm)
end
end Parrot

/-! ## Part 3. Compiled programs -/
namespace Hosted
open Solo.Parrot (base read written read_app written_app)
section
variable {l : List Nat} {rd wr : Word → Bool} {B : List Ask → St × Word → Prop} {s0 : View}
/-- **On its way to `Q`**: it gets there after finitely many instructions, without a call, on every run -/
theorem ways_due {Q : St × Word → Prop} {P : View → Prop} {c : Nat} {rd' wr' : Word → Bool} {z : St × Word} (w : Ways rd' wr' (codeL l) Q z) : ∀ {s : View}, Solo.Code s base l → (∀ j, j < l.length → s.wr (W (base + j)) = false) → s.rd = rd' → s.wr = wr' → (s.st, s.ip) = z →
    (∀ s', Steps s [] s' → Q (s'.st, s'.ip) → (s'.rd = s.rd ∧ s'.wr = s.wr ∧ s'.ex = s.ex) → Solo.Code s' base l → Due P c s') → Due P c s := by
  induction w with
  | here q => rintro s C _ _ _ rfl k; exact k s .nil q ⟨rfl, rfl, rfl⟩ C
  | step a _ ih =>
    rintro s C ro r1 r2 rfl k
    obtain ⟨y, a⟩ := a
    cases a with
    | go c _ =>
      have nx := codeL_next C c
      refine .op (fun h => by rw [View.calls_next h] at nx; cases nx) fun e s' g => ?_
      have g0 := g
      obtain ⟨rfl, any, st, ip, x, rfl⟩ := g.known nx
      have C' : Solo.Code { s with st := st, ip := ip } base l := fun j v hj => ⟨(C j v hj).1, by
        rw [← (C j v hj).2]
        refine congrArg _ (Classical.byContradiction fun ne => ?_)
        cases (ro j (List.getElem?_eq_some_iff.1 hj).1).symm.trans (exec_where x ne)⟩
      exact ih (st, ip) (.go c (by rw [← r1, ← r2]; exact x)) C' ro r1 r2 rfl fun s' S q R C2 => k s' (by have := (Steps.snoc .nil g0).trans S; exact this) q R C2
/-- **From everywhere the next question for a character comes**, on every run, whatever the kernel answers, if it refuses no page.  `most`: at most so many characters are written after these inputs; then there are at most as many calls before the question as characters are still missing, and two: one for the page, and one if it sleeps -/
theorem Hosts.due (H : Hosts l rd wr B) (P : Placed l s0) (free : ∀ a : Word, a.toNat / 4096 = dat / 4096 → s0.rd a = false) {most : List Nat → Nat} (few : ∀ {T z}, B T z → (puts T).length ≤ most (gots T)) {es : List Io} {s : View} (g : Steps s0 es s) :
    Due Asking (most (read es) - (written es).length + 2) s := by
  -- in the second phase
  have main : ∀ (k : Nat) {es : List Io} {s : View}, Steps s0 es s → most (read es) - (written es).length = k → s.rd = (paged s0).rd → Due Asking (k + 1) s := fun k => by
    induction k with
    | zero | succ k ih =>
      intro es s g ek r
      obtain ⟨C, ⟨_, R, _⟩ | ⟨T, R, r1, r2, w⟩⟩ := H.inv P g
      · -- the rights are others there
        have a := congrFun (R.1.symm.trans r) (W dat)
        rw [free _ (by decide)] at a
        have b : (paged s0).rd (W dat) = true := (if_pos (show (W dat).toNat / 4096 = dat / 4096 by decide) : (if (W dat).toNat / 4096 = dat / 4096 then true else s0.rd (W dat)) = true)
        rw [b] at a; cases a
      have ro : ∀ {s' : View}, s'.wr = s.wr → ∀ j, j < l.length → s'.wr (W (base + j)) = false := fun e j h => by rw [e, R.2.1]; exact (if_neg (off_page H h)).trans (P.rom _)
      refine ways_due w C (ro rfl) rfl rfl rfl fun s1 S1 q R1 C1 => ?_
      have g1 := g.trans S1; rw [List.append_nil] at g1
      obtain ⟨_, ⟨c2, _, _, _, _, _, e6⟩, _⟩ := crt_code H.begins
      rcases q with ⟨z, b, m, N, ⟨ip, g0⟩ | ⟨ip, g0⟩⟩ | ⟨z, b, m, N, g5, ip, g0⟩
      · exact .here ⟨H.begins.call C1 ip rfl rfl, g0⟩
      · -- it sleeps first
        have c := H.begins.call C1 ip rfl rfl
        refine (Due.call (c := 0) c fun e s2 g2 _ => ?_).more (by omega)
        obtain ⟨rfl, a, _, rfl⟩ := g2.is_sleep c g0
        have w2 : Ways s1.rd s1.wr (codeL l) (fun y => y.2 = W (base + 36) ∧ y.1.g 0 = 8) ((s1.back a).st, (s1.back a).ip) := by
          rw [show (s1.back a).ip = W (base + 58) from ip2 ip]
          exact .one e6 fun _ => ⟨_, rfl, .one c2 fun _ => ⟨_, rfl, .here ⟨rfl, rfl⟩⟩⟩
        exact ways_due w2 (s := s1.back a) C1 (ro R1.2.1) rfl rfl rfl fun s3 _ q3 _ C3 => .here ⟨H.begins.call C3 q3.1 rfl rfl, q3.2⟩
      · -- it writes a character
        have c := H.begins.call C1 ip rfl rfl
        have g3 := g1.snoc (Step.out c g0)
        have e1 : read (es ++ [.out ((s1.st.g 5).toNat % 256)]) = read es := (read_app es _).trans (List.append_nil _)
        have e2 : (written (es ++ [.out ((s1.st.g 5).toNat % 256)])).length = (written es).length + 1 := by rw [written_app, List.length_append]; rfl
        -- so there was room for one more
        have lt2 : (written es).length + 1 ≤ most (read es) := by
          obtain ⟨T', t1, t2, h⟩ := H.calls P g3
          rw [e1] at t1
          rw [← e2, t2, t1]
          rcases h with rfl | ⟨z, b⟩
          · rw [t2] at e2; exact absurd e2 (Nat.succ_ne_zero _).symm
          · exact few b
        first
          | omega
          | exact .call c fun e s2 g2 _ => by
              obtain ⟨rfl, rfl⟩ := g2.is_out c g0
              exact ih g3 (by rw [e1, e2]; omega) (R1.1.trans r)
  obtain ⟨C, ⟨rfl, R, w⟩ | ⟨T, R, _⟩⟩ := H.inv P g
  · -- first it gets its page
    refine ways_due w C (fun j h => by rw [R.2.1]; exact P.rom _) rfl rfl rfl fun s1 S1 ⟨ip, g0, g5, g4⟩ R1 C1 => ?_
    dsimp only at ip g0 g5 g4
    have c := H.begins.call C1 ip rfl rfl
    refine .call c fun e s2 g2 v => ?_
    obtain ⟨rfl, rfl⟩ := g2.is_page c g0 (v c g0)
    have pg : (s1.st.g 5).toNat / 4096 = dat / 4096 := by rw [g5]; decide
    refine main _ ((g.trans S1).snoc g2) rfl ?_
    rw [pg]; unfold paged View.page View.back; rw [R1.1, R.1]
  · exact (main _ g rfl R.1).more (Nat.le_succ _)
/-- **When it goes to sleep**, too, there is no call of the compiled code that hasn't been carried out: `Hosts.asks`, for system call 10 -/
theorem Hosts.dozes (H : Hosts l rd wr B) (P : Placed l s0) {es : List Io} {s : View} (g : Steps s0 es s) (a : Dozing s) : ∃ T z, read es = gots T ∧ written es = puts T ∧ B T (z, W getA) := by
  obtain ⟨C, I⟩ := H.inv P g
  have no : ∀ {Q : St × Word → Prop}, Ways s.rd s.wr (codeL l) Q (s.st, s.ip) → Q (s.st, s.ip) := fun {Q} w => by
    generalize ez : (s.st, s.ip) = z at w
    cases w with
    | here h => exact ez ▸ h
    | step x _ =>
      subst ez
      obtain ⟨y, x⟩ := x
      cases x with
      | go c' e => have := codeL_next C c'; rw [View.calls_next a.1] at this; cases this
  rcases I with ⟨_, _, w⟩ | ⟨T, _, r1, r2, w⟩
  · have := (no w).2.1; dsimp only at this; rw [a.2] at this; exact absurd this (by decide)
  · rcases no w with ⟨z, b, _⟩ | ⟨_, _, _, _, _, _, g0⟩
    · exact ⟨T, z, r1, r2, b⟩
    · dsimp only at g0; rw [a.2] at g0; exact absurd g0 (by decide)
/-- it asks for its page as long as it hasn't got it, and never again -/
theorem Hosts.modest (H : Hosts l rd wr B) (P : Placed l s0) (free : ∀ a : Word, a.toNat / 4096 = dat / 4096 → s0.rd a = false) : Modest s0 := fun es s g c g0 => by
  obtain ⟨C, I⟩ := H.inv P g
  have no : ∀ {Q : St × Word → Prop}, Ways s.rd s.wr (codeL l) Q (s.st, s.ip) → Q (s.st, s.ip) := fun {Q} w => by
    generalize ez : (s.st, s.ip) = z at w
    cases w with
    | here h => exact ez ▸ h
    | step a _ =>
      subst ez
      obtain ⟨y, a⟩ := a
      cases a with
      | go c' e => have := codeL_next C c'; rw [View.calls_next c] at this; cases this
  rcases I with ⟨_, R, w⟩ | ⟨T, _, _, _, w⟩
  · obtain ⟨_, _, g5, _⟩ := no w
    dsimp only at g5
    exact ⟨by rw [g5]; decide, by rw [R.1, g5]; exact free _ (by decide), R.1⟩
  · exfalso
    rcases no w with ⟨_, _, _, _, ⟨_, h⟩ | ⟨_, h⟩⟩ | ⟨_, _, _, _, _, _, h⟩ <;> dsimp only at h <;> rw [g0] at h <;> exact absurd h (by decide)
end
end Hosted
end Solo

/-! ## Part 4. When the kernel rests -/
namespace MIR.Calls.Paging.Process.Trap.Entry.UserCode
open MIR X86
section
variable {u : ULay} {p : Nat} {X : PMem} {H0 : FailKAT.Heap Val} {pc : Nat} {m0 : Mach} {l : List Round} {o : List Io}
/-- **The kernel rests only because the program has asked to sleep**: after an interrupt `e` of the process `q`, which is alone, nobody has run, and the kernel's next record says that it has rested (`rest`).  Then `e` was system call 10, and nothing else has been written or read -/
theorem user_dozes {s0 s m e s1 o' s0' s' q ob ph} (H : Hist u p X H0 pc m0 l o (.code s0 s)) (F : Fine p X H0 s m) (i : UStep u.int p s (.event e) s1) (P : Along u p (Idles p (· = q)) (.code s0 s1) o' (.back s0' s')) (so : Sole p m q) (n : e.why = 0 → m.r 0 ≠ 0)
    (g : CStep u p (.back s0' s') ob (some ph)) (r : Io.rest ∈ ob) : Dozes e.why m.r ∧ o' ++ ob = [.rest] := by
  have md := i.isUser
  have nz := F.user.1 md
  have L : Lead u p (Carries p X H0 (fun w m' => ∃ o1 r1 m1 w', Talks p m.h e.why m.r o1 r1 ∧ Trap.Step p { m with r := r1 } (.trap e.why) m1 ∧ Away p q m1 m' ∧ w = o1 ++ w' ∧ (Sole p m1 q → w' = [] ∧ Sole p m' q)) []) (.code s0 s1) := event_carries H F i fun o1 r' m1 T st =>
    ⟨o1, r', m1, [], T, st, .nil, by simp, fun h => ⟨rfl, h⟩⟩
  have key := (P.track (fun s2 m2 d s3 w F2 us n ⟨o1, r1, m1, w', T, st1, A, e, so⟩ => by
    -- while a program runs, there is another one
    have no : ¬ Sole p m1 q := fun S => by
      obtain ⟨x, r⟩ := some_runs F2.reached (F2.user.1 us.isUser)
      exact n q rfl (F2.whose us.isUser ((so S).2 x r.1 ▸ r))
    have k := keeps_idle (m1 := m1) (Q := (· = q)) s2 m2 d s3 w F2 us n (fun q' e => e ▸ A)
    exact ⟨fun m' b st h => ⟨o1, r1, m1, w', T, st1, k.1 m' b st h q rfl, e, fun S => absurd S no⟩, fun e' ed o2 r' m' T' st => ⟨o1, r1, m1, w' ++ o2, T, st1, k.2 e' ed o2 r' m' T' st q rfl, by rw [e, List.append_assoc], fun S => absurd S no⟩⟩) (H.go (.user i)) L).2
  cases key with
  | here Q =>
    obtain ⟨_, s2, m2, F2, u2, eh, hw, t⟩ := Q
    have fin : ∀ {r' w h' l'} {a : Nat}, Hears p s' ob r' → Runs prog (again p s' r') w (.done h' l') → l' 0 = .int a → Dozes e.why m.r ∧ o' ++ ob = [.rest] := fun {r' w h' l' a} Tk R e' => by
      obtain ⟨r2, T', m', st, _⟩ := trap_ready F2 u2 eh (by omega : s'.g 0 < 2 ^ 64) Tk R e'
      obtain ⟨o1, r1, m1, w', T, st1, _, ew, so1⟩ := t _ r2 m' T' st
      have S1 : Sole p m1 q := Sole.step (s := { m with r := r1 }) so (T.reached nz F.reached) st1 fun x => by
        show r1 0 ≠ 0
        rw [T.reg (by decide)]; exact n (by injection x)
      rw [(so1 S1).1, List.append_nil] at ew
      have : Io.rest ∈ o1 := by rw [← ew]; exact List.mem_append.2 (.inr r)
      cases T with
      | rest D => exact ⟨D, ew⟩
      | quiet => cases this
      | out => cases this with | tail _ h => cases h
      | inp => cases this with | tail _ h => cases h
    generalize eq : some ph = oph at g
    cases g with
    | next _ Tk R e' => exact fin Tk R e'
    | stop _ Tk R e' => exact fin (a := 0) Tk R e'
    | _ => cases eq
end
end MIR.Calls.Paging.Process.Trap.Entry.UserCode
#print axioms MIR.Calls.Paging.Process.Trap.Entry.UserCode.user_dozes
#print axioms Solo.Due.soon
#print axioms Solo.Parrot.soon
#print axioms Solo.Parrot.asked
#print axioms Solo.Hosted.Hosts.due
