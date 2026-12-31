-- SPDX-License-Identifier: Apache-2.0
/-
  What the kernel can be got to do for a program, if one chooses what is typed.

  `Solo.lean` says what a program finds after each step, whatever the kernel answers.  Nothing there says which answers do come.  Here is the other side, for a program that is alone: a list `t` of characters is given, and the program gets them one after the other, in this order, when it asks.

    Part 1  `Gets`: from a view the program can get to one with `Q`, when these characters are typed.  It chooses nothing: only what is typed is chosen, and what the processor leaves in flags about which nothing is said; when the program sleeps, either answer may come
    Part 2  programs in the form of `Hosted.lean`: from every state that it gets to there is such a way to the next question for a character, whatever is typed then (`Hosts.gets`); and the same for the 34 bytes of `Parrot.lean` (`Parrot.gets`)
    Part 3  `getc` on bytes, with a port that has a given character and does nothing on its own: this character is the answer (`pick_act`)
    Part 4  a process that is alone gets the page that it asks for, as long as it has no more than 76 frames with it (`alone_gets`); at the beginning it has at most 65 (`boot_frames`)
    Part 5  a step of the kernel in the model whose code is a list is one of the whole machine, the very same (`step_exact`)

  asm/Chosen.lean connects this with the kernel in the finished file.
-/
import Paths
import Hosted
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option autoImplicit false
set_option linter.deprecated false

/-! ## Part 1. The machine of one program, when it is known what is typed -/
namespace Solo
open Machine (Word Reg Flags St Op Env exec may)
open MIR.Calls.Paging.Process.Trap (Io)
open OneCpu (W)
/-- **The program can get from the view `s`, after the events `es`, to a view with `Q`, when `t` is typed**: it makes its instructions and calls, and whenever it asks for a character, it gets the next one of `t`; at the end it has got all of them.
    When it sleeps, it isn't known which of the two answers it gets, so there has to be a way for both.  When it asks for a page, it gets it.  `g`: how many pages it asks for at most, `m`: how many calls it makes at most -/
inductive Gets (Q : List Io → View → Prop) : Nat → Nat → List Nat → List Io → View → Prop
  | here {g m es s} : Q es s → Gets Q g m [] es s
  | op {g m t es s any o n st ip} : s.next = some (o, n) → exec ⟨s.rd, s.wr, any⟩ n o s.st = some (st, ip) → Gets Q g m t es { s with st := st, ip := ip } → Gets Q g m t es s
  | out {g m t es s} : s.calls → s.st.g 0 = 7 → Gets Q g m t (es ++ [.out ((s.st.g 5).toNat % 256)]) (s.back 0) → Gets Q g (m + 1) t es s
  | inp {g m c t es s} : s.calls → s.st.g 0 = 8 → c < 256 → Gets Q g m t (es ++ [.inp c]) { s.back 0 with st := (s.back 0).st.put 5 (W c) } → Gets Q g (m + 1) (c :: t) es s
  | sleep {g m t es s} : s.calls → s.st.g 0 = 10 → (∀ a : Word, a.toNat ≤ 1 → Gets Q g m t es (s.back a)) → Gets Q g (m + 1) t es s
  | page {g m t es s} : s.calls → s.st.g 0 = 1 → (s.st.g 5).toNat < 2 ^ 47 → (∀ a : Word, a.toNat / 4096 = (s.st.g 5).toNat / 4096 → s.rd a = false) → Gets Q g m t es ((s.back 0).page ((s.st.g 5).toNat / 4096) (s.st.g 4 != 0)) → Gets Q (g + 1) (m + 1) t es s
section
variable {Q Q' : List Io → View → Prop} {g g' m m' : Nat} {t : List Nat} {es : List Io} {s : View}
theorem Gets.more (h : Gets Q g m t es s) : ∀ {g' m'}, g ≤ g' → m ≤ m' → Gets Q g' m' t es s := by
  induction h with
  | here q => exact fun _ _ => .here q
  | op a b _ ih => exact fun x y => .op a b (ih x y)
  | out a b _ ih => intro g' m' x y; obtain ⟨m', rfl⟩ : ∃ k, m' = k + 1 := ⟨m' - 1, by omega⟩; exact .out a b (ih x (by omega))
  | inp a b c _ ih => intro g' m' x y; obtain ⟨m', rfl⟩ : ∃ k, m' = k + 1 := ⟨m' - 1, by omega⟩; exact .inp a b c (ih x (by omega))
  | sleep a b _ ih => intro g' m' x y; obtain ⟨m', rfl⟩ : ∃ k, m' = k + 1 := ⟨m' - 1, by omega⟩; exact .sleep a b fun v l => ih v l x (by omega)
  | page a b c d _ ih => intro g' m' x y; obtain ⟨m', rfl⟩ : ∃ k, m' = k + 1 := ⟨m' - 1, by omega⟩; obtain ⟨g', rfl⟩ : ∃ k, g' = k + 1 := ⟨g' - 1, by omega⟩; exact .page a b c d (ih (by omega) (by omega))
/-- **That is a run of `Solo.lean`**, on which exactly `t` has been read: so `Gets` promises nothing that this machine can't do -/
theorem Gets.steps (h : Gets Q g m t es s) : ∃ es' s', Steps s es' s' ∧ Q (es ++ es') s' ∧ Parrot.read es' = t := by
  have on : ∀ {s s1 : View} {e : List Io} {es : List Io} {t : List Nat}, Step s e s1 → (∃ es' s', Steps s1 es' s' ∧ Q (es ++ e ++ es') s' ∧ Parrot.read es' = t) → ∃ es' s', Steps s es' s' ∧ Q (es ++ es') s' ∧ Parrot.read es' = Parrot.read e ++ t := fun {s s1 e es t} g ⟨es', s', a, b, c⟩ =>
    ⟨e ++ es', s', (Steps.snoc .nil g).trans a, by rw [← List.append_assoc]; exact b, by rw [Parrot.read_app, c]⟩
  induction h with
  | here q => exact ⟨[], _, .nil, by rw [List.append_nil]; exact q, rfl⟩
  | op a b _ ih => exact on (.op a b) (by rw [List.append_nil]; exact ih)
  | out a b _ ih => exact on (.out a b) ih
  | @inp g m c t es s a b l _ ih =>
    have := on (.inp (W c) a b) (by rw [OneCpu.W_nat (by omega)]; exact ih)
    rw [OneCpu.W_nat (by omega), show Parrot.read [.inp c] = [c] from List.filterMap_cons_some (if_pos l)] at this; exact this
  | sleep a b _ ih => exact on (.sleep (a := 0) a b (by decide)) (by rw [List.append_nil]; exact ih 0 (by decide))
  | page a b c d _ ih => exact on (.page a b c d) (by rw [List.append_nil]; exact ih)
/-- **A step never takes rights to read away**; and either they stay, and then an answer to service 1 isn't 0, or there is an address that couldn't be read before -/
theorem Step.rights {s' : View} {e : List Io} (h : Step s e s') : (∀ a, s.rd a = true → s'.rd a = true) ∧ (s'.rd = s.rd ∧ (s.calls → s.st.g 0 = 1 → s'.st.g 0 ≠ 0) ∨ ∃ a, s.rd a = false ∧ s'.rd a = true) := by
  cases h with
  | op n => exact ⟨fun _ => id, .inl ⟨rfl, fun c => by rw [View.calls_next c] at n; cases n⟩⟩
  | out _ r => exact ⟨fun _ => id, .inl ⟨rfl, fun _ e => by rw [r] at e; cases e⟩⟩
  | inp _ _ r => exact ⟨fun _ => id, .inl ⟨rfl, fun _ e => by rw [r] at e; cases e⟩⟩
  | sleep _ r => exact ⟨fun _ => id, .inl ⟨rfl, fun _ e => by rw [r] at e; cases e⟩⟩
  | @full a _ _ na => exact ⟨fun _ => id, .inl ⟨rfl, fun _ _ e => na ((BitVec.setWidth_eq a).symm.trans e)⟩⟩
  | page _ _ _ fr => exact ⟨fun a h => by show (if _ then true else s.rd a) = true; split <;> first | rfl | exact h, .inr ⟨s.st.g 5, fr _ rfl, if_pos rfl⟩⟩
/-! What a step is, when the program calls the kernel and the answer is known -/
theorem Step.is_out {s' : View} {e : List Io} (h : Step s e s') (c : s.calls) (g0 : s.st.g 0 = 7) : e = [.out ((s.st.g 5).toNat % 256)] ∧ s' = s.back 0 := by
  cases h with
  | op n => rw [View.calls_next c] at n; cases n
  | out => exact ⟨rfl, rfl⟩
  | inp _ _ r => rw [g0] at r; cases r
  | sleep _ r => rw [g0] at r; cases r
  | page _ r => rw [g0] at r; cases r
  | full _ r => rw [g0] at r; cases r
theorem Step.is_inp {s' : View} {n : Nat} (h : Step s [.inp n] s') : s' = { s.back 0 with st := (s.back 0).st.put 5 (W n) } := by
  cases h with
  | inp x => rw [OneCpu.W_to]
theorem Step.asks {s' : View} {e : List Io} (h : Step s e s') (c : s.calls) (g0 : s.st.g 0 = 8) : ∃ x : Word, e = [.inp x.toNat] := by
  cases h with
  | op n => rw [View.calls_next c] at n; cases n
  | inp x => exact ⟨x, rfl⟩
  | out _ r => rw [g0] at r; cases r
  | sleep _ r => rw [g0] at r; cases r
  | page _ r => rw [g0] at r; cases r
  | full _ r => rw [g0] at r; cases r
theorem Step.is_sleep {s' : View} {e : List Io} (h : Step s e s') (c : s.calls) (g0 : s.st.g 0 = 10) : e = [] ∧ ∃ a : Word, a.toNat ≤ 1 ∧ s' = s.back a := by
  cases h with
  | op n => rw [View.calls_next c] at n; cases n
  | sleep _ _ l => exact ⟨rfl, _, l, rfl⟩
  | inp _ _ r => rw [g0] at r; cases r
  | out _ r => rw [g0] at r; cases r
  | page _ r => rw [g0] at r; cases r
  | full _ r => rw [g0] at r; cases r
theorem Step.is_page {s' : View} {e : List Io} (h : Step s e s') (c : s.calls) (g0 : s.st.g 0 = 1) (ok : s'.st.g 0 = 0) : e = [] ∧ s' = (s.back 0).page ((s.st.g 5).toNat / 4096) (s.st.g 4 != 0) := by
  cases h with
  | op n => rw [View.calls_next c] at n; cases n
  | page => exact ⟨rfl, rfl⟩
  | @full a _ _ na => exact absurd ((BitVec.setWidth_eq a).symm.trans ok) na
  | inp _ _ r => rw [g0] at r; cases r
  | out _ r => rw [g0] at r; cases r
  | sleep _ r => rw [g0] at r; cases r
end

/-! ## Part 2. Programs behind `crt` -/
namespace Hosted
open Solo.Parrot (base read written read_app written_app)
/-- on its way to `Q`, it can get there; `to_there`, and what it can get to from there it can get to from here -/
theorem there {l : List Nat} {Q : St × Word → Prop} {rd' wr' : Word → Bool} {z : St × Word} (w : Ways rd' wr' (codeL l) Q z) : ∀ {s : View}, Solo.Code s base l → (∀ j, j < l.length → s.wr (W (base + j)) = false) → s.rd = rd' → s.wr = wr' → (s.st, s.ip) = z →
    ∃ s', Steps s [] s' ∧ Q (s'.st, s'.ip) ∧ (s'.rd = s.rd ∧ s'.wr = s.wr ∧ s'.ex = s.ex) ∧ Solo.Code s' base l ∧ ∀ {R g m t es}, Gets R g m t es s' → Gets R g m t es s := by
  induction w with
  | here q => rintro s C _ _ _ rfl; exact ⟨s, .nil, q, ⟨rfl, rfl, rfl⟩, C, id⟩
  | step a k ih =>
    rintro s C ro r1 r2 rfl
    obtain ⟨y, a⟩ := a
    cases a with
    | @go _ _ o n any y c x =>
      obtain ⟨st, ip⟩ := y
      have x' : exec ⟨s.rd, s.wr, any⟩ n o s.st = some (st, ip) := by rw [r1, r2]; exact x
      have g : Step s [] { s with st := st, ip := ip } := .op (codeL_next C c) x'
      have C' : Solo.Code { s with st := st, ip := ip } base l := fun j v hj => ⟨(C j v hj).1, by
        rw [← (C j v hj).2]
        refine congrArg _ (Classical.byContradiction fun ne => ?_)
        cases (ro j (List.getElem?_eq_some_iff.1 hj).1).symm.trans (exec_where x' ne)⟩
      obtain ⟨s', S, q, R, C2, i⟩ := ih _ (.go c x) C' ro r1 r2 rfl
      exact ⟨s', (Steps.snoc .nil g).trans S, q, R, C2, fun h => .op (codeL_next C c) x' (i h)⟩
section
variable {l : List Nat} {rd wr : Word → Bool} {B : List Ask → St × Word → Prop} {s0 : View}
/-- **From every state that the program gets to, and whatever is typed then, it can get to the question for a character at which exactly this has been read**, in a number of calls that is known: two for each character that is still to come, one for each that is written, and one; and one more for its page, if it hasn't got it yet.
    `es0`: what has been written and read before, `x`: what is typed from now on.  `most`: at most so many characters are written after these inputs; `M`: never more than that -/
theorem Hosts.gets (H : Hosts l rd wr B) (P : Placed l s0) (free : ∀ a : Word, a.toNat / 4096 = dat / 4096 → s0.rd a = false) {most : List Nat → Nat} (few : ∀ {T z}, B T z → (puts T).length ≤ most (gots T)) {es0 : List Io} {s : View} (g0 : Steps s0 es0 s) {M : Nat} {x : List Nat} (lt : ∀ c ∈ x, c < 256)
    (le : ∀ u, u <+: read es0 ++ x → most u ≤ M) {Q : List Io → View → Prop} (q : ∀ es s, Steps s0 es s → read es = read es0 ++ x → s.calls → s.st.g 0 = 8 → Q es s) :
    Gets Q 0 (2 * x.length + M + 1) x es0 s ∨ s.rd = s0.rd ∧ Gets Q 1 (2 * x.length + M + 2) x es0 s := by
  generalize eX : read es0 ++ x = X at le q
  have small : ∀ {es : List Io} {s : View}, Steps s0 es s → ∀ {t}, read es ++ t = X → (written es).length ≤ M := fun {es s} g {t} e => by
    obtain ⟨T, t1, t2, h⟩ := H.calls P g
    rcases h with rfl | ⟨z, b⟩
    · rw [t2]; exact Nat.zero_le _
    · rw [t2]; exact Nat.le_trans (few b) (le _ (by rw [← t1, ← e]; exact List.prefix_append _ _))
  -- in the second phase, from everywhere to the next question for a character
  have loop : ∀ (t : List Nat), (∀ {es : List Io} {s : View}, Steps s0 es s → s.rd = (paged s0).rd → read es ++ t = X → s.calls → s.st.g 0 = 8 → Gets Q 0 (2 * t.length + (M - (written es).length)) t es s) →
      ∀ (k : Nat) {es : List Io} {s : View}, M - (written es).length < k → Steps s0 es s → s.rd = (paged s0).rd → read es ++ t = X → Gets Q 0 (2 * t.length + 1 + (M - (written es).length)) t es s := fun t ask k => by
    induction k with
    | zero => exact fun h => absurd h (Nat.not_lt_zero _)
    | succ k ih =>
      intro es s lt' g r e
      obtain ⟨C, ⟨_, R, _⟩ | ⟨T, R, r1, r2, w⟩⟩ := H.inv P g
      · -- the rights are others there
        have a := congrFun (R.1.symm.trans r) (W dat)
        rw [free _ (by decide)] at a
        have b : (paged s0).rd (W dat) = true := (if_pos (show (W dat).toNat / 4096 = dat / 4096 by decide) : (if (W dat).toNat / 4096 = dat / 4096 then true else s0.rd (W dat)) = true)
        rw [b] at a; cases a
      have ro : ∀ {s' : View}, s'.wr = s.wr → ∀ j, j < l.length → s'.wr (W (base + j)) = false := fun e j h => by rw [e, R.2.1]; exact (if_neg (off_page H h)).trans (P.rom _)
      obtain ⟨s1, S1, q1, R1, C1, i1⟩ := there w C (ro rfl) rfl rfl rfl
      refine i1 ?_
      have g1 := g.trans S1; rw [List.append_nil] at g1
      obtain ⟨_, ⟨c2, _, _, _, _, _, e6⟩, _⟩ := crt_code H.begins
      rcases q1 with ⟨z, b, m, N, ⟨ip, g0⟩ | ⟨ip, g0⟩⟩ | ⟨z, b, m, N, g5, ip, g0⟩
      · exact (ask g1 (R1.1.trans r) e (H.begins.call C1 ip rfl rfl) g0).more (Nat.le_refl _) (by omega)
      · -- it sleeps first
        refine (Gets.sleep (m := 2 * t.length + (M - (written es).length)) (H.begins.call C1 ip rfl rfl) g0 fun a la => ?_).more (Nat.le_refl _) (by omega)
        have g2 : Step s1 [] (s1.back a) := .sleep (H.begins.call C1 ip rfl rfl) g0 la
        have w2 : Ways s1.rd s1.wr (codeL l) (fun y => y.2 = W (base + 36) ∧ y.1.g 0 = 8) ((s1.back a).st, (s1.back a).ip) := by
          rw [show (s1.back a).ip = W (base + 58) from ip2 ip]
          exact .one e6 fun _ => ⟨_, rfl, .one c2 fun _ => ⟨_, rfl, .here ⟨rfl, rfl⟩⟩⟩
        obtain ⟨s3, S3, q3, R3, C3, i3⟩ := there w2 (s := s1.back a) C1 (ro R1.2.1) rfl rfl rfl
        have g3 := (g1.snoc g2).trans S3; rw [List.append_nil, List.append_nil] at g3
        exact i3 (ask g3 (R3.1.trans (R1.1.trans r)) e (H.begins.call C3 q3.1 rfl rfl) q3.2)
      · -- it writes a character
        have c := H.begins.call C1 ip rfl rfl
        have g3 := g1.snoc (.out c g0)
        have e1 : read (es ++ [.out ((s1.st.g 5).toNat % 256)]) = read es := (read_app es _).trans (List.append_nil _)
        have e2 : (written (es ++ [.out ((s1.st.g 5).toNat % 256)])).length = (written es).length + 1 := by rw [written_app, List.length_append]; rfl
        have e' : read (es ++ [.out ((s1.st.g 5).toNat % 256)]) ++ t = X := e1.symm ▸ e
        -- so there was room for one more
        have lt2 := small g3 e'
        have := ih (by omega) g3 (R1.1.trans r) e'
        exact (Gets.out c g0 this).more (Nat.le_refl _) (by omega)
  have main : ∀ (t : List Nat), (∀ c ∈ t, c < 256) → ∀ {es : List Io} {s : View}, Steps s0 es s → s.rd = (paged s0).rd → read es ++ t = X → Gets Q 0 (2 * t.length + 1 + (M - (written es).length)) t es s := fun t => by
    induction t with
    | nil => exact fun _ {es s} => loop [] (fun {es s} g r e c g8 => .here (q es s g (by rwa [List.append_nil] at e) c g8)) _ (Nat.lt_succ_self _)
    | cons c0 t iht =>
      refine fun lt {es s} => loop (c0 :: t) (fun {es s} g r e c g8 => ?_) _ (Nat.lt_succ_self _)
      have l0 := lt c0 List.mem_cons_self
      have g2 := Step.inp (W c0) c g8
      rw [OneCpu.W_nat (by omega)] at g2
      have e1 : read (es ++ [.inp c0]) = read es ++ [c0] := by rw [read_app]; exact congrArg _ (List.filterMap_cons_some (if_pos l0))
      have e2 : written (es ++ [.inp c0]) = written es := by rw [written_app]; exact List.append_nil _
      have := iht (fun c m => lt c (List.mem_cons_of_mem _ m)) (g.snoc g2) r (by rw [e1, List.append_assoc]; exact e)
      rw [e2] at this
      exact (Gets.inp c g8 l0 this).more (Nat.le_refl _) (by rw [List.length_cons]; omega)
  obtain ⟨C, ⟨rfl, R, w⟩ | ⟨T, R, _⟩⟩ := H.inv P g0
  · -- first it gets its page
    refine .inr ⟨R.1, ?_⟩
    obtain ⟨s1, S1, ⟨ip, g1, g5, g4⟩, R1, C1, i1⟩ := there w C (fun j h => by rw [R.2.1]; exact P.rom _) rfl rfl rfl
    dsimp only at ip g1 g5 g4
    have pg : (s1.st.g 5).toNat / 4096 = dat / 4096 := by rw [g5]; decide
    have fr : ∀ a : Word, a.toNat / 4096 = (s1.st.g 5).toNat / 4096 → s1.rd a = false := fun a h => by rw [R1.1, R.1]; exact free a (h.trans pg)
    have c := H.begins.call C1 ip rfl rfl
    have g2 := (g0.trans S1).snoc (.page c g1 (by rw [g5]; decide) fr)
    refine i1 ((Gets.page c g1 (by rw [g5]; decide) fr (main x lt g2 (by rw [pg]; unfold paged View.page View.back; rw [R1.1, R.1]) eX)).more (Nat.le_refl _) ?_)
    show 2 * x.length + 1 + (M - 0) + 1 ≤ _
    omega
  · exact .inl ((main x lt g0 R.1 eX).more (Nat.le_refl _) (by omega))
end
end Hosted
end Solo
namespace Solo.Parrot
open Machine (Flags)
open MIR.Calls.Paging.Process.Trap (Io)
open OneCpu (W)
section
variable {Q : List Io → View → Prop} {es : List Io} {s : View} {m : Nat} {t : List Nat}
/-- what the processor leaves in flags about which nothing is said: nothing here depends on it -/
abbrev any0 : Flags := ⟨false, false, false, false⟩
/-- from the first instruction to the question for a character -/
theorem to5 (C : Code s base bytes) (ip : s.ip = W (base + 0)) (h : ∀ {v : View}, Code v base bytes → v.ip = W (base + 5) → v.st.g 0 = 8 → Gets Q 0 m t es v) : Gets Q 0 m t es s :=
  .op (any := any0) ((ins C).1 ip) rfl (h (fun j x e => C j x e) rfl rfl)
theorem from23 (C : Code s base bytes) (ip : s.ip = W (base + 23)) (h : ∀ {v : View}, Code v base bytes → v.ip = W (base + 5) → v.st.g 0 = 8 → Gets Q 0 m t es v) : Gets Q 0 m t es s :=
  .op (any := any0) ((ins C).2.2.2.2.1 ip) rfl (to5 (fun j x e => C j x e) rfl h)
theorem from32 (C : Code s base bytes) (ip : s.ip = W (base + 32)) (h : ∀ {v : View}, Code v base bytes → v.ip = W (base + 5) → v.st.g 0 = 8 → Gets Q 0 m t es v) : Gets Q 0 m t es s :=
  .op (any := any0) ((ins C).2.2.2.2.2.2 ip) rfl (to5 (fun j x e => C j x e) rfl h)
theorem from30 (C : Code s base bytes) (ip : s.ip = W (base + 30)) (g0 : s.st.g 0 = 10) (h : ∀ {v : View}, Code v base bytes → v.ip = W (base + 5) → v.st.g 0 = 8 → Gets Q 0 m t es v) : Gets Q 0 (m + 1) t es s :=
  .sleep (C.calls ip rfl rfl) g0 fun a _ => from32 (fun j x e => C j x e) (by show s.ip + 2 = _; rw [ip]; exact OneCpu.W_add _ 2) h
theorem from25 (C : Code s base bytes) (ip : s.ip = W (base + 25)) (h : ∀ {v : View}, Code v base bytes → v.ip = W (base + 5) → v.st.g 0 = 8 → Gets Q 0 m t es v) : Gets Q 0 (m + 1) t es s :=
  .op (any := any0) ((ins C).2.2.2.2.2.1 ip) rfl (from30 (fun j x e => C j x e) rfl rfl h)
theorem from21 (C : Code s base bytes) (ip : s.ip = W (base + 21)) (g0 : s.st.g 0 = 7) (h : ∀ {v : View}, Code v base bytes → v.ip = W (base + 5) → v.st.g 0 = 8 → Gets Q 0 m t (es ++ [.out ((s.st.g 5).toNat % 256)]) v) : Gets Q 0 (m + 1) t es s :=
  .out (C.calls ip rfl rfl) g0 (from23 (fun j x e => C j x e) (by show s.ip + 2 = _; rw [ip]; exact OneCpu.W_add _ 2) h)
theorem from16 (C : Code s base bytes) (ip : s.ip = W (base + 16)) (h : ∀ {v : View}, Code v base bytes → v.ip = W (base + 5) → v.st.g 0 = 8 → Gets Q 0 m t (es ++ [.out ((s.st.g 5).toNat % 256)]) v) : Gets Q 0 (m + 1) t es s :=
  .op (any := any0) ((ins C).2.2.2.1 ip) rfl (from21 (fun j x e => C j x e) rfl rfl h)
/-- the two ways after an answer: it is a character, or it isn't -/
theorem from14 (C : Code s base bytes) (ip : s.ip = W (base + 14)) (f : Machine.Cond.a.holds s.st.fl = true ↔ 256 ≤ (s.st.g 5).toNat)
    (h : ∀ {v : View}, Code v base bytes → v.ip = W (base + 5) → v.st.g 0 = 8 → Gets Q 0 m t (es ++ if (s.st.g 5).toNat < 256 then [.out (s.st.g 5).toNat] else []) v) : Gets Q 0 (m + 1) t es s := by
  by_cases c : (s.st.g 5).toNat < 256
  · rw [if_pos c] at h
    refine .op (any := any0) (st := s.st) (ip := W (base + 16)) ((ins C).2.2.1 ip) (congrArg some (Prod.ext rfl (if_neg fun e => by have := f.1 e; omega))) (from16 (fun j x e => C j x e) rfl ?_)
    show ∀ {v : View}, Code v base bytes → v.ip = W (base + 5) → v.st.g 0 = 8 → Gets Q 0 m t (es ++ [.out ((s.st.g 5).toNat % 256)]) v
    rw [Nat.mod_eq_of_lt c]; exact h
  · rw [if_neg c, List.append_nil] at h
    exact .op (any := any0) (st := s.st) (ip := W (base + 25)) ((ins C).2.2.1 ip) (congrArg some (Prod.ext rfl (if_pos (f.2 (by omega))))) (from25 (fun j x e => C j x e) rfl h)
theorem from7 (C : Code s base bytes) (ip : s.ip = W (base + 7)) (h : ∀ {v : View}, Code v base bytes → v.ip = W (base + 5) → v.st.g 0 = 8 → Gets Q 0 m t (es ++ if (s.st.g 5).toNat < 256 then [.out (s.st.g 5).toNat] else []) v) : Gets Q 0 (m + 1) t es s :=
  .op (any := any0) ((ins C).2.1 ip) rfl (from14 (fun j x e => C j x e) rfl (by simpa [Machine.St.get] using flag (s.st.g 5)) h)
end
/-- what counts as a character that was read is below 256 -/
theorem read_lt {es : List Io} : ∀ c ∈ read es, c < 256 := fun c m => by
  obtain ⟨x, _, h⟩ := List.mem_filterMap.1 m
  cases x with
  | inp x => dsimp only at h; split at h <;> cases h; assumption
  | _ => cases h
/-- **From every state that the 34 bytes of `Parrot.lean` get to, they can write back whatever is typed then**, and whatever is still on its way: the program asks for a character, and has written all that it has read, before and since -/
theorem gets {Q : List Io → View → Prop} {es : List Io} {s : View} (I : Inv es s) {x : List Nat} (lt : ∀ c ∈ x, c < 256) (q : ∀ es' s', read es' = read es ++ x → written es' = read es ++ x → Q es' s') : Gets Q 0 (2 * x.length + 1) x es s := by
  have key : ∀ (t : List Nat), (∀ c ∈ t, c < 256) → ∀ {es1 : List Io} {v : View}, read es1 ++ t = read es ++ x → written es1 = read es1 → Code v base bytes → v.ip = W (base + 5) → v.st.g 0 = 8 → Gets Q 0 (2 * t.length) t es1 v := fun t => by
    induction t with
    | nil => exact fun _ {es1 v} e w _ _ _ => .here (q _ _ (by rwa [List.append_nil] at e) (by rw [w]; rwa [List.append_nil] at e))
    | cons c t ih =>
      intro lt es1 v e w C ip g0
      have l := lt c List.mem_cons_self
      have cn : (W c).toNat = c := OneCpu.W_nat (by omega)
      refine (Gets.inp (m := 2 * t.length + 1) (C.calls ip rfl rfl) g0 l (from7 (fun j x e => C j x e) (by show v.ip + 2 = _; rw [ip]; exact OneCpu.W_add _ 2) fun {v'} C' ip' g' => ?_)).more (Nat.le_refl _) (Nat.le_refl _)
      have r5 : (((v.back 0).st.put 5 (W c)).g 5).toNat = c := by simp [Machine.St.put, cn]
      show Gets Q 0 _ t (es1 ++ [.inp c] ++ if (((v.back 0).st.put 5 (W c)).g 5).toNat < 256 then [.out (((v.back 0).st.put 5 (W c)).g 5).toNat] else []) v'
      rw [r5, if_pos l]
      have a : read (es1 ++ [.inp c] ++ [.out c]) = read es1 ++ [c] := by rw [read_app, read_app, show read [.inp c] = [c] from List.filterMap_cons_some (if_pos l)]; exact List.append_nil _
      have b : written (es1 ++ [.inp c] ++ [.out c]) = written es1 ++ [c] := by rw [written_app, written_app]; exact congrArg (· ++ [c]) (List.append_nil _)
      exact ih (fun c m => lt c (List.mem_cons_of_mem _ m)) (by rw [a, List.append_assoc]; exact e) (by rw [a, b, w]) C' ip' g'
  have out : ∀ c : Nat, read (es ++ if c < 256 then [Io.out c] else []) = read es ∧ (read es = written es ++ (if c < 256 then [c] else []) → written (es ++ if c < 256 then [Io.out c] else []) = read es) := fun c => by
    by_cases h : c < 256
    · rw [if_pos h, if_pos h, read_app, written_app]; exact ⟨List.append_nil _, fun e => e.symm⟩
    · rw [if_neg h, if_neg h, List.append_nil, List.append_nil]; exact ⟨rfl, fun e => e.symm⟩
  obtain ⟨C, k, ip, h⟩ := I
  rcases h with ⟨k, r⟩ | ⟨rfl, r⟩ | ⟨rfl, r, f⟩ | ⟨k, l, r⟩
  · have go := @key x lt es
    rcases k with rfl | ⟨rfl, a⟩ | rfl | rfl | ⟨rfl, a⟩ | rfl
    · exact (to5 C ip fun C ip g => go rfl r.symm C ip g).more (Nat.le_refl _) (Nat.le_succ _)
    · exact (go rfl r.symm C ip a).more (Nat.le_refl _) (Nat.le_succ _)
    · exact (from23 C ip fun C ip g => go rfl r.symm C ip g).more (Nat.le_refl _) (Nat.le_succ _)
    · exact from25 C ip fun C ip g => go rfl r.symm C ip g
    · exact from30 C ip a fun C ip g => go rfl r.symm C ip g
    · exact (from32 C ip fun C ip g => go rfl r.symm C ip g).more (Nat.le_refl _) (Nat.le_succ _)
  · obtain ⟨a, b⟩ := out (s.st.g 5).toNat
    exact from7 C ip fun C ip g => key x lt (by rw [a]) (by rw [a]; exact b r) C ip g
  · obtain ⟨a, b⟩ := out (s.st.g 5).toNat
    exact from14 C ip f fun C ip g => key x lt (by rw [a]) (by rw [a]; exact b r) C ip g
  · have a : read (es ++ [.out ((s.st.g 5).toNat % 256)]) = read es := (read_app _ _).trans (List.append_nil _)
    have b : written (es ++ [.out ((s.st.g 5).toNat % 256)]) = read es := by rw [written_app, r, Nat.mod_eq_of_lt l]; rfl
    rcases k with rfl | ⟨rfl, g0⟩
    · exact from16 C ip fun C ip g => key x lt (by rw [a]) (by rw [a, b]) C ip g
    · exact from21 C ip g0 fun C ip g => key x lt (by rw [a]) (by rw [a, b]) C ip g
end Solo.Parrot

/-! ## Part 3. `getc` with a character that is there -/
namespace MIR.Calls.Paging.Process.Trap.Entry.Port
open X86 MIR MIR.Calls
open UserCode (ULay)
/-- at an instruction of `getc`: the character `c` is there and hasn't been fetched, or it is the answer -/
def Picks (c : Fin 256) (s : Cpu) (d : Uart) : Nat → Prop
  | 8 | 9 => d.got = some c
  | 10 => d.got = some c ∧ (s.g 0).testBit 0 = true
  | 11 | 12 => d.got = some c ∧ s.zf = false
  | 13 | 14 | 15 => d.got = some c
  | 16 => s.g 0 = c
  | _ => False
section
variable {y : PLay} {u : ULay} {p : Nat} {s0 s : Cpu} {w : List Io} {d : Uart} {c : Fin 256}
theorem pick_step {pc} (V : Sees p s.X s.h s.cr3) (o : Roomy u (s0.g 7)) (B : Busy s0 w .get s d) (m : s.mode = .kern pc) (H : Picks c s d pc) :
    (∀ s2 d2, PStep y u p s d (some (.code s2, d2)) → s2.mode = .kern (pc + 1) ∧ Picks c s2 d2 (pc + 1)) ∧ ∀ s2 d2, PStep y u p s d (some (.back s2, d2)) → s2.g 0 = c := by
  have nf := (io_step (y := y) V o B).1
  have fet : ∀ b, b < 16 → s.at p (y.loc pc + b) .exec = true := Classical.byContradiction fun h => nf (.blind m h)
  have pl : ∀ {i s1}, pcode[pc]? = some i → plain pc s i = some s1 → (match i with | .inb | .outb | .ret | .wait | .unwind => False | _ => True) → s1.mode = .kern (pc + 1) → Picks c s1 d (pc + 1) →
      (∀ s2 d2, PStep y u p s d (some (.code s2, d2)) → s2.mode = .kern (pc + 1) ∧ Picks c s2 d2 (pc + 1)) ∧ ∀ s2 d2, PStep y u p s d (some (.back s2, d2)) → s2.g 0 = c := fun {i s1} k e t e2 S2 => by
    have key : ∀ x, PStep y u p s d x → x = some (.code s1, d) := fun x g => by
      have := g.inv m k fet
      cases i <;> first | exact this.trans (by rw [e]; rfl) | cases t
    exact ⟨fun s2 d2 g => by (cases key _ g); exact ⟨e2, S2⟩, fun s2 d2 g => by cases key _ g⟩
  obtain ⟨_, _, _, _, _, _, a7, pc', m', P⟩ := B
  rw [m] at m'; cases m'
  generalize ek : Call.get = k at P
  unfold Pos at P
  split at P <;> first | exact P.elim | (cases ek; done) | skip
  · exact pl rfl rfl trivial rfl (show d.got = some c from H)
  · have H : d.got = some c := H
    have key : ∀ x, PStep y u p s d x → ∃ b, Says d b ∧ x = some (.code (nxt 9 { s with g := upd s.g 0 (low (s.g 0) b) }), d) := fun x g => by
      rcases g.inv m rfl fet with ⟨b, _, h, e⟩ | ⟨_, _, _, h⟩ | ⟨_, h⟩ | ⟨h, _⟩
      · exact ⟨b, h, e⟩
      · rw [P.2] at h; cases h
      · rw [P.2] at h; cases h
      · rw [P.2] at h; exact absurd rfl h
    refine ⟨fun s2 d2 g => ?_, fun s2 d2 g => by (obtain ⟨_, _, h⟩ := key _ g); cases h⟩
    obtain ⟨b, hb, e⟩ := key _ g
    cases e
    refine ⟨rfl, H, ?_⟩
    show (upd s.g 0 (low (s.g 0) b) 0).testBit 0 = true
    rw [upd_same, low_bit hb.1 (by decide), hb.2.2, H]; rfl
  · obtain ⟨H, z⟩ : d.got = some c ∧ (s.g 0).testBit 0 = true := H
    refine pl rfl rfl trivial rfl ⟨H, ?_⟩
    show (!(s.g 0).testBit 0) = false
    rw [z]; rfl
  · exact pl rfl rfl trivial rfl (show d.got = some c ∧ s.zf = false from H)
  · obtain ⟨H, z⟩ : d.got = some c ∧ s.zf = false := H
    exact pl rfl rfl trivial (by show Mode.kern (if s.zf then 16 else 13) = _; rw [z]; rfl) (show d.got = some c from H)
  · exact pl rfl rfl trivial rfl (show d.got = some c from H)
  · exact pl rfl rfl trivial rfl (show d.got = some c from H)
  · have H : d.got = some c := H
    have e' : s.g 3 % 65536 = dataPort := by rw [P.2.2.1]; rfl
    have key : ∀ x, PStep y u p s d x → ∃ d2, x = some (.code (nxt 15 { s with g := upd s.g 0 (low (s.g 0) c) }), d2) := fun x g => by
      rcases g.inv m rfl fet with ⟨_, h, _⟩ | ⟨c', h, e, _⟩ | ⟨h, _⟩ | ⟨_, h⟩
      · rw [e'] at h; cases h
      · rw [H] at h; cases h; exact ⟨_, e⟩
      · rw [H] at h; cases h
      · exact absurd e' h
    refine ⟨fun s2 d2 g => ?_, fun s2 d2 g => by (obtain ⟨_, h⟩ := key _ g); cases h⟩
    obtain ⟨_, e⟩ := key _ g
    cases e
    refine ⟨rfl, ?_⟩
    show upd s.g 0 (low (s.g 0) c) 0 = c
    rw [upd_same, P.2.2.2]; unfold low; omega
  · have key : ∀ x, PStep y u p s d x → x = some (.back { s with ip := s.stk (s.g 7), g := upd s.g 7 (s.g 7 + 8) }, d) := fun x g => (g.inv m rfl fet).resolve_right fun n => nf (.noret m rfl n)
    exact ⟨fun s2 d2 g => by (cases key _ g), fun s2 d2 g => by (cases key _ g); exact H⟩
/-- before the first instruction the port may get any character, also if another one is there that nobody has fetched -/
theorem type_own (d : Uart) (c : Fin 256) : Own d { d with got := some c } := ⟨rfl, id, fun _ => rfl⟩
end
end MIR.Calls.Paging.Process.Trap.Entry.Port
namespace OneCpu
open MIR X86 MIR.Calls MIR.Calls.Paging MIR.Calls.Paging.Process
open MIR.Calls.Paging.Process.Trap (Io)
open MIR.Calls.Paging.Process.Trap.Entry (Cpu)
open MIR.Calls.Paging.Process.Trap.Entry.UserCode (ULay)
open MIR.Calls.Paging.Process.Trap.Entry.Port (PLay Call Picks pick_step pcode Roomy)
section
variable {y : PLay} {u : ULay} {p : Nat} {s0 s : Cpu} {w : List Io} {b : Proc} {mem0 : Machine.Word → BitVec 8} {code : XCode} {c : Fin 256}
/-- **One instruction of `getc` on bytes, while the port does nothing on its own**: there is a next step, it isn't the one that waits for an interrupt, and the answer will be `c` -/
theorem pick_act (P : PlacedIo u y code) (T : KTab s0.X) (cr : s0.cr3 = Trap.Entry.kcr3) (on_ : Roomy u (s0.g 7)) (I : Doing y u p s0 w .get mem0 b s) {pc} (m : s.mode = .kern pc) (H : Picks c s b.port pc) :
    pc < 17 ∧ (∀ n, code b.ip ≠ some (.wait, n)) ∧ ∃ b', Act u code b (some b') ∧ ((∃ s2, Doing y u p s0 w .get mem0 b' s2 ∧ s2.mode = .kern (pc + 1) ∧ Picks c s2 b'.port (pc + 1)) ∨ ∃ s2, Did u p s0 w .get mem0 b' s2 ∧ s2.g 0 = c) := by
  have V : Trap.Entry.Sees p s.X s.h s.cr3 := by rw [I.busy.X, I.busy.h, I.busy.cr3, cr]; exact Trap.Entry.own_sees T _
  obtain ⟨k1, k2⟩ := pick_step (y := y) V on_ I.busy m H
  have lt : pc < 17 := by unfold Picks at H; split at H <;> first | decide | exact H.elim
  refine ⟨lt, fun n e => ?_, ?_⟩
  · have l : pc < pcode.length := Nat.lt_trans lt (by decide)
    have co := P.1 pc _ (List.getElem?_eq_getElem l)
    rw [← I.ip pc m, e] at co
    have nw := List.all_eq_true.1 (by decide : (List.range 17).all (fun q => pcode[q]? != some .wait) = true) pc (List.mem_range.2 lt)
    rw [List.getElem?_eq_getElem l] at nw
    have co := congrArg Prod.fst (Option.some.inj co)
    generalize pcode[pc] = i at co nw
    cases i <;> first | (cases co; done) | exact absurd nw (by decide)
  · obtain ⟨b', g⟩ := I.acts P T cr on_
    obtain ⟨_, e, h⟩ := I.act P T cr on_ g
    cases e
    refine ⟨b', g, ?_⟩
    rcases h with ⟨s2, g, D⟩ | ⟨s2, g, D⟩
    · exact .inl ⟨s2, D, k1 _ _ g⟩
    · exact .inr ⟨s2, D, k2 _ _ g⟩
end
end OneCpu

/-! ## Part 4. A process that is alone gets its pages -/
namespace MIR.Calls.Paging.Process.Trap
open MIR X86
section
variable {p : Nat} {X : PMem} {H0 : FailKAT.Heap Val} {s s' : Mach} {q : Nat}
/-- who isn't there has no frames -/
theorem dead_frames (R : Reached p X H0 s) {x} (h : x < 16) (n : ¬ live p s.h x) : frames p s.h x = 0 := by
  obtain ⟨S, K, I, _⟩ := R.inv
  rw [I.frames h]; exact held_dead h fun l => n (I.live.2 l)
/-- **A process that is alone gets the page that it asks for**, at any address in the lower half where it has none, if it has no more than 76 frames with it.  (`call_gets` says it for 12 frames, whoever else is there) -/
theorem alone_gets (R : Reached p X H0 s) (o : Sole p s q) (r : Running p s q) (low : s.r 16 < 2 ^ 47) (H : Step p s (.trap 0) s') (nr : s.r 0 = 1) (hv : s.r 5 < 2 ^ 47)
    (new : sees p s q (s.r 5) = none) (few : frames p s.h q + costs p s q (s.r 5) ≤ 76) : reg p s' q 0 = 0 := by
  have n3 : reg p s' q 0 ≠ 3 := fun h => ((call_refuses R r low H (.inl nr)).1.1 h) <| by
    have e : others (frames p s.h) q 16 = others (fun _ => 0) q 16 := others_congr fun x hx ne => dead_frames R hx fun l => ne (o x l)
    have hq : q < 16 := r.1.1
    have : others (fun _ => 0) q 16 = 180 := (by decide : ∀ q, q < 16 → others (fun _ => 0) q 16 = 180) q hq
    unfold Grants; rw [e, this]; omega
  obtain ⟨S, K, I, _⟩ := R.inv
  obtain ⟨S', K1, n, I', eX, l, _, A, _⟩ := I.served r low (by omega) H
  rw [nr] at A
  have A : Mmapped S q _ _ _ S' := A.served (.inr fun h => n3 (Int.ofNat.inj h))
  rcases A with ⟨_, _, h⟩ | ⟨_, _, _, _, _, _, ⟨_, h, _⟩ | ⟨_, _, h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩⟩
  · exact absurd l h
  · omega
  · refine absurd (I.sys.good.2.walk_none (X := s.X) (I.sys.good.1.space q l) hv ?_) (h _)
    rw [I.sees l] at new
    unfold St.view uread at new
    cases e : user (phys s.X S.m) (S.root q - 1 + 4096) (s.r 5) .read with
    | none => rfl
    | some _ => rw [e] at new; cases new
  · exact absurd (Int.ofNat.inj h) n3
  · exact Int.ofNat.inj h
theorem sums_only {f : Nat → Nat} {q : Nat} : ∀ n, (∀ x, x < n → x ≠ q → f x = 0) → sums f n = if q < n then f q else 0
  | 0, _ => rfl
  | n + 1, h => by
    unfold sums; rw [sums_only n fun x l => h x (by omega)]
    by_cases e : n = q
    · subst e; rw [if_neg (Nat.lt_irrefl _), if_pos (Nat.lt_succ_self _)]; omega
    · rw [h n (Nat.lt_succ_self _) e]
      by_cases c : q < n
      · rw [if_pos c, if_pos (by omega)]; rfl
      · rw [if_neg c, if_neg (by omega)]
/-- all frames in use belong to a process that is alone -/
theorem alone_frames (R : Reached p X H0 s) (o : Sole p s q) (h : q < 16) : frames p s.h q + nfree p s.h = 256 := by
  have := frames_sum R
  rwa [sums_only 16 fun x hx ne => dead_frames R hx fun l => ne (o x l), if_pos h] at this
/-- **... and system calls 7, 8 and 10 take none** -/
theorem alone_keeps {s1 : Mach} {r' : Nat → Nat} {o1} (R : Reached p X H0 s) (o : Sole p s q) (r : Running p s q) (low : s.r 16 < 2 ^ 47) (nr : s.r 0 = 7 ∨ s.r 0 = 8 ∨ s.r 0 = 10) (T : Talks p s.h 0 s.r o1 r') (H : Step p { s with r := r' } (.trap 0) s1) : frames p s1.h q = frames p s.h q := by
  have nz : s.c ≠ 0 := by cases H; assumption
  have R1 := T.reached nz R
  have o' : Sole p s1 q := Sole.step (s := { s with r := r' }) o R1 H fun _ => by show r' 0 ≠ 0; rw [T.reg (by decide)]; omega
  have a := alone_frames R o r.1.1
  have b := alone_frames (R1.next H) o' r.1.1
  have e : nfree p s1.h = nfree p s.h := by
    rcases nr with nr | nr | nr
    · obtain rfl := T.same fun a => by have := a.2.1; omega
      exact (call_writes R r low H nr).2.2.1
    · obtain ⟨_, _, _, _, _, _, e, _⟩ := call_reads R r low nr T H; exact e
    · obtain rfl := T.same fun a => by have := a.2.1; omega
      exact (call_naps R r low H nr).2.2.2.1
  omega
theorem sums_at {f : Nat → Nat} : ∀ {n i : Nat}, i < n → f i ≤ sums f n
  | n + 1, i, h => by
    unfold sums
    by_cases e : i = n
    · subst e; omega
    · have := sums_at (f := f) (n := n) (i := i) (by omega); omega
/-- **At the beginning** the first program has 65 frames at most: 16 pages, and the tables on the way to them -/
theorem boot_frames {pc} (B : Boots p X H0 pc s) (hp : pc + 65536 ≤ 2 ^ 47) (R : Reached p X H0 s) (h : q < 16) : frames p s.h q ≤ 65 := by
  obtain ⟨S, K, i, _, _, Y, _, _, _, _, ⟨_, _, _, _, fw, _⟩, _⟩ := B.booted hp
  have a := Y.nfree
  have b : used St.zero.own 256 = 0 := used_none 256
  have c := frames_sum R
  have d := sums_at (f := frames p s.h) h
  unfold Few at fw; omega
end
end MIR.Calls.Paging.Process.Trap

/-! ## Part 5. The same step on the whole machine -/
namespace StartUp
open OneCpu (Proc XCode Act)
open MIR.Calls.Paging.Process.Trap.Entry.UserCode (ULay)
open Decode (fetch)
section
variable {u : ULay} {x : Full} {code : XCode} {b : Proc}
/-- **A step of the kernel is this step of the whole machine**, if the bytes at rip are what the list `code` says, there is no instruction of Part 1 there, and the kernel doesn't wait.  (`step_there` says only that there is one) -/
theorem step_exact (S : Set u x) (p : x.p.prog = none) (N : x.next = none) (eq : code x.p.ip = fetch x.p x.p.ip) (nw : ∀ n, code x.p.ip ≠ some (.wait, n)) (a : Act u code x.p (some b)) : Step x (some (x.with b)) := by
  obtain ⟨d, g⟩ : ∃ d, x.p.port = d ∧ Act u (fetch x.p) x.p (some b) := by
    refine ⟨_, rfl, ?_⟩
    generalize some b = o at a
    cases a with
    | plain any p c i => exact .plain any p (eq.symm.trans c) i
    | status p c a b => exact .status p (eq.symm.trans c) a b
    | fetch p c a b => exact .fetch p (eq.symm.trans c) a b
    | send p c a b => exact .send p (eq.symm.trans c) a b
    | arm p c a => exact .arm p (eq.symm.trans c) a
    | wait f cs ss p c => exact absurd c (nw _)
    | early p c a b => exact .early p (eq.symm.trans c) a b
    | busy p c a b => exact .busy p (eq.symm.trans c) a b
    | elsewhere p c a => exact .elsewhere p (c.imp (fun c => ⟨eq.symm.trans c.1, c.2⟩) fun c => ⟨eq.symm.trans c.1, c.2⟩) a
    | lost p c => exact .lost p (eq.symm.trans c)
    | blind p n => exact .blind p n
    | comp h => cases p.symm.trans h
    | write h => cases p.symm.trans h
    | event h => cases p.symm.trans h
    | astray h => cases p.symm.trans h
    | dark h => cases p.symm.trans h
  exact .mk (d := x.p.port) (MIR.Calls.Paging.Process.Trap.Entry.Port.Own.refl _) (.run (x := x) u p N (fun ⟨n, c⟩ => nw n (eq.trans c)) g.2 fun _ => S.segs)
end
end StartUp
#print axioms Solo.Gets.steps
#print axioms Solo.Hosted.Hosts.gets
#print axioms Solo.Parrot.gets
#print axioms OneCpu.pick_act
#print axioms MIR.Calls.Paging.Process.Trap.alone_gets
#print axioms MIR.Calls.Paging.Process.Trap.boot_frames
#print axioms StartUp.step_exact
