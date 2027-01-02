-- SPDX-License-Identifier: Apache-2.0
/-
  **The porter answers**: whoever has knocked at the server of `Porter.lean` is answered by it after a bounded number of turns, on every run on which it isn't forgotten (`Watched` in `Ward.lean`), **whoever the other programs are and whatever they do**.

  `PorterAmong.lean` says that whoever has knocked stays on the porter's list until he has been answered, and nothing about when that is.  Here is when.  The porter goes through 16 numbers, with at most two calls of the kernel for each, ends a line, and asks who has knocked.  A knock that comes just after this question is in the next answer.  So there are at most 65 calls (`Rank`, `rank_most`), if the porter doesn't sleep; and it doesn't, as `Vigil.lean` says, as long as somebody is on its list.
  Others can't make this number bigger: they can only knock, too, and a round has 16 places however many do.

  Main theorem: answers_soon.  `asm/KernelPrompt.lean` has it for the kernel in the finished file.
-/
import Vigil
import PorterAmong
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option autoImplicit false
set_option linter.deprecated false
namespace Many.Mixed.Porter
open MIR.Locks (Proto)
open MIR.Porter
open Many.Library (Call Fn Able Prog evs evOf)
open Many.Mixed
open Machine (Word)
open OneCpu (W)

/-! ## How many calls -/
/-- how many calls the porter makes until it has answered the process `x`, which it has been told of, this answer included -/
def far : PSt → Nat → Nat
  | .at_ _ c, x => 2 * (x - c) + 1
  | .say _ c, x => 2 * (x - c)
  | _, _ => 0
/-- ... until it asks who has knocked, without this question -/
def round : PSt → Nat
  | .line => 1
  | .ask => 0
  | .at_ _ c => 2 * (16 - c) + 1
  | .say _ c => 2 * (16 - c)
/-- **The process `x` is on the list and is answered after at most `k` calls of the porter**: it has been told of `x`; or `x` is in its notes `b`.  `n` is its lag -/
def Rank (s : PSt) (b x n k : Nat) : Prop := owes s x ∧ far s x ≤ k ∨ b.testBit x = true ∧ round s + n + 2 * x + 2 ≤ k
/-- **Each call of its compiled code brings it nearer**, or is the answer: here for all calls but the question who has knocked -/
theorem rank_next {s s' : PSt} {e : Call} {b b' x k : Nat} (sm : s.Small) (x16 : x < 16) (h : porterP.next s (evOf e) = some s') (n1 : e.fn ≠ .hear) (r : Rank s b x 0 (k + 1)) (bs : b.testBit x = true → b'.testBit x = true) : (e.fn = .knock ∧ e.a = x) ∨ Rank s' b' x 0 k := by
  obtain ⟨f, a, d, r0⟩ := e
  -- one number further
  have step : ∀ {w c : Nat}, c < 16 → (owes (.at_ w c) x ∧ x ≠ c ∧ far (.at_ w c) x ≤ k + 1 ∨ owes (.say w c) x ∧ far (.say w c) x ≤ k + 1 ∨ b.testBit x = true ∧ 2 * (16 - c) + 2 * x + 2 ≤ k + 1) → Rank (go w (c + 1)) b' x 0 k := fun {w c} lc h => by
    rcases h with ⟨o, ne, h⟩ | ⟨o, h⟩ | ⟨o, h⟩
    · refine .inl ⟨owes_go.2 ⟨by have := o.1; omega, o.2⟩, ?_⟩
      have := o.1
      have h : 2 * (x - c) + 1 ≤ k + 1 := h
      unfold go; rw [if_pos (by omega)]
      show 2 * (x - (c + 1)) + 1 ≤ k; omega
    · refine .inl ⟨owes_go.2 ⟨by have := o.1; omega, o.2⟩, ?_⟩
      have := o.1
      have h : 2 * (x - c) ≤ k + 1 := h
      unfold go; rw [if_pos (by omega)]
      show 2 * (x - (c + 1)) + 1 ≤ k; omega
    · refine .inr ⟨bs o, ?_⟩
      unfold go; split
      · show 2 * (16 - (c + 1)) + 1 + 0 + 2 * x + 2 ≤ k; omega
      · show 1 + 0 + 2 * x + 2 ≤ k; omega
  cases f <;> first | exact absurd rfl n1 | skip
  all_goals cases s
  all_goals first | (exfalso; cases h; done) | skip
  · -- a line ends
    change (if _ then some PSt.ask else none) = some s' at h
    split at h <;> cases h
    rcases r with ⟨o, _⟩ | ⟨o, h⟩
    · exact o.elim
    · refine .inr (.inr ⟨bs o, ?_⟩)
      have h : 1 + 0 + 2 * x + 2 ≤ k + 1 := h
      show 0 + 0 + 2 * x + 2 ≤ k; omega
  · rename_i w c
    change (if _ then some (go w (c + 1)) else none) = some s' at h
    split at h <;> cases h
    rename_i nb
    have lc : c < 16 := sm
    refine .inr (step lc ?_)
    rcases r with ⟨o, h⟩ | ⟨o, h⟩
    · exact .inl ⟨o, fun e => nb.2 (e ▸ o.2.2), h⟩
    · have h : 2 * (16 - c) + 1 + 0 + 2 * x + 2 ≤ k + 1 := h
      exact .inr (.inr ⟨o, by omega⟩)
  · rename_i w c
    change (if _ then some (go w (c + 1)) else none) = some s' at h
    split at h <;> cases h
    have lc : c < 16 := sm
    refine .inr (step lc ?_)
    rcases r with ⟨o, h⟩ | ⟨o, h⟩
    · exact .inr (.inl ⟨o, h⟩)
    · have h : 2 * (16 - c) + 0 + 2 * x + 2 ≤ k + 1 := h
      exact .inr (.inr ⟨o, by omega⟩)
  · -- it knocks
    rename_i w c
    change (if ((a : Nat) : Int) = c ∧ _ then some (PSt.say w c) else none) = some s' at h
    split at h <;> cases h
    rename_i nb
    have ac : a = c := by have := nb.1; omega
    by_cases e : a = x
    · exact .inl ⟨rfl, e⟩
    rcases r with ⟨o, h⟩ | ⟨o, h⟩
    · refine .inr (.inl ⟨⟨by have := o.1; omega, o.2⟩, ?_⟩)
      have h : 2 * (x - c) + 1 ≤ k + 1 := h
      show 2 * (x - c) ≤ k; omega
    · refine .inr (.inr ⟨bs o, ?_⟩)
      have h : 2 * (16 - c) + 1 + 0 + 2 * x + 2 ≤ k + 1 := h
      show 2 * (16 - c) + 0 + 2 * x + 2 ≤ k; omega
/-- the question who has knocked: whoever is in the notes is on its part of the list now -/
theorem rank_hear {s s' : PSt} {b b' x k : Nat} (x16 : x < 16) (h : porterP.next s (evOf ⟨.hear, 0, 0, b⟩) = some s') (r : Rank s b x 0 (k + 1)) : Rank s' b' x 0 k := by
  cases s with
  | ask =>
    cases h
    rcases r with ⟨o, _⟩ | ⟨o, h⟩
    · exact o.elim
    · refine .inl ⟨⟨Nat.zero_le _, x16, ?_⟩, ?_⟩
      · rwa [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq] at o
      · have h : 0 + 0 + 2 * x + 2 ≤ k + 1 := h
        show 2 * (x - 0) + 1 ≤ k; omega
  | _ => cases h
/-- **At most 65 calls**, wherever the porter is -/
theorem rank_most {s : PSt} {b x n : Nat} (sm : s.Small) (x16 : x < 16) (ln : n ≤ 2) (l0 : n ≠ 0 → s = .line ∨ s = .ask) (l : b.testBit x = true ∨ owes s x) : Rank s b x n 65 := by
  rcases l with l | l
  · refine .inr ⟨l, ?_⟩
    by_cases z : n = 0
    · subst z
      cases s with
      | line => show 1 + 0 + 2 * x + 2 ≤ 65; omega
      | ask => show 0 + 0 + 2 * x + 2 ≤ 65; omega
      | at_ w c => show 2 * (16 - c) + 1 + 0 + 2 * x + 2 ≤ 65; omega
      | say w c => show 2 * (16 - c) + 0 + 2 * x + 2 ≤ 65; omega
    · rcases l0 z with rfl | rfl
      · show 1 + n + 2 * x + 2 ≤ 65; omega
      · show 0 + n + 2 * x + 2 ≤ 65; omega
  · refine .inl ⟨l, ?_⟩
    cases s with
    | at_ w c => show 2 * (x - c) + 1 ≤ 65; omega
    | say w c => show 2 * (x - c) ≤ 65; omega
    | _ => exact l.elim

/-! ## What the protocol says about its calls -/
section
variable {kn : Nat → Bool} {p : Nat → Prog} {pp : Nat} {P : Prog}
/-- **It calls only three functions**: it writes, it knocks, and it asks who has knocked -/
theorem only_three (H : Able P.l P.rd P.wr P.B) (ok : ∀ {A}, (∃ z, P.B A z) → porterP.Ok (evs A)) {A : List Call} {z : Machine.St} {f : Fn} (b : P.B A (z, W (Fn.adr f))) : f = .put ∨ f = .knock ∨ f = .hear := by
  obtain ⟨_, r'⟩ := Many.Library.returns z (W 0)
  have h := ok ⟨_, H.call f b (Fn.zero f) r'⟩
  obtain ⟨s0, a⟩ := ok ⟨_, b⟩
  obtain ⟨s', n, _⟩ := nx a h
  cases f <;> first | exact .inl rfl | exact .inr (.inl rfl) | exact .inr (.inr rfl) | (exfalso; cases s0 <;> cases n)
theorem only_clerk (H : Able P.l P.rd P.wr P.B) (ok : ∀ {A}, (∃ z, P.B A z) → porterP.Ok (evs A)) : Clerk P := fun b => by rcases only_three H ok b with rfl | rfl | rfl <;> rfl
/-- its window is always closed -/
theorem always_shut {S0 : Solo.View} {T : Task} {X : Guest} {u nt : Prop} {h b n : Nat} (Y : Stock kn p) (ok : ∀ {A}, Poss p pp A → porterP.Ok (evs A)) (V : Ward kn p S0 T X u nt h b n) (k : X.k = pp) : X.box = .shut := by
  subst k
  refine (V.waiting Y).resolve_right fun ⟨_, _, h⟩ => ?_
  obtain ⟨_, h⟩ := ok (h 0 (by decide))
  rw [show evs (X.A ++ [⟨.wait, X.n, 0, 0⟩]) = evs X.A ++ [evOf ⟨.wait, X.n, 0, 0⟩] from List.map_append] at h
  obtain ⟨s0, _, n⟩ := Proto.less h
  cases s0 <;> cases n
/-- it is inside of `knocks` only when it has to ask -/
theorem at_hear (H : Able P.l P.rd P.wr P.B) (ok : ∀ {A}, (∃ z, P.B A z) → porterP.Ok (evs A)) {A : List Call} {s : PSt} (r : porterP.run (evs A) = some s) (b : ∃ z, P.B A (z, W Fn.hear.adr)) : s = .ask := by
  obtain ⟨z, b⟩ := b
  obtain ⟨_, r'⟩ := Many.Library.returns z (W 0)
  have h := ok ⟨_, H.call .hear b (Fn.zero .hear) r'⟩
  obtain ⟨s', n, _⟩ := nx r h
  cases s with
  | ask => rfl
  | _ => cases n
/-- such a program, if it is the porter, is somewhere in its protocol -/
theorem at_tended {S0 : Solo.View} {q n : Nat} {a : Sight} {C : Town} {X : Guest} (ok : ∀ {A}, Poss p pp A → porterP.Ok (evs A)) (H : Tended kn p S0 q a C X n) (k : X.k = pp) : ∃ s, At pp C q s := by
  subst k
  obtain ⟨T, _, V⟩ := H.ward
  rcases V.poss with h | h
  · exact ⟨.line, X, H.here, rfl, by rw [h]; rfl⟩
  · obtain ⟨s, r⟩ := ok h; exact ⟨s, X, H.here, rfl, r⟩

/-! ## The porter answers -/
variable {S0 : Solo.View} {q K L c : Nat} {s : Nat → Sight} {run : Nat → Nat → Prop} {w : Nat → Deed} {t : Nat → Nat} {C0 : Town} {B0 : Notes}
/-- at the moment `i`: steps of anybody lead there from `C0`; `q` is the porter, and answers `c` after at most `k` calls -/
def Near_ (kn : Nat → Bool) (p : Nat → Prog) (pp : Nat) (S0 : Solo.View) (C0 : Town) (B0 : Notes) (q c : Nat) (s : Nat → Sight) (k i : Nat) : Prop :=
  ∃ I O C X n st, NSteps kn (Poss p) C0 B0 I O C (s i).who ∧ Tended kn p S0 q (s i) C X n ∧ X.k = pp ∧ porterP.run (evs X.A) = some st ∧ Rank st ((s i).who q) c n k
/-- at the moment `i`: steps of anybody lead there from `C0`, and in one of them the porter `q` has answered `c` -/
def Done (kn : Nat → Bool) (p : Nat → Prog) (pp : Nat) (S0 : Solo.View) (C0 : Town) (B0 : Notes) (q c : Nat) (s : Nat → Sight) (i : Nat) : Prop :=
  ∃ I O C X n, NSteps kn (Poss p) C0 B0 I O C (s i).who ∧ Tended kn p S0 q (s i) C X n ∧ X.k = pp ∧ Answered kn (Poss p) pp C0 B0 q c C (s i).who
variable (Y : Stock kn p) (ro : ∀ a, S0.wr a = false) (only : ∀ {k}, kn k = true → Clerk (p k)) (ok : ∀ {A}, Poss p pp A → porterP.Ok (evs A))
include Y ro only ok
/-- **The porter is always on its way to a call that brings the answer nearer** -/
theorem porter_course (c16 : c < 16) (k : Nat) : Course L s run w t q (Near_ kn p pp S0 C0 B0 q c s (k + 1)) fun j => Done kn p pp S0 C0 B0 q c s j ∨ Near_ kn p pp S0 C0 B0 q c s k j where
  there := by
    rintro i ⟨I, O, C, X, n, st, g, H, rfl, r, rk⟩
    obtain ⟨T, t, V⟩ := H.ward
    have A := Y.able V.k
    obtain ⟨Tw, cl⟩ := V.toward Y only ro
    -- as long as somebody is on its list, it isn't where it could sleep without a bit
    have bit : st = .line ∨ st = .ask → (s i).who q ≠ 0 := fun h => by
      rcases rk with ⟨o, _⟩ | ⟨o, _⟩
      · rcases h with rfl | rfl <;> exact o.elim
      · exact fun e => by rw [e, Nat.zero_testBit] at o; cases o
    refine ⟨V.awake.resolve_right fun ⟨z, h⟩ => bit (.inr (at_hear A ok r h)) z, T, t, V.good.known Y, Tw, fun cs => ⟨(cl cs).1, fun g10 => ?_⟩⟩
    obtain ⟨n1, nn⟩ := (cl cs).2 g10
    refine nn (bit ?_)
    rcases (V.lag.2 (by omega)).2 with h | ⟨_, h⟩
    · rw [h] at r; cases r; exact .inl rfl
    · exact .inr (at_hear A ok r h)
  other := by
    rintro i j x d ⟨I, O, C, X, n, st, g, H, k, r, rk⟩ _ ne _ sh
    obtain ⟨I', O', C', X', g', H', hx⟩ := H.other Y ro sh ne
    obtain ⟨_, _, V⟩ := H.ward
    have e : X' = X := hx.resolve_right fun h => by rw [always_shut Y ok V k] at h; cases h.1
    subst e
    obtain ⟨_, s', _⟩ := sh.acts
    exact ⟨_, _, C', _, n, st, g.trans g', H', k, r, rk.imp id fun ⟨a, b⟩ => ⟨s'.keeps ne a, b⟩⟩
  own := by
    rintro i j ⟨I, O, C, X, n, st, g, H, k, r, rk⟩ _ _ nc sh
    obtain ⟨e, H'⟩ := H.own Y ro sh nc
    exact ⟨I, O, C, X, n, st, by rw [e]; exact g, H', k, r, by rw [e]; exact rk⟩
  call := by
    rintro i j ⟨I, O, C, X, n, st, g, H, rfl, r, rk⟩ _ _ _ sh
    obtain ⟨i', o', C', X', n', g', H', k', h⟩ := H.call Y only sh
    obtain ⟨T, t, V⟩ := H.ward
    have A := Y.able V.k
    have gg := g.snoc g'
    have bx := always_shut Y ok V rfl
    rcases h with ⟨rfl, _, e, rfl⟩ | ⟨rfl, _, z, h⟩ | ⟨_, _, _, _, _, h⟩ | ⟨_, _, h, _⟩ | @⟨e, rfl, rfl, ea, _, _, h, _, _, po⟩
    · refine .inr ⟨_, _, C', X', n', st, gg, H', rfl, r, ?_⟩
      rcases rk with ⟨o, _⟩ | ⟨o, l⟩
      · exfalso
        rcases (V.lag.2 (by omega)).2 with h | ⟨_, h⟩
        · rw [h] at r; cases r; exact o
        · rw [at_hear A ok r h] at o; exact o
      · exact .inr ⟨by rw [e]; exact o, by omega⟩
    · exfalso
      obtain rfl := at_hear A ok r h
      rcases rk with ⟨o, _⟩ | ⟨o, _⟩
      · exact o
      · rw [z, Nat.zero_testBit] at o; cases o
    · -- it never waits for a message
      exfalso
      obtain ⟨_, h⟩ := ok (h 0 (by decide))
      obtain ⟨_, n, _⟩ := nx r ⟨_, h⟩
      cases st <;> cases n
    · exact absurd bx h
    · obtain ⟨T', t', V'⟩ := H'.ward
      -- the call is one that the protocol allows
      have po : porterP.Ok (evs (X.A ++ [e])) := by rw [← ea]; exact ok po
      obtain ⟨st', nxt, r'⟩ := nx r po
      have sm := porter_small r
      by_cases hr : e.fn = .hear
      · obtain ⟨_, er⟩ := h.resolve_right fun h => h.1 hr
        have ee : evOf e = evOf ⟨.hear, 0, 0, (s i).who q⟩ := by
          obtain ⟨f, a, b, r0⟩ := e
          dsimp only at hr er; subst hr er; rfl
        rw [ee] at nxt
        exact .inr ⟨_, _, C', X', 0, st', gg, H', k', by rw [ea]; exact r', rank_hear c16 nxt rk⟩
      · obtain ⟨_, bs⟩ := h.resolve_left fun h => hr h.1
        rcases rank_next sm c16 nxt hr rk (bs c) with ⟨kf, ka⟩ | rk'
        · -- it is the answer
          refine .inl ⟨_, _, C', X', 0, gg, H', k', _, _, C, _, _, _, C', _, [], [], g, g', .nil, X, X', e.r, H.here, rfl, H'.here, ?_⟩
          rw [ea]
          obtain ⟨f, a, b, r0⟩ := e
          dsimp only at kf ka; subst kf ka
          have b0 : b = 0 := by
            have tl := g'.2
            obtain ⟨B2, hb⟩ : ∃ B2, (s j).who = B2 := ⟨_, rfl⟩
            rw [hb] at tl
            have last : ∀ {A : List Call} {a b : Call}, A ++ [a] = A ++ [b] → a = b := fun h => (List.cons.inj (List.append_cancel_left h)).1
            have hx := H.here
            have hx' := H'.here
            cases tl with
            | @knocks Z to z _ h => cases z.symm.trans hx; rw [h, set_same] at hx'; cases hx'; have := last ea; injection this with _ _ h _; exact h.symm
            | @knocks_not Z to z _ h => cases z.symm.trans hx; rw [h, set_same] at hx'; cases hx'; have := last ea; injection this with _ _ h _; exact h.symm
            | @called Z z _ h => cases z.symm.trans hx; rw [h, set_same] at hx'; cases hx'; have := last ea; injection this with h _ _ _; cases h
            | exits _ h => rw [h] at hx'; cases hx'
            | @other Z Z' z z' h =>
              cases z.symm.trans hx; cases z'.symm.trans hx'
              rcases h with h | ⟨_, h, h', _⟩
              · have := congrArg List.length (h.symm.trans ea); simp at this
              · have := last (h.symm.trans ea); rw [this] at h'; exact absurd rfl h'
            | strange h => rw [hx] at h; cases h
          rw [b0]
        · exact .inr ⟨_, _, C', X', 0, st', gg, H', k', by rw [ea]; exact r', rk'⟩
/-- **Whoever is on the porter's list is answered**, after at most `16 * 65 (K + 1)` turns of anybody, on every run on which the porter isn't forgotten, whoever the other programs are and whatever they do -/
theorem answers_soon (F : Watched q K L s run w t) {i n : Nat} {C : Town} {X : Guest} (H : Tended kn p S0 q (s i) C X n) (k : X.k = pp) (l : Listed pp C (s i).who q c) (rx : ∃ x, run i x) (big : t i + 65 * (16 * (K + 1)) < L) :
    ∃ j, i ≤ j ∧ (∃ x, run j x) ∧ t j ≤ t i + 65 * (16 * (K + 1)) ∧ Done kn p pp S0 C (s i).who q c s j := by
  obtain ⟨st, ⟨X', x', _, r⟩, l⟩ := l
  cases H.here.symm.trans x'
  subst k
  obtain ⟨T, t', V⟩ := H.ward
  have A := Y.able V.k
  have c16 : c < 16 := by
    rcases l with l | l
    · refine Classical.byContradiction fun h => ?_
      have := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (H.fit q).1 (Nat.pow_le_pow_right (by decide) (show 16 ≤ c by omega)))
      rw [l] at this; cases this
    · cases st with
      | at_ => exact l.2.1
      | say => exact l.2.1
      | _ => exact l.elim
  have lag := V.lag
  refine F.ranks (Rank := Near_ kn p X.k S0 C (s i).who q c s) (Goal := Done kn p X.k S0 C (s i).who q c s) ?_ (porter_course Y ro only ok c16) 65 ⟨[], [], C, X, n, st, .nil, H, rfl, r, rank_most (porter_small r) c16 lag.1 (fun h => ?_) l⟩ rx big
  · rintro j ⟨_, _, _, _, _, st', _, _, _, _, rk⟩
    exfalso
    rcases rk with ⟨o, h⟩ | ⟨_, h⟩
    · cases st' with
      | at_ w c' => have h : 2 * (c - c') + 1 ≤ 0 := h; omega
      | say w c' => have h : 2 * (c - c') ≤ 0 := h; have := o.1; omega
      | _ => exact o
    · omega
  · rcases (lag.2 h).2 with h | ⟨_, h⟩
    · rw [h] at r; cases r; exact .inl rfl
    · exact .inr (at_hear A ok r h)
end
end Many.Mixed.Porter
#print axioms Many.Mixed.Porter.answers_soon
