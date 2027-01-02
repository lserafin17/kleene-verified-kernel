-- SPDX-License-Identifier: Apache-2.0
/-
  **A server that listens to one at a time**: the desk of `Desk.lean` among any number of programs about which nothing is known, on the machine of calls of `Mixed.lean`.

  Only its protocol is used; of the others nothing at all.  They may send messages to the desk as often as they like, knock at it, be called in, and say nothing then.
    * `desk_true`: **what stands behind a letter was said by the process with that letter**, and it was said when the desk had called it in, not before;
    * `called_in`: while the desk waits for the process `c`, **nobody else can do anything to it**, and `c` is heard at its first try;
    * `desk_can`, `desk_goes_on`: it happens; and who is called in and says nothing is given up, after 64 looks.
  For both the general theorems are in `Mixed.lean` (`honest`, `Only.first_try`): they hold for every program that uses `msg_only`, and need from its protocol only what it has said.
  What is not said here: when somebody who has knocked is called in, or that he has enough time.
-/
import PorterAmong
import Desk
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option autoImplicit false
set_option linter.deprecated false
namespace Many.Mixed.Desk
open MIR.Locks (Proto)
open MIR.Desk
open Many.Library (Call Fn Box none_ evs evOf)
open Many.Mixed
section
variable {kn : Nat → Bool} {Poss : Nat → List Call → Prop} {C C' : Town} {q x c dp : Nat} {I O : List Nat}
theorem run_snoc {A : List Call} {c : Call} {s : DSt} (h : deskP.run (evs (A ++ [c])) = some s) : ∃ s0, deskP.run (evs A) = some s0 ∧ deskP.next s0 (evOf c) = some s := by
  rw [show evs (A ++ [c]) = evs A ++ [evOf c] from List.map_append] at h; exact Proto.less h
theorem desk_small {A : List Call} {s : DSt} (h : deskP.run (evs A) = some s) : s.Small := desk_small_of h fun e m => by
  obtain ⟨c, _, rfl⟩ := List.mem_map.1 m
  unfold evOf; cases c.fn <;> first | exact Int.natCast_nonneg _ | exact Int.le_refl _
/-- the process that the desk has called in, or is about to -/
def DSt.guest : DSt → Option Nat | .named _ c | .wait _ c | .say _ c _ => some c | _ => none
/-- **While it waits for `c`, it has said that only `c` may send it messages** -/
theorem named_told : ∀ {A : List Call} {s : DSt} {c : Nat}, deskP.run (evs A) = some s → DSt.guest s = some c → told A = c ∧ c < 16 := by
  have key : ∀ (v : List Call) {A s c}, A = v.reverse → deskP.run (evs A) = some s → DSt.guest s = some c → told A = c ∧ c < 16 := fun v => by
    induction v with
    | nil => intro A s c e h g; subst e; cases h; cases g
    | cons d v ih =>
      intro A s c e h g
      rw [List.reverse_cons] at e; subst e
      obtain ⟨s0, h0, n⟩ := run_snoc h
      have small := desk_small h0
      rw [told_snoc]
      have ih := fun {c} g => ih (c := c) rfl h0 g
      obtain ⟨f, a, b, r⟩ := d
      cases s0 with
      | line => cases f <;> first | cases n | skip
                change (if _ then some DSt.ask else none) = some s at n
                split at n <;> cases n; cases g
      | ask => cases f <;> cases n; cases g
      | at_ w d =>
        cases f <;> first | cases n | skip
        · change (if _ then some (go w (d + 1)) else none) = some s at n
          split at n <;> cases n; unfold go at g; split at g <;> cases g
        · change (if ((a : Nat) : Int) = d ∧ w / 2 ^ d % 2 = 1 then some (if ((r : Nat) : Int) = 0 then DSt.named w d else .dot w d) else none) = some s at n
          split at n <;> cases n
          rename_i e
          split at g <;> cases g
          have sm : c < 16 := small
          rename_i r0
          rw [if_pos ⟨rfl, by show r = 0; have r0 : ((r : Nat) : Int) = 0 := r0; omega⟩]
          exact ⟨by show min a 16 = c; omega, sm⟩
      | named w d =>
        cases f <;> first | cases n | skip
        change (if _ then some (DSt.wait w d) else none) = some s at n
        split at n <;> cases n; cases g
        rw [if_neg fun h => nomatch h.1]; exact ih rfl
      | wait w d =>
        cases f <;> first | cases n | skip
        change (if _ then some (if ((r : Nat) : Int) < 256 then DSt.say w d ((r : Nat) : Int).toNat else .dot w d) else none) = some s at n
        split at n
        · by_cases l : ((r : Nat) : Int) < 256
          · rw [if_pos l] at n; cases n; cases g
            rw [if_neg fun h => nomatch h.1]; exact ih rfl
          · rw [if_neg l] at n; cases n; cases g
        · cases n
      | dot w d =>
        cases f <;> first | cases n | skip
        change (if _ then some (go w (d + 1)) else none) = some s at n
        split at n <;> cases n; unfold go at g; split at g <;> cases g
      | say w d y =>
        cases f <;> first | cases n | skip
        change (if _ then some (DSt.word w d y) else none) = some s at n
        split at n <;> cases n; cases g
      | word w d y =>
        cases f <;> first | cases n | skip
        change (if _ then some (go w (d + 1)) else none) = some s at n
        split at n <;> cases n; unfold go at g; split at g <;> cases g
  exact fun {A s c} => key A.reverse (List.reverse_reverse A).symm
/-- if the desk is about to write the letter of `c`, and then `a`, then it has just heard this -/
theorem says_of {A : List Call} {w a : Nat} (r : deskP.run (evs A) = some (.say w c a)) : ∃ B d, A = B ++ [d] ∧ d.fn = .wait ∧ d.r = a ∧ deskP.run (evs B) = some (.wait w c) := by
  rcases List.eq_nil_or_concat A with rfl | ⟨B, d, rfl⟩
  · cases r
  rw [List.concat_eq_append] at r ⊢
  obtain ⟨s0, h0, n⟩ := run_snoc r
  obtain ⟨f, a', b, r'⟩ := d
  have no : ∀ {P : Prop} [Decidable P] {t : DSt}, (if P then some t else none) = some (DSt.say w c a) → t = .say w c a := fun h => by split at h <;> cases h; rfl
  have go_ : ∀ {w' c'}, go w' c' ≠ .say w c a := fun h => by unfold go at h; split at h <;> cases h
  cases s0 with
  | wait w' c' =>
    cases f <;> first | cases n | skip
    change (if ((a' : Nat) : Int) = 64 then some (if ((r' : Nat) : Int) < 256 then DSt.say w' c' ((r' : Nat) : Int).toNat else .dot w' c') else none) = some _ at n
    by_cases h : ((a' : Nat) : Int) = 64
    · rw [if_pos h] at n
      by_cases l : ((r' : Nat) : Int) < 256
      · rw [if_pos l] at n
        cases n
        exact ⟨B, _, rfl, rfl, rfl, h0⟩
      · rw [if_neg l] at n; cases n
    · rw [if_neg h] at n; cases n
  | at_ w' c' =>
    cases f <;> first | cases n | skip
    · exact (go_ (no n)).elim
    · have n := no n; split at n <;> cases n
  | dot => cases f <;> first | cases n | exact (go_ (no n)).elim
  | word => cases f <;> first | cases n | exact (go_ (no n)).elim
  | _ => cases f <;> first | cases n | exact nomatch no n
/-- **What stands behind a letter was said by the process with that number**, whoever the others are, and whatever they have sent to the desk.  `C` is a moment at which the desk `x` begins, and `C'` any later one; `A` are its calls at some moment in between.  If it has to write the letter of `c` then, and after it `a` (`.say w c a` in `Desk.lean`), then `c` has sent it a word `v` whose lower half is `a`, **after it was called in** (`B` are the calls of the desk at that moment), and not before.  If `c` is a stranger, the upper half of `v` may be anything -/
theorem desk_true {X : Guest} {b : Bool} {j w a : Nat} {A : List Call} (e0 : C x = some (.known (fresh j b))) (S : MSteps kn Poss C I O C') (e : C' x = some (.known X)) (h : A <+: X.A) (r : deskP.run (evs A) = some (.say w c a)) :
    c < 16 ∧ c ≠ x ∧ ∃ B v, B <+: A ∧ deskP.run (evs B) = some (.wait w c) ∧ v % 2 ^ 32 = a ∧ Sent kn Poss C c x B v C' := by
  have H := honest S (fun X e => ⟨j, _, by cases e0.symm.trans e; rfl⟩) X e
  have small : a < 256 := (desk_small r).2
  obtain ⟨B, d, rfl, d1, d2, rB⟩ := says_of r
  obtain ⟨t, c16⟩ := named_told rB rfl
  rcases H.calls B d h (.inr (.inr d1)) with ⟨_, h⟩ | ⟨q, v, q', e, s⟩
  · omega
  · obtain rfl : q = c := by omega
    exact ⟨c16, s.ne, B, v, List.prefix_append _ _, rB, e.trans d2, s⟩
/-- **The desk stays the desk**, whatever anybody does: it is never over, and its calls follow its protocol -/
theorem desk_stays (pg : ∀ {A}, Poss dp A → deskP.Ok (evs A)) {X : Guest} (e : C x = some (.known X)) (k : X.k = dp) (ok : deskP.Ok (evs X.A)) (S : MSteps kn Poss C I O C') : ∃ X', C' x = some (.known X') ∧ X'.k = dp ∧ deskP.Ok (evs X'.A) := by
  induction S with
  | nil => exact ⟨X, e, k, ok⟩
  | @snoc _ _ _ q _ _ _ _ g ih =>
    obtain ⟨Y, y, k, ok⟩ := ih
    by_cases ne : q = x
    · subst ne
      rcases g.grows y with ⟨Y', y', k', a | ⟨d, a, p⟩⟩ | ⟨_, p⟩
      · exact ⟨Y', y', k'.trans k, by rw [a]; exact ok⟩
      · exact ⟨Y', y', k'.trans k, by rw [a]; exact pg (k ▸ p)⟩
      · obtain ⟨s, h⟩ := pg (k ▸ p)
        obtain ⟨s0, _, n⟩ := run_snoc h
        cases s0 <;> cases n
    · obtain ⟨Y', y', k', a⟩ := g.others ne y
      exact ⟨Y', y', k'.trans k, by rw [a]; exact ok⟩
/-- **While the desk waits for `c`, nobody else can do anything to it, and `c` is heard at its first try.**  `C` is any moment after the first one of the desk `x`, at which it has called in `c` and its window is open.  Whatever any other process does then, known or not: the desk is as it was.  And if the known program `c` sends it a message, then the answer is 0, and the desk has it -/
theorem called_in {C0 : Town} {X : Guest} {w j : Nat} {b : Bool} (e0 : C0 x = some (.known (fresh j b))) (S : MSteps kn Poss C0 I O C) (e : C x = some (.known X)) (r : deskP.run (evs X.A) = some (.wait w c)) (op : X.box = .open_) :
    (∀ {q i o C'}, q ≠ x → q ≠ c → MStep kn Poss C q i o C' → C' x = C x) ∧
      ∀ {Y Y' : Guest} {i o C' v r}, x ≠ c → C c = some (.known Y) → MStep kn Poss C c i o C' → C' c = some (.known Y') → Y'.A = Y.A ++ [⟨.send, x, v, r⟩] → r = 0 ∧ C' x = some (.known (X.gets c v)) := by
  have H := honest S (fun X e => ⟨j, _, by cases e0.symm.trans e; rfl⟩) X e
  obtain ⟨t, c16⟩ := named_told r rfl
  have on : X.only = c := H.only.trans t
  exact ⟨fun n n' g => g.spared n e ⟨by omega, by rw [on]; exact Ne.symm n'⟩, fun ne hc g hc' s => g.heard ne hc e op (fun n => n.2 on) hc' s⟩
end

/-! ## It happens -/
/-- what the desk can do, in page 1, and a known program in page 2 that may do anything -/
def both : Nat → List Call → Prop := fun k A => k = 1 → deskP.Ok (evs A)
theorem run_it {A : List Call} {k : Nat} (h : (deskP.run (evs A)).isSome = true) : both k A := fun _ => by
  obtain ⟨s, h⟩ := Option.isSome_iff_exists.1 h; exact ⟨s, h⟩
theorem ran {A : List Call} {s : DSt} {e : Call} (h : deskP.run (evs A) = some s) (n : (deskP.next s (evOf e)).isSome = true) : both 1 (A ++ [e]) := fun _ => by
  obtain ⟨s', n⟩ := Option.isSome_iff_exists.1 n
  exact ⟨s', by rw [show evs (A ++ [e]) = evs A ++ [evOf e] from List.map_append]; exact Proto.more h n⟩
/-- the desk (with the number 1; the processes 2 and 3 of `trio` are a known program and a stranger) has called in the process 2, and its window is open -/
def waiting : Guest := ⟨1, false, [⟨.put, 10, 0, 0⟩, ⟨.hear, 0, 0, 4⟩, ⟨.put, 46, 0, 0⟩, ⟨.put, 46, 0, 0⟩, ⟨.only, 2, 0, 0⟩, ⟨.knock, 2, 0, 0⟩], .open_, .wait, 16, 2, 64, 64⟩
/-- it can get there -/
theorem desk_waits (kn : Nat → Bool) : ∃ C, MSteps kn both trio [] [10, 46, 46] C ∧ C 1 = some (.known waiting) ∧ C 2 = trio 2 ∧ C 3 = trio 3 := by
  have s0 : MSteps kn both trio [] [] trio := .nil
  have s1 := s0.snoc (.own (q := 1) (V := .known (fresh 1 false)) rfl (.put (n := 10) rfl (by decide) (run_it rfl)))
  have s2 := s1.snoc (.own (q := 1) rfl (.called (w := 4) rfl (by decide) (by decide) (run_it rfl)))
  have s3 := s2.snoc (.own (q := 1) rfl (.put (n := 46) rfl (by decide) (run_it rfl)))
  have s4 := s3.snoc (.own (q := 1) rfl (.put (n := 46) rfl (by decide) (run_it rfl)))
  have s5 := s4.snoc (.own (q := 1) rfl (.admits (c := 2) rfl (by decide) (run_it rfl)))
  have s6 := s5.snoc (.own (q := 1) rfl (.knocks (to := 2) (r := 0) rfl (by decide) (.inl rfl) (run_it rfl)))
  have s7 := s6.snoc (.own (q := 1) rfl (.waits (n := 64) rfl (by decide) fun m _ => ran (s := .wait 4 2) rfl rfl))
  exact ⟨_, s7, rfl, rfl, rfl⟩
/-- **Somebody is heard**: there are steps in which the process 2 is called in, says 72, and the desk writes its letter and 72 (the letter of 2 is 99).  So `desk_true` isn't true only because the desk never writes a letter -/
theorem desk_can (kn : Nat → Bool) : ∃ C X, MSteps kn both trio [] [10, 46, 46, 99, 72] C ∧ C 1 = some (.known X) ∧ deskP.run (evs X.A) = some (.at_ 4 3) := by
  obtain ⟨C, s7, c1, c2, _⟩ := desk_waits kn
  have s8 := s7.snoc (.mail (q := 2) (x := 1) (w := 72) (V := .known (fresh 2 false)) c2 (by decide) c1 rfl (.known rfl (by decide) nofun) fun h => h.2 rfl)
  have s9 := s8.snoc (.own (q := 1) set_same (.waited (w := 72) rfl (.inl rfl) (by decide) nofun (run_it rfl)))
  have s10 := s9.snoc (.own (q := 1) set_same (.put (n := 99) rfl (by decide) (run_it rfl)))
  have s11 := s10.snoc (.own (q := 1) set_same (.put (n := 72) rfl (by decide) (run_it rfl)))
  exact ⟨_, _, s11, set_same, rfl⟩
/-- **... and who is called in and says nothing is given up**, by steps of the desk alone -/
theorem desk_goes_on (kn : Nat → Bool) : ∃ C X, MSteps kn both trio [] [10, 46, 46] C ∧ C 1 = some (.known X) ∧ deskP.run (evs X.A) = some (.dot 4 2) := by
  obtain ⟨C, s7, c1, _⟩ := desk_waits kn
  obtain ⟨C', S, _, h⟩ := gives_up (kn := kn) c1 rfl rfl (run_it rfl : both 1 _)
  exact ⟨_, _, s7.trans S, h, rfl⟩
end Many.Mixed.Desk
#print axioms Many.Mixed.Desk.desk_true
#print axioms Many.Mixed.Desk.called_in
#print axioms Many.Mixed.Desk.desk_can
#print axioms Many.Mixed.Desk.desk_goes_on
