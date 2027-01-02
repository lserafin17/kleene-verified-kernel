-- SPDX-License-Identifier: Apache-2.0
/-
  **The desk calls in everybody who knocks**: whoever has knocked at the server of `Desk.lean` is called in after a bounded number of turns, and has the desk's window for himself then, on every run on which the desk isn't forgotten (`Watched` in `Ward.lean`), **whoever the other programs are and whatever they do**.

  `DeskAmong.lean` says that what the desk writes behind a letter was said by the process with that letter, and that nobody can disturb it while it waits for one process.  It says nothing about when somebody is called in.  Here is when.
  The desk goes through 16 numbers.  For each one that has knocked it makes at most 70 calls of the kernel: it says that only this process may send it messages, and knocks back; `msg_wait` opens the window, looks 64 times, and closes it; and two characters.  Then a line ends, and it asks who has knocked.  So there are at most 2175 calls until the window is open for somebody who has knocked (`rank_most`), in the worst case: it has just been told of all 16 processes when the knock comes, and nobody else says anything.
  Others can't make this number bigger: a message into its window, which only one process can send at a time, only makes it shorter, and a round has 16 places however many knock.

  If the desk wants to call somebody in, and the kernel says that there is no process with this number, he isn't called in.  That this is so, and not only said, is known here (`Shift.names`): then there was such a moment of the run (`Vacant`).

  And whoever is called in has time (`has_time`): the window stays open for him until his message has come, or he has had 64 turns, if he doesn't sleep.  For this the order of turns matters: when the desk has looked, everybody else who is awake has his turn before the desk has one again (`Sharing` in `Ward.lean`).

  Main theorems: called_soon, has_time.  `asm/KernelCalls.lean` has them for the kernel in the finished file.
-/
import Vigil
import DeskAmong
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option autoImplicit false
set_option linter.deprecated false
namespace Many.Mixed.Desk
open MIR.Locks (Proto)
open MIR.Desk
open Many.Library (Call Fn Box Able Prog evs evOf)
open Many.Mixed
open Machine (Word)
open OneCpu (W)

/-! ## How many calls -/
/-- the process `x` comes behind `c` in the line `w` -/
def Later (w c x : Nat) : Prop := c < x ∧ x < 16 ∧ w / 2 ^ x % 2 = 1
/-- **The process `x` is on the desk's own list**: it has been told that `x` has knocked, and its window hasn't been open for `x` since.  `sh`: its window is closed -/
def owes (sh : Prop) : DSt → Nat → Prop
  | .at_ w c, x => c ≤ x ∧ x < 16 ∧ w / 2 ^ x % 2 = 1
  | .named w c, x => x = c ∨ Later w c x
  | .wait w c, x => x = c ∧ sh ∨ Later w c x
  | .dot w c, x | .say w c _, x | .word w c _, x => Later w c x
  | _, _ => False
/-- how many calls of the kernel `msg_wait` still makes: to open the window, 64 looks, and to close it; or the looks that are left, and that one -/
def inn (X : Guest) : Nat := match X.box with | .shut => 66 | _ => X.left + 1
/-- how many calls the desk makes until it is done with the number at which it is, if this has knocked -/
def rest (h : Nat) : DSt → Nat
  | .at_ _ _ => 70 | .named _ _ => 69 | .wait _ _ => h + 2 | .say _ _ _ => 2 | .dot _ _ | .word _ _ _ => 1 | _ => 0
/-- how many until its window is open for the process `x`, which it has been told of -/
def far (h : Nat) : DSt → Nat → Nat
  | .at_ _ c, x => 70 * (x - c) + 3
  | .named w c, x => if x = c then 2 else rest h (.named w c) + 70 * (x - (c + 1)) + 3
  | .wait w c, x => if x = c then 1 else rest h (.wait w c) + 70 * (x - (c + 1)) + 3
  | .dot _ c, x | .word _ c _, x => 1 + 70 * (x - (c + 1)) + 3
  | .say _ c _, x => 2 + 70 * (x - (c + 1)) + 3
  | _, _ => 0
/-- how many until it asks who has knocked, without this question -/
def round (h : Nat) : DSt → Nat
  | .line => 1
  | .ask => 0
  | .at_ _ c => 70 * (16 - c) + 1
  | .named w c => rest h (.named w c) + 70 * (15 - c) + 1
  | .wait w c => rest h (.wait w c) + 70 * (15 - c) + 1
  | .dot _ c | .word _ c _ => 1 + 70 * (15 - c) + 1
  | .say _ c _ => 2 + 70 * (15 - c) + 1
/-- **The window is open for `x` after at most `k` calls of the desk**: it has been told of `x`; or `x` is in its notes `b`.  `n` is its lag, `h` what `msg_wait` still has to do -/
def Rank (sh : Prop) (h : Nat) (s : DSt) (b x n k : Nat) : Prop := owes sh s x ∧ far h s x ≤ k ∨ b.testBit x = true ∧ round h s + n + 70 * x + 4 ≤ k
/-- one number further -/
theorem rank_go {sh : Prop} {w c b x k h : Nat} (lc : c < 16) (r : Later w c x ∧ 70 * (x - (c + 1)) + 3 ≤ k ∨ b.testBit x = true ∧ 70 * (15 - c) + 1 + 70 * x + 4 ≤ k) : Rank sh h (go w (c + 1)) b x 0 k := by
  rcases r with ⟨⟨l, l2, o⟩, r⟩ | ⟨o, r⟩
  · refine .inl ?_
    unfold go; rw [if_pos (by omega)]
    exact ⟨⟨l, l2, o⟩, r⟩
  · refine .inr ⟨o, ?_⟩
    unfold go; split
    · show 70 * (16 - (c + 1)) + 1 + 0 + 70 * x + 4 ≤ k; omega
    · show 1 + 0 + 70 * x + 4 ≤ k; omega
/-- **Each call of its compiled code brings it nearer**, for all calls but the question who has knocked; if it is `msg_only` for `x`, then only if the answer is 0.  `h`: what `msg_wait` still had to do, if it was this function; its window is closed afterwards -/
theorem rank_next {sh : Prop} {s s' : DSt} {e : Call} {b b' x k h : Nat} (sm : s.Small) (x16 : x < 16) (n : deskP.next s (evOf e) = some s') (n1 : e.fn ≠ .hear) (w : sh ↔ e.fn ≠ .wait) (h1 : 1 ≤ h) (r : Rank sh h s b x 0 (k + 1)) (bs : b.testBit x = true → b'.testBit x = true) :
    (e.fn = .only ∧ e.a = x ∧ e.r ≠ 0) ∨ Rank True 66 s' b' x 0 k := by
  obtain ⟨f, a, d, r0⟩ := e
  have bs' : ∀ {P : Prop}, b.testBit x = true ∧ P → b'.testBit x = true ∧ P := fun h => ⟨bs h.1, h.2⟩
  cases f <;> first | exact absurd rfl n1 | skip
  all_goals cases s
  all_goals first | (exfalso; cases n; done) | skip
  · -- a line ends
    change (if _ then some DSt.ask else none) = some s' at n
    split at n <;> cases n
    rcases r with ⟨o, _⟩ | ⟨o, r⟩
    · exact o.elim
    · refine .inr (.inr ⟨bs o, ?_⟩)
      have r : 1 + 0 + 70 * x + 4 ≤ k + 1 := r
      show 0 + 0 + 70 * x + 4 ≤ k; omega
  · -- nobody with this number
    rename_i w' c
    change (if _ then some (go w' (c + 1)) else none) = some s' at n
    split at n <;> cases n
    rename_i nb
    have lc : c < 16 := sm
    refine .inr (rank_go lc ?_)
    rcases r with ⟨⟨o1, o2, o3⟩, r⟩ | ⟨o, r⟩
    · have ne : x ≠ c := fun e => nb.2 (e ▸ o3)
      have r : 70 * (x - c) + 3 ≤ k + 1 := r
      exact .inl ⟨⟨by omega, o2, o3⟩, by omega⟩
    · have r : 70 * (16 - c) + 1 + 0 + 70 * x + 4 ≤ k + 1 := r
      exact .inr ⟨bs o, by omega⟩
  · -- a dot
    rename_i w' c
    change (if _ then some (go w' (c + 1)) else none) = some s' at n
    split at n <;> cases n
    have lc : c < 16 := sm
    refine .inr (rank_go lc ?_)
    rcases r with ⟨o, r⟩ | ⟨o, r⟩
    · have r : 1 + 70 * (x - (c + 1)) + 3 ≤ k + 1 := r
      exact .inl ⟨o, by omega⟩
    · have r : 1 + 70 * (15 - c) + 1 + 0 + 70 * x + 4 ≤ k + 1 := r
      exact .inr ⟨bs o, by omega⟩
  · -- a letter
    rename_i w' c y
    change (if _ then some (DSt.word w' c y) else none) = some s' at n
    split at n <;> cases n
    refine .inr ?_
    rcases r with ⟨o, r⟩ | ⟨o, r⟩
    · have r : 2 + 70 * (x - (c + 1)) + 3 ≤ k + 1 := r
      exact .inl ⟨o, by show 1 + 70 * (x - (c + 1)) + 3 ≤ k; omega⟩
    · have r : 2 + 70 * (15 - c) + 1 + 0 + 70 * x + 4 ≤ k + 1 := r
      exact .inr ⟨bs o, by show 1 + 70 * (15 - c) + 1 + 0 + 70 * x + 4 ≤ k; omega⟩
  · -- a word
    rename_i w' c y
    change (if _ then some (go w' (c + 1)) else none) = some s' at n
    split at n <;> cases n
    have lc : c < 16 := sm.1
    refine .inr (rank_go lc ?_)
    rcases r with ⟨o, r⟩ | ⟨o, r⟩
    · have r : 1 + 70 * (x - (c + 1)) + 3 ≤ k + 1 := r
      exact .inl ⟨o, by omega⟩
    · have r : 1 + 70 * (15 - c) + 1 + 0 + 70 * x + 4 ≤ k + 1 := r
      exact .inr ⟨bs o, by omega⟩
  · -- it is called in
    rename_i w' c
    change (if ((a : Nat) : Int) = c then some (DSt.wait w' c) else none) = some s' at n
    split at n <;> cases n
    refine .inr ?_
    rcases r with ⟨o, r⟩ | ⟨o, r⟩
    · refine .inl ⟨o.imp (fun o => ⟨o, trivial⟩) id, ?_⟩
      have r : (if x = c then 2 else 69 + 70 * (x - (c + 1)) + 3) ≤ k + 1 := r
      show (if x = c then 1 else 66 + 2 + 70 * (x - (c + 1)) + 3) ≤ k
      split at r <;> rename_i e
      · rw [if_pos e]; omega
      · rw [if_neg e]; omega
    · have r : 69 + 70 * (15 - c) + 1 + 0 + 70 * x + 4 ≤ k + 1 := r
      exact .inr ⟨bs o, by show 66 + 2 + 70 * (15 - c) + 1 + 0 + 70 * x + 4 ≤ k; omega⟩
  · -- only `c` may speak
    rename_i w' c
    change (if ((a : Nat) : Int) = c ∧ w' / 2 ^ c % 2 = 1 then some (if ((r0 : Nat) : Int) = 0 then DSt.named w' c else .dot w' c) else none) = some s' at n
    split at n <;> cases n
    rename_i nb
    have ac : a = c := by have := nb.1; omega
    have lc : c < 16 := sm
    by_cases z : ((r0 : Nat) : Int) = 0
    · rw [if_pos z]
      refine .inr ?_
      rcases r with ⟨⟨o1, o2, o3⟩, r⟩ | ⟨o, r⟩
      · have r : 70 * (x - c) + 3 ≤ k + 1 := r
        by_cases e : x = c
        · exact .inl ⟨.inl e, by show (if x = c then 2 else _) ≤ k; rw [if_pos e]; omega⟩
        · exact .inl ⟨.inr ⟨by omega, o2, o3⟩, by show (if x = c then 2 else 69 + 70 * (x - (c + 1)) + 3) ≤ k; rw [if_neg e]; omega⟩
      · have r : 70 * (16 - c) + 1 + 0 + 70 * x + 4 ≤ k + 1 := r
        exact .inr ⟨bs o, by show 69 + 70 * (15 - c) + 1 + 0 + 70 * x + 4 ≤ k; omega⟩
    · rw [if_neg z]
      by_cases e : a = x
      · exact .inl ⟨rfl, e, fun h => z (by have h : r0 = 0 := h; omega)⟩
      refine .inr ?_
      rcases r with ⟨⟨o1, o2, o3⟩, r⟩ | ⟨o, r⟩
      · have r : 70 * (x - c) + 3 ≤ k + 1 := r
        exact .inl ⟨⟨by omega, o2, o3⟩, by show 1 + 70 * (x - (c + 1)) + 3 ≤ k; omega⟩
      · have r : 70 * (16 - c) + 1 + 0 + 70 * x + 4 ≤ k + 1 := r
        exact .inr ⟨bs o, by show 1 + 70 * (15 - c) + 1 + 0 + 70 * x + 4 ≤ k; omega⟩
  · -- it has waited
    rename_i w' c
    have ns : ¬ sh := fun h => w.1 h rfl
    change (if _ then some (if ((r0 : Nat) : Int) < 256 then DSt.say w' c ((r0 : Nat) : Int).toNat else .dot w' c) else none) = some s' at n
    split at n
    rotate_left
    · cases n
    obtain rfl := Option.some.inj n
    refine .inr ?_
    have r : Later w' c x ∧ h + 2 + 70 * (x - (c + 1)) + 3 ≤ k + 1 ∨ b.testBit x = true ∧ h + 2 + 70 * (15 - c) + 1 + 0 + 70 * x + 4 ≤ k + 1 := by
      rcases r with ⟨o | o, r⟩ | r
      · exact absurd o.2 ns
      · have r : (if x = c then 1 else h + 2 + 70 * (x - (c + 1)) + 3) ≤ k + 1 := r
        rw [if_neg (by have := o.1; omega)] at r; exact .inl ⟨o, r⟩
      · exact .inr r
    split
    · rcases r with ⟨o, r⟩ | ⟨o, r⟩
      · exact .inl ⟨o, by show 2 + 70 * (x - (c + 1)) + 3 ≤ k; omega⟩
      · exact .inr ⟨bs o, by show 2 + 70 * (15 - c) + 1 + 0 + 70 * x + 4 ≤ k; omega⟩
    · rcases r with ⟨o, r⟩ | ⟨o, r⟩
      · exact .inl ⟨o, by show 1 + 70 * (x - (c + 1)) + 3 ≤ k; omega⟩
      · exact .inr ⟨bs o, by show 1 + 70 * (15 - c) + 1 + 0 + 70 * x + 4 ≤ k; omega⟩
/-- the question who has knocked: whoever is in the notes is on its own list now -/
theorem rank_hear {sh : Prop} {s s' : DSt} {b b' x k h : Nat} (x16 : x < 16) (n : deskP.next s (evOf ⟨.hear, 0, 0, b⟩) = some s') (r : Rank sh h s b x 0 (k + 1)) : Rank True 66 s' b' x 0 k := by
  cases s with
  | ask =>
    cases n
    rcases r with ⟨o, _⟩ | ⟨o, r⟩
    · exact o.elim
    · refine .inl ⟨⟨Nat.zero_le _, x16, ?_⟩, ?_⟩
      · rwa [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq] at o
      · have r : 0 + 0 + 70 * x + 4 ≤ k + 1 := r
        show 70 * (x - 0) + 3 ≤ k; omega
  | _ => cases n
/-- a call inside of `msg_wait`, after which its window is open: it has one look less, or, if the window was closed, all 64 of them -/
theorem rank_look {sh : Prop} {w c b x k h h' : Nat} (lt : h' + 1 ≤ h) (r : Rank sh h (.wait w c) b x 0 (k + 1)) : x = c ∧ sh ∨ Rank False h' (.wait w c) b x 0 k := by
  rcases r with ⟨o | o, r⟩ | ⟨o, r⟩
  · exact .inl o
  · have ne : x ≠ c := by have := o.1; omega
    have r : (if x = c then 1 else h + 2 + 70 * (x - (c + 1)) + 3) ≤ k + 1 := r
    rw [if_neg ne] at r
    exact .inr (.inl ⟨.inr o, by show (if x = c then 1 else h' + 2 + 70 * (x - (c + 1)) + 3) ≤ k; rw [if_neg ne]; omega⟩)
  · have r : h + 2 + 70 * (15 - c) + 1 + 0 + 70 * x + 4 ≤ k + 1 := r
    exact .inr (.inr ⟨o, by show h' + 2 + 70 * (15 - c) + 1 + 0 + 70 * x + 4 ≤ k; omega⟩)
/-- **At most 2175 calls**, wherever the desk is -/
theorem rank_most {sh : Prop} {s : DSt} {b x n h : Nat} (sm : s.Small) (x16 : x < 16) (h66 : h ≤ 66) (ln : n ≤ 2) (l0 : n ≠ 0 → s = .line ∨ s = .ask) (l : b.testBit x = true ∨ owes sh s x) : Rank sh h s b x n 2175 := by
  rcases l with l | l
  · refine .inr ⟨l, ?_⟩
    by_cases z : n = 0
    · subst z
      cases s with
      | line => show 1 + 0 + 70 * x + 4 ≤ 2175; omega
      | ask => show 0 + 0 + 70 * x + 4 ≤ 2175; omega
      | at_ w c => show 70 * (16 - c) + 1 + 0 + 70 * x + 4 ≤ 2175; omega
      | named w c => show 69 + 70 * (15 - c) + 1 + 0 + 70 * x + 4 ≤ 2175; omega
      | wait w c => show h + 2 + 70 * (15 - c) + 1 + 0 + 70 * x + 4 ≤ 2175; omega
      | dot w c => show 1 + 70 * (15 - c) + 1 + 0 + 70 * x + 4 ≤ 2175; omega
      | say w c y => show 2 + 70 * (15 - c) + 1 + 0 + 70 * x + 4 ≤ 2175; omega
      | word w c y => show 1 + 70 * (15 - c) + 1 + 0 + 70 * x + 4 ≤ 2175; omega
    · rcases l0 z with rfl | rfl
      · show 1 + n + 70 * x + 4 ≤ 2175; omega
      · show 0 + n + 70 * x + 4 ≤ 2175; omega
  · refine .inl ⟨l, ?_⟩
    cases s with
    | at_ w c => show 70 * (x - c) + 3 ≤ 2175; omega
    | named w c => show (if x = c then 2 else 69 + 70 * (x - (c + 1)) + 3) ≤ 2175; split <;> omega
    | wait w c => show (if x = c then 1 else h + 2 + 70 * (x - (c + 1)) + 3) ≤ 2175; split <;> omega
    | dot w c => show 1 + 70 * (x - (c + 1)) + 3 ≤ 2175; omega
    | say w c y => show 2 + 70 * (x - (c + 1)) + 3 ≤ 2175; omega
    | word w c y => show 1 + 70 * (x - (c + 1)) + 3 ≤ 2175; omega
    | _ => exact l.elim
/-- whoever is on a list is a process with a number below 16 -/
theorem owes_lt {sh : Prop} {s : DSt} {x : Nat} (sm : s.Small) (h : owes sh s x) : x < 16 := by
  cases s with
  | at_ => exact h.2.1
  | named w c => have sm : c < 16 := sm; exact h.elim (fun e => e ▸ sm) fun h => h.2.1
  | wait w c => have sm : c < 16 := sm; exact h.elim (fun e => e.1 ▸ sm) fun h => h.2.1
  | dot => exact h.2.1
  | say => exact h.2.1
  | word => exact h.2.1
  | _ => exact h.elim

/-! ## What the protocol says about its calls -/
section
variable {kn : Nat → Bool} {p : Nat → Prog} {pp : Nat} {P : Prog}
/-- one more call is one more step of the protocol -/
theorem nx {A : List Call} {e : Call} {s : DSt} (r : deskP.run (evs A) = some s) (h : deskP.Ok (evs (A ++ [e]))) : ∃ s', deskP.next s (evOf e) = some s' ∧ deskP.run (evs (A ++ [e])) = some s' := by
  obtain ⟨s', h⟩ := h
  obtain ⟨s0, h0, n⟩ := run_snoc h
  cases h0.symm.trans r
  exact ⟨s', n, h⟩
/-- **It calls only functions that come to an end by themselves**, and `knocks` -/
theorem only_clerk (H : Able P.l P.rd P.wr P.B) (ok : ∀ {A}, (∃ z, P.B A z) → deskP.Ok (evs A)) : Clerk P := fun {A z f} b => by
  obtain ⟨_, r'⟩ := Many.Library.returns z (W 0)
  have h := ok ⟨_, H.call f b (Fn.zero f) r'⟩
  obtain ⟨s0, a⟩ := ok ⟨_, b⟩
  obtain ⟨s', n, _⟩ := nx a h
  cases f <;> first | rfl | (exfalso; cases s0 <;> cases n)
/-- it is inside of `knocks` only when it has to ask -/
theorem at_hear (H : Able P.l P.rd P.wr P.B) (ok : ∀ {A}, (∃ z, P.B A z) → deskP.Ok (evs A)) {A : List Call} {s : DSt} (r : deskP.run (evs A) = some s) (b : ∃ z, P.B A (z, W Fn.hear.adr)) : s = .ask := by
  obtain ⟨z, b⟩ := b
  obtain ⟨_, r'⟩ := Many.Library.returns z (W 0)
  have h := ok ⟨_, H.call .hear b (Fn.zero .hear) r'⟩
  obtain ⟨s', n, _⟩ := nx r h
  cases s with
  | ask => rfl
  | _ => cases n
/-- it waits only for somebody that it has called in, and with 64 looks -/
theorem at_wait {A : List Call} {s : DSt} {n : Nat} (r : deskP.run (evs A) = some s) (h : deskP.Ok (evs (A ++ [⟨.wait, n, 0, 0⟩]))) : n = 64 ∧ ∃ w c, s = .wait w c := by
  obtain ⟨s', h, _⟩ := nx r h
  cases s with
  | wait w c =>
    change (if ((n : Nat) : Int) = 64 then _ else none) = some s' at h
    split at h
    · exact ⟨by omega, w, c, rfl⟩
    · cases h
  | _ => cases h
/-- such a program, if it is the desk, is somewhere in its protocol, and if its window isn't closed for good, it waits there, with at most 64 looks left -/
theorem at_tended {S0 : Solo.View} {q n : Nat} {a : Sight} {C : Town} {X : Guest} (Y : Stock kn p) (ok : ∀ {A}, Poss p pp A → deskP.Ok (evs A)) (H : Tended kn p S0 q a C X n) (k : X.k = pp) :
    ∃ s, deskP.run (evs X.A) = some s ∧ (X.box ≠ .shut → X.left ≤ 64 ∧ ∃ w c, s = .wait w c) := by
  subst k
  obtain ⟨T, _, V⟩ := H.ward
  obtain ⟨s, r⟩ : deskP.Ok (evs X.A) := V.poss.elim (fun h => ⟨.line, by rw [h]; rfl⟩) ok
  refine ⟨s, r, fun h => ?_⟩
  obtain ⟨_, l, h⟩ := (V.waiting Y).resolve_left h
  obtain ⟨e, h⟩ := at_wait r (ok (h 0 (by decide)))
  exact ⟨by omega, h⟩

/-! ## The desk calls in -/
/-- **The process `c` is on the list of the desk `q`**: the kernel has noted that it has knocked, and the desk hasn't asked since; or the desk has been told, and its window hasn't been open for `c` since -/
def Listed (pp : Nat) (C : Town) (B : Notes) (q c : Nat) : Prop := ∃ X s, C q = some (.known X) ∧ X.k = pp ∧ deskP.run (evs X.A) = some s ∧ ((B q).testBit c = true ∨ owes (X.box = .shut) s c)
/-- **The desk `q` has called in the process `c`, and its window is open**, with all 64 looks left.  While it waits, nobody else can use this window or do anything else to the desk (`called_in` in `DeskAmong.lean`) -/
def Invited (pp : Nat) (C : Town) (q c : Nat) : Prop := ∃ X w, C q = some (.known X) ∧ X.k = pp ∧ deskP.run (evs X.A) = some (.wait w c) ∧ X.box = .open_ ∧ X.left = 64
/-- **at one of the moments from `i0` to `i` at which somebody has his turn, no process has the number `c`** -/
def Vacant (s : Nat → Sight) (run : Nat → Nat → Prop) (c i0 i : Nat) : Prop := ∃ m, i0 ≤ m ∧ m ≤ i ∧ (∃ x, run m x) ∧ (s m).net c = none
variable {S0 : Solo.View} {q K L c : Nat} {s : Nat → Sight} {run : Nat → Nat → Prop} {w : Nat → Deed} {t : Nat → Nat} {C0 : Town} {B0 : Notes} {i0 : Nat}
/-- at the moment `i`, not before `i0`: steps of anybody lead there from `C0`; `q` is the desk, and its window is open for `c` after at most `k` calls -/
def Near_ (kn : Nat → Bool) (p : Nat → Prog) (pp : Nat) (S0 : Solo.View) (C0 : Town) (B0 : Notes) (q c : Nat) (s : Nat → Sight) (i0 k i : Nat) : Prop :=
  i0 ≤ i ∧ ∃ I O C X n st, NSteps kn (Poss p) C0 B0 I O C (s i).who ∧ Tended kn p S0 q (s i) C X n ∧ X.k = pp ∧ deskP.run (evs X.A) = some st ∧ Rank (X.box = .shut) (inn X) st ((s i).who q) c n k
/-- at the moment `i`: steps of anybody lead there from `C0`, and the desk `q` has just opened its window for `c`, or nobody had this number at some moment since `i0` -/
def Done (kn : Nat → Bool) (p : Nat → Prog) (pp : Nat) (S0 : Solo.View) (C0 : Town) (B0 : Notes) (q c : Nat) (s : Nat → Sight) (run : Nat → Nat → Prop) (i0 i : Nat) : Prop :=
  ∃ I O C X n, NSteps kn (Poss p) C0 B0 I O C (s i).who ∧ Tended kn p S0 q (s i) C X n ∧ X.k = pp ∧ (Invited pp C q c ∨ Vacant s run c i0 i)
theorem inn_shut {X : Guest} (h : X.box = .shut) : inn X = 66 := by unfold inn; rw [h]
theorem inn_left {X : Guest} (h : X.box ≠ .shut) : inn X = X.left + 1 := by unfold inn; split; exact absurd ‹_› h; rfl
theorem Rank.same {sh sh' : Prop} {h h' : Nat} {st : DSt} {b b' x n k : Nat} (r : Rank sh h st b x n k) (e : sh ↔ sh') (eh : h = h') (bs : b.testBit x = true → b'.testBit x = true) : Rank sh' h' st b' x n k := by
  subst eh
  rw [show sh' = sh from (propext e).symm]
  exact r.imp id fun ⟨a, l⟩ => ⟨bs a, l⟩
variable (Y : Stock kn p) (ro : ∀ a, S0.wr a = false) (only : ∀ {k}, kn k = true → Clerk (p k)) (ok : ∀ {A}, Poss p pp A → deskP.Ok (evs A))
include Y ro only ok
/-- **The desk is always on its way to a call that brings it nearer to `c`** -/
theorem desk_course (c16 : c < 16) (k : Nat) : Course L s run w t q (Near_ kn p pp S0 C0 B0 q c s i0 (k + 1)) fun j => Done kn p pp S0 C0 B0 q c s run i0 j ∨ Near_ kn p pp S0 C0 B0 q c s i0 k j where
  there := by
    rintro i ⟨_, I, O, C, X, n, st, g, H, rfl, r, rk⟩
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
    rintro i j x d ⟨le, I, O, C, X, n, st, g, H, k, r, rk⟩ _ ne nn sh
    obtain ⟨I', O', C', X', g', H', hx⟩ := H.other Y ro sh ne
    obtain ⟨_, s', _⟩ := sh.acts
    obtain ⟨k', ea, _, _, el, _, eb⟩ := hx.same
    refine ⟨Nat.le_trans le (Nat.le_of_lt nn.lt), _, _, C', X', n, st, g.trans g', H', k'.trans k, by rw [ea]; exact r, rk.same eb.symm ?_ (s'.keeps ne)⟩
    by_cases h : X.box = .shut
    · rw [inn_shut h, inn_shut (eb.2 h)]
    · rw [inn_left h, inn_left fun h' => h (eb.1 h'), el]
  own := by
    rintro i j ⟨le, I, O, C, X, n, st, g, H, k, r, rk⟩ _ nn nc sh
    obtain ⟨e, H'⟩ := H.own Y ro sh nc
    exact ⟨Nat.le_trans le (Nat.le_of_lt nn.lt), I, O, C, X, n, st, by rw [e]; exact g, H', k, r, by rw [e]; exact rk⟩
  call := by
    rintro i j ⟨le, I, O, C, X, n, st, g, H, rfl, r, rk⟩ rq nn _ sh
    have le' := Nat.le_trans le (Nat.le_of_lt nn.lt)
    obtain ⟨i', o', C', X', n', g', H', k', h⟩ := H.call Y only sh
    obtain ⟨T, t, V⟩ := H.ward
    have A := Y.able V.k
    have gg := g.snoc g'
    rcases h with ⟨rfl, _, e, rfl⟩ | ⟨rfl, _, z, h⟩ | @⟨m, rfl, rfl, bx, rfl, ew, po⟩ | ⟨rfl, rfl, bx, l0, rfl, ew⟩ | @⟨e, rfl, rfl, ea, bx', _, h, hw, ho, po⟩
    · -- it has got a page, or has asked for sleep
      refine .inr ⟨le', _, _, C', X', n', st, gg, H', rfl, r, ?_⟩
      rcases rk with ⟨o, _⟩ | ⟨o, l⟩
      · exfalso
        rcases (V.lag.2 (by omega)).2 with h | ⟨_, h⟩
        · rw [h] at r; cases r; exact o
        · rw [at_hear A ok r h] at o; exact o
      · exact .inr ⟨by rw [e]; exact o, by omega⟩
    · -- nobody has knocked: that isn't so
      exfalso
      obtain rfl := at_hear A ok r h
      rcases rk with ⟨o, _⟩ | ⟨o, _⟩
      · exact o
      · rw [z, Nat.zero_testBit] at o; cases o
    · -- it opens its window
      obtain ⟨rfl, w', c', rfl⟩ := at_wait r (ok (po 0 (by decide)))
      rcases rank_look (h' := 65) (by rw [inn_shut bx]; exact Nat.le_refl _) rk with ⟨rfl, _⟩ | rk'
      · exact .inl ⟨_, _, C', _, 0, gg, H', rfl, .inl ⟨_, w', H'.here, rfl, r, rfl, rfl⟩⟩
      · exact .inr ⟨le', _, _, C', _, 0, _, gg, H', rfl, r, rk'.same ⟨False.elim, fun h => by cases h⟩ rfl (by rw [ew]; exact id)⟩
    · -- it has had its turn, and has looked
      obtain ⟨_, _, h⟩ := (V.waiting Y).resolve_left bx
      obtain ⟨_, w', c', rfl⟩ := at_wait r (ok (h 0 (by decide)))
      rcases rank_look (h' := X.left) (by rw [inn_left bx]; exact Nat.le_refl _) rk with ⟨_, h⟩ | rk'
      · exact absurd h bx
      · exact .inr ⟨le', _, _, C', _, 0, _, gg, H', rfl, r, rk'.same ⟨False.elim, fun h => bx h⟩ (by rw [inn_left (X := { X with left := X.left - 1 }) bx]; show X.left = X.left - 1 + 1; omega) (by rw [ew]; exact id)⟩
    · -- a call of its compiled code
      have po : deskP.Ok (evs (X.A ++ [e])) := by rw [← ea]; exact ok po
      obtain ⟨st', nxt, r'⟩ := nx r po
      have sm := desk_small r
      have next_ : Rank True 66 st' ((s j).who q) c 0 k → Near_ kn p X.k S0 C0 B0 q c s i0 k j := fun rk' => ⟨le', _, _, C', X', 0, st', gg, H', k', by rw [ea]; exact r', rk'.same ⟨fun _ => bx', fun _ => trivial⟩ (inn_shut bx').symm id⟩
      by_cases hr : e.fn = .hear
      · obtain ⟨_, er⟩ := h.resolve_right fun h => h.1 hr
        have ee : evOf e = evOf ⟨.hear, 0, 0, (s i).who q⟩ := by
          obtain ⟨f, a, b, r0⟩ := e
          dsimp only at hr er; subst hr er; rfl
        rw [ee] at nxt
        exact .inr (next_ (rank_hear c16 nxt rk))
      · obtain ⟨_, bs⟩ := h.resolve_left fun h => hr h.1
        have h1 : 1 ≤ inn X := by unfold inn; split <;> omega
        rcases rank_next sm c16 nxt hr ⟨fun h h' => hw.2 h' h, fun h => Classical.byContradiction fun n => h (hw.1 n)⟩ h1 rk (bs c) with ⟨f, a, r0⟩ | rk'
        · -- nobody has this number
          have gone := (ho f).resolve_left r0
          rw [a] at gone
          exact .inl ⟨_, _, C', X', 0, gg, H', k', .inr ⟨i, le, Nat.le_of_lt nn.lt, ⟨q, rq⟩, gone⟩⟩
        · exact .inr (next_ rk')
/-- **Whoever is on the desk's list is called in**, and has the desk's window for himself, after at most `16 * 2175 (K + 1)` turns of anybody, on every run on which the desk isn't forgotten, whoever the other programs are and whatever they do; unless at some moment in between nobody has his number -/
theorem called_soon (F : Watched q K L s run w t) {i n : Nat} {C : Town} {X : Guest} (H : Tended kn p S0 q (s i) C X n) (k : X.k = pp) (l : Listed pp C (s i).who q c) (rx : ∃ x, run i x) (big : t i + 2175 * (16 * (K + 1)) < L) :
    ∃ j, i ≤ j ∧ (∃ x, run j x) ∧ t j ≤ t i + 2175 * (16 * (K + 1)) ∧ Done kn p pp S0 C (s i).who q c s run i j := by
  obtain ⟨st, r, wt⟩ := at_tended Y ok H k
  obtain ⟨X', st', x', _, r', l⟩ := l
  cases H.here.symm.trans x'
  cases r.symm.trans r'
  subst k
  obtain ⟨T, t', V⟩ := H.ward
  have A := Y.able V.k
  have sm := desk_small r
  have c16 : c < 16 := by
    rcases l with l | l
    · refine Classical.byContradiction fun h => ?_
      have := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (H.fit q).1 (Nat.pow_le_pow_right (by decide) (show 16 ≤ c by omega)))
      rw [l] at this; cases this
    · exact owes_lt sm l
  have lag := V.lag
  have h66 : inn X ≤ 66 := by
    by_cases h : X.box = .shut
    · rw [inn_shut h]; exact Nat.le_refl _
    · rw [inn_left h]; have := (wt h).1; omega
  refine F.ranks (Rank := Near_ kn p X.k S0 C (s i).who q c s i) (Goal := Done kn p X.k S0 C (s i).who q c s run i) ?_ (desk_course Y ro only ok c16) 2175 ⟨Nat.le_refl _, [], [], C, X, n, st, .nil, H, rfl, r, rank_most sm c16 h66 lag.1 (fun h => ?_) l⟩ rx big
  · rintro j ⟨_, _, _, _, X1, _, st', _, _, _, _, rk⟩
    exfalso
    rcases rk with ⟨o, h⟩ | ⟨_, h⟩
    · cases st' with
      | at_ w c' => have h : 70 * (c - c') + 3 ≤ 0 := h; omega
      | named w c' => have h : (if c = c' then 2 else 69 + 70 * (c - (c' + 1)) + 3) ≤ 0 := h; split at h <;> omega
      | wait w c' => have h : (if c = c' then 1 else inn X1 + 2 + 70 * (c - (c' + 1)) + 3) ≤ 0 := h; split at h <;> omega
      | dot w c' => have h : 1 + 70 * (c - (c' + 1)) + 3 ≤ 0 := h; omega
      | say w c' => have h : 2 + 70 * (c - (c' + 1)) + 3 ≤ 0 := h; omega
      | word w c' => have h : 1 + 70 * (c - (c' + 1)) + 3 ≤ 0 := h; omega
      | _ => exact o
    · omega
  · rcases (lag.2 h).2 with h | ⟨_, h⟩
    · rw [h] at r; cases r; exact .inl rfl
    · exact .inr (at_hear A ok r h)

/-! ## ... and who is called in has time -/
/-- a message of `c` has come into the window of `q`, at one of the moments from `i0` to `i` -/
def Came (s : Nat → Sight) (run : Nat → Nat → Prop) (q c i0 i : Nat) : Prop := ∃ m T, i0 ≤ m ∧ m ≤ i ∧ (∃ x, run m x) ∧ (s m).net q = some T ∧ T.len = 0 ∧ T.sender = c
/-- at the moment `i`: the desk still waits for `c`, in the same call, and nothing has come; and there are as many looks left as `c` has had turns less than 64 since `i0`, or one less, if the desk has just had its turn and `c` hasn't yet -/
def Waits_ (kn : Nat → Bool) (p : Nat → Prog) (pp : Nat) (S0 : Solo.View) (q c : Nat) (s : Nat → Sight) (run : Nat → Nat → Prop) (w : Nat → Deed) (i0 i : Nat) : Prop :=
  ∃ C X n m, Tended kn p S0 q (s i) C X n ∧ X.k = pp ∧ X.only = c ∧ X.box = .open_ ∧
    (Had run c q i0 m i ∧ 64 ≤ X.left + m ∨ ∃ h, i0 ≤ h ∧ h < i ∧ run h q ∧ w h = .call ∧ (∀ k, h < k → k ≤ i → ¬ run k q) ∧ Had run c q i0 m h ∧ 64 ≤ X.left + m + 1)
/-- **Who has been called in has time**: `i` is a moment at which the desk `q` has just opened its window for the process `c`, and `b` any later one.  If `c` hasn't ended or slept in between, then **the window is still open for it, or a message of `c` has come, or `c` has had 64 turns**, whoever the other programs are and whatever they do -/
theorem has_time (F : Watched q K L s run w t) (Sh : Sharing q L s run w t) {i n : Nat} {C : Town} {X : Guest} (H : Tended kn p S0 q (s i) C X n) (k : X.k = pp) (on : X.only = c) (c16 : c < 16) (cq : c ≠ q) (op : X.box = .open_) (l64 : X.left = 64) (rx : ∃ x, run i x) :
    ∀ {b}, i ≤ b → (∃ x, run b x) → t b + 1 < L → (∀ m, i ≤ m → m ≤ b → (∃ x, run m x) → (s m).net c ≠ none ∧ (s m).up c) →
      (∃ T, (s b).net q = some T ∧ T.len = 1 ∧ T.only = c) ∨ Came s run q c i b ∨ Had run c q i 64 b := by
  -- from one moment to the next one
  have key : ∀ (d : Nat) {m b : Nat}, b - m = d → i ≤ m → m ≤ b → (∃ x, run m x) → (∃ x, run b x) → t b + 1 < L → (∀ m, i ≤ m → m ≤ b → (∃ x, run m x) → (s m).net c ≠ none ∧ (s m).up c) → Waits_ kn p pp S0 q c s run w i m →
      Waits_ kn p pp S0 q c s run w i b ∨ Came s run q c i b ∨ Had run c q i 64 b := fun d => by
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro m b ed im mb ⟨x, rm⟩ rb big aw W
      by_cases e : m = b
      · subst e; exact .inl W
      have tm := F.mono mb
      obtain ⟨C, X, n, hm, H, kk, on, op, cnt⟩ := W
      obtain ⟨T, tq, V⟩ := H.ward
      have up : (s m).up q := V.awake.resolve_right fun ⟨_, h⟩ => by
        -- it waits for a message, and doesn't ask who has knocked
        subst kk
        obtain ⟨_, _, h'⟩ := (V.waiting Y).resolve_left (by rw [op]; nofun)
        obtain ⟨st, r, _⟩ := at_tended Y ok H rfl
        obtain rfl := at_hear (Y.able V.k) ok r h
        obtain ⟨_, _, _, e⟩ := at_wait r (ok (h' 0 (by decide)))
        cases e
      -- the next moment
      have goOn : ∀ {j}, m < j → j ≤ b → (∃ x, run j x) → Waits_ kn p pp S0 q c s run w i j ∨ Came s run q c i j ∨ Had run c q i 64 j → Waits_ kn p pp S0 q c s run w i b ∨ Came s run q c i b ∨ Had run c q i 64 b := fun {j} mj jb rj h => by
        rcases h with h | ⟨m', T, a1, a2, a3⟩ | h
        · exact ih (b - j) (by omega) rfl (by omega) jb rj rb big aw h
        · exact .inr (.inl ⟨m', T, a1, by omega, a3⟩)
        · exact .inr (.inr (h.mono jb))
      have before : ∀ {j}, (∀ k, m < k → k < j → ∀ x, ¬ run k x) → j ≤ b := fun {j} no => Nat.le_of_not_lt fun h => by obtain ⟨x, rb⟩ := rb; exact no b (by omega) h x rb
      -- `c` has had a turn, if the desk has one again
      have settle : ∀ {j h a : Nat} {X' : Guest}, j ≤ b → h < j → i ≤ h → run h q → w h = .call → (∀ k, h < k → k < j → ¬ run k q) → Had run c q i a h → 64 ≤ X'.left + a + 1 →
          (∃ a', Had run c q i a' j ∧ 64 ≤ X'.left + a') ∨ ∃ h, i ≤ h ∧ h < j ∧ run h q ∧ w h = .call ∧ (∀ k, h < k → k ≤ j → ¬ run k q) ∧ Had run c q i a h ∧ 64 ≤ X'.left + a + 1 := fun {j h a X'} jb hj ih' rh wh no hd le => by
        by_cases rj : run j q
        · have tj := F.mono jb
          obtain ⟨a1, a2⟩ := aw h ih' (by omega) ⟨q, rh⟩
          obtain ⟨m1, l1, l2, r1⟩ := Sh hj (by omega) rh wh rj no cq a1 a2
          exact .inl ⟨a + 1, .succ hd (Nat.le_of_lt l1) r1 l2 rj (Nat.le_refl _), by omega⟩
        · refine .inr ⟨h, ih', hj, rh, wh, fun k k1 k2 => ?_, hd, le⟩
          by_cases e : k = j
          · subst e; exact rj
          · exact no k k1 (by omega)
      by_cases xq : x = q
      · -- the desk itself
        subst xq
        obtain ⟨hd, le⟩ : Had run c x i hm m ∧ 64 ≤ X.left + hm := cnt.resolve_right fun ⟨h, _, h1, _, _, no, _⟩ => no m h1 (Nat.le_refl _) rm
        have kw := V.good.known Y
        obtain ⟨_, T', tq', aa⟩ := F.awake (by omega) rm
        cases tq.symm.trans tq'
        obtain ⟨_, cl⟩ := V.toward Y only ro
        obtain ⟨j, d', lj, rj, no, fw, t0, sh⟩ := F.next rm (by omega) (fun e => absurd rfl e) fun _ => ⟨T, tq, kw, fun e => by
          have cs : T.v.calls := by rcases aa kw with h | h | h <;> first | exact h.2 | (rw [h] at e; cases e) | (rw [h.1] at e; cases e)
          exact ⟨(cl cs).1, fun g => by
            obtain ⟨n1, _⟩ := (cl cs).2 g
            have := (V.lag.2 (by omega)).1
            rw [op] at this; cases this⟩⟩
        have jb := before no
        refine goOn lj jb rj ?_
        obtain ⟨rfl, _⟩ := t0 rfl
        by_cases wc : w m = .call
        · rw [wc] at sh
          obtain ⟨_, _, C', X', n', _, H', k', h⟩ := H.call Y only sh
          rcases h with ⟨_, bx, _⟩ | ⟨_, bx, _⟩ | ⟨_, _, bx, _⟩ | ⟨_, rfl, _, l0, rfl, _⟩ | @⟨e, _, rfl, ea, bx', l0, _, _, _, _⟩
          · rw [op] at bx; cases bx
          · rw [op] at bx; cases bx
          · rw [op] at bx; cases bx
          · -- it has looked
            refine .inl ?_
            rcases settle (X' := { X with left := X.left - 1 }) (j := j) (h := m) jb lj im rm wc (fun k k1 k2 => no k k1 k2 x) hd (by show 64 ≤ X.left - 1 + hm + 1; omega) with ⟨a', h⟩ | h
            · exact ⟨C', _, 0, a', H', kk, on, op, .inl h⟩
            · exact ⟨C', _, 0, hm, H', kk, on, op, .inr h⟩
          · -- it has given up, and no look was left
            have := l0 op
            exact .inr (.inr ((hd.fewer (by omega)).mono (Nat.le_of_lt lj)))
        · obtain ⟨_, H'⟩ := H.own Y ro sh wc
          exact .inl ⟨C, X, n, hm, H', kk, on, op, .inl ⟨hd.mono (Nat.le_of_lt lj), le⟩⟩
      · -- somebody else
        obtain ⟨j, d', lj, rj, no, fw, _, sh⟩ := F.next rm (by omega) (fun _ => ⟨by rw [tq]; nofun, up⟩) fun e => absurd e xq
        have jb := before no
        refine goOn lj jb rj ?_
        obtain ⟨_, _, C', X', _, H', hx⟩ := H.other Y ro sh xq
        rcases hx with rfl | ⟨_, q', w', nb, rfl⟩
        · refine .inl ?_
          rcases cnt with ⟨hd, le⟩ | ⟨h, h0, h1, rh, wh, nh, hd, le⟩
          · exact ⟨C', _, n, hm, H', kk, on, op, .inl ⟨hd.mono (Nat.le_of_lt lj), le⟩⟩
          · rcases settle (X' := X') (j := j) jb (by omega) h0 rh wh (fun k k1 k2 => by
              by_cases e : k ≤ m
              · exact nh k k1 e
              · exact no k (by omega) k2 q) hd le with ⟨a', h⟩ | h
            · exact ⟨C', _, n, a', H', kk, on, op, .inl h⟩
            · exact ⟨C', _, n, hm, H', kk, on, op, .inr h⟩
        · -- a message has come, and it is from `c`
          obtain ⟨T', t', V'⟩ := H'.ward
          refine .inr (.inl ⟨j, T', by omega, Nat.le_refl _, rj, t', ?_, ?_⟩)
          · rcases V'.good.win Y with ⟨z, _⟩ | ⟨z, _⟩
            · exact z
            · cases z
          · rw [V'.who]
            exact Classical.byContradiction fun n => nb ⟨by omega, by rw [on]; exact Ne.symm n⟩
  intro b ib rb big aw
  refine (key (b - i) rfl (Nat.le_refl _) ib rx rb big aw ⟨C, X, n, 0, H, k, on, op, .inl ⟨.zero (Nat.le_refl _), by omega⟩⟩).imp (fun ⟨C, X, n, _, H, _, on, op, _⟩ => ?_) id
  obtain ⟨T, t, V⟩ := H.ward
  refine ⟨T, t, ?_, V.only.trans on⟩
  rcases V.good.win Y with ⟨_, n⟩ | ⟨_, l, _⟩
  · exact absurd op n
  · exact l
end
end Many.Mixed.Desk
#print axioms Many.Mixed.Desk.has_time
#print axioms Many.Mixed.Desk.called_soon
