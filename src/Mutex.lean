-- SPDX-License-Identifier: Apache-2.0
/-
  Mutual exclusion by a lock server: what the programs of `Locks.lean` do together, on the machine of calls of `Library.lean`.

  Nothing is used of the programs but their protocols (`Allowed`).  There is one first process, one lock server and up to 14 clients at a time; clients end, and others are started with their numbers, for ever.
  Main theorem: `lines_whole`: whatever the scheduler does, only whole lines are written, each by one process (`Whole`), though each letter is a call of its own.

    Part 1  what is to be shown                                    Part 3  the calls that the protocols allow
    Part 2  the lock server and its clients, as states of their    Part 4  every step of the machine of calls
            protocols (`Shop`: the invariant)

  The invariant: a client that writes, or has written and not given the lock back, or to which the answer has come and is still in its window, has the lock (`holds`); there is one at most; while there is one, the server knows it, and no message that gives the lock back is on its way.  The clients in the queue, together with the one whose message is still in the window of the server (`pend`), are all different, and each of them has asked and waits: so a message that comes to a client is always the answer, and the client needn't look at it.
-/
import Library
import Locks
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option autoImplicit false
set_option linter.deprecated false
namespace Many.Mutex
open MIR.Locks
open Many.Library

/-! ## Part 1. What is to be shown -/
/-- the line that the process with the number `i` writes: 20 times its letter (97 is `a`), and the end of the line -/
def line (i : Nat) : List Nat := List.replicate 20 (97 + i) ++ [10]
/-- **Only whole lines have been written**, one after the other, each by one process; of the last one perhaps only the beginning -/
def Whole (O : List Nat) : Prop := ∃ ids : List Nat, (∀ i ∈ ids, i < 16) ∧ O <+: ids.flatMap line
/-- the calls that the programs in the pages 0, 1 and 2 can make follow the protocols of Locks.lean -/
def Allowed : Nat → List Call → Prop
  | 0, A => starterP.Ok (evs A)
  | 1, A => keeperP.Ok (evs A)
  | 2, A => writerP.Ok (evs A)
  | _, _ => False

/-! ## Part 2. The lock server and its clients, as states of their protocols -/
/-- the process `x` is a client in the state `s` of its protocol, with its window in the state `b`; `tell x`: the first program still has to tell it who it is -/
inductive Cl (tell : Nat → Prop) (kk x : Nat) (b : Box) : WSt → Prop
  | new : (∀ w, b = .full w → w = x + 16 * kk) → ((∀ w, b ≠ .full w) → tell x) → Cl tell kk x b .new
  | ask {n} : b = .shut → Cl tell kk x b (.ask x kk n)
  | wait {n} : Cl tell kk x b (.wait x kk n)
  | hold {n i} : b = .shut → i ≤ 20 → Cl tell kk x b (.hold x kk n i)
  | free {n} : b = .shut → Cl tell kk x b (.free x kk n)
/-- it has the lock: it writes, or has to give it back, or the answer that says so has come -/
def holds : WSt → Box → Prop
  | .hold .., _ => True
  | .free .., _ => True
  | .wait .., b => ∃ w, b = .full w
  | _, _ => False
/-- what it has written of its line -/
def part (x : Nat) : WSt → List Nat
  | .hold _ _ _ i => List.replicate i (97 + x)
  | _ => []
/-- it has asked for the lock, and no answer has come -/
def Asks : WSt × Box → Prop
  | (.wait .., b) => ∀ w, b ≠ .full w
  | _ => False
/-- who waits according to the lock server -/
def KSt.line : KSt → List Nat
  | .idle _ l => l
  | .grant c l => c :: l
theorem line_settle : ∀ b l, KSt.line (settle b l) = l
  | true, _ => rfl
  | false, [] => rfl
  | false, _ :: _ => rfl
/-- the client whose question is still in the window of the lock server -/
def asks : Box → List Nat
  | .full m => if m < 16 then [m] else []
  | _ => []
/-- everybody who waits -/
def pend (kb : Box) (ks : KSt) : List Nat := asks kb ++ KSt.line ks
theorem pend_small {m ks} (h : m < 16) : pend (.full m) ks = m :: KSt.line ks := by
  show (if m < 16 then [m] else []) ++ _ = _
  rw [if_pos h]; rfl
theorem pend_big {m ks} (h : 16 ≤ m) : pend (.full m) ks = KSt.line ks := by
  show (if m < 16 then [m] else []) ++ _ = _
  rw [if_neg (by omega)]; rfl
abbrev Clients := Nat → Option (WSt × Box)
/-- **The invariant**: `ks`, `kb`: the lock server, its state and its window; `f`: the clients; `O`: what has been written -/
structure Shop (tell : Nat → Prop) (kk : Nat) (ks : KSt) (kb : Box) (f : Clients) (O : List Nat) : Prop where
  cl : ∀ {x s b}, f x = some (s, b) → x < 16 ∧ Cl tell kk x b s
  /-- the lock server waits for a message only when it has given the lock to the one that is next -/
  idle : kb ≠ .shut → ∃ h l, ks = .idle h l
  /-- those who wait are different clients, each of which has asked -/
  once : (pend kb ks).Nodup
  asked : ∀ {m}, m ∈ pend kb ks → ∃ c, f m = some c ∧ Asks c
  /-- while somebody has the lock, the server knows it, and no message is on its way that gives it back -/
  lock : ∀ {x s b}, f x = some (s, b) → holds s b → (∃ l, ks = .idle true l) ∧ ∀ w, kb = .full w → w < 16
  /-- **one at a time** -/
  uniq : ∀ {x s b y s' b'}, f x = some (s, b) → holds s b → f y = some (s', b') → holds s' b' → x = y
  /-- whole lines, and what the one that has the lock has written of its own -/
  out : ∃ ids P : List Nat, (∀ i ∈ ids, i < 16) ∧ O = ids.flatMap line ++ P ∧ (∀ {x s b}, f x = some (s, b) → holds s b → P = part x s) ∧ ((∀ {x s b}, f x = some (s, b) → ¬ holds s b) → P = [])
def Clients.set (f : Clients) (x : Nat) (c : Option (WSt × Box)) : Clients := fun y => if y = x then c else f y
section
variable {f : Clients} {x y : Nat} {c : Option (WSt × Box)}
theorem fset_same : f.set x c x = c := if_pos rfl
theorem fset_ne (h : y ≠ x) : f.set x c y = f y := if_neg h
/-- who is there after a change: the one that has changed, or another one as before -/
theorem fset_cases {d} (h : f.set x c y = some d) : y = x ∧ c = some d ∨ y ≠ x ∧ f y = some d := by
  unfold Clients.set at h; split at h
  · exact .inl ⟨by assumption, h⟩
  · exact .inr ⟨by assumption, h⟩
end
section
variable {tell : Nat → Prop} {kk : Nat} {ks : KSt} {kb : Box} {f : Clients} {O : List Nat} (I : Shop tell kk ks kb f O)
include I
/-- what has been written are whole lines -/
theorem Shop.whole : Whole O := by
  obtain ⟨ids, P, l, rfl, a, b⟩ := I.out
  by_cases h : ∃ x s b, f x = some (s, b) ∧ holds s b
  · obtain ⟨x, s, bx, e, h⟩ := h
    obtain ⟨lt, c⟩ := I.cl e
    refine ⟨ids ++ [x], fun i m => ?_, ?_⟩
    · rcases List.mem_append.1 m with m | m
      · exact l i m
      · cases List.mem_singleton.1 m; exact lt
    · rw [a e h, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      refine (List.prefix_append_right_inj _).2 ?_
      cases c with
      | hold _ i20 =>
        rename_i n i _
        unfold part line
        refine ⟨List.replicate (20 - i) (97 + x) ++ [10], ?_⟩
        rw [← List.append_assoc, List.replicate_append_replicate, show i + (20 - i) = 20 by omega]
      | _ => exact List.nil_prefix
  · rw [b fun e h' => h ⟨_, _, _, e, h'⟩, List.append_nil]
    exact ⟨ids, l, List.prefix_rfl⟩
/-- a client changes its state, and neither whether it has the lock, nor what it has written, nor that it waits for an answer -/
theorem Shop.client {x s b s' b'} (h : f x = some (s, b)) (c : Cl tell kk x b' s') (ho : holds s' b' ↔ holds s b) (pa : part x s' = part x s) (wa : Asks (s, b) → Asks (s', b')) : Shop tell kk ks kb (f.set x (some (s', b'))) O := by
  have keep : ∀ {m}, (∃ c, f m = some c ∧ Asks c) → ∃ c, f.set x (some (s', b')) m = some c ∧ Asks c := fun {m} ⟨c, e, a⟩ => by
    by_cases q : m = x
    · subst q; cases h.symm.trans e; exact ⟨_, fset_same, wa a⟩
    · exact ⟨c, (fset_ne q).trans e, a⟩
  have back : ∀ {y t d}, f.set x (some (s', b')) y = some (t, d) → holds t d → ∃ t0 d0, f y = some (t0, d0) ∧ holds t0 d0 ∧ part y t = part y t0 := fun {y t d} e k => by
    rcases fset_cases e with ⟨rfl, e1⟩ | ⟨_, e1⟩
    · cases e1; exact ⟨_, _, h, ho.1 k, pa⟩
    · exact ⟨_, _, e1, k, rfl⟩
  refine ⟨fun {y t d} e => ?_, I.idle, I.once, fun e => keep (I.asked e), fun e k => ?_, fun e k e' k' => ?_, ?_⟩
  · rcases fset_cases e with ⟨rfl, e1⟩ | ⟨_, e1⟩
    · cases e1; exact ⟨(I.cl h).1, c⟩
    · exact I.cl e1
  · obtain ⟨_, _, e1, k, _⟩ := back e k; exact I.lock e1 k
  · obtain ⟨_, _, e1, k, _⟩ := back e k
    obtain ⟨_, _, e', k', _⟩ := back e' k'
    exact I.uniq e1 k e' k'
  · obtain ⟨ids, P, l, o, a, n⟩ := I.out
    refine ⟨ids, P, l, o, fun e1 k => ?_, fun no => n fun {y t d} e1 k => ?_⟩
    · obtain ⟨_, _, e1, k, p⟩ := back e1 k; rw [p]; exact a e1 k
    · by_cases q : y = x
      · subst q; cases h.symm.trans e1; exact no fset_same (ho.2 k)
      · exact no ((fset_ne q).trans e1) k
/-- the one that has the lock writes `v` -/
theorem Shop.writes {x s b s' b' v} (h : f x = some (s, b)) (k : holds s b) (k' : holds s' b') (c : Cl tell kk x b' s') (w : ¬ Asks (s, b)) (o : ∀ ids : List Nat, (∀ i ∈ ids, i < 16) → ∃ ids' : List Nat, (∀ i ∈ ids', i < 16) ∧ ids.flatMap line ++ part x s ++ v = ids'.flatMap line ++ part x s') : Shop tell kk ks kb (f.set x (some (s', b'))) (O ++ v) := by
  have keep : ∀ {m}, (∃ c, f m = some c ∧ Asks c) → ∃ c, f.set x (some (s', b')) m = some c ∧ Asks c := fun {m} ⟨c, e, a⟩ => by
    by_cases q : m = x
    · subst q; cases h.symm.trans e; exact absurd a w
    · exact ⟨c, (fset_ne q).trans e, a⟩
  have only : ∀ {y t d}, f.set x (some (s', b')) y = some (t, d) → holds t d → y = x ∧ t = s' := fun {y t d} e q => by
    rcases fset_cases e with ⟨rfl, e1⟩ | ⟨n, e1⟩
    · cases e1; exact ⟨rfl, rfl⟩
    · exact absurd (I.uniq e1 q h k) n
  refine ⟨fun {y t d} e => ?_, I.idle, I.once, fun e => keep (I.asked e), fun e q => I.lock h k, fun e q e' q' => (only e q).1.trans (only e' q').1.symm, ?_⟩
  · rcases fset_cases e with ⟨rfl, e1⟩ | ⟨_, e1⟩
    · cases e1; exact ⟨(I.cl h).1, c⟩
    · exact I.cl e1
  · obtain ⟨ids, P, l, rfl, a, _⟩ := I.out
    obtain ⟨ids', l', e1⟩ := o ids l
    refine ⟨ids', part x s', l', by rw [a h k]; exact e1, fun e1 q => ?_, fun no => absurd k' (no fset_same)⟩
    obtain ⟨rfl, rfl⟩ := only e1 q; rfl
/-- the lock server opens its window -/
theorem Shop.opens (b : kb = .shut) (i : ∃ h l, ks = .idle h l) : Shop tell kk ks .open_ f O := by
  subst b
  exact ⟨I.cl, fun _ => i, I.once, I.asked, fun e k => ⟨(I.lock e k).1, nofun⟩, I.uniq, I.out⟩
/-- it looks at a message: the client waits in the queue, if there is room, or the lock is back; and if nobody has the lock, the first one gets it -/
theorem Shop.hears {h l w} (b : kb = .full w) (i : ks = .idle h l) : Shop tell kk (if 16 ≤ w then settle false l else settle h (if l.length < 15 then l ++ [w] else l)) .shut f O := by
  subst b i
  have o := I.once
  have old : ∀ {m}, m ∈ l → ∃ c, f m = some c ∧ Asks c := fun m => I.asked (List.mem_append_right _ m)
  have on : l.Nodup := (List.nodup_append.1 o).2.1
  have all : ∀ {b l'}, l'.Nodup → (∀ {m}, m ∈ l' → ∃ c, f m = some c ∧ Asks c) → (pend .shut (settle b l')).Nodup ∧ ∀ {m}, m ∈ pend .shut (settle b l') → ∃ c, f m = some c ∧ Asks c := fun {b l'} n a => by
    rw [show pend .shut (settle b l') = l' from line_settle b l']; exact ⟨n, a⟩
  have k : (pend .shut (if 16 ≤ w then settle false l else settle h (if l.length < 15 then l ++ [w] else l))).Nodup ∧ ∀ {m}, m ∈ pend .shut (if 16 ≤ w then settle false l else settle h (if l.length < 15 then l ++ [w] else l)) → ∃ c, f m = some c ∧ Asks c := by
    split
    · exact all on old
    · have e : pend (.full w) (.idle h l) = w :: l := pend_small (by omega)
      have a := @Shop.asked _ _ _ _ _ _ I
      rw [e] at o a
      split
      · refine all ?_ fun m => ?_
        · exact (List.perm_append_singleton w l).symm.nodup o
        · exact a ((List.perm_append_singleton w l).mem_iff.1 m)
      · exact all on old
  refine ⟨I.cl, fun n => absurd rfl n, k.1, k.2, fun e q => ?_, I.uniq, I.out⟩
  obtain ⟨⟨_, a⟩, n⟩ := I.lock e q
  have := n w rfl
  cases a
  refine ⟨?_, nofun⟩
  rw [if_neg (by omega)]; exact ⟨_, rfl⟩
/-- its answer arrives -/
theorem Shop.answers {c : Nat} {l : List Nat} {w : Nat} {s : WSt} (r : ks = .grant c l) (h : f c = some (s, .open_)) : Shop tell kk (.idle true l) kb (f.set c (some (s, .full w))) O := by
  subst r
  obtain rfl : kb = .shut := Classical.byContradiction fun n => by obtain ⟨_, _, i⟩ := I.idle n; cases i
  have o : (c :: l).Nodup := I.once
  obtain ⟨⟨s0, b0⟩, h', a⟩ := I.asked (m := c) (List.mem_cons_self (l := l))
  cases h.symm.trans h'
  obtain ⟨me, k, n, rfl⟩ : ∃ me k n, s = .wait me k n := by cases s <;> first | exact a.elim | exact ⟨_, _, _, rfl⟩
  obtain ⟨m16, c'⟩ := I.cl h
  have nobody : ∀ {y t d}, f y = some (t, d) → ¬ holds t d := fun e' q => by obtain ⟨_, i⟩ := (I.lock e' q).1; cases i
  refine ⟨fun {y t d} e => ?_, fun _ => ⟨_, _, rfl⟩, (List.nodup_cons.1 o).2, fun {m} e => ?_, fun _ _ => ⟨⟨_, rfl⟩, nofun⟩, fun {x s b y s' b'} e q e' q' => ?_, ?_⟩
  · rcases fset_cases e with ⟨rfl, e1⟩ | ⟨_, e1⟩
    · cases e1
      refine ⟨m16, ?_⟩
      cases c' with | wait => exact .wait
    · exact I.cl e1
  · have ne : m ≠ c := fun q => (List.nodup_cons.1 o).1 (q ▸ e)
    obtain ⟨d, e, a⟩ := I.asked (m := m) (List.mem_cons_of_mem c e)
    exact ⟨d, (fset_ne ne).trans e, a⟩
  · rcases fset_cases e with ⟨rfl, e1⟩ | ⟨n1, e1⟩ <;> rcases fset_cases e' with ⟨rfl, e2⟩ | ⟨n2, e2⟩
    · rfl
    · exact absurd q' (nobody e2)
    · exact absurd q (nobody e1)
    · exact I.uniq e1 q e2 q'
  · obtain ⟨ids, P, l, o, a, n⟩ := I.out
    refine ⟨ids, P, l, o, fun e1 q => ?_, fun no => n fun {y t d} e1 q => nobody e1 q⟩
    rcases fset_cases e1 with ⟨rfl, e2⟩ | ⟨n1, e2⟩
    · cases e2; exact n nobody
    · exact a e2 q
/-- a client asks for the lock -/
theorem Shop.request {x me k n b} (h : f x = some (.ask me k n, b)) (o : kb = .open_) : Shop tell kk ks (.full x) (f.set x (some (.wait me k n, .shut))) O := by
  subst o
  obtain ⟨x16, c⟩ := I.cl h
  have J := I.client (s' := .wait me k n) (b' := .shut) h (by cases c; exact .wait) ⟨nofun, False.elim⟩ rfl (fun a => a.elim)
  have e1 : pend (.full x) ks = x :: pend .open_ ks := pend_small x16
  have new : x ∉ pend .open_ ks := fun m => by obtain ⟨_, e, a⟩ := I.asked m; cases h.symm.trans e; exact a
  refine ⟨J.cl, fun _ => I.idle nofun, ?_, fun {m} e => ?_, fun e q => ⟨(J.lock e q).1, fun w e => ?_⟩, J.uniq, J.out⟩
  · rw [e1]; exact List.nodup_cons.2 ⟨new, I.once⟩
  · rw [e1] at e
    rcases List.mem_cons.1 e with rfl | e
    · exact ⟨_, fset_same, nofun⟩
    · exact J.asked e
  · cases e; exact x16
/-- it gives the lock back -/
theorem Shop.release {x me k n b} (h : f x = some (.free me k n, b)) (o : kb = .open_) : Shop tell kk ks (.full (16 + x)) (f.set x (some (.ask me k (n + 1), .shut))) O := by
  obtain ⟨x16, c⟩ := I.cl h
  have none_ : ∀ {y t d}, f.set x (some (.ask me k (n + 1), .shut)) y = some (t, d) → ¬ holds t d := fun {y t d} e q => by
    rcases fset_cases e with ⟨rfl, e1⟩ | ⟨n1, e1⟩
    · cases e1; exact q
    · exact n1 (I.uniq e1 q h trivial)
  subst o
  have pe : pend (.full (16 + x)) ks = pend .open_ ks := pend_big (by omega)
  refine ⟨fun {y t d} e => ?_, fun _ => I.idle nofun, pe ▸ I.once, fun {m} e => ?_, fun e q => absurd q (none_ e), fun e q => absurd q (none_ e), ?_⟩
  · rcases fset_cases e with ⟨rfl, e1⟩ | ⟨_, e1⟩
    · cases e1; refine ⟨x16, ?_⟩; cases c; exact .ask rfl
    · exact I.cl e1
  · rw [pe] at e
    obtain ⟨d, e, a⟩ := I.asked e
    refine ⟨d, (fset_ne fun q => ?_).trans e, a⟩
    rw [q] at e; cases h.symm.trans e; exact a
  · obtain ⟨ids, P, l, e1, a, _⟩ := I.out
    refine ⟨ids, [], l, by rw [e1, a h trivial]; rfl, fun e1 q => absurd q (none_ e1), fun _ => rfl⟩
/-- a client is over -/
theorem Shop.exits {x me k n b} (h : f x = some (.ask me k n, b)) : Shop tell kk ks kb (f.set x none) O := by
  have keep : ∀ {m}, (∃ c, f m = some c ∧ Asks c) → ∃ c, f.set x none m = some c ∧ Asks c := fun {m} ⟨c, e, a⟩ => by
    by_cases q : m = x
    · subst q; cases h.symm.trans e; exact a.elim
    · exact ⟨c, (fset_ne q).trans e, a⟩
  have back : ∀ {y d}, f.set x none y = some d → f y = some d := fun e => by
    rcases fset_cases e with ⟨_, e1⟩ | ⟨_, e1⟩
    · cases e1
    · exact e1
  refine ⟨fun e => I.cl (back e), I.idle, I.once, fun e => keep (I.asked e), fun e => I.lock (back e), fun e q e' => I.uniq (back e) q (back e'), ?_⟩
  · obtain ⟨ids, P, l, o, a, n⟩ := I.out
    refine ⟨ids, P, l, o, fun e => a (back e), fun no => n fun {y t d} e q => ?_⟩
    by_cases c : y = x
    · subst c; cases h.symm.trans e; exact q
    · exact no ((fset_ne c).trans e) q
end
/-- the first program starts a client, which gets a number that is free -/
theorem Shop.born {kk ks kb f O} (I : Shop (fun _ => False) kk ks kb f O) {c : Nat} (no : f c = none) (lt : c < 16) : Shop (· = c) kk ks kb (f.set c (some (.new, .shut))) O := by
  have keep : ∀ {m}, (∃ c, f m = some c ∧ Asks c) → ∃ d, f.set c (some (.new, .shut)) m = some d ∧ Asks d := fun {m} ⟨d, e, a⟩ => by
    by_cases q : m = c
    · subst q; rw [no] at e; cases e
    · exact ⟨d, (fset_ne q).trans e, a⟩
  have back : ∀ {y t d}, f.set c (some (.new, .shut)) y = some (t, d) → holds t d → f y = some (t, d) := fun {y t d} e q => by
    rcases fset_cases e with ⟨rfl, e1⟩ | ⟨_, e1⟩
    · cases e1; exact q.elim
    · exact e1
  refine ⟨fun {y t d} e => ?_, I.idle, I.once, fun e => keep (I.asked e), fun e q => I.lock (back e q) q, fun e q e' q' => I.uniq (back e q) q (back e' q') q', ?_⟩
  · rcases fset_cases e with ⟨rfl, e1⟩ | ⟨_, e1⟩
    · cases e1; exact ⟨lt, .new nofun fun _ => rfl⟩
    · obtain ⟨l, c⟩ := I.cl e1
      refine ⟨l, ?_⟩
      cases c with
      | new a b => exact .new a fun h => (b h).elim
      | ask a => exact .ask a
      | wait => exact .wait
      | hold a b => exact .hold a b
      | free a => exact .free a
  · obtain ⟨ids, P, l, o, a, n⟩ := I.out
    refine ⟨ids, P, l, o, fun e q => a (back e q) q, fun no' => n fun {y t d} e q => ?_⟩
    by_cases q' : y = c
    · subst q'; rw [no] at e; cases e
    · exact no' ((fset_ne q').trans e) q
/-- it has told the client who it is -/
theorem Shop.told {kk ks kb f O} {c : Nat} (I : Shop (· = c) kk ks kb f O) (h : f c = some (.new, .open_)) : Shop (fun _ => False) kk ks kb (f.set c (some (.new, .full (c + 16 * kk)))) O := by
  have J := I.client (s' := .new) (b' := .full (c + 16 * kk)) h (.new (fun w e => by cases e; rfl) fun h => absurd rfl (h _)) (by constructor <;> exact id) rfl id
  refine ⟨fun {y t d} e => ?_, J.idle, J.once, J.asked, J.lock, J.uniq, J.out⟩
  obtain ⟨l, k⟩ := J.cl e
  refine ⟨l, ?_⟩
  cases k with
  | new a b =>
    refine .new a fun n => ?_
    have := b n
    subst this
    rw [fset_same] at e; cases e; exact n _ rfl
  | ask a => exact .ask a
  | wait => exact .wait
  | hold a b => exact .hold a b
  | free a => exact .free a

/-! ## Part 3. The calls that the protocols allow -/
section
variable {c : Call}
theorem nx {σ : Type} {P : Proto σ} {A : List Call} {s : σ} (h : P.run (evs A) = some s) (o : P.Ok (evs (A ++ [c]))) : ∃ s', P.next s (evOf c) = some s' ∧ P.run (evs (A ++ [c])) = some s' := by
  have e : evs (A ++ [c]) = evs A ++ [evOf c] := List.map_append
  obtain ⟨s', o⟩ := o
  rw [e] at o ⊢
  obtain ⟨s0, a, b⟩ := Proto.less o
  cases h.symm.trans a
  exact ⟨s', b, o⟩
set_option hygiene false in
local macro "calls_ " P:ident : tactic => `(tactic| (
  obtain ⟨f, a, b, r⟩ := c
  cases f <;> simp only [$P:ident, evOf, reduceCtorEq] at h ⊢ <;> (try (split at h)) <;> simp_all <;> omega))
theorem st_new {s'} (h : starterP.next .new (evOf c) = some s') : c.fn = .start ∧ c.a = 1 ∧ s' = if c.r < 16 then .run c.r else .new := by
  obtain ⟨f, a, b, r⟩ := c
  cases f <;> simp only [starterP, evOf, reduceCtorEq] at h ⊢ <;> split at h <;> first
    | (rename_i e q; cases e; simp only [Prod.mk.injEq, List.cons.injEq, true_and, and_true] at q; obtain ⟨q, rfl⟩ := q; cases h; exact ⟨trivial, by omega, by split <;> split <;> first | rfl | omega⟩)
    | (simp_all; done)
theorem st_run {k s'} (h : starterP.next (.run k) (evOf c) = some s') : c.fn = .start ∧ c.a = 2 ∧ s' = if c.r < 16 then .tell k c.r else .run k := by
  obtain ⟨f, a, b, r⟩ := c
  cases f <;> simp only [starterP, evOf, reduceCtorEq] at h ⊢ <;> split at h <;> first
    | (rename_i e q; cases e; simp only [Prod.mk.injEq, List.cons.injEq, true_and, and_true] at q; obtain ⟨q, rfl⟩ := q; cases h; exact ⟨trivial, by omega, by split <;> split <;> first | rfl | omega⟩)
    | (simp_all; done)
theorem st_tell {k d s'} (h : starterP.next (.tell k d) (evOf c) = some s') : c.fn = .send ∧ (c.a : Int) = d ∧ (c.b : Int) = d + 16 * k ∧ s' = if c.r = 0 then .run k else .tell k d := by calls_ starterP
theorem kp_idle {h0 l s'} (h : keeperP.next (.idle h0 l) (evOf c) = some s') : c.fn = .recv ∧ s' = if 16 ≤ c.r then settle false l else settle h0 (if l.length < 15 then l ++ [c.r] else l) := by
  obtain ⟨f, a, b, r⟩ := c
  cases f <;> simp only [keeperP, evOf, reduceCtorEq] at h ⊢
  case recv =>
    cases h
    refine ⟨trivial, ?_⟩
    by_cases c : 16 ≤ r
    · rw [if_pos c, if_pos (show (16 : Int) ≤ r by omega)]
    · rw [if_neg c, if_neg (show ¬ (16 : Int) ≤ r by omega)]; rfl
theorem kp_grant {m l s'} (h : keeperP.next (.grant m l) (evOf c) = some s') : c.fn = .send ∧ c.a = m ∧ c.b = 1 ∧ s' = if c.r = 0 then .idle true l else .grant m l := by calls_ keeperP
theorem wr_new {s'} (h : writerP.next .new (evOf c) = some s') : c.fn = .recv ∧ s' = .ask ((c.r : Int) % 16) ((c.r : Int) / 16) 0 := by calls_ writerP
theorem wr_ask {me k n s'} (h : writerP.next (.ask me k n) (evOf c) = some s') : n < 3 ∧ c.fn = .send ∧ (c.a : Int) = k ∧ (c.b : Int) = me ∧ (s' = if c.r = 0 then .wait me k n else .ask me k n) ∨ 3 ≤ n ∧ c.fn = .exit := by calls_ writerP
theorem wr_wait {me k n s'} (h : writerP.next (.wait me k n) (evOf c) = some s') : c.fn = .recv ∧ s' = .hold me k n 0 := by calls_ writerP
theorem wr_hold {me k n i s'} (h : writerP.next (.hold me k n i) (evOf c) = some s') : c.fn = .put ∧ (i < 20 ∧ (c.a : Int) = 97 + me ∧ s' = .hold me k n (i + 1) ∨ 20 ≤ i ∧ c.a = 10 ∧ s' = .free me k n) := by calls_ writerP
theorem wr_free {me k n s'} (h : writerP.next (.free me k n) (evOf c) = some s') : c.fn = .send ∧ (c.a : Int) = k ∧ (c.b : Int) = 16 + me ∧ s' = if c.r = 0 then .ask me k (n + 1) else .free me k n := by calls_ writerP
end

/-- **They start only processes with a program**: one of the first three pages -/
theorem starts_known {k a r : Nat} {A : List Call} (h : Allowed k (A ++ [⟨.start, a, 0, r⟩])) : a < 3 := by
  have split_ : ∀ {σ : Type} {P : Proto σ}, P.Ok (evs (A ++ [⟨.start, a, 0, r⟩])) → ∃ s s', P.next s (evOf ⟨.start, a, 0, r⟩) = some s' := fun ⟨s', o⟩ => by
    rw [show evs (A ++ [⟨.start, a, 0, r⟩]) = evs A ++ [evOf ⟨.start, a, 0, r⟩] from List.map_append] at o
    obtain ⟨s, _, b⟩ := Proto.less o; exact ⟨s, s', b⟩
  match k, h with
  | 0, h =>
    obtain ⟨s, _, b⟩ := split_ h
    cases s with
    | new => have := (st_new b).2.1; dsimp only at this; omega
    | run => have := (st_run b).2.1; dsimp only at this; omega
    | tell => cases (st_tell b).1
  | 1, h =>
    obtain ⟨s, _, b⟩ := split_ h
    cases s with
    | idle => cases (kp_idle b).1
    | grant => cases (kp_grant b).1
  | 2, h =>
    obtain ⟨s, _, b⟩ := split_ h
    cases s with
    | new => cases (wr_new b).1
    | ask => rcases wr_ask b with ⟨_, h, _⟩ | ⟨_, h⟩ <;> cases h
    | wait => cases (wr_wait b).1
    | hold => cases (wr_hold b).1
    | free => cases (wr_free b).1

/-- ... and never call the four functions that the machine of calls doesn't have -/
theorem plain_known {k : Nat} {A : List Call} {c : Call} (h : Allowed k (A ++ [c])) : c.fn.plain = true := by
  have split_ : ∀ {σ : Type} {P : Proto σ}, P.Ok (evs (A ++ [c])) → ∃ s s', P.next s (evOf c) = some s' := fun ⟨s', o⟩ => by
    rw [show evs (A ++ [c]) = evs A ++ [evOf c] from List.map_append] at o
    obtain ⟨s, _, b⟩ := Proto.less o; exact ⟨s, s', b⟩
  obtain ⟨f, a, b, r⟩ := c
  refine Decidable.byContradiction fun e => ?_
  cases f <;> first | exact e rfl | skip
  all_goals
    match k, h with
    | 0, h => obtain ⟨s, _, b⟩ := split_ h; cases s <;> cases b
    | 1, h => obtain ⟨s, _, b⟩ := split_ h; cases s <;> cases b
    | 2, h => obtain ⟨s, _, b⟩ := split_ h; cases s <;> cases b

/-! ## Part 4. Every step of the machine of calls -/
/-- the process `x` is a client, or there is none -/
def Link (C : Crew) (f : Clients) (x : Nat) : Prop := C x = none ∧ f x = none ∨ ∃ Y s, C x = some Y ∧ Y.k = 2 ∧ writerP.run (evs Y.A) = some s ∧ f x = some (s, Y.box)
/-- what the first program has to do: start clients, or tell one who it is -/
def Tells (kk : Nat) (f : Clients) (tell : Nat → Prop) : SSt → Prop
  | .new => False
  | .run k => k = kk ∧ tell = fun _ => False
  | .tell k d => k = kk ∧ ∃ c : Nat, d = c ∧ tell = (· = c) ∧ ∃ b, f c = some (.new, b) ∧ ∀ w, b ≠ .full w
/-- **All processes**: the first one, `q0`, alone; or with the lock server `kk` and its clients -/
inductive State (q0 : Nat) (O : List Nat) (C : Crew) : Prop
  | alone {X} : C q0 = some X → X.k = 0 → X.whole = true → X.box = .shut → starterP.run (evs X.A) = some .new → (∀ x, x ≠ q0 → C x = none) → O = [] → State q0 O C
  | shop {X s kk Kp ks f tell} : C q0 = some X → X.k = 0 → X.whole = true → X.box = .shut → starterP.run (evs X.A) = some s → Tells kk f tell s → kk ≠ q0 → kk < 16 → C kk = some Kp → Kp.k = 1 → keeperP.run (evs Kp.A) = some ks →
      (∀ x, x ≠ q0 → x ≠ kk → Link C f x) → f q0 = none → f kk = none → Shop tell kk ks Kp.box f O → State q0 O C
theorem State.whole {q0 O C} (S : State q0 O C) : Whole O := by
  cases S with
  | alone _ _ _ _ _ _ e => exact ⟨[], nofun, by rw [e]; exact List.prefix_rfl⟩
  | shop _ _ _ _ _ _ _ _ _ _ _ _ _ _ I => exact I.whole
/-- the lock server when it begins -/
theorem Shop.opened (kk : Nat) : Shop (fun _ => False) kk (.idle false []) .shut (fun _ => none) [] :=
  ⟨nofun, fun _ => ⟨_, _, rfl⟩, List.nodup_nil, nofun, nofun, nofun, [], [], nofun, rfl, nofun, fun _ => rfl⟩
section
variable {q0 q : Nat} {O i o : List Nat} {C C' : Crew}
theorem alone_step {X : Actor} (c0 : C q0 = some X) (k0 : X.k = 0) (w : X.whole = true) (b : X.box = .shut) (r : starterP.run (evs X.A) = some .new) (no : ∀ x, x ≠ q0 → C x = none) (g : CStep 3 Allowed C q i o C') : State q0 o C' := by
  have me : ∀ {Y : Actor}, C q = some Y → q = q0 ∧ Y = X := fun {Y} h => by
    by_cases e : q = q0
    · subst e; cases c0.symm.trans h; exact ⟨rfl, rfl⟩
    · rw [no q e] at h; cases h
  have ok : ∀ {c : Call}, Allowed X.k (X.A ++ [c]) → ∃ s', starterP.next .new (evOf c) = some s' ∧ starterP.run (evs (X.A ++ [c])) = some s' := fun h => by rw [k0] at h; exact nx r h
  have bad : ∀ {c : Call}, Allowed X.k (X.A ++ [c]) → c.fn ≠ .start → False := fun h n => by obtain ⟨_, a, _⟩ := ok h; exact n (st_new a).1
  cases g with
  | stay => exact .alone c0 k0 w b r no rfl
  | got h _ _ p => obtain ⟨rfl, rfl⟩ := me h; exact (bad p nofun).elim
  | put h _ _ p => obtain ⟨rfl, rfl⟩ := me h; exact (bad p nofun).elim
  | opens h _ p => obtain ⟨rfl, rfl⟩ := me h; exact (bad (p 0 (by decide)) nofun).elim
  | hears h b' => obtain ⟨rfl, rfl⟩ := me h; rw [b] at b'; cases b'
  | sends h _ _ _ _ _ p => obtain ⟨rfl, rfl⟩ := me h; exact (bad p nofun).elim
  | sends_not h _ _ _ _ _ p => obtain ⟨rfl, rfl⟩ := me h; exact (bad p nofun).elim
  | exits h _ p => obtain ⟨rfl, rfl⟩ := me h; exact (bad p nofun).elim
  | @starts _ y j i h _ sh ci i16 p =>
    obtain ⟨rfl, rfl⟩ := me h
    obtain ⟨s', a, r'⟩ := ok p
    obtain ⟨_, y1, e⟩ := st_new a
    rw [if_pos (show i < 16 from i16)] at e; subst e
    obtain rfl : y = 1 := y1
    have j1 : j = 1 := by unfold shelf at sh; rw [if_pos w, if_pos (by decide)] at sh; cases sh; rfl
    subst j1
    have ne : i ≠ q := fun e => by rw [e, c0] at ci; cases ci
    refine .shop (kk := i) (f := fun _ => none) ((set_ne (Ne.symm ne)).trans set_same) k0 w rfl r' ⟨rfl, rfl⟩ ne i16 set_same rfl rfl (fun x a b => .inl ⟨(set_ne b).trans ((set_ne a).trans (no x a)), rfl⟩) rfl rfl (Shop.opened i)
  | @starts_not _ y n h _ n16 _ p =>
    obtain ⟨rfl, rfl⟩ := me h
    obtain ⟨s', a, r'⟩ := ok p
    obtain ⟨_, y1, e⟩ := st_new a
    rw [if_neg (show ¬ n < 16 by omega)] at e; subst e
    exact .alone set_same k0 w rfl r' (fun x a => (set_ne a).trans (no x a)) rfl
section
variable {f : Clients} {x y : Nat} {Y : Actor} {s : WSt}
theorem Link.other (L : Link C f x) {Z} (n : x ≠ y) : Link (C.set y Z) f x := by unfold Link; rw [set_ne n]; exact L
theorem Link.same (k : Y.k = 2) (r : writerP.run (evs Y.A) = some s) : Link (C.set x (some Y)) (f.set x (some (s, Y.box))) x := .inr ⟨Y, s, set_same, k, r, fset_same⟩
theorem Link.both (L : Link C f x) {Z c} (n : x ≠ y) : Link (C.set y Z) (f.set y c) x := by unfold Link; rw [set_ne n, fset_ne n]; exact L
theorem Link.gone : Link (C.set x none) (f.set x none) x := .inl ⟨set_same, fset_same⟩
end
theorem shop_step {X Kp : Actor} {s : SSt} {kk : Nat} {ks : KSt} {f : Clients} {tell : Nat → Prop} (c0 : C q0 = some X) (k0 : X.k = 0) (w0 : X.whole = true) (b0 : X.box = .shut) (r0 : starterP.run (evs X.A) = some s) (te : Tells kk f tell s) (ne : kk ≠ q0) (k16 : kk < 16) (ck : C kk = some Kp) (k1 : Kp.k = 1)
    (rk : keeperP.run (evs Kp.A) = some ks) (L : ∀ x, x ≠ q0 → x ≠ kk → Link C f x) (f0 : f q0 = none) (fk : f kk = none) (I : Shop tell kk ks Kp.box f O) (g : CStep 3 Allowed C q i o C') : State q0 (O ++ o) C' := by
  by_cases e0 : q = q0
  · -- the first program
    subst e0
    have me : ∀ {Y : Actor}, C q = some Y → Y = X := fun {Y} h => Option.some.inj (h.symm.trans c0)
    have ok : ∀ {c : Call}, Allowed X.k (X.A ++ [c]) → ∃ s', starterP.next s (evOf c) = some s' ∧ starterP.run (evs (X.A ++ [c])) = some s' := fun h => by rw [k0] at h; exact nx r0 h
    have fn : ∀ {c : Call}, Allowed X.k (X.A ++ [c]) → c.fn = .start ∨ c.fn = .send := fun h => by
      obtain ⟨_, a, _⟩ := ok h
      cases s with
      | new => exact te.elim
      | run => exact .inl (st_run a).1
      | tell => exact .inr (st_tell a).1
    -- a change of the first process alone
    have quiet : ∀ {c : Call} {s'}, starterP.run (evs (X.A ++ [c])) = some s' → Tells kk f tell s' → State q (O ++ []) (C.set q (some (X.did c))) := fun r t => by
      rw [List.append_nil]
      exact .shop set_same k0 w0 rfl r t ne k16 ((set_ne ne).trans ck) k1 rk (fun x a b => (L x a b).other a) f0 fk I
    cases g with
    | stay => rw [List.append_nil]; exact .shop c0 k0 w0 b0 r0 te ne k16 ck k1 rk L f0 fk I
    | got h _ _ p => obtain rfl := me h; rcases fn p with h | h <;> cases h
    | put h _ _ p => obtain rfl := me h; rcases fn p with h | h <;> cases h
    | opens h _ p => obtain rfl := me h; rcases fn (p 0 (by decide)) with h | h <;> cases h
    | hears h b' => obtain rfl := me h; rw [b0] at b'; cases b'
    | exits h _ p => obtain rfl := me h; rcases fn p with h | h <;> cases h
    | @sends _ Y to w h _ nq ct bo w32 p =>
      obtain rfl := me h
      obtain ⟨s', a, r'⟩ := ok p
      cases s with
      | new => exact te.elim
      | run => cases (st_run a).1
      | tell k d =>
        obtain ⟨_, a1, a2, e⟩ := st_tell a
        obtain ⟨rfl, c, rfl, rfl, b, fc, nf⟩ := te
        obtain rfl : to = c := by dsimp only at a1; omega
        obtain rfl : w = to + 16 * kk := by dsimp only at a2; omega
        have tk : to ≠ kk := fun e => by rw [e, fk] at fc; cases fc
        rcases L to nq tk with ⟨n, _⟩ | ⟨Y', s2, c2, y2, r2, f2⟩
        · rw [ct] at n; cases n
        · cases ct.symm.trans c2
          cases fc.symm.trans f2
          rw [if_pos rfl] at e; subst e
          rw [List.append_nil]
          rw [bo] at fc
          refine .shop (f := f.set to (some (.new, .full (to + 16 * kk)))) ((set_ne (Ne.symm nq)).trans set_same) k0 w0 rfl r' ⟨rfl, rfl⟩ ne k16 ((set_ne (Ne.symm tk)).trans ((set_ne ne).trans ck)) k1 rk (fun x a b => ?_) ((fset_ne (Ne.symm nq)).trans f0) ((fset_ne (Ne.symm tk)).trans fk) (I.told fc)
          by_cases q' : x = to
          · subst q'; exact Link.same (Y := { Y with box := .full (x + 16 * kk) }) y2 r2
          · exact ((L x a b).other a).both q'
    | @sends_not _ to w n h _ no w32 n0 n100 p =>
      obtain rfl := me h
      obtain ⟨s', a, r'⟩ := ok p
      cases s with
      | new => exact te.elim
      | run => cases (st_run a).1
      | tell k d =>
        obtain ⟨_, a1, a2, e⟩ := st_tell a
        rw [if_neg (by exact n0)] at e; subst e
        exact quiet r' te
    | @starts _ y j i h _ sh ci i16 p =>
      obtain rfl := me h
      obtain ⟨s', a, r'⟩ := ok p
      cases s with
      | new => exact te.elim
      | tell => cases (st_tell a).1
      | run k =>
        obtain ⟨_, y2, e⟩ := st_run a
        obtain ⟨rfl, rfl⟩ := te
        rw [if_pos (show i < 16 from i16)] at e; subst e
        obtain rfl : y = 2 := y2
        have j2 : j = 2 := by unfold shelf at sh; rw [if_pos w0, if_pos (by decide)] at sh; cases sh; rfl
        subst j2
        have nq : i ≠ q := fun e => by rw [e, c0] at ci; cases ci
        have nk : i ≠ kk := fun e => by rw [e, ck] at ci; cases ci
        have fi : f i = none := by
          rcases L i nq nk with ⟨_, n⟩ | ⟨_, _, c2, _⟩
          · exact n
          · rw [ci] at c2; cases c2
        rw [List.append_nil]
        refine .shop (f := f.set i (some (.new, .shut))) ((set_ne (Ne.symm nq)).trans set_same) k0 w0 rfl r' ⟨rfl, i, rfl, rfl, .shut, fset_same, nofun⟩ ne k16 ((set_ne (Ne.symm nk)).trans ((set_ne ne).trans ck)) k1 rk (fun x a b => ?_) ((fset_ne (Ne.symm nq)).trans f0) ((fset_ne (Ne.symm nk)).trans fk) (I.born fi i16)
        by_cases q' : x = i
        · subst q'; exact Link.same (Y := ⟨2, false, [], .shut⟩) rfl rfl
        · exact ((L x a b).other a).both q'
    | @starts_not _ y n h _ n16 _ p =>
      obtain rfl := me h
      obtain ⟨s', a, r'⟩ := ok p
      cases s with
      | new => exact te.elim
      | tell => cases (st_tell a).1
      | run k =>
        obtain ⟨_, y2, e⟩ := st_run a
        rw [if_neg (show ¬ n < 16 by omega)] at e; subst e
        exact quiet r' te
  by_cases ek : q = kk
  · -- the lock server
    subst ek
    have me : ∀ {Y : Actor}, C q = some Y → Y = Kp := fun {Y} h => Option.some.inj (h.symm.trans ck)
    have ok : ∀ {c : Call}, Allowed Kp.k (Kp.A ++ [c]) → ∃ s', keeperP.next ks (evOf c) = some s' ∧ keeperP.run (evs (Kp.A ++ [c])) = some s' := fun h => by rw [k1] at h; exact nx rk h
    have fn : ∀ {c : Call}, Allowed Kp.k (Kp.A ++ [c]) → c.fn = .recv ∧ (∃ h l, ks = .idle h l) ∨ c.fn = .send ∧ ∃ m l, ks = .grant m l := fun h => by
      obtain ⟨_, a, _⟩ := ok h
      cases ks with
      | idle => exact .inl ⟨(kp_idle a).1, _, _, rfl⟩
      | grant => exact .inr ⟨(kp_grant a).1, _, _, rfl⟩
    have quiet : ∀ {K' : Actor} {ks'}, K'.k = 1 → keeperP.run (evs K'.A) = some ks' → Shop tell q ks' K'.box f O → State q0 (O ++ []) (C.set q (some K')) := fun a r J => by
      rw [List.append_nil]
      exact .shop ((set_ne (Ne.symm ne)).trans c0) k0 w0 b0 r0 te ne k16 set_same a r (fun x a b => (L x a b).other b) f0 fk J
    cases g with
    | stay => rw [List.append_nil]; exact .shop c0 k0 w0 b0 r0 te ne k16 ck k1 rk L f0 fk I
    | got h _ _ p => obtain rfl := me h; rcases fn p with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
    | put h _ _ p => obtain rfl := me h; rcases fn p with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
    | exits h _ p => obtain rfl := me h; rcases fn p with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
    | starts h _ _ _ _ p => obtain rfl := me h; rcases fn p with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
    | starts_not h _ _ _ p => obtain rfl := me h; rcases fn p with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
    | @opens Z h b p =>
      obtain rfl := me h
      rcases fn (p 0 (by decide)) with ⟨_, i⟩ | ⟨h, _⟩
      · exact quiet (K' := { Z with box := .open_ }) k1 rk (I.opens b i)
      · cases h
    | @hears Z w h b w32 p =>
      obtain rfl := me h
      obtain ⟨s', a, r'⟩ := ok p
      rcases fn p with ⟨_, h0, l0, rfl⟩ | ⟨h, _⟩
      · obtain ⟨_, e⟩ := kp_idle a
        have J := I.hears b rfl
        rw [← e] at J
        exact quiet (K' := Z.did ⟨.recv, 0, 0, w⟩) k1 r' J
      · cases h
    | @sends_not Z to w n h bz no w32 n0 n100 p =>
      obtain rfl := me h
      obtain ⟨s', a, r'⟩ := ok p
      rcases fn p with ⟨h, _⟩ | ⟨_, m, l0, rfl⟩
      · cases h
      · obtain ⟨_, _, _, e⟩ := kp_grant a
        rw [if_neg (by exact n0)] at e; subst e
        rw [bz] at I
        exact quiet (K' := Z.did ⟨.send, to, w, n⟩) k1 r' I
    | @sends _ Y to w h b nq ct bo w32 p =>
      obtain rfl := me h
      obtain ⟨s', a, r'⟩ := ok p
      rcases fn p with ⟨h, _⟩ | ⟨_, m, l0, rfl⟩
      · cases h
      · obtain ⟨_, a1, _, e⟩ := kp_grant a
        rw [if_pos rfl] at e; subst e
        obtain rfl : to = m := a1
        obtain ⟨⟨sm, bm⟩, fm, wm⟩ := I.asked (m := to) (List.mem_append_right _ (List.mem_cons_self (l := l0)))
        have t0 : to ≠ q0 := fun e => by rw [e, f0] at fm; cases fm
        rcases L to t0 nq with ⟨n, _⟩ | ⟨Y', s2, c2, y2, r2, f2⟩
        · rw [ct] at n; cases n
        · cases ct.symm.trans c2
          rw [bo] at f2
          have J := I.answers (w := w) rfl f2
          rw [b] at J
          rw [List.append_nil]
          -- the first program doesn't wait for this one
          have te' : Tells q (f.set to (some (s2, .full w))) tell s := by
            cases s with
            | new => exact te
            | run => exact te
            | tell k d =>
              obtain ⟨e, c, e1, e2, b, fc, nf⟩ := te
              refine ⟨e, c, e1, e2, b, (fset_ne fun e => ?_).trans fc, nf⟩
              subst e; cases fm.symm.trans fc; exact wm.elim
          refine .shop ((set_ne (Ne.symm t0)).trans ((set_ne (Ne.symm ne)).trans c0)) k0 w0 b0 r0 te' ne k16 ((set_ne (Ne.symm nq)).trans set_same) k1 r' (fun x a b => ?_) ((fset_ne (Ne.symm t0)).trans f0) ((fset_ne (Ne.symm nq)).trans fk) J
          by_cases q' : x = to
          · subst q'; exact Link.same (Y := { Y with box := .full w }) y2 r2
          · exact ((L x a b).other b).both q'
  · -- a client
    rcases L q e0 ek with ⟨n, _⟩ | ⟨Y, t, cq, k2, rq, fq⟩
    · have no : ∀ {Y}, C q = some Y → False := fun h => by rw [n] at h; cases h
      cases g with
      | stay => rw [List.append_nil]; exact .shop c0 k0 w0 b0 r0 te ne k16 ck k1 rk L f0 fk I
      | got h => exact (no h).elim
      | put h => exact (no h).elim
      | opens h => exact (no h).elim
      | hears h => exact (no h).elim
      | sends h => exact (no h).elim
      | sends_not h => exact (no h).elim
      | starts h => exact (no h).elim
      | starts_not h => exact (no h).elim
      | exits h => exact (no h).elim
    obtain ⟨q16, cc⟩ := I.cl fq
    have me : ∀ {Z : Actor}, C q = some Z → Z = Y := fun {Z} h => Option.some.inj (h.symm.trans cq)
    have ok : ∀ {c : Call}, Allowed Y.k (Y.A ++ [c]) → ∃ s', writerP.next t (evOf c) = some s' ∧ writerP.run (evs (Y.A ++ [c])) = some s' := fun h => by rw [k2] at h; exact nx rq h
    -- the first program goes on as before, unless it has to tell this one who it is
    have tell_ : ∀ {c'}, (∀ b, t = .new → Y.box = b → (∀ w, b ≠ .full w) → ∃ b', c' = some (.new, b') ∧ ∀ w, b' ≠ .full w) → Tells kk (f.set q c') tell s := fun {c'} h => by
      cases s with
      | new => exact te
      | run => exact te
      | tell k d =>
        obtain ⟨e, c, e1, e2, b, fc, nf⟩ := te
        by_cases cq' : c = q
        · subst cq'
          cases fq.symm.trans fc
          obtain ⟨b', e', nf'⟩ := h _ rfl rfl nf
          exact ⟨e, c, e1, e2, b', by rw [fset_same, e'], nf'⟩
        · exact ⟨e, c, e1, e2, b, (fset_ne cq').trans fc, nf⟩
    have quiet : ∀ {Y' : Actor} {t'} {O'}, Y'.k = 2 → writerP.run (evs Y'.A) = some t' → (t = .new → (∀ w, Y.box ≠ .full w) → t' = .new ∧ ∀ w, Y'.box ≠ .full w) → Shop tell kk ks Kp.box (f.set q (some (t', Y'.box))) O' → State q0 O' (C.set q (some Y')) := fun {Y' t' O'} a r h J => by
      refine .shop ((set_ne (Ne.symm e0)).trans c0) k0 w0 b0 r0 (tell_ fun b e1 e2 nf => ?_) ne k16 ((set_ne (Ne.symm ek)).trans ck) k1 rk (fun x a' b => ?_) ((fset_ne (Ne.symm e0)).trans f0) ((fset_ne (Ne.symm ek)).trans fk) J
      · subst e2
        obtain ⟨e3, h'⟩ := h e1 nf
        subst e3
        exact ⟨_, rfl, h'⟩
      · by_cases q' : x = q
        · subst q'; exact Link.same a r
        · exact (L x a' b).both q'
    -- a message to the lock server
    have post_ : ∀ {Z : Actor} {to w : Nat} {t'} {Y' : Actor}, C to = some Z → (to : Int) = kk → Y'.k = 2 → writerP.run (evs Y'.A) = some t' → t ≠ .new → Shop tell kk ks (.full w) (f.set q (some (t', Y'.box))) O → State q0 O ((C.set q (some Y')).set to (some { Z with box := .full w })) := fun {Z to w t' Y'} ct e a r h J => by
      obtain rfl : to = kk := by omega
      cases ct.symm.trans ck
      refine .shop ((set_ne (Ne.symm ne)).trans ((set_ne (Ne.symm e0)).trans c0)) k0 w0 b0 r0 (tell_ fun b e1 => absurd e1 h) ne k16 set_same (Kp := { Kp with box := .full w }) k1 rk (fun x a' b => ?_) ((fset_ne (Ne.symm e0)).trans f0) ((fset_ne (Ne.symm ek)).trans fk) J
      by_cases q' : x = q
      · subst q'; exact (Link.same a r).other b
      · exact ((L x a' b).both q').other b
    cases g with
    | stay => rw [List.append_nil]; exact .shop c0 k0 w0 b0 r0 te ne k16 ck k1 rk L f0 fk I
    | got h _ _ p =>
      obtain rfl := me h
      obtain ⟨_, a, _⟩ := ok p
      cases cc with
      | new => cases (wr_new a).1
      | ask => rcases wr_ask a with ⟨_, h, _⟩ | ⟨_, h⟩ <;> cases h
      | wait => cases (wr_wait a).1
      | hold => cases (wr_hold a).1
      | free => cases (wr_free a).1
    | starts h _ _ _ _ p =>
      obtain rfl := me h
      obtain ⟨_, a, _⟩ := ok p
      cases cc with
      | new => cases (wr_new a).1
      | ask => rcases wr_ask a with ⟨_, h, _⟩ | ⟨_, h⟩ <;> cases h
      | wait => cases (wr_wait a).1
      | hold => cases (wr_hold a).1
      | free => cases (wr_free a).1
    | starts_not h _ _ _ p =>
      obtain rfl := me h
      obtain ⟨_, a, _⟩ := ok p
      cases cc with
      | new => cases (wr_new a).1
      | ask => rcases wr_ask a with ⟨_, h, _⟩ | ⟨_, h⟩ <;> cases h
      | wait => cases (wr_wait a).1
      | hold => cases (wr_hold a).1
      | free => cases (wr_free a).1
    | exits h _ p =>
      obtain rfl := me h
      obtain ⟨_, a, _⟩ := ok p
      cases cc with
      | new => cases (wr_new a).1
      | wait => cases (wr_wait a).1
      | hold => cases (wr_hold a).1
      | free => cases (wr_free a).1
      | ask b =>
        rw [List.append_nil]
        refine .shop ((set_ne (Ne.symm e0)).trans c0) k0 w0 b0 r0 (tell_ fun _ e => by cases e) ne k16 ((set_ne (Ne.symm ek)).trans ck) k1 rk (fun x a' b => ?_) ((fset_ne (Ne.symm e0)).trans f0) ((fset_ne (Ne.symm ek)).trans fk) (I.exits fq)
        by_cases q' : x = q
        · subst q'; exact .gone
        · exact (L x a' b).both q'
    | @put Z n h _ n32 p =>
      obtain rfl := me h
      obtain ⟨t', a, r'⟩ := ok p
      cases cc with
      | new => cases (wr_new a).1
      | ask => rcases wr_ask a with ⟨_, h, _⟩ | ⟨_, h⟩ <;> cases h
      | wait => cases (wr_wait a).1
      | free => cases (wr_free a).1
      | @hold m i b i20 =>
        rcases (wr_hold a).2 with ⟨lt, e, rfl⟩ | ⟨ge, e, rfl⟩
        · obtain rfl : n = 97 + q := by dsimp only at e; omega
          refine quiet (Y' := Z.did ⟨.put, 97 + q, 0, 0⟩) k2 r' nofun (I.writes fq trivial trivial (.hold rfl (by omega)) id fun ids l => ⟨ids, l, ?_⟩)
          show _ ++ List.replicate i (97 + q) ++ [(97 + q) % 256] = _ ++ List.replicate (i + 1) (97 + q)
          rw [Nat.mod_eq_of_lt (by omega), List.append_assoc, ← List.replicate_succ']
        · obtain rfl : n = 10 := e
          obtain rfl : i = 20 := by omega
          refine quiet (Y' := Z.did ⟨.put, 10, 0, 0⟩) k2 r' nofun (I.writes fq trivial trivial (.free rfl) id fun ids l => ⟨ids ++ [q], fun j m => ?_, ?_⟩)
          · rcases List.mem_append.1 m with m | m
            · exact l j m
            · cases List.mem_singleton.1 m; exact q16
          · show _ ++ List.replicate 20 (97 + q) ++ [10] = _ ++ []
            rw [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_nil, List.append_assoc]; rfl
    | @opens Z h bz p =>
      obtain rfl := me h
      obtain ⟨_, a, _⟩ := ok (p 0 (by decide))
      rw [List.append_nil]
      rw [bz] at fq cc
      cases cc with
      | ask => rcases wr_ask a with ⟨_, h, _⟩ | ⟨_, h⟩ <;> cases h
      | hold => cases (wr_hold a).1
      | free => cases (wr_free a).1
      | new _ b => exact quiet (Y' := { Z with box := .open_ }) k2 rq (fun _ _ => ⟨rfl, nofun⟩) (I.client fq (.new nofun fun _ => b nofun) Iff.rfl rfl id)
      | wait => exact quiet (Y' := { Z with box := .open_ }) k2 rq nofun (I.client fq .wait ⟨nofun, nofun⟩ rfl fun _ => nofun)
    | @hears Z w h bz w32 p =>
      obtain rfl := me h
      obtain ⟨t', a, r'⟩ := ok p
      rw [List.append_nil]
      rw [bz] at fq cc
      cases cc with
      | ask b => cases b
      | hold b => cases b
      | free b => cases b
      | new b =>
        obtain ⟨_, e⟩ := wr_new a
        obtain rfl := b w rfl
        rw [show ((Call.mk .recv 0 0 (q + 16 * kk)).r : Int) % 16 = q by dsimp only; omega, show ((Call.mk .recv 0 0 (q + 16 * kk)).r : Int) / 16 = kk by dsimp only; omega] at e
        subst e
        exact quiet (Y' := Z.did ⟨.recv, 0, 0, q + 16 * kk⟩) k2 r' (fun _ n => absurd bz (n _)) (I.client fq (.ask rfl) Iff.rfl rfl id)
      | @wait m =>
        obtain ⟨_, e⟩ := wr_wait a
        subst e
        exact quiet (Y' := Z.did ⟨.recv, 0, 0, w⟩) k2 r' nofun (I.client fq (.hold rfl (by omega)) ⟨fun _ => ⟨w, rfl⟩, fun _ => trivial⟩ rfl fun a => absurd rfl (a w))
    | @sends_not Z to w n h bz no w32 n0 n100 p =>
      obtain rfl := me h
      obtain ⟨t', a, r'⟩ := ok p
      rw [List.append_nil]
      rw [bz] at fq cc
      cases cc with
      | new => cases (wr_new a).1
      | wait => cases (wr_wait a).1
      | hold => cases (wr_hold a).1
      | ask b =>
        rcases wr_ask a with ⟨_, _, _, _, e⟩ | ⟨_, h⟩
        · rw [if_neg (by exact n0)] at e; subst e
          exact quiet (Y' := Z.did ⟨.send, to, w, n⟩) k2 r' nofun (I.client fq (.ask rfl) Iff.rfl rfl id)
        · cases h
      | free b =>
        obtain ⟨_, _, _, e⟩ := wr_free a
        rw [if_neg (by exact n0)] at e; subst e
        exact quiet (Y' := Z.did ⟨.send, to, w, n⟩) k2 r' nofun (I.client fq (.free rfl) Iff.rfl rfl id)
    | @sends Z Z2 to w h bz nq ct bo w32 p =>
      obtain rfl := me h
      obtain ⟨t', a, r'⟩ := ok p
      rw [List.append_nil]
      rw [bz] at fq cc
      have bk : (to : Int) = kk → Kp.box = .open_ := fun e => by
        obtain rfl : to = kk := by omega
        cases ct.symm.trans ck; exact bo
      cases cc with
      | new => cases (wr_new a).1
      | wait => cases (wr_wait a).1
      | hold => cases (wr_hold a).1
      | ask b =>
        rcases wr_ask a with ⟨_, _, e1, e2, e⟩ | ⟨_, h⟩
        · rw [if_pos rfl] at e; subst e
          obtain rfl : w = q := by dsimp only at e2; omega
          exact post_ (Y' := Z.did ⟨.send, to, w, 0⟩) ct e1 k2 r' nofun (I.request fq (bk e1))
        · cases h
      | free b =>
        obtain ⟨_, e1, e2, e⟩ := wr_free a
        rw [if_pos rfl] at e; subst e
        obtain rfl : w = 16 + q := by dsimp only at e2; omega
        exact post_ (Y' := Z.did ⟨.send, to, 16 + q, 0⟩) ct e1 k2 r' nofun (I.release fq (bk e1))
end
/-- **Every step**, whoever makes it -/
theorem State.step {q0 q : Nat} {O i o : List Nat} {C C' : Crew} (S : State q0 O C) (g : CStep 3 Allowed C q i o C') : State q0 (O ++ o) C' := by
  cases S with
  | alone a b c d e f h => subst h; exact alone_step a b c d e f g
  | shop a b c d e f h i j k l m n o p => exact shop_step a b c d e f h i j k l m n o p g
/-- **Mutual exclusion**: whatever the processes do, as long as each of them follows its own protocol, only whole lines are written, one after the other -/
theorem lines_whole {q : Nat} {I O : List Nat} {C : Crew} (g : CSteps 3 Allowed (one q) I O C) : Whole O :=
  (CSteps.always (J := fun _ O C => State q O C) (.alone (if_pos rfl) rfl rfl rfl rfl (fun x n => if_neg n) rfl) (fun _ _ _ _ _ _ _ S g => S.step g) g).whole
end Many.Mutex
#print axioms Many.Mutex.lines_whole
