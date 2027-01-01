-- SPDX-License-Identifier: Apache-2.0
/-
  The lock server and its clients (`Locks.lean`) get on, on every fair run: lines are written again and again, and each client whose question has reached the lock server gets the lock, in the order of the questions, after a known number of turns.

  `Mutex.lean` says that nothing wrong happens, and that is true also if nothing happens.  Here, as there, nothing is used of the programs but their protocols.

    Part 1  the processes as one small machine: the first program, the lock server and its clients, each in the state of its protocol, with their windows and lags (`Plan`, `Turn_`)
    Part 2  each step of the machine of calls with lags (`LibFlow.lean`) is one of it (`Abs.step`)
    Part 3  what is always true (`Tidy`): no question is lost, and the lock server never thinks that somebody has the lock when nobody has it, unless the message that gives it back is on its way
    Part 4  how many calls are missing until the next line is finished, and whose turn it is (`Rank`, `Rank.step`): 91 at most
    Part 5  who waits is served in turn (`Waits`)
    Part 6  the theorems

  Main theorems: `lines_go_on`, `all_served`.

  What is not true: that a client that asks is heard.  `msg_send` doesn't wait, and a message that finds the window of the lock server closed is refused; the others may be faster each time.  So the second theorem begins when the question has arrived.
-/
import LibFlow
import LocksGo
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option autoImplicit false
set_option linter.deprecated false
namespace Many.Mutex
open MIR.Locks
open Many.Library

/-! ## Part 1. One small machine -/
/-- **All processes but for their code**: `new`: the client that the first program has started and still has to tell who it is; `ks`, `kb`: the lock server and its window; `f`: the clients; `n`: the lags -/
structure Plan where
  new : Option Nat
  ks : KSt
  kb : Box
  f : Clients
  n : Nat → Nat
/-- **What the process `x` does in its turn**: `q0` is the first program, and `kk` the lock server.  In the list: what is written -/
inductive Turn_ (q0 kk : Nat) (P : Plan) (x : Nat) : Deed → List Nat → Plan → Prop
  | still {d} : d ≠ .call → Turn_ q0 kk P x d [] P
  | waits : (x = kk ∧ P.kb = .open_ ∨ ∃ s, P.f x = some (s, .open_)) → Turn_ q0 kk P x .call [] P
  | less {m} : P.n x = m + 1 → (x = kk → P.kb ≠ .open_) → (∀ s, P.f x ≠ some (s, .open_)) → Turn_ q0 kk P x .call [] { P with n := upd P.n x m }
  /-- the first program starts a client, or finds that there is no number -/
  | starts {c} : x = q0 → P.n q0 = 0 → P.new = none → P.f c = none → c ≠ q0 → c ≠ kk → c < 16 → Turn_ q0 kk P x .call [] { P with new := some c, f := P.f.set c (some (.new, .shut)), n := upd P.n c 2 }
  | starts_not : x = q0 → P.new = none → (∀ c, c < 16 → c ≠ q0 → c ≠ kk → P.f c ≠ none) → Turn_ q0 kk P x .call [] P
  /-- it tells it who it is -/
  | tells {c m} : x = q0 → P.new = some c → P.f c = some (.new, .open_) → m ≤ 1 → Turn_ q0 kk P x .call [] { P with new := none, f := P.f.set c (some (.new, .full (c + 16 * kk))), n := upd P.n c m }
  | tells_not {c b} : x = q0 → P.new = some c → P.f c = some (.new, b) → b ≠ .open_ → Turn_ q0 kk P x .call [] P
  /-- the lock server opens its window, and looks at a message -/
  | opens {h l} : x = kk → P.kb = .shut → P.ks = .idle h l → Turn_ q0 kk P x .call [] { P with kb := .open_ }
  | looks {h l w} : x = kk → P.n kk = 0 → P.kb = .full w → P.ks = .idle h l → Turn_ q0 kk P x .op [] { P with ks := if 16 ≤ w then settle false l else settle h (if l.length < 15 then l ++ [w] else l), kb := .shut }
  /-- it gives the lock to a client -/
  | grants {c l j m} : x = kk → P.kb = .shut → P.ks = .grant c l → P.f c = some (.wait c kk j, .open_) → m ≤ 1 → Turn_ q0 kk P x .call [] { P with ks := .idle true l, f := P.f.set c (some (.wait c kk j, .full 1)), n := upd P.n c m }
  | grants_not {c l j b} : x = kk → P.kb = .shut → P.ks = .grant c l → P.f c = some (.wait c kk j, b) → b ≠ .open_ → Turn_ q0 kk P x .call [] P
  /-- a client opens its window, and looks at its first message, and at the answer -/
  | listens {s} : P.f x = some (s, .shut) → (s = .new ∨ ∃ j, s = .wait x kk j) → Turn_ q0 kk P x .call [] { P with f := P.f.set x (some (s, .open_)) }
  | learns : P.f x = some (.new, .full (x + 16 * kk)) → Turn_ q0 kk P x .op [] { P with f := P.f.set x (some (.ask x kk 0, .shut)) }
  | gets {j w} : P.f x = some (.wait x kk j, .full w) → Turn_ q0 kk P x .op [] { P with f := P.f.set x (some (.hold x kk j 0, .shut)) }
  /-- it asks for the lock -/
  | asks {j m} : P.f x = some (.ask x kk j, .shut) → j < 3 → P.kb = .open_ → m ≤ 1 → Turn_ q0 kk P x .call [] { P with kb := .full x, f := P.f.set x (some (.wait x kk j, .shut)), n := upd P.n kk m }
  | asks_not {j} : P.f x = some (.ask x kk j, .shut) → j < 3 → P.kb ≠ .open_ → Turn_ q0 kk P x .call [] P
  /-- it writes -/
  | letter {j i} : P.f x = some (.hold x kk j i, .shut) → i < 20 → Turn_ q0 kk P x .call [97 + x] { P with f := P.f.set x (some (.hold x kk j (i + 1), .shut)) }
  | newline {j} : P.f x = some (.hold x kk j 20, .shut) → Turn_ q0 kk P x .call [10] { P with f := P.f.set x (some (.free x kk j, .shut)) }
  /-- it gives the lock back -/
  | frees {j m} : P.f x = some (.free x kk j, .shut) → P.kb = .open_ → m ≤ 1 → Turn_ q0 kk P x .call [] { P with kb := .full (16 + x), f := P.f.set x (some (.ask x kk (j + 1), .shut)), n := upd P.n kk m }
  | frees_not {j} : P.f x = some (.free x kk j, .shut) → P.kb ≠ .open_ → Turn_ q0 kk P x .call [] P
  /-- it is over -/
  | leaves {j} : P.f x = some (.ask x kk j, .shut) → 3 ≤ j → Turn_ q0 kk P x .call [] { P with f := P.f.set x none }

/-! ## Part 2. The machine of calls is this one -/
/-- what the first program does, from `new` -/
def stOf (kk : Nat) : Option Nat → SSt
  | none => .run kk
  | some c => .tell kk c
def tellOf : Option Nat → Nat → Prop
  | none => fun _ => False
  | some c => (· = c)
/-- the calls and lags `C`, `n` are as `P` says -/
structure Raw (q0 kk : Nat) (C : Crew) (n : Nat → Nat) (P : Plan) : Prop where
  lag : P.n = n
  first : ∃ X, C q0 = some X ∧ X.k = 0 ∧ X.whole = true ∧ X.box = .shut ∧ starterP.run (evs X.A) = some (stOf kk P.new)
  ne : kk ≠ q0
  k16 : kk < 16
  server : ∃ X, C kk = some X ∧ X.k = 1 ∧ X.box = P.kb ∧ keeperP.run (evs X.A) = some P.ks
  link : ∀ x, x ≠ q0 → x ≠ kk → Link C P.f x
  f0 : P.f q0 = none
  fk : P.f kk = none
/-- **... and the invariant of `Mutex.lean` holds** -/
structure Abs (q0 kk : Nat) (C : Crew) (n : Nat → Nat) (O : List Nat) (P : Plan) : Prop extends Raw q0 kk C n P where
  shop : Shop (tellOf P.new) kk P.ks P.kb P.f O
  told : ∀ c, P.new = some c → ∃ b, P.f c = some (.new, b) ∧ ∀ w, b ≠ .full w
section
variable {q0 kk x : Nat} {C C' : Crew} {n n' : Nat → Nat} {O o : List Nat} {P P' : Plan} {d : Deed}
/-- who is what follows from the calls -/
theorem Raw.abs (R : Raw q0 kk C n P) (S : State q0 O C) : Abs q0 kk C n O P := by
  obtain ⟨X, c0, k0, w0, b0, r0⟩ := R.first
  obtain ⟨Kp, ck, k1, bk, rk⟩ := R.server
  cases S with
  | alone _ _ _ _ _ no => rw [no kk R.ne] at ck; cases ck
  | @shop X' s kk' Kp' ks f tell c0' _ _ _ r0' te ne' k16' ck' k1' rk' L f0 fk I =>
    cases c0.symm.trans c0'
    cases r0.symm.trans r0'
    obtain rfl : kk' = kk := Classical.byContradiction fun h => by
      rcases L kk R.ne (Ne.symm h) with ⟨h, _⟩ | ⟨Y, _, c, k2, _⟩
      · rw [ck] at h; cases h
      · cases ck.symm.trans c; rw [k1] at k2; cases k2
    cases ck.symm.trans ck'
    cases rk.symm.trans rk'
    obtain rfl : f = P.f := funext fun x => by
      by_cases h : x = q0
      · subst h; rw [f0, R.f0]
      by_cases h' : x = kk'
      · subst h'; rw [fk, R.fk]
      rcases L x h h' with ⟨a, b⟩ | ⟨Y, s, a, _, r, b⟩ <;> rcases R.link x h h' with ⟨a', b'⟩ | ⟨Y', s', a', _, r', b'⟩
      · rw [b, b']
      · rw [a] at a'; cases a'
      · rw [a] at a'; cases a'
      · cases a.symm.trans a'; cases r.symm.trans r'; rw [b, b']
    rw [bk] at I
    have e : tell = tellOf P.new ∧ ∀ c, P.new = some c → ∃ b, P.f c = some (.new, b) ∧ ∀ w, b ≠ .full w := by
      generalize P.new = o at te
      cases o with
      | none => exact ⟨te.2, nofun⟩
      | some c =>
        obtain ⟨_, c', e, h, b⟩ := te
        obtain rfl : c = c' := by omega
        exact ⟨h, fun _ e => by cases e; exact b⟩
    rw [e.1] at I
    exact ⟨R, I, e.2⟩
/-- **Each step of the machine of calls with lags is one of the small machine** -/
theorem Raw.step (A : Abs q0 kk C n O P) (g : LStep 3 Allowed C n x d o C' n') : ∃ P', Turn_ q0 kk P x d o P' ∧ Raw q0 kk C' n' P' := by
  obtain ⟨⟨ln, ⟨X, c0, k0, w0, b0, r0⟩, ne, k16, ⟨Kp, ck, k1, bk, rk⟩, L, f0, fk⟩, I, T⟩ := A
  have same : Raw q0 kk C n P := ⟨ln, ⟨X, c0, k0, w0, b0, r0⟩, ne, k16, ⟨Kp, ck, k1, bk, rk⟩, L, f0, fk⟩
  by_cases e0 : x = q0
  · -- the first program
    subst e0
    have me : ∀ {Y : Actor}, C x = some Y → Y = X := fun {Y} h => Option.some.inj (h.symm.trans c0)
    have ok : ∀ {c : Call}, Allowed X.k (X.A ++ [c]) → ∃ s', starterP.next (stOf kk P.new) (evOf c) = some s' ∧ starterP.run (evs (X.A ++ [c])) = some s' := fun h => by rw [k0] at h; exact nx r0 h
    have fn : ∀ {c : Call}, Allowed X.k (X.A ++ [c]) → c.fn = .start ∨ c.fn = .send := fun h => by
      obtain ⟨_, a, _⟩ := ok h
      generalize P.new = w at a
      cases w with
      | none => exact .inl (st_run a).1
      | some c => exact .inr (st_tell a).1
    have quiet : ∀ {c : Call}, starterP.run (evs (X.A ++ [c])) = some (stOf kk P.new) → Raw x kk (C.set x (some (X.did c))) n P := fun r =>
      ⟨ln, ⟨_, set_same, k0, w0, rfl, r⟩, ne, k16, ⟨Kp, (set_ne ne).trans ck, k1, bk, rk⟩, fun y a b => (L y a b).other a, f0, fk⟩
    cases g with
    | still h => exact ⟨P, .still h, same⟩
    | waits h b => obtain rfl := me h; rw [b0] at b; cases b
    | less h b nx => exact ⟨_, .less (by rw [ln]; exact nx) (fun e => absurd e.symm ne) (fun s e => by rw [f0] at e; cases e), ⟨by show upd P.n _ _ = _; rw [ln], ⟨X, c0, k0, w0, b0, r0⟩, ne, k16, ⟨Kp, ck, k1, bk, rk⟩, L, f0, fk⟩⟩
    | hears h b => obtain rfl := me h; rw [b0] at b; cases b
    | put h _ _ _ p => obtain rfl := me h; rcases fn p with h | h <;> cases h
    | opens h _ _ p => obtain rfl := me h; rcases fn (p 0 (by decide)) with h | h <;> cases h
    | exits h _ _ p => obtain rfl := me h; rcases fn p with h | h <;> cases h
    | @sends _ Y to w m h _ _ nq ct bo w32 m1 p =>
      obtain rfl := me h
      obtain ⟨s', a, r'⟩ := ok p
      cases en : P.new with
      | none => rw [en] at a; cases (st_run a).1
      | some c =>
        rw [en] at a
        obtain ⟨_, a1, a2, e⟩ := st_tell a
        obtain ⟨b, fc, nf⟩ := T c en
        obtain rfl : to = c := by dsimp only at a1; omega
        obtain rfl : w = to + 16 * kk := by dsimp only at a2; omega
        have tk : to ≠ kk := fun e => by rw [e, fk] at fc; cases fc
        rcases L to nq tk with ⟨n, _⟩ | ⟨Y', s2, c2, y2, r2, f2⟩
        · rw [ct] at n; cases n
        cases ct.symm.trans c2
        cases fc.symm.trans f2
        rw [if_pos rfl] at e; subst e
        rw [bo] at fc
        refine ⟨_, .tells rfl en fc m1, by show upd P.n _ _ = _; rw [ln], ⟨_, (set_ne (Ne.symm nq)).trans set_same, k0, w0, rfl, r'⟩, ne, k16, ⟨Kp, (set_ne (Ne.symm tk)).trans ((set_ne ne).trans ck), k1, bk, rk⟩, fun y a b => ?_, (fset_ne (Ne.symm nq)).trans f0, (fset_ne (Ne.symm tk)).trans fk⟩
        by_cases q' : y = to
        · subst q'; exact Link.same (Y := { Y with box := .full (y + 16 * kk) }) y2 r2
        · exact ((L y a b).other a).both q'
    | @sends_not _ to w r h _ _ no w32 n0 n100 p =>
      obtain rfl := me h
      obtain ⟨s', a, r'⟩ := ok p
      cases en : P.new with
      | none => rw [en] at a; cases (st_run a).1
      | some c =>
        rw [en] at a
        obtain ⟨_, a1, a2, e⟩ := st_tell a
        rw [if_neg (by exact n0)] at e; subst e
        obtain ⟨b, fc, nf⟩ := T c en
        refine ⟨P, .tells_not rfl en fc fun bo => ?_, quiet (by rw [en]; exact r')⟩
        obtain rfl : to = c := by dsimp only at a1; omega
        have t0 : to ≠ x := fun e => by rw [e, f0] at fc; cases fc
        have tk : to ≠ kk := fun e => by rw [e, fk] at fc; cases fc
        rcases L to t0 tk with ⟨_, n⟩ | ⟨Y', s2, c2, y2, r2, f2⟩
        · rw [fc] at n; cases n
        cases fc.symm.trans f2
        exact no.elim t0 fun no => no _ c2 bo
    | @starts _ y j i h _ n0 sh ci i16 p =>
      obtain rfl := me h
      obtain ⟨s', a, r'⟩ := ok p
      cases en : P.new with
      | some c => rw [en] at a; cases (st_tell a).1
      | none =>
        rw [en] at a
        obtain ⟨_, y2, e⟩ := st_run a
        rw [if_pos (show i < 16 from i16)] at e; subst e
        obtain rfl : y = 2 := y2
        have j2 : j = 2 := by unfold shelf at sh; rw [if_pos w0, if_pos (by decide)] at sh; cases sh; rfl
        subst j2
        have nq : i ≠ x := fun e => by rw [e, c0] at ci; cases ci
        have nk : i ≠ kk := fun e => by rw [e, ck] at ci; cases ci
        have fi : P.f i = none := by
          rcases L i nq nk with ⟨_, n⟩ | ⟨_, _, c2, _⟩
          · exact n
          · rw [ci] at c2; cases c2
        refine ⟨_, .starts rfl (by rw [ln]; exact n0) en fi nq nk i16, by show upd P.n _ _ = _; rw [ln], ⟨_, (set_ne (Ne.symm nq)).trans set_same, k0, w0, rfl, r'⟩, ne, k16, ⟨Kp, (set_ne (Ne.symm nk)).trans ((set_ne ne).trans ck), k1, bk, rk⟩, fun y a b => ?_, (fset_ne (Ne.symm nq)).trans f0, (fset_ne (Ne.symm nk)).trans fk⟩
        by_cases q' : y = i
        · subst q'; exact Link.same (Y := ⟨2, false, [], .shut⟩) rfl rfl
        · exact ((L y a b).other a).both q'
    | @starts_not _ y r h _ _ n16 _ full p =>
      obtain rfl := me h
      obtain ⟨s', a, r'⟩ := ok p
      cases en : P.new with
      | some c => rw [en] at a; cases (st_tell a).1
      | none =>
        rw [en] at a
        obtain ⟨_, y2, e⟩ := st_run a
        rw [if_neg (show ¬ r < 16 by omega)] at e; subst e
        obtain rfl : y = 2 := y2
        refine ⟨P, .starts_not rfl en fun c c16 h0 hk fc => ?_, quiet (by rw [en]; exact r')⟩
        refine full (by unfold shelf; rw [if_pos w0, if_pos (by decide)]; nofun) c c16 ?_
        rcases L c h0 hk with ⟨n, _⟩ | ⟨_, _, _, _, _, f2⟩
        · exact n
        · rw [fc] at f2; cases f2
  by_cases ek : x = kk
  · -- the lock server
    subst ek
    have me : ∀ {Y : Actor}, C x = some Y → Y = Kp := fun {Y} h => Option.some.inj (h.symm.trans ck)
    have ok : ∀ {c : Call}, Allowed Kp.k (Kp.A ++ [c]) → ∃ s', keeperP.next P.ks (evOf c) = some s' ∧ keeperP.run (evs (Kp.A ++ [c])) = some s' := fun h => by rw [k1] at h; exact nx rk h
    have fn : ∀ {c : Call}, Allowed Kp.k (Kp.A ++ [c]) → c.fn = .recv ∧ (∃ h l, P.ks = .idle h l) ∨ c.fn = .send ∧ ∃ m l, P.ks = .grant m l := fun h => by
      obtain ⟨_, a, _⟩ := ok h
      generalize P.ks = w at a
      cases w with
      | idle => exact .inl ⟨(kp_idle a).1, _, _, rfl⟩
      | grant => exact .inr ⟨(kp_grant a).1, _, _, rfl⟩
    have quiet : ∀ {K' : Actor} {P' : Plan}, P'.n = n → P'.new = P.new → P'.f = P.f → K'.k = 1 → K'.box = P'.kb → keeperP.run (evs K'.A) = some P'.ks → Raw q0 x (C.set x (some K')) n P' := fun {K' P'} a b c k bx r =>
      ⟨a, ⟨X, (set_ne (Ne.symm ne)).trans c0, k0, w0, b0, by rw [b]; exact r0⟩, ne, k16, ⟨K', set_same, k, bx, r⟩, fun y a b => by rw [c]; exact (L y a b).other b, by rw [c]; exact f0, by rw [c]; exact fk⟩
    cases g with
    | still h => exact ⟨P, .still h, same⟩
    | waits h b => obtain rfl := me h; exact ⟨P, .waits (.inl ⟨rfl, bk.symm.trans b⟩), same⟩
    | less h b nx => obtain rfl := me h; exact ⟨_, .less (by rw [ln]; exact nx) (fun _ => by rw [← bk]; exact b) (fun s e => by rw [fk] at e; cases e), ⟨by show upd P.n _ _ = _; rw [ln], ⟨X, c0, k0, w0, b0, r0⟩, ne, k16, ⟨_, ck, k1, bk, rk⟩, L, f0, fk⟩⟩
    | put h _ _ _ p => obtain rfl := me h; rcases fn p with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
    | exits h _ _ p => obtain rfl := me h; rcases fn p with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
    | starts h _ _ _ _ _ p => obtain rfl := me h; rcases fn p with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
    | starts_not h _ _ _ _ _ p => obtain rfl := me h; rcases fn p with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
    | @opens Z h b _ p =>
      obtain rfl := me h
      rcases fn (p 0 (by decide)) with ⟨_, h0, l0, i⟩ | ⟨h, _⟩
      · exact ⟨_, .opens rfl (bk.symm.trans b) i, quiet (K' := { Z with box := .open_ }) ln rfl rfl k1 rfl rk⟩
      · cases h
    | @hears Z w h b w32 n0 p =>
      obtain rfl := me h
      obtain ⟨s', a, r'⟩ := ok p
      rcases fn p with ⟨_, h0, l0, i⟩ | ⟨h, _⟩
      · rw [i] at a
        obtain ⟨_, e⟩ := kp_idle a
        subst e
        exact ⟨_, .looks rfl (by rw [ln]; exact n0) (bk.symm.trans b) i, quiet (K' := Z.did ⟨.recv, 0, 0, w⟩) ln rfl rfl k1 rfl r'⟩
      · cases h
    | @sends_not Z to w r h bz _ no w32 n0 n100 p =>
      obtain rfl := me h
      obtain ⟨s', a, r'⟩ := ok p
      rcases fn p with ⟨h, _⟩ | ⟨_, m, l0, i⟩
      · cases h
      rw [i] at a
      obtain ⟨_, a1, _, e⟩ := kp_grant a
      rw [if_neg (by exact n0)] at e; subst e
      obtain rfl : to = m := a1
      obtain ⟨⟨sm, bm⟩, fm, wm⟩ := I.asked (m := to) (List.mem_append_right _ (by rw [i]; exact List.mem_cons_self))
      obtain ⟨_, cm⟩ := I.cl fm
      cases cm with
      | @wait j =>
        refine ⟨P, .grants_not rfl (bk.symm.trans bz) i fm fun bo => ?_, quiet (K' := Z.did ⟨.send, to, w, r⟩) ln rfl rfl k1 (bz.symm.trans bk) (by rw [i]; exact r')⟩
        have t0 : to ≠ q0 := fun e => by rw [e, f0] at fm; cases fm
        have tk : to ≠ x := fun e => by rw [e, fk] at fm; cases fm
        rcases L to t0 tk with ⟨_, n⟩ | ⟨Y', s2, c2, y2, r2, f2⟩
        · rw [fm] at n; cases n
        cases fm.symm.trans f2
        exact no.elim tk fun no => no _ c2 bo
      | _ => exact wm.elim
    | @sends Z Y to w m h b _ nq ct bo w32 m1 p =>
      obtain rfl := me h
      obtain ⟨s', a, r'⟩ := ok p
      rcases fn p with ⟨h, _⟩ | ⟨_, m', l0, i⟩
      · cases h
      rw [i] at a
      obtain ⟨_, a1, a2, e⟩ := kp_grant a
      rw [if_pos rfl] at e; subst e
      obtain rfl : to = m' := a1
      obtain rfl : w = 1 := a2
      obtain ⟨⟨sm, bm⟩, fm, wm⟩ := I.asked (m := to) (List.mem_append_right _ (by rw [i]; exact List.mem_cons_self))
      have t0 : to ≠ q0 := fun e => by rw [e, f0] at fm; cases fm
      rcases L to t0 nq with ⟨n, _⟩ | ⟨Y', s2, c2, y2, r2, f2⟩
      · rw [ct] at n; cases n
      cases ct.symm.trans c2
      cases fm.symm.trans f2
      obtain ⟨_, cm⟩ := I.cl fm
      rw [bo] at fm
      cases cm with
      | @wait j =>
        refine ⟨_, .grants rfl (bk.symm.trans b) i fm m1, by show upd P.n _ _ = _; rw [ln], ⟨X, (set_ne (Ne.symm t0)).trans ((set_ne (Ne.symm ne)).trans c0), k0, w0, b0, r0⟩, ne, k16, ⟨Z.did ⟨.send, to, 1, 0⟩, (set_ne (Ne.symm nq)).trans set_same, k1, b.symm.trans bk, r'⟩, fun y a b' => ?_, (fset_ne (Ne.symm t0)).trans f0, (fset_ne (Ne.symm nq)).trans fk⟩
        by_cases q' : y = to
        · subst q'; exact Link.same (Y := { Y with box := .full 1 }) y2 r2
        · exact ((L y a b').other b').both q'
      | _ => exact wm.elim
  · -- a client
    rcases L x e0 ek with ⟨no_, _⟩ | ⟨Y, t, cq, k2, rq, fq⟩
    · have no : ∀ {Y}, C x = some Y → False := fun h => by rw [no_] at h; cases h
      cases g with
      | still h => exact ⟨P, .still h, same⟩
      | waits h => exact (no h).elim
      | less h => exact (no h).elim
      | put h => exact (no h).elim
      | opens h => exact (no h).elim
      | hears h => exact (no h).elim
      | sends h => exact (no h).elim
      | sends_not h => exact (no h).elim
      | starts h => exact (no h).elim
      | starts_not h => exact (no h).elim
      | exits h => exact (no h).elim
    obtain ⟨q16, cc⟩ := I.cl fq
    have me : ∀ {Z : Actor}, C x = some Z → Z = Y := fun {Z} h => Option.some.inj (h.symm.trans cq)
    have ok : ∀ {c : Call}, Allowed Y.k (Y.A ++ [c]) → ∃ s', writerP.next t (evOf c) = some s' ∧ writerP.run (evs (Y.A ++ [c])) = some s' := fun h => by rw [k2] at h; exact nx rq h
    have quiet : ∀ {Y' : Actor} {t'} {P' : Plan}, P'.n = n → P'.new = P.new → P'.ks = P.ks → P'.kb = P.kb → P'.f = P.f.set x (some (t', Y'.box)) → Y'.k = 2 → writerP.run (evs Y'.A) = some t' → Raw q0 kk (C.set x (some Y')) n P' := fun {Y' t' P'} a b c d e k r =>
      ⟨a, ⟨X, (set_ne (Ne.symm e0)).trans c0, k0, w0, b0, by rw [b]; exact r0⟩, ne, k16, ⟨Kp, (set_ne (Ne.symm ek)).trans ck, k1, by rw [d]; exact bk, by rw [c]; exact rk⟩, fun y a' b' => by
        rw [e]
        by_cases q' : y = x
        · subst q'; exact Link.same k r
        · exact (L y a' b').both q', by rw [e]; exact (fset_ne (Ne.symm e0)).trans f0, by rw [e]; exact (fset_ne (Ne.symm ek)).trans fk⟩
    have fset_id : ∀ {c}, P.f x = c → P.f.set x c = P.f := fun h => funext fun y => by unfold Clients.set; split; (rename_i e; rw [e, h]); rfl
    -- a message to the lock server
    have post_ : ∀ {Z : Actor} {to w m : Nat} {t'} {Y' : Actor}, C to = some Z → (to : Int) = kk → Y'.k = 2 → writerP.run (evs Y'.A) = some t' → Raw q0 kk ((C.set x (some Y')).set to (some { Z with box := .full w })) (upd n to m) { P with kb := .full w, f := P.f.set x (some (t', Y'.box)), n := upd P.n kk m } := fun {Z to w m t' Y'} ct e a r => by
      obtain rfl : to = kk := by omega
      cases ct.symm.trans ck
      refine ⟨by show upd P.n _ _ = _; rw [ln], ⟨X, (set_ne (Ne.symm ne)).trans ((set_ne (Ne.symm e0)).trans c0), k0, w0, b0, r0⟩, ne, k16, ⟨{ Kp with box := .full w }, set_same, k1, rfl, rk⟩, fun y a' b => ?_, (fset_ne (Ne.symm e0)).trans f0, (fset_ne (Ne.symm ek)).trans fk⟩
      by_cases q' : y = x
      · subst q'; exact (Link.same a r).other b
      · exact ((L y a' b).both q').other b
    cases g with
    | still h => exact ⟨P, .still h, same⟩
    | waits h b => obtain rfl := me h; exact ⟨P, .waits (.inr ⟨t, by rw [fq, b]⟩), same⟩
    | less h b nx => obtain rfl := me h; exact ⟨_, .less (by rw [ln]; exact nx) (fun e => absurd e ek) (fun s e => by rw [fq] at e; exact b (congrArg (fun c => c.2) (Option.some.inj e))), ⟨by show upd P.n _ _ = _; rw [ln], ⟨X, c0, k0, w0, b0, r0⟩, ne, k16, ⟨Kp, ck, k1, bk, rk⟩, L, f0, fk⟩⟩
    | starts h _ _ _ _ _ p =>
      obtain rfl := me h
      obtain ⟨_, a, _⟩ := ok p
      cases cc with
      | new => cases (wr_new a).1
      | ask => rcases wr_ask a with ⟨_, h, _⟩ | ⟨_, h⟩ <;> cases h
      | wait => cases (wr_wait a).1
      | hold => cases (wr_hold a).1
      | free => cases (wr_free a).1
    | starts_not h _ _ _ _ _ p =>
      obtain rfl := me h
      obtain ⟨_, a, _⟩ := ok p
      cases cc with
      | new => cases (wr_new a).1
      | ask => rcases wr_ask a with ⟨_, h, _⟩ | ⟨_, h⟩ <;> cases h
      | wait => cases (wr_wait a).1
      | hold => cases (wr_hold a).1
      | free => cases (wr_free a).1
    | exits h bz _ p =>
      obtain rfl := me h
      obtain ⟨_, a, _⟩ := ok p
      rw [bz] at fq
      cases cc with
      | new => cases (wr_new a).1
      | wait => cases (wr_wait a).1
      | hold => cases (wr_hold a).1
      | free => cases (wr_free a).1
      | @ask j b =>
        rcases wr_ask a with ⟨_, h, _⟩ | ⟨j3, _⟩
        · cases h
        refine ⟨_, .leaves fq j3, ln, ⟨X, (set_ne (Ne.symm e0)).trans c0, k0, w0, b0, r0⟩, ne, k16, ⟨Kp, (set_ne (Ne.symm ek)).trans ck, k1, bk, rk⟩, fun y a' b => ?_, (fset_ne (Ne.symm e0)).trans f0, (fset_ne (Ne.symm ek)).trans fk⟩
        by_cases q' : y = x
        · subst q'; exact .gone
        · exact (L y a' b).both q'
    | @put Z c h bz _ n32 p =>
      obtain rfl := me h
      obtain ⟨t', a, r'⟩ := ok p
      rw [bz] at fq
      cases cc with
      | new => cases (wr_new a).1
      | ask => rcases wr_ask a with ⟨_, h, _⟩ | ⟨_, h⟩ <;> cases h
      | wait => cases (wr_wait a).1
      | free => cases (wr_free a).1
      | @hold m i b i20 =>
        rcases (wr_hold a).2 with ⟨lt, e, rfl⟩ | ⟨ge, e, rfl⟩
        · obtain rfl : c = 97 + x := by dsimp only at e; omega
          rw [Nat.mod_eq_of_lt (by omega)]
          exact ⟨_, .letter fq lt, quiet (Y' := Z.did ⟨.put, 97 + x, 0, 0⟩) ln rfl rfl rfl rfl k2 r'⟩
        · obtain rfl : c = 10 := e
          obtain rfl : i = 20 := by omega
          exact ⟨_, .newline fq, quiet (Y' := Z.did ⟨.put, 10, 0, 0⟩) ln rfl rfl rfl rfl k2 r'⟩
    | @opens Z h bz _ p =>
      obtain rfl := me h
      obtain ⟨_, a, _⟩ := ok (p 0 (by decide))
      rw [bz] at fq
      cases cc with
      | ask => rcases wr_ask a with ⟨_, h, _⟩ | ⟨_, h⟩ <;> cases h
      | hold => cases (wr_hold a).1
      | free => cases (wr_free a).1
      | new => exact ⟨_, .listens fq (.inl rfl), quiet (Y' := { Z with box := .open_ }) ln rfl rfl rfl rfl k2 rq⟩
      | wait => exact ⟨_, .listens fq (.inr ⟨_, rfl⟩), quiet (Y' := { Z with box := .open_ }) ln rfl rfl rfl rfl k2 rq⟩
    | @hears Z w h bz w32 _ p =>
      obtain rfl := me h
      obtain ⟨t', a, r'⟩ := ok p
      rw [bz] at fq cc
      cases cc with
      | ask b => cases b
      | hold b => cases b
      | free b => cases b
      | new b =>
        obtain ⟨_, e⟩ := wr_new a
        obtain rfl := b w rfl
        rw [show ((Call.mk .recv 0 0 (x + 16 * kk)).r : Int) % 16 = x by dsimp only; omega, show ((Call.mk .recv 0 0 (x + 16 * kk)).r : Int) / 16 = kk by dsimp only; omega] at e
        subst e
        exact ⟨_, .learns fq, quiet (Y' := Z.did ⟨.recv, 0, 0, x + 16 * kk⟩) ln rfl rfl rfl rfl k2 r'⟩
      | @wait m =>
        obtain ⟨_, e⟩ := wr_wait a
        subst e
        exact ⟨_, .gets fq, quiet (Y' := Z.did ⟨.recv, 0, 0, w⟩) ln rfl rfl rfl rfl k2 r'⟩
    | @sends_not Z to w r h bz _ no w32 n0 n100 p =>
      obtain rfl := me h
      obtain ⟨t', a, r'⟩ := ok p
      rw [bz] at fq
      have bk' : (to : Int) = kk → P.kb ≠ .open_ := fun e o => by
        obtain rfl : to = kk := by omega
        exact no.elim (fun e => ek e.symm) fun no => no _ ck (bk.trans o)
      cases cc with
      | new => cases (wr_new a).1
      | wait => cases (wr_wait a).1
      | hold => cases (wr_hold a).1
      | ask b =>
        rcases wr_ask a with ⟨j3, _, e1, _, e⟩ | ⟨_, h⟩
        · rw [if_neg (by exact n0)] at e; subst e
          exact ⟨P, .asks_not fq j3 (bk' e1), quiet (Y' := Z.did ⟨.send, to, w, r⟩) ln rfl rfl rfl (fset_id fq).symm k2 r'⟩
        · cases h
      | free b =>
        obtain ⟨_, e1, _, e⟩ := wr_free a
        rw [if_neg (by exact n0)] at e; subst e
        exact ⟨P, .frees_not fq (bk' e1), quiet (Y' := Z.did ⟨.send, to, w, r⟩) ln rfl rfl rfl (fset_id fq).symm k2 r'⟩
    | @sends Z Z2 to w m h bz _ nq ct bo w32 m1 p =>
      obtain rfl := me h
      obtain ⟨t', a, r'⟩ := ok p
      rw [bz] at fq
      have bk' : (to : Int) = kk → P.kb = .open_ := fun e => by
        obtain rfl : to = kk := by omega
        cases ct.symm.trans ck; exact bk.symm.trans bo
      cases cc with
      | new => cases (wr_new a).1
      | wait => cases (wr_wait a).1
      | hold => cases (wr_hold a).1
      | ask b =>
        rcases wr_ask a with ⟨j3, _, e1, e2, e⟩ | ⟨_, h⟩
        · rw [if_pos rfl] at e; subst e
          obtain rfl : w = x := by dsimp only at e2; omega
          exact ⟨_, .asks fq j3 (bk' e1) m1, post_ (Y' := Z.did ⟨.send, to, w, 0⟩) ct e1 k2 r'⟩
        · cases h
      | free b =>
        obtain ⟨_, e1, e2, e⟩ := wr_free a
        rw [if_pos rfl] at e; subst e
        obtain rfl : w = 16 + x := by dsimp only at e2; omega
        exact ⟨_, .frees fq (bk' e1) m1, post_ (Y' := Z.did ⟨.send, to, 16 + x, 0⟩) ct e1 k2 r'⟩
/-- ... and the invariant holds after it -/
theorem Abs.step (A : Abs q0 kk C n O P) (S : State q0 O C) (g : LStep 3 Allowed C n x d o C' n') : ∃ P', Turn_ q0 kk P x d o P' ∧ Abs q0 kk C' n' (O ++ o) P' := by
  obtain ⟨P', t, R⟩ := Raw.step A g
  exact ⟨P', t, R.abs (S.step g.plain)⟩
end

/-! ## Part 3. What is always true -/
/-- **What `Shop` doesn't say**, since nothing wrong happens without it:
    * `empty`: if nobody has the lock, nobody waits for long in the queue;
    * `busy`: if the lock server thinks that somebody has the lock, that is so, or the message that gives it back is in its window;
    * `back`: and such a message comes only then;
    * `kept`: **no question is lost**: who has asked is in the queue, or its question is in the window of the lock server -/
structure Tidy (q0 kk : Nat) (P : Plan) : Prop where
  empty : ∀ l, P.ks = .idle false l → l = []
  busy : ∀ l, P.ks = .idle true l → (∃ x s b, P.f x = some (s, b) ∧ holds s b) ∨ ∃ w, P.kb = .full w ∧ 16 ≤ w
  back : ∀ w, P.kb = .full w → 16 ≤ w → ∃ l, P.ks = .idle true l
  kept : ∀ {x j b}, P.f x = some (.wait x kk j, b) → (∀ w, b ≠ .full w) → x ∈ pend P.kb P.ks
  small : ∀ x, P.n x ≤ 2
section
variable {q0 kk x : Nat} {C C' : Crew} {n n' : Nat → Nat} {O O' o : List Nat} {P P' : Plan} {d : Deed}
theorem upd_small {n : Nat → Nat} {y m : Nat} (h : ∀ x, n x ≤ 2) (l : m ≤ 2) : ∀ x, upd n y m x ≤ 2 := fun x => by unfold upd; split; exact l; exact h x
theorem settle_idle {b b' : Bool} {l l' : List Nat} (h : settle b l = .idle b' l') : b' = b ∧ l' = l ∧ (b = false → l = []) := by
  unfold settle at h
  split at h
  · cases h
  · cases h
    rename_i hh
    refine ⟨rfl, rfl, fun e => ?_⟩
    subst e
    cases l with
    | nil => rfl
    | cons c l => exact absurd rfl (hh c l rfl)
/-- a client changes its state; `holds` and waiting stay as they were -/
theorem Tidy.client (T : Tidy q0 kk P) {s s' : WSt} {b b' : Box} (h : P.f x = some (s, b)) (ho : holds s b → holds s' b') (wa : ∀ j, s' = .wait x kk j → (∀ w, b' ≠ .full w) → s = .wait x kk j ∧ ∀ w, b ≠ .full w) : Tidy q0 kk { P with f := P.f.set x (some (s', b')) } := by
  refine ⟨T.empty, fun l e => ?_, T.back, fun {y j c} e nf => ?_, T.small⟩
  · refine (T.busy l e).imp (fun ⟨y, t, c, f, k⟩ => ?_) id
    by_cases q : y = x
    · subst q; cases h.symm.trans f; exact ⟨_, _, _, fset_same, ho k⟩
    · exact ⟨y, t, c, (fset_ne q).trans f, k⟩
  · rcases fset_cases e with ⟨rfl, e1⟩ | ⟨_, e1⟩
    · cases e1
      obtain ⟨e2, nf2⟩ := wa j rfl nf
      subst e2; exact T.kept h nf2
    · exact T.kept e1 nf
theorem pend_len (I : Shop (tellOf P.new) kk P.ks P.kb P.f O) (q16 : q0 < 16) (k16 : kk < 16) (ne : kk ≠ q0) (f0 : P.f q0 = none) (fk : P.f kk = none) {l : List Nat} (nd : l.Nodup) (h : ∀ m ∈ l, ∃ c, P.f m = some c) : l.length ≤ 14 := by
  have pigeon : ∀ (N : Nat) (l : List Nat), l.Nodup → (∀ m ∈ l, m < N) → l.length ≤ N := fun N => by
    induction N with
    | zero => intro l _ h; cases l with | nil => exact Nat.le_refl _ | cons m _ => exact absurd (h m List.mem_cons_self) (Nat.not_lt_zero _)
    | succ N ih =>
      intro l nd h
      have := ih (l.erase N) (nd.erase N) fun m hm => by
        have := (List.Nodup.mem_erase_iff nd).1 hm
        have := h m this.2; omega
      rw [List.length_erase] at this
      split at this <;> omega
  have := pigeon 16 (q0 :: kk :: l) (by
    refine List.nodup_cons.2 ⟨fun m => ?_, List.nodup_cons.2 ⟨fun m => ?_, nd⟩⟩
    · rcases List.mem_cons.1 m with e | m
      · exact ne e.symm
      · obtain ⟨_, e⟩ := h _ m; rw [f0] at e; cases e
    · obtain ⟨_, e⟩ := h _ m; rw [fk] at e; cases e) fun m hm => by
    rcases List.mem_cons.1 hm with rfl | hm
    · exact q16
    rcases List.mem_cons.1 hm with rfl | hm
    · exact k16
    obtain ⟨⟨s, b⟩, e⟩ := h m hm
    exact (I.cl e).1
  simp only [List.length_cons] at this; omega
theorem pend_open {ks : KSt} : pend .open_ ks = KSt.line ks := rfl
theorem pend_shut {ks : KSt} : pend .shut ks = KSt.line ks := rfl
/-- **It is always true** -/
theorem Tidy.step (A : Abs q0 kk C n O P) (T : Tidy q0 kk P) (q16 : q0 < 16) (g : Turn_ q0 kk P x d o P') : Tidy q0 kk P' := by
  have I := A.shop
  cases g with
  | still => exact T
  | waits => exact T
  | less e => exact ⟨T.empty, T.busy, T.back, T.kept, upd_small T.small (by have := T.small x; omega)⟩
  | @starts c e n0 en fc c0 ck c16 =>
    refine ⟨T.empty, fun l e => ?_, T.back, fun {y j b} e nf => ?_, upd_small T.small (Nat.le_refl _)⟩
    · refine (T.busy l e).imp (fun ⟨y, t, b, f, k⟩ => ⟨y, t, b, (fset_ne fun q => ?_).trans f, k⟩) id
      subst q; rw [fc] at f; cases f
    · rcases fset_cases e with ⟨rfl, e1⟩ | ⟨_, e1⟩
      · cases e1
      · exact T.kept e1 nf
  | starts_not => exact T
  | @tells c m e en fc m1 =>
    have := T.client fc (s' := .new) (b' := .full (c + 16 * kk)) id nofun
    exact ⟨this.empty, this.busy, this.back, this.kept, upd_small T.small (by omega)⟩
  | tells_not => exact T
  | opens e b i =>
    refine ⟨T.empty, fun l e => ?_, nofun, fun e nf => ?_, T.small⟩
    · exact (T.busy l e).imp id fun ⟨w, h, _⟩ => by rw [b] at h; cases h
    · have := T.kept e nf; rw [b] at this; exact this
  | @looks h l w e n0 b i =>
    have len : w < 16 → l.length < 15 := fun hw => by
      have := pend_len I q16 A.k16 A.ne A.f0 A.fk I.once fun m hm => (I.asked hm).imp fun _ h => h.1
      rw [b, i, pend_small hw] at this
      simp only [List.length_cons, KSt.line] at this; omega
    refine ⟨fun l' e => ?_, fun l' e => .inl ?_, nofun, fun {y j c} e nf => ?_, T.small⟩
    · dsimp only at e
      split at e
      · obtain ⟨_, h, h'⟩ := settle_idle e; exact h.trans (h' rfl)
      · obtain ⟨h, h1, h'⟩ := settle_idle e; exact h1.trans (h' h.symm)
    · dsimp only at e
      split at e
      · exact absurd (settle_idle e).1 nofun
      · obtain ⟨h, _, _⟩ := settle_idle e; subst h
        exact (T.busy l i).resolve_right fun ⟨w', h, hw⟩ => by rw [b] at h; cases h; omega
    · have m := T.kept e nf
      show y ∈ pend .shut (if 16 ≤ w then settle false l else settle h (if l.length < 15 then l ++ [w] else l))
      rw [b, i] at m
      rw [pend_shut]
      by_cases hw : 16 ≤ w
      · rw [pend_big hw] at m; rw [if_pos hw, line_settle]; exact m
      · rw [pend_small (by omega)] at m
        rw [if_neg hw, if_pos (len (by omega)), line_settle]
        exact List.mem_append.2 ((List.mem_cons.1 m).symm.imp id fun h => List.mem_singleton.2 h)
  | @grants c l j m e b i fc m1 =>
    refine ⟨nofun, fun l' e => .inl ⟨c, _, _, fset_same, _, rfl⟩, fun w e => (by dsimp only at e; rw [b] at e; cases e), fun {y j' c'} e nf => ?_, upd_small T.small (by omega)⟩
    rcases fset_cases e with ⟨rfl, e1⟩ | ⟨ny, e1⟩
    · cases e1; exact absurd rfl (nf 1)
    · have m := T.kept e1 nf
      rw [b, i] at m
      show y ∈ pend P.kb _
      rw [b]
      exact (List.mem_cons.1 m).resolve_left ny
  | grants_not => exact T
  | @listens s fx hs =>
    exact T.client fx (by rcases hs with rfl | ⟨_, rfl⟩; exact id; exact fun ⟨_, h⟩ => by cases h) fun j e _ => ⟨e, nofun⟩
  | learns fx => exact T.client fx (by exact False.elim) nofun
  | gets fx => exact T.client fx (fun _ => trivial) nofun
  | @asks j m fx j3 o m1 =>
    obtain ⟨x16, _⟩ := I.cl fx
    refine ⟨T.empty, fun l e => .inl ?_, fun w e hw => by cases e; omega, fun {y j' c'} e nf => ?_, upd_small T.small (by omega)⟩
    · obtain ⟨y, t, b, f, k⟩ := (T.busy l e).resolve_right fun ⟨w, h, _⟩ => by rw [o] at h; cases h
      exact ⟨y, t, b, (fset_ne fun q => by subst q; cases fx.symm.trans f; exact k).trans f, k⟩
    · show y ∈ pend (.full x) P.ks
      rw [pend_small x16]
      rcases fset_cases e with ⟨rfl, _⟩ | ⟨_, e1⟩
      · exact List.mem_cons_self
      · have m := T.kept e1 nf; rw [o] at m; exact List.mem_cons_of_mem _ m
  | asks_not => exact T
  | letter fx => exact T.client fx (fun _ => trivial) nofun
  | newline fx => exact T.client fx (fun _ => trivial) nofun
  | @frees j m fx o m1 =>
    refine ⟨T.empty, fun l e => .inr ⟨_, rfl, by omega⟩, fun w e hw => (I.lock fx trivial).1, fun {y j' c'} e nf => ?_, upd_small T.small (by omega)⟩
    show y ∈ pend (.full (16 + x)) P.ks
    rw [pend_big (by omega)]
    rcases fset_cases e with ⟨rfl, e1⟩ | ⟨_, e1⟩
    · cases e1
    · have m := T.kept e1 nf; rw [o] at m; exact m
  | frees_not => exact T
  | leaves fx =>
    refine ⟨T.empty, fun l e => ?_, T.back, fun {y j c} e nf => ?_, T.small⟩
    · refine (T.busy l e).imp (fun ⟨y, t, b, f, k⟩ => ⟨y, t, b, (fset_ne fun q => ?_).trans f, k⟩) id
      subst q; cases fx.symm.trans f; exact k
    · rcases fset_cases e with ⟨rfl, e1⟩ | ⟨_, e1⟩
      · cases e1
      · exact T.kept e1 nf
/-! ## Part 4. How far it is to the next line -/
/-- what nobody else can change: a client whose window isn't open -/
theorem Turn_.other (A : Raw q0 kk C n P) (g : Turn_ q0 kk P x d o P') {y : Nat} (ne : y ≠ x) {s : WSt} {b : Box} (h : P.f y = some (s, b)) (nb : b ≠ .open_) : P'.f y = some (s, b) ∧ P'.n y = P.n y := by
  have yk : y ≠ kk := fun e => by rw [e, A.fk] at h; cases h
  have no : ∀ {c s}, P.f c = some (s, .open_) → y ≠ c := fun f e => by subst e; cases f.symm.trans h; exact nb rfl
  cases g with
  | less => exact ⟨h, upd_ne ne⟩
  | starts _ _ _ fc =>
    have : y ≠ _ := fun e => by rw [e, fc] at h; cases h
    exact ⟨(fset_ne this).trans h, upd_ne this⟩
  | tells _ _ fc => exact ⟨(fset_ne (no fc)).trans h, upd_ne (no fc)⟩
  | grants _ _ _ fc => exact ⟨(fset_ne (no fc)).trans h, upd_ne (no fc)⟩
  | asks => exact ⟨(fset_ne ne).trans h, upd_ne yk⟩
  | frees => exact ⟨(fset_ne ne).trans h, upd_ne yk⟩
  | still => exact ⟨h, rfl⟩
  | waits => exact ⟨h, rfl⟩
  | starts_not => exact ⟨h, rfl⟩
  | tells_not => exact ⟨h, rfl⟩
  | grants_not => exact ⟨h, rfl⟩
  | asks_not => exact ⟨h, rfl⟩
  | frees_not => exact ⟨h, rfl⟩
  | opens => exact ⟨h, rfl⟩
  | looks => exact ⟨h, rfl⟩
  | _ => exact ⟨(fset_ne ne).trans h, rfl⟩
/-- ... and the lock server, unless it has its window open -/
theorem Turn_.server (A : Raw q0 kk C n P) (g : Turn_ q0 kk P x d o P') (ne : x ≠ kk) (nb : P.kb ≠ .open_) : P'.ks = P.ks ∧ P'.kb = P.kb ∧ P'.n kk = P.n kk := by
  have no : ∀ {c d}, P.f c = some d → kk ≠ c := fun f e => by rw [← e, A.fk] at f; cases f
  cases g with
  | less => exact ⟨rfl, rfl, upd_ne (Ne.symm ne)⟩
  | starts _ _ _ _ _ ck => exact ⟨rfl, rfl, upd_ne (Ne.symm ck)⟩
  | tells _ _ fc => exact ⟨rfl, rfl, upd_ne (no fc)⟩
  | grants e => exact absurd e ne
  | opens e => exact absurd e ne
  | looks e => exact absurd e ne
  | asks _ _ h => exact absurd h nb
  | frees _ h => exact absurd h nb
  | _ => exact ⟨rfl, rfl, rfl⟩
/-- ... and the first program -/
theorem Turn_.first (A : Raw q0 kk C n P) (g : Turn_ q0 kk P x d o P') (ne : x ≠ q0) : P'.new = P.new ∧ P'.n q0 = P.n q0 := by
  have no : ∀ {c d}, P.f c = some d → q0 ≠ c := fun f e => by rw [← e, A.f0] at f; cases f
  cases g with
  | less => exact ⟨rfl, upd_ne (Ne.symm ne)⟩
  | starts e => exact absurd e ne
  | tells e => exact absurd e ne
  | grants _ _ _ fc => exact ⟨rfl, upd_ne (no fc)⟩
  | asks => exact ⟨rfl, upd_ne (Ne.symm A.ne)⟩
  | frees => exact ⟨rfl, upd_ne (Ne.symm A.ne)⟩
  | _ => exact ⟨rfl, rfl⟩
/-- **Nobody has the lock, and nobody has asked**: how many calls until somebody has, at most, if the window of the lock server is open; and whose turn it is:
    * `told`: a client that knows who it is, or is about to learn it;
    * `tell_shut`, `tell_open`: the first program still has to tell a client who it is, and that one opens its window first;
    * `run`: there is a number for a new client;
    * `full`: there is none, and a client that has written its three lines makes room -/
inductive Stage (q0 kk : Nat) (P : Plan) : Nat → Nat → Prop
  | told {y} : (P.f y = some (.new, .full (y + 16 * kk)) ∨ ∃ j, j < 3 ∧ P.f y = some (.ask y kk j, .shut)) → Stage q0 kk P (P.n y + 1) y
  | tell_shut {c} : P.new = some c → P.f c = some (.new, .shut) → Stage q0 kk P (P.n c + P.n q0 + 4) c
  | tell_open {c} : P.new = some c → P.f c = some (.new, .open_) → Stage q0 kk P (P.n q0 + 3) q0
  | run {c} : P.new = none → P.f c = none → c ≠ q0 → c ≠ kk → c < 16 → Stage q0 kk P (P.n q0 + 7) q0
  | full {y j} : P.new = none → P.f y = some (.ask y kk j, .shut) → 3 ≤ j → Stage q0 kk P (P.n y + 10) y
/-- **How many calls of the kernel are missing until the next line is finished**, at most, and **whose turn it is**:
    * `wait`, `hold`: a client has the lock, and has still to write `20 - i` letters and the end of the line;
    * `free_shut`, `free_open`: a client has to give the lock back.  Each of the others can come before it with its question, but only once;
    * `back`: the message that gives the lock back is in the window of the lock server;
    * `grant_shut`, `grant_open`: the lock server has to tell the client that is next, which opens its window first;
    * `asked`: there is a question in the window of the lock server;
    * `empty_shut`, `empty_open`: nobody has asked (`Stage`), and the lock server opens its window first -/
inductive Rank (q0 kk : Nat) (P : Plan) : Nat → Nat → Prop
  | wait {y j w} : P.f y = some (.wait y kk j, .full w) → Rank q0 kk P (P.n y + 21) y
  | hold {y j i} : P.f y = some (.hold y kk j i, .shut) → i ≤ 20 → Rank q0 kk P (P.n y + 21 - i) y
  | free_shut {y j} : P.f y = some (.free y kk j, .shut) → P.kb ≠ .open_ → Rank q0 kk P (P.n y + P.n kk + 45 + 3 * (14 - (pend P.kb P.ks).length)) kk
  | free_open {y j} : P.f y = some (.free y kk j, .shut) → P.kb = .open_ → Rank q0 kk P (P.n y + 44 + 3 * (14 - (pend P.kb P.ks).length)) y
  | back {w l} : P.kb = .full w → 16 ≤ w → P.ks = .idle true l → Rank q0 kk P (P.n kk + 42) kk
  | grant_shut {c l j} : P.kb = .shut → P.ks = .grant c l → P.f c = some (.wait c kk j, .shut) → Rank q0 kk P (P.n c + P.n kk + 24) c
  | grant_open {c l j} : P.kb = .shut → P.ks = .grant c l → P.f c = some (.wait c kk j, .open_) → Rank q0 kk P (P.n kk + 23) kk
  | asked {w} : P.kb = .full w → w < 16 → P.ks = .idle false [] → Rank q0 kk P (P.n kk + 27) kk
  | empty_shut {m q} : P.kb = .shut → P.ks = .idle false [] → Stage q0 kk P m q → Rank q0 kk P (P.n kk + m + 29) kk
  | empty_open {m q} : P.kb = .open_ → P.ks = .idle false [] → Stage q0 kk P m q → Rank q0 kk P (m + 28) q
/-- there is no client that has the lock -/
def Nobody (P : Plan) : Prop := ∀ {x s b}, P.f x = some (s, b) → ¬ holds s b
/-- somebody gets on -/
theorem Stage.there (A : Abs q0 kk C n O P) (T : Tidy q0 kk P) (no : Nobody P) (q16 : q0 < 16) (i : P.ks = .idle false []) (e : ∀ w, P.kb ≠ .full w) : ∃ m q, Stage q0 kk P m q ∧ m ≤ 12 := by
  have I := A.shop
  have small := T.small
  cases en : P.new with
  | some c =>
    obtain ⟨b, fc, nf⟩ := A.told c en
    have := small c; have := small q0
    cases b with
    | shut => exact ⟨_, _, .tell_shut en fc, by omega⟩
    | open_ => exact ⟨_, _, .tell_open en fc, by omega⟩
    | full w => exact absurd rfl (nf w)
  | none =>
    by_cases h : ∃ c, P.f c = none ∧ c ≠ q0 ∧ c ≠ kk ∧ c < 16
    · obtain ⟨c, fc, a, b, c16⟩ := h
      have := small q0
      exact ⟨_, _, .run en fc a b c16, by omega⟩
    obtain ⟨y, y0, yk, y16⟩ : ∃ y, y ≠ q0 ∧ y ≠ kk ∧ y < 16 := by
      by_cases a : 0 ≠ q0 ∧ 0 ≠ kk
      · exact ⟨0, a.1, a.2, by decide⟩
      · by_cases b : 1 ≠ q0 ∧ 1 ≠ kk
        · exact ⟨1, b.1, b.2, by decide⟩
        · exact ⟨2, by omega, by omega, by decide⟩
    cases fy : P.f y with
    | none => exact absurd ⟨y, fy, y0, yk, y16⟩ h
    | some c =>
      obtain ⟨s, b⟩ := c
      obtain ⟨_, cy⟩ := I.cl fy
      have := small y
      cases cy with
      | new a t =>
        cases b with
        | full w => rw [a w rfl] at fy; exact ⟨_, _, .told (.inl fy), by omega⟩
        | _ => rw [en] at t; exact (t nofun).elim
      | @ask j hb =>
        subst hb
        by_cases j3 : j < 3
        · exact ⟨_, _, .told (.inr ⟨j, j3, fy⟩), by omega⟩
        · exact ⟨_, _, .full en fy (by omega), by omega⟩
      | @wait j =>
        exfalso
        by_cases hb : ∃ w, b = .full w
        · exact no fy hb
        · have m := T.kept fy fun w e => hb ⟨w, e⟩
          rw [i] at m
          cases hk : P.kb with
          | full w => exact e w hk
          | _ => rw [hk] at m; cases m
      | hold => exact (no fy trivial).elim
      | free => exact (no fy trivial).elim
/-- **There is always somebody whose turn it is**, and the next line is 91 calls away at most -/
theorem Rank.there (A : Abs q0 kk C n O P) (T : Tidy q0 kk P) (q16 : q0 < 16) : ∃ r q, Rank q0 kk P r q ∧ r ≤ 91 := by
  have I := A.shop
  have small := T.small
  have hk := small kk
  by_cases h : ∃ x s b, P.f x = some (s, b) ∧ holds s b
  · obtain ⟨x, s, b, fx, hx⟩ := h
    obtain ⟨_, cx⟩ := I.cl fx
    have hx' := small x
    cases cx with
    | new => exact hx.elim
    | ask => exact hx.elim
    | wait => obtain ⟨w, rfl⟩ := hx; exact ⟨_, _, .wait fx, by omega⟩
    | hold hb i20 => subst hb; exact ⟨_, _, .hold fx i20, by omega⟩
    | free hb =>
      subst hb
      by_cases o : P.kb = .open_
      · exact ⟨_, _, .free_open fx o, by omega⟩
      · exact ⟨_, _, .free_shut fx o, by omega⟩
  have no : Nobody P := fun f k => h ⟨_, _, _, f, k⟩
  cases hs : P.ks with
  | grant c l =>
    have hb : P.kb = .shut := Classical.byContradiction fun n => by obtain ⟨_, _, e⟩ := I.idle n; rw [hs] at e; cases e
    obtain ⟨⟨s, b⟩, fc, a⟩ := I.asked (m := c) (List.mem_append_right _ (by rw [hs]; exact List.mem_cons_self))
    obtain ⟨_, cc⟩ := I.cl fc
    have := small c
    cases cc with
    | wait =>
      cases b with
      | shut => exact ⟨_, _, .grant_shut hb hs fc, by omega⟩
      | open_ => exact ⟨_, _, .grant_open hb hs fc, by omega⟩
      | full w => exact absurd rfl (a w)
    | _ => exact a.elim
  | idle b l =>
    cases b with
    | true =>
      obtain ⟨w, e, hw⟩ := (T.busy l hs).resolve_left h
      exact ⟨_, _, .back e hw hs, by omega⟩
    | false =>
      obtain rfl := T.empty l hs
      cases hb : P.kb with
      | full w =>
        by_cases hw : w < 16
        · exact ⟨_, _, .asked hb hw hs, by omega⟩
        · obtain ⟨_, e⟩ := T.back w hb (by omega); rw [hs] at e; cases e
      | shut =>
        obtain ⟨m, q, S, l⟩ := Stage.there A T no q16 hs (by rw [hb]; nofun)
        exact ⟨_, _, .empty_shut hb hs S, by omega⟩
      | open_ =>
        obtain ⟨m, q, S, l⟩ := Stage.there A T no q16 hs (by rw [hb]; nofun)
        exact ⟨_, _, .empty_open hb hs S, by omega⟩
/-- a step brings `Stage` nearer to its end, or leaves it as it is; then it wasn't a call of the one whose turn it is, unless that one has found the window of the lock server closed.  (If the message arrives, there is a question.) -/
theorem Stage.step (A : Raw q0 kk C n P) (T : Tidy q0 kk P) {m q : Nat} (S : Stage q0 kk P m q) (g : Turn_ q0 kk P x d o P') (x16 : ∀ {c}, P.f x = some c → x < 16) (xk : x ≠ kk) (kb : P'.kb = P.kb) : ∃ m' q', Stage q0 kk P' m' q' ∧ (m' < m ∨ m' = m ∧ q' = q ∧ (x = q → d = .call → P.kb ≠ .open_)) := by
  have c0 : ∀ {c d}, P.f c = some d → c ≠ q0 := fun f e => by rw [e, A.f0] at f; cases f
  have same : ∀ {m q : Nat}, Stage q0 kk P' m q → (x = q → d = .call → P.kb ≠ .open_) → ∃ m' q', Stage q0 kk P' m' q' ∧ (m' < m ∨ m' = m ∧ q' = q ∧ (x = q → d = .call → P.kb ≠ .open_)) := fun S h => ⟨_, _, S, .inr ⟨rfl, rfl, h⟩⟩
  have small := T.small
  cases S with
  | @told q h =>
    by_cases e : x = q
    · subst e
      have shut_ : ∀ s, P.f x ≠ some (s, .open_) := fun s e => by rcases h with h | ⟨_, _, h⟩ <;> (rw [h] at e; cases e)
      cases g with
      | still h' => exact same (.told h) fun _ e => absurd e h'
      | waits h' => rcases h' with ⟨e, _⟩ | ⟨s, e⟩; exact absurd e xk; exact absurd e (shut_ s)
      | @less m e => exact ⟨_, _, .told h, .inl (by show upd P.n x m x + 1 < _; rw [upd_same]; omega)⟩
      | starts e => rcases h with h | ⟨_, _, h⟩ <;> exact absurd e (c0 h)
      | starts_not e => rcases h with h | ⟨_, _, h⟩ <;> exact absurd e (c0 h)
      | tells e => rcases h with h | ⟨_, _, h⟩ <;> exact absurd e (c0 h)
      | tells_not e => rcases h with h | ⟨_, _, h⟩ <;> exact absurd e (c0 h)
      | opens e => exact absurd e xk
      | looks e => exact absurd e xk
      | grants e => exact absurd e xk
      | grants_not e => exact absurd e xk
      | listens f hs => rcases h with h | ⟨_, _, h⟩ <;> (rw [f] at h; cases h); rcases hs with h | ⟨_, h⟩ <;> cases h
      | learns f => exact same (.told (.inr ⟨0, by decide, fset_same⟩)) nofun
      | gets f => rcases h with h | ⟨_, _, h⟩ <;> (rw [f] at h; cases h)
      | asks _ _ h' => rw [h'] at kb; cases kb
      | asks_not _ _ nb => exact same (.told h) fun _ _ => nb
      | letter f => rcases h with h | ⟨_, _, h⟩ <;> (rw [f] at h; cases h)
      | newline f => rcases h with h | ⟨_, _, h⟩ <;> (rw [f] at h; cases h)
      | frees f => rcases h with h | ⟨_, _, h⟩ <;> (rw [f] at h; cases h)
      | frees_not f => rcases h with h | ⟨_, _, h⟩ <;> (rw [f] at h; cases h)
      | leaves f j3 => rcases h with h | ⟨_, l, h⟩ <;> (rw [f] at h; cases h); omega
    · have ne := Ne.symm e
      have : Stage q0 kk P' (P'.n q + 1) q := by
        rcases h with h | ⟨j, l, h⟩
        · exact .told (.inl (g.other A ne h nofun).1)
        · exact .told (.inr ⟨j, l, (g.other A ne h nofun).1⟩)
      have e' : P'.n q = P.n q := by rcases h with h | ⟨_, _, h⟩ <;> exact (g.other A ne h nofun).2
      rw [e'] at this
      exact same this fun h => absurd h e
  | @tell_shut q en fc =>
    by_cases e : x = q0
    · subst e
      have cx := c0 fc
      cases g with
      | still h' => exact same (.tell_shut en fc) fun h => absurd h.symm cx
      | waits h' => rcases h' with ⟨e, _⟩ | ⟨s, e⟩; exact absurd e xk; exact absurd rfl (c0 e)
      | @less m e => exact ⟨_, _, .tell_shut en fc, .inl (by show upd P.n x m q + upd P.n x m x + 4 < _; rw [upd_same, upd_ne cx]; omega)⟩
      | starts _ _ e => rw [en] at e; cases e
      | starts_not _ e => rw [en] at e; cases e
      | tells _ e f => rw [en] at e; cases e; rw [fc] at f; cases f
      | tells_not => exact same (.tell_shut en fc) fun h => absurd h.symm cx
      | opens e => exact absurd e xk
      | looks e => exact absurd e xk
      | grants e => exact absurd e xk
      | grants_not e => exact absurd e xk
      | listens f => exact absurd rfl (c0 f)
      | learns f => exact absurd rfl (c0 f)
      | gets f => exact absurd rfl (c0 f)
      | asks f => exact absurd rfl (c0 f)
      | asks_not f => exact absurd rfl (c0 f)
      | letter f => exact absurd rfl (c0 f)
      | newline f => exact absurd rfl (c0 f)
      | frees f => exact absurd rfl (c0 f)
      | frees_not f => exact absurd rfl (c0 f)
      | leaves f => exact absurd rfl (c0 f)
    obtain ⟨n1, n2⟩ := g.first A e
    by_cases e' : x = q
    · subst e'
      cases g with
      | still h' => exact same (.tell_shut en fc) fun _ e => absurd e h'
      | waits h' => rcases h' with ⟨e, _⟩ | ⟨s, e⟩; exact absurd e xk; rw [fc] at e; cases e
      | @less m e' => exact ⟨_, _, .tell_shut en fc, .inl (by show upd P.n x m x + upd P.n x m q0 + 4 < _; rw [upd_same, upd_ne (Ne.symm e)]; omega)⟩
      | starts h => exact absurd h e
      | starts_not h => exact absurd h e
      | tells h => exact absurd h e
      | tells_not h => exact absurd h e
      | opens e => exact absurd e xk
      | looks e => exact absurd e xk
      | grants e => exact absurd e xk
      | grants_not e => exact absurd e xk
      | listens f => rw [fc] at f; cases f; exact ⟨_, _, .tell_open en fset_same, .inl (by show P.n q0 + 3 < _; omega)⟩
      | learns f => rw [fc] at f; cases f
      | gets f => rw [fc] at f; cases f
      | asks f => rw [fc] at f; cases f
      | asks_not f => rw [fc] at f; cases f
      | letter f => rw [fc] at f; cases f
      | newline f => rw [fc] at f; cases f
      | frees f => rw [fc] at f; cases f
      | frees_not f => rw [fc] at f; cases f
      | leaves f => rw [fc] at f; cases f
    · obtain ⟨f', e2⟩ := g.other A (Ne.symm e') fc nofun
      have := Stage.tell_shut (q0 := q0) (kk := kk) (n1.trans en) f'
      rw [e2, n2] at this
      exact same this fun h => absurd h e'
  | @tell_open c en fc =>
    have cx := c0 fc
    by_cases e : x = q0
    · subst e
      cases g with
      | still h' => exact same (.tell_open en fc) fun _ e => absurd e h'
      | waits h' => rcases h' with ⟨e, _⟩ | ⟨s, e⟩; exact absurd e xk; exact absurd rfl (c0 e)
      | @less m e => exact ⟨_, _, .tell_open en fc, .inl (by show upd P.n x m x + 3 < _; rw [upd_same]; omega)⟩
      | starts _ _ e => rw [en] at e; cases e
      | starts_not _ e => rw [en] at e; cases e
      | @tells c' m _ e f m1 =>
        rw [en] at e; cases e
        exact ⟨_, _, .told (y := c) (.inl fset_same), .inl (by show upd P.n c m c + 1 < _; rw [upd_same]; omega)⟩
      | tells_not _ e f nb => rw [en] at e; cases e; rw [fc] at f; cases f; exact absurd rfl nb
      | opens e => exact absurd e xk
      | looks e => exact absurd e xk
      | grants e => exact absurd e xk
      | grants_not e => exact absurd e xk
      | listens f => exact absurd rfl (c0 f)
      | learns f => exact absurd rfl (c0 f)
      | gets f => exact absurd rfl (c0 f)
      | asks f => exact absurd rfl (c0 f)
      | asks_not f => exact absurd rfl (c0 f)
      | letter f => exact absurd rfl (c0 f)
      | newline f => exact absurd rfl (c0 f)
      | frees f => exact absurd rfl (c0 f)
      | frees_not f => exact absurd rfl (c0 f)
      | leaves f => exact absurd rfl (c0 f)
    obtain ⟨n1, n2⟩ := g.first A e
    have f' : P'.f c = some (.new, .open_) := by
      have go : ∀ {s : WSt} {b : Box} {c'}, P.f x = some (s, b) → b ≠ .open_ → P.f.set x c' c = some (.new, .open_) := fun {s b c'} f nb => (fset_ne fun e => by subst e; cases fc.symm.trans f; exact nb rfl).trans fc
      cases g with
      | starts h => exact absurd h e
      | tells h => exact absurd h e
      | grants e => exact absurd e xk
      | opens e => exact absurd e xk
      | looks e => exact absurd e xk
      | listens f => exact go f nofun
      | learns f => exact go f nofun
      | gets f => exact go f nofun
      | asks f => exact go f nofun
      | letter f => exact go f nofun
      | newline f => exact go f nofun
      | frees f => exact go f nofun
      | leaves f => exact go f nofun
      | _ => exact fc
    have := Stage.tell_open (q0 := q0) (kk := kk) (n1.trans en) f'
    rw [n2] at this
    exact same this fun h => absurd h e
  | @run c en fc h0 hk c16 =>
    by_cases e : x = q0
    · subst e
      cases g with
      | still h' => exact same (.run en fc h0 hk c16) fun _ e => absurd e h'
      | waits h' => rcases h' with ⟨e, _⟩ | ⟨s, e⟩; exact absurd e xk; exact absurd rfl (c0 e)
      | @less m e => exact ⟨_, _, .run en fc h0 hk c16, .inl (by show upd P.n x m x + 7 < _; rw [upd_same]; omega)⟩
      | @starts c' _ n0 _ _ c'x =>
        exact ⟨_, _, .tell_shut (c := c') rfl fset_same, .inl (by show upd P.n c' 2 c' + upd P.n c' 2 x + 4 < _; rw [upd_same, upd_ne (Ne.symm c'x)]; omega)⟩
      | starts_not _ _ full => exact absurd fc (full c c16 h0 hk)
      | tells _ e => rw [en] at e; cases e
      | tells_not _ e => rw [en] at e; cases e
      | opens e => exact absurd e xk
      | looks e => exact absurd e xk
      | grants e => exact absurd e xk
      | grants_not e => exact absurd e xk
      | listens f => exact absurd rfl (c0 f)
      | learns f => exact absurd rfl (c0 f)
      | gets f => exact absurd rfl (c0 f)
      | asks f => exact absurd rfl (c0 f)
      | asks_not f => exact absurd rfl (c0 f)
      | letter f => exact absurd rfl (c0 f)
      | newline f => exact absurd rfl (c0 f)
      | frees f => exact absurd rfl (c0 f)
      | frees_not f => exact absurd rfl (c0 f)
      | leaves f => exact absurd rfl (c0 f)
    obtain ⟨n1, n2⟩ := g.first A e
    have f' : P'.f c = none := by
      have go : ∀ {d c'}, P.f x = some d → P.f.set x c' c = none := fun {d c'} f => (fset_ne fun e => by subst e; cases fc.symm.trans f).trans fc
      cases g with
      | starts h => exact absurd h e
      | tells h => exact absurd h e
      | grants e => exact absurd e xk
      | opens e => exact absurd e xk
      | looks e => exact absurd e xk
      | listens f => exact go f
      | learns f => exact go f
      | gets f => exact go f
      | asks f => exact go f
      | letter f => exact go f
      | newline f => exact go f
      | frees f => exact go f
      | leaves f => exact go f
      | _ => exact fc
    have := Stage.run (q0 := q0) (kk := kk) (n1.trans en) f' h0 hk c16
    rw [n2] at this
    exact same this fun h => absurd h e
  | @full q j en fy j3 =>
    have yx := c0 fy
    by_cases e : x = q0
    · subst e
      cases g with
      | still h' => exact same (.full en fy j3) fun h => absurd h.symm yx
      | waits h' => rcases h' with ⟨e, _⟩ | ⟨s, e⟩; exact absurd e xk; exact absurd rfl (c0 e)
      | @less m e =>
        have := Stage.full (q0 := x) (kk := kk) (P := { P with n := upd P.n x m }) en fy j3
        rw [show ({ P with n := upd P.n x m } : Plan).n q = P.n q from upd_ne yx] at this
        exact same this fun h => absurd h.symm yx
      | @starts c' _ n0 _ _ c'x =>
        exact ⟨_, _, .tell_shut (c := c') rfl fset_same, .inl (by show upd P.n c' 2 c' + upd P.n c' 2 x + 4 < _; rw [upd_same, upd_ne (Ne.symm c'x)]; omega)⟩
      | starts_not => exact same (.full en fy j3) fun h => absurd h.symm yx
      | tells _ e => rw [en] at e; cases e
      | tells_not _ e => rw [en] at e; cases e
      | opens e => exact absurd e xk
      | looks e => exact absurd e xk
      | grants e => exact absurd e xk
      | grants_not e => exact absurd e xk
      | listens f => exact absurd rfl (c0 f)
      | learns f => exact absurd rfl (c0 f)
      | gets f => exact absurd rfl (c0 f)
      | asks f => exact absurd rfl (c0 f)
      | asks_not f => exact absurd rfl (c0 f)
      | letter f => exact absurd rfl (c0 f)
      | newline f => exact absurd rfl (c0 f)
      | frees f => exact absurd rfl (c0 f)
      | frees_not f => exact absurd rfl (c0 f)
      | leaves f => exact absurd rfl (c0 f)
    obtain ⟨n1, n2⟩ := g.first A e
    by_cases e' : x = q
    · subst e'
      cases g with
      | still h' => exact same (.full en fy j3) fun _ e => absurd e h'
      | waits h' => rcases h' with ⟨e, _⟩ | ⟨s, e⟩; exact absurd e xk; rw [fy] at e; cases e
      | @less m e' => exact ⟨_, _, .full en fy j3, .inl (by show upd P.n x m x + 10 < _; rw [upd_same]; omega)⟩
      | starts h => exact absurd h e
      | starts_not h => exact absurd h e
      | tells h => exact absurd h e
      | tells_not h => exact absurd h e
      | opens e => exact absurd e xk
      | looks e => exact absurd e xk
      | grants e => exact absurd e xk
      | grants_not e => exact absurd e xk
      | listens f hs => rw [fy] at f; cases f; rcases hs with h | ⟨_, h⟩ <;> cases h
      | learns f => rw [fy] at f; cases f
      | gets f => rw [fy] at f; cases f
      | asks f h => rw [fy] at f; cases f; omega
      | asks_not f h => rw [fy] at f; cases f; omega
      | letter f => rw [fy] at f; cases f
      | newline f => rw [fy] at f; cases f
      | frees f => rw [fy] at f; cases f
      | frees_not f => rw [fy] at f; cases f
      | leaves f => exact ⟨_, _, .run (c := x) en fset_same e xk (x16 f), .inl (by show P.n q0 + 7 < _; have := small q0; omega)⟩
    · obtain ⟨f', e2⟩ := g.other A (Ne.symm e') fy nofun
      have := Stage.full (q0 := q0) (kk := kk) (n1.trans en) f' j3
      rw [e2] at this
      exact same this fun h => absurd h e'
theorem Stage.who (A : Raw q0 kk C n P) {m q : Nat} (S : Stage q0 kk P m q) : q ≠ kk ∧ 1 ≤ m := by
  have ck : ∀ {c d}, P.f c = some d → c ≠ kk := fun f e => by rw [e, A.fk] at f; cases f
  cases S with
  | told h => rcases h with h | ⟨_, _, h⟩ <;> exact ⟨ck h, by omega⟩
  | tell_shut _ f => exact ⟨ck f, by omega⟩
  | tell_open _ f => exact ⟨Ne.symm A.ne, by omega⟩
  | run => exact ⟨Ne.symm A.ne, by omega⟩
  | full _ f => exact ⟨ck f, by omega⟩
/-- it doesn't matter there what the lock server does -/
theorem Stage.server (A : Raw q0 kk C n P) {m q : Nat} (S : Stage q0 kk P m q) (a : P'.new = P.new) (b : P'.f = P.f) (c : ∀ x, x ≠ kk → P'.n x = P.n x) : Stage q0 kk P' m q := by
  have ck : ∀ {c d}, P.f c = some d → c ≠ kk := fun f e => by rw [e, A.fk] at f; cases f
  have n0 := c q0 (Ne.symm A.ne)
  cases S with
  | told h =>
    rw [← c q (by rcases h with h | ⟨_, _, h⟩ <;> exact ck h)]; exact .told (by rw [b]; exact h)
  | tell_shut e f => rw [← c q (ck f), ← n0]; exact .tell_shut (a.trans e) (by rw [b]; exact f)
  | tell_open e f => rw [← n0]; exact .tell_open (a.trans e) (by rw [b]; exact f)
  | run e f g h i => rw [← n0]; exact .run (a.trans e) (by rw [b]; exact f) g h i
  | full e f g => rw [← c q (ck f)]; exact .full (a.trans e) (by rw [b]; exact f) g
/-- what the others do to the lock server: nothing, or a message comes into its window -/
theorem Turn_.fills (A : Raw q0 kk C n P) (g : Turn_ q0 kk P x d o P') (ne : x ≠ kk) : (P'.ks = P.ks ∧ P'.kb = P.kb ∧ P'.n kk = P.n kk) ∨
    P.kb = .open_ ∧ P'.ks = P.ks ∧ P'.n kk ≤ 1 ∧ ((∃ j, P.f x = some (.ask x kk j, .shut) ∧ P'.kb = .full x) ∨ ∃ j, P.f x = some (.free x kk j, .shut)) := by
  by_cases h : P.kb = .open_
  · have no : ∀ {c d}, P.f c = some d → kk ≠ c := fun f e => by rw [← e, A.fk] at f; cases f
    cases g with
    | less => exact .inl ⟨rfl, rfl, upd_ne (Ne.symm ne)⟩
    | starts _ _ _ _ _ ck => exact .inl ⟨rfl, rfl, upd_ne (Ne.symm ck)⟩
    | tells _ _ fc => exact .inl ⟨rfl, rfl, upd_ne (no fc)⟩
    | grants e => exact absurd e ne
    | opens e => exact absurd e ne
    | looks e => exact absurd e ne
    | asks f _ _ m1 => exact .inr ⟨h, rfl, by show upd P.n kk _ kk ≤ 1; rw [upd_same]; exact m1, .inl ⟨_, f, rfl⟩⟩
    | frees f _ m1 => exact .inr ⟨h, rfl, by show upd P.n kk _ kk ≤ 1; rw [upd_same]; exact m1, .inr ⟨_, f⟩⟩
    | _ => exact .inl ⟨rfl, rfl, rfl⟩
  · exact .inl (g.server A ne h)
/-- a client that isn't new is changed by nobody but itself and the lock server -/
theorem Turn_.other2 (A : Raw q0 kk C n P) (g : Turn_ q0 kk P x d o P') {y : Nat} (ne : y ≠ x) (xk : x ≠ kk) {s : WSt} {b : Box} (h : P.f y = some (s, b)) (nn : s ≠ .new) : P'.f y = some (s, b) ∧ P'.n y = P.n y := by
  by_cases o : b = .open_
  · subst o
    have yk : y ≠ kk := fun e => by rw [e, A.fk] at h; cases h
    have no : ∀ {c b}, P.f c = some (.new, b) → y ≠ c := fun f e => by subst e; cases f.symm.trans h; exact nn rfl
    cases g with
    | less => exact ⟨h, upd_ne ne⟩
    | starts _ _ _ fc =>
      have : y ≠ _ := fun e => by rw [e, fc] at h; cases h
      exact ⟨(fset_ne this).trans h, upd_ne this⟩
    | tells _ _ fc => exact ⟨(fset_ne (no fc)).trans h, upd_ne (no fc)⟩
    | grants e => exact absurd e xk
    | asks => exact ⟨(fset_ne ne).trans h, upd_ne yk⟩
    | frees => exact ⟨(fset_ne ne).trans h, upd_ne yk⟩
    | still => exact ⟨h, rfl⟩
    | waits => exact ⟨h, rfl⟩
    | starts_not => exact ⟨h, rfl⟩
    | tells_not => exact ⟨h, rfl⟩
    | grants_not => exact ⟨h, rfl⟩
    | asks_not => exact ⟨h, rfl⟩
    | frees_not => exact ⟨h, rfl⟩
    | opens => exact ⟨h, rfl⟩
    | looks => exact ⟨h, rfl⟩
    | _ => exact ⟨(fset_ne ne).trans h, rfl⟩
  · exact g.other A ne h o
/-- the lock server is about to give the lock to the client that waits -/
theorem Rank.grant (A : Abs q0 kk C n O P) (T : Tidy q0 kk P) {c : Nat} {l : List Nat} (b : P.kb = .shut) (i : P.ks = .grant c l) : ∃ r q, Rank q0 kk P r q ∧ r ≤ P.n kk + 26 := by
  obtain ⟨⟨s, bc⟩, fc, a⟩ := A.shop.asked (m := c) (List.mem_append_right _ (by rw [i]; exact List.mem_cons_self))
  obtain ⟨_, cc⟩ := A.shop.cl fc
  have := T.small c
  cases cc with
  | wait =>
    cases bc with
    | shut => exact ⟨_, _, .grant_shut b i fc, by omega⟩
    | open_ => exact ⟨_, _, .grant_open b i fc, by omega⟩
    | full w => exact absurd rfl (a w)
  | _ => exact a.elim
/-- closes the cases in which a process would be in two states -/
local macro "clash" : tactic => `(tactic| (exfalso; simp_all; done))
/-- **Every step finishes a line, or brings the end of the next one nearer, or leaves it as far as it was; then it wasn't a call of the one whose turn it is** -/
theorem Rank.step (A : Abs q0 kk C n O P) (T : Tidy q0 kk P) (A' : Abs q0 kk C' n' O' P') (T' : Tidy q0 kk P') (q16 : q0 < 16) {r q : Nat} (R : Rank q0 kk P r q) (g : Turn_ q0 kk P x d o P') :
    o = [10] ∨ ∃ r' q', Rank q0 kk P' r' q' ∧ (r' < r ∨ r' = r ∧ q' = q ∧ (x = q → d ≠ .call)) := by
  have I := A.shop
  have f0 := A.f0
  have fk := A.fk
  have ne := A.ne
  have small := T.small
  have ck : ∀ {c d}, P.f c = some d → c ≠ kk := fun f e => by rw [e, fk] at f; cases f
  have same : ∀ {r q : Nat}, Rank q0 kk P' r q → (x = q → d ≠ .call) → o = [10] ∨ ∃ r' q', Rank q0 kk P' r' q' ∧ (r' < r ∨ r' = r ∧ q' = q ∧ (x = q → d ≠ .call)) := fun R h => .inr ⟨_, _, R, .inr ⟨rfl, rfl, h⟩⟩
  have less : ∀ {r r' q q' : Nat}, Rank q0 kk P' r' q' → r' < r → o = [10] ∨ ∃ r' q', Rank q0 kk P' r' q' ∧ (r' < r ∨ r' = r ∧ q' = q ∧ (x = q → d ≠ .call)) := fun R h => .inr ⟨_, _, R, .inl h⟩
  cases R with
  | @wait _ j w fq =>
    by_cases e : x = q
    · subst e
      cases g with
      | still h => exact same (.wait fq) fun _ => h
      | @less m e => exact less (.wait fq) (by show upd P.n x m x + 21 < _; rw [upd_same]; omega)
      | @gets j' w' f => exact same (Rank.hold (i := 0) fset_same (by decide)) fun _ => nofun
      | _ => clash
    · obtain ⟨f, e2⟩ := g.other A.toRaw (Ne.symm e) fq nofun
      have := Rank.wait (q0 := q0) f
      rw [e2] at this
      exact same this fun h => absurd h e
  | @hold _ j i fq i20 =>
    by_cases e : x = q
    · subst e
      cases g with
      | still h => exact same (.hold fq i20) fun _ => h
      | @less m e => exact less (.hold fq i20) (by show upd P.n x m x + 21 - i < _; rw [upd_same]; omega)
      | letter f l =>
        rw [fq] at f; cases f
        exact less (.hold (i := i + 1) fset_same (by omega)) (by show P.n x + 21 - (i + 1) < _; omega)
      | newline => exact .inl rfl
      | _ => clash
    · obtain ⟨f, e2⟩ := g.other A.toRaw (Ne.symm e) fq nofun
      have := Rank.hold (q0 := q0) f i20
      rw [e2] at this
      exact same this fun h => absurd h e
  | @free_shut y j fy nb =>
    have yk := ck fy
    obtain ⟨⟨l, hl⟩, hw⟩ := I.lock fy trivial
    by_cases e : x = kk
    · subst e
      cases g with
      | still h => exact same (.free_shut fy nb) fun _ => h
      | @less m e =>
        refine less (.free_shut fy nb) ?_
        show upd P.n x m y + upd P.n x m x + 45 + 3 * (14 - (pend P.kb P.ks).length) < _
        rw [upd_same, upd_ne yk]; omega
      | opens _ b i =>
        refine less (.free_open fy rfl) ?_
        show P.n y + 44 + 3 * (14 - (pend .open_ P.ks).length) < _
        rw [b, pend_open, pend_shut]; omega
      | @looks h l w _ n0 b i =>
        have w16 := hw w b
        have len := pend_len I q16 A.k16 A.ne A.f0 A.fk I.once fun m hm => (I.asked hm).imp fun _ h => h.1
        have e : (pend .shut (if 16 ≤ w then settle false l else settle h (if l.length < 15 then l ++ [w] else l))).length = (pend P.kb P.ks).length := by
          rw [b, i, pend_small w16] at len ⊢
          simp only [List.length_cons, KSt.line] at len
          rw [if_neg (by omega), if_pos (by omega), pend_shut, line_settle, List.length_append]; rfl
        have := Rank.free_shut (q0 := q0) (kk := x) (P := { P with ks := if 16 ≤ w then settle false l else settle h (if l.length < 15 then l ++ [w] else l), kb := .shut }) fy nofun
        rw [e] at this
        exact same this fun _ => nofun
      | _ => clash
    by_cases e' : x = y
    · subst e'
      cases g with
      | still h => exact same (.free_shut fy nb) fun h => absurd h e
      | @less m _ =>
        refine less (.free_shut fy nb) ?_
        show upd P.n x m x + upd P.n x m kk + 45 + 3 * (14 - (pend P.kb P.ks).length) < _
        rw [upd_same, upd_ne (Ne.symm e)]; omega
      | frees_not => exact same (.free_shut fy nb) fun h => absurd h e
      | _ => clash
    · obtain ⟨f, e2⟩ := g.other A.toRaw (Ne.symm e') fy nofun
      obtain ⟨k1, k2, k3⟩ := g.server A.toRaw e nb
      have := Rank.free_shut (q0 := q0) (kk := kk) f (by rw [k2]; exact nb)
      rw [e2, k1, k2, k3] at this
      exact same this fun h => absurd h e
  | @free_open _ j fq bo =>
    have yk := ck fq
    obtain ⟨⟨l, hl⟩, hw⟩ := I.lock fq trivial
    by_cases e : x = q
    · subst e
      cases g with
      | still h => exact same (.free_open fq bo) fun _ => h
      | @less m _ =>
        refine less (.free_open fq bo) ?_
        show upd P.n x m x + 44 + 3 * (14 - (pend P.kb P.ks).length) < _
        rw [upd_same]; omega
      | @frees j' m f _ m1 =>
        refine less (.back rfl (by omega) hl) ?_
        show upd P.n kk m kk + 42 < _
        rw [upd_same]; omega
      | _ => clash
    by_cases e' : x = kk
    · subst e'
      cases g with
      | still h => exact same (.free_open fq bo) fun h => absurd h e
      | waits => exact same (.free_open fq bo) fun h => absurd h e
      | less _ h => exact absurd bo (h rfl)
      | _ => clash
    · obtain ⟨f, e2⟩ := g.other A.toRaw (Ne.symm e) fq nofun
      rcases g.fills A.toRaw e' with ⟨k1, k2, k3⟩ | ⟨_, k1, k3, ⟨j', fx, k2⟩ | ⟨j', fx⟩⟩
      · have := Rank.free_open (q0 := q0) (kk := kk) f (k2.trans bo)
        rw [e2, k1, k2] at this
        exact same this fun h => absurd h e
      · -- a question comes before
        have x16 := (I.cl fx).1
        have len := pend_len A'.shop q16 A'.k16 A'.ne A'.f0 A'.fk A'.shop.once fun m hm => (A'.shop.asked hm).imp fun _ h => h.1
        refine less (.free_shut f (by rw [k2]; nofun)) ?_
        rw [k1, k2, pend_small x16] at len ⊢
        rw [e2, bo, pend_open]
        simp only [List.length_cons] at len ⊢
        omega
      · exact absurd (I.uniq fx trivial fq trivial) e
  | @back w l b w16 i =>
    by_cases e : x = kk
    · subst e
      cases g with
      | still h => exact same (.back b w16 i) fun _ => h
      | @less m _ => exact less (.back b w16 i) (by show upd P.n x m x + 42 < _; rw [upd_same]; omega)
      | @looks h' l' w' _ n0 b' i' =>
        rw [b] at b'; cases b'
        rw [i] at i'; cases i'
        cases l with
        | nil =>
          have i2 : (if 16 ≤ w then settle false [] else settle true (if ([] : List Nat).length < 15 then [] ++ [w] else [])) = .idle false [] := if_pos w16
          have no : Nobody P := fun f k => by have := (I.lock f k).2 w b; omega
          obtain ⟨m, q, S, hm⟩ := Stage.there A' T' (fun f k => no f k) q16 i2 nofun
          exact less (.empty_shut rfl i2 S) (by show P.n x + m + 29 < _; omega)
        | cons c l =>
          have i2 : (if 16 ≤ w then settle false (c :: l) else settle true (if (c :: l).length < 15 then (c :: l) ++ [w] else c :: l)) = .grant c l := if_pos w16
          obtain ⟨r, q, R, hr⟩ := Rank.grant A' T' rfl i2
          have hr : r ≤ P.n x + 26 := hr
          exact less R (by omega)
      | _ => clash
    · obtain ⟨k1, k2, k3⟩ := g.server A.toRaw e (by rw [b]; nofun)
      have := Rank.back (q0 := q0) (kk := kk) (k2.trans b) w16 (k1.trans i)
      rw [k3] at this
      exact same this fun h => absurd h e
  | @asked w b w16 i =>
    by_cases e : x = kk
    · subst e
      cases g with
      | still h => exact same (.asked b w16 i) fun _ => h
      | @less m _ => exact less (.asked b w16 i) (by show upd P.n x m x + 27 < _; rw [upd_same]; omega)
      | @looks h' l' w' _ n0 b' i' =>
        rw [b] at b'; cases b'
        rw [i] at i'; cases i'
        have i2 : (if 16 ≤ w then settle false [] else settle false (if ([] : List Nat).length < 15 then [] ++ [w] else [])) = .grant w [] := (if_neg (by omega)).trans rfl
        obtain ⟨r, q, R, hr⟩ := Rank.grant A' T' rfl i2
        have hr : r ≤ P.n x + 26 := hr
        exact less R (by omega)
      | _ => clash
    · obtain ⟨k1, k2, k3⟩ := g.server A.toRaw e (by rw [b]; nofun)
      have := Rank.asked (q0 := q0) (kk := kk) (k2.trans b) w16 (k1.trans i)
      rw [k3] at this
      exact same this fun h => absurd h e
  | @grant_shut _ l j b i fq =>
    have qk := ck fq
    by_cases e : x = q
    · subst e
      cases g with
      | still h => exact same (.grant_shut b i fq) fun _ => h
      | @less m _ => exact less (.grant_shut b i fq) (by show upd P.n x m x + upd P.n x m kk + 24 < _; rw [upd_same, upd_ne (Ne.symm qk)]; omega)
      | listens f =>
        rw [fq] at f; cases f
        exact less (.grant_open b i fset_same) (by show P.n kk + 23 < _; omega)
      | _ => clash
    by_cases e' : x = kk
    · subst e'
      cases g with
      | still h => exact same (.grant_shut b i fq) fun h => absurd h e
      | @less m _ => exact less (.grant_shut b i fq) (by show upd P.n x m q + upd P.n x m x + 24 < _; rw [upd_same, upd_ne qk]; omega)
      | grants_not => exact same (.grant_shut b i fq) fun h => absurd h e
      | grants _ _ i' f => rw [i] at i'; cases i'; rw [fq] at f; cases f
      | _ => clash
    · obtain ⟨f, e2⟩ := g.other A.toRaw (Ne.symm e) fq nofun
      obtain ⟨k1, k2, k3⟩ := g.server A.toRaw e' (by rw [b]; nofun)
      have := Rank.grant_shut (q0 := q0) (kk := kk) (k2.trans b) (k1.trans i) f
      rw [e2, k3] at this
      exact same this fun h => absurd h e
  | @grant_open c l j b i fc =>
    have cn := ck fc
    by_cases e : x = kk
    · subst e
      cases g with
      | still h => exact same (.grant_open b i fc) fun _ => h
      | @less m _ => exact less (.grant_open b i fc) (by show upd P.n x m x + 23 < _; rw [upd_same]; omega)
      | @grants c' l' j' m _ _ i' f m1 => exact less (.wait fset_same) (by show upd P.n c' m c' + 21 < _; rw [upd_same]; omega)
      | grants_not _ _ i' f nb => rw [i] at i'; cases i'; rw [fc] at f; cases f; exact absurd rfl nb
      | _ => clash
    obtain ⟨k1, k2, k3⟩ := g.server A.toRaw e (by rw [b]; nofun)
    by_cases e' : x = c
    · subst e'
      cases g with
      | still h => exact same (.grant_open b i fc) fun h => absurd h e
      | waits => exact same (.grant_open b i fc) fun h => absurd h e
      | less _ _ h => exact absurd fc (h _)
      | _ => clash
    · obtain ⟨f, e2⟩ := g.other2 A.toRaw (Ne.symm e') e fc nofun
      have := Rank.grant_open (q0 := q0) (kk := kk) (k2.trans b) (k1.trans i) f
      rw [k3] at this
      exact same this fun h => absurd h e
  | @empty_shut m q b i S =>
    by_cases e : x = kk
    · subst e
      cases g with
      | still h => exact same (.empty_shut b i S) fun _ => h
      | @less m' _ => exact less (.empty_shut b i (S.server A.toRaw rfl rfl fun y h => upd_ne h)) (by show upd P.n x m' x + m + 29 < _; rw [upd_same]; omega)
      | opens => exact less (.empty_open rfl i (S.server A.toRaw rfl rfl fun y h => rfl)) (by omega)
      | _ => clash
    · obtain ⟨k1, k2, k3⟩ := g.server A.toRaw e (by rw [b]; nofun)
      obtain ⟨m', q', S', h⟩ := S.step A.toRaw T g (fun f => (I.cl f).1) e k2
      have := Rank.empty_shut (k2.trans b) (k1.trans i) S'
      rw [k3] at this
      rcases h with h | ⟨rfl, _⟩
      · exact less this (by omega)
      · exact same this fun h => absurd h e
  | @empty_open m _ b i S =>
    obtain ⟨qk, m1⟩ := S.who A.toRaw
    by_cases e : x = kk
    · subst e
      cases g with
      | still h => exact same (.empty_open b i S) fun _ => h
      | waits => exact same (.empty_open b i S) fun h => absurd h.symm qk
      | less _ h => exact absurd b (h rfl)
      | _ => clash
    · rcases g.fills A.toRaw e with ⟨k1, k2, k3⟩ | ⟨_, k1, k3, ⟨j', fx, k2⟩ | ⟨j', fx⟩⟩
      · obtain ⟨m', q', S', h⟩ := S.step A.toRaw T g (fun f => (I.cl f).1) e k2
        have := Rank.empty_open (k2.trans b) (k1.trans i) S'
        rcases h with h | ⟨rfl, rfl, h⟩
        · exact less this (by omega)
        · exact same this fun h' e => h h' e b
      · exact less (.asked k2 (I.cl fx).1 (k1.trans i)) (by omega)
      · obtain ⟨⟨l, h⟩, _⟩ := I.lock fx trivial
        rw [i] at h; cases h
theorem Rank.pos {r q : Nat} (R : Rank q0 kk P r q) : 1 ≤ r := by cases R <;> omega
/-- the one whose turn it is has its window closed -/
theorem Rank.who {r q : Nat} (R : Rank q0 kk P r q) : q = q0 ∨ q = kk ∧ P.kb ≠ .open_ ∨ ∃ s b, P.f q = some (s, b) ∧ b ≠ .open_ := by
  cases R with
  | wait f => exact .inr (.inr ⟨_, _, f, nofun⟩)
  | hold f => exact .inr (.inr ⟨_, _, f, nofun⟩)
  | free_shut _ b => exact .inr (.inl ⟨rfl, b⟩)
  | free_open f => exact .inr (.inr ⟨_, _, f, nofun⟩)
  | back b => exact .inr (.inl ⟨rfl, by rw [b]; nofun⟩)
  | grant_shut _ _ f => exact .inr (.inr ⟨_, _, f, nofun⟩)
  | grant_open b => exact .inr (.inl ⟨rfl, by rw [b]; nofun⟩)
  | asked b => exact .inr (.inl ⟨rfl, by rw [b]; nofun⟩)
  | empty_shut b => exact .inr (.inl ⟨rfl, by rw [b]; nofun⟩)
  | empty_open _ _ S =>
    cases S with
    | told h => rcases h with h | ⟨_, _, h⟩ <;> exact .inr (.inr ⟨_, _, h, nofun⟩)
    | tell_shut _ f => exact .inr (.inr ⟨_, _, f, nofun⟩)
    | tell_open => exact .inl rfl
    | run => exact .inl rfl
    | full _ f => exact .inr (.inr ⟨_, _, f, nofun⟩)

/-! ## Part 5. In turn -/
/-- the client `z` has the lock, and hasn't finished its line -/
def Writes (kk : Nat) (P : Plan) (z : Nat) : Prop := ∃ j, (∃ w, P.f z = some (.wait z kk j, .full w)) ∨ ∃ i, P.f z = some (.hold z kk j i, .shut)
/-- who waits, in the order in which the questions have come -/
def ord (P : Plan) : List Nat := KSt.line P.ks ++ asks P.kb
/-- **The client `y` is served in turn**: `O0` is what had been written when it had asked, and when `m` more lines are finished, its own is one of them; no more than `N` lines are finished then.
    * `queue`: it waits, and `u` are before it; one more writes, perhaps;
    * `has`: it has the lock, and has written a part of its line;
    * `done`: its line is there -/
inductive Waits (kk y : Nat) (O0 : List Nat) (N m : Nat) (P : Plan) (O : List Nat) : Prop
  | queue {j b u v} : P.f y = some (.wait y kk j, b) → (∀ w, b ≠ .full w) → ord P = u ++ y :: v → u.length + 1 ≤ m → (∀ z, Writes kk P z → u.length + 2 ≤ m) → O0 <+: O → O.count 10 + m ≤ N → Waits kk y O0 N m P O
  | has {s b B} : P.f y = some (s, b) → Writes kk P y → O = B ++ part y s → O0 <+: B → 1 ≤ m → B.count 10 + 1 ≤ N → Waits kk y O0 N m P O
  | done {B v} : O = B ++ line y ++ v → O0 <+: B → B.count 10 + 1 ≤ N → Waits kk y O0 N m P O
theorem Writes.holds {z : Nat} (h : Writes kk P z) : ∃ s b, P.f z = some (s, b) ∧ holds s b := by
  obtain ⟨j, ⟨w, h⟩ | ⟨i, h⟩⟩ := h
  · exact ⟨_, _, h, w, rfl⟩
  · exact ⟨_, _, h, trivial⟩
/-- who writes after a step has written before, or the lock server has given it the lock -/
theorem Turn_.writes (g : Turn_ q0 kk P x d o P') {z : Nat} (h : Writes kk P' z) : Writes kk P z ∨ ∃ l, x = kk ∧ P.ks = .grant z l ∧ ord P = z :: ord P' := by
  have back : ∀ {c s b}, Writes kk { P with f := P.f.set c (some (s, b)) } z → (z = c → ∀ j, (∀ w, (s, b) ≠ (.wait c kk j, .full w)) ∧ ∀ i, (s, b) ≠ (.hold c kk j i, .shut)) → Writes kk P z := fun {c s b} ⟨j, h⟩ no => by
    refine ⟨j, h.imp (fun ⟨w, h⟩ => ?_) fun ⟨i, h⟩ => ?_⟩ <;> rcases fset_cases h with ⟨e, e1⟩ | ⟨_, e1⟩
    · subst e; exact absurd (Option.some.inj e1) ((no rfl j).1 w)
    · exact ⟨w, e1⟩
    · subst e; exact absurd (Option.some.inj e1) ((no rfl j).2 i)
    · exact ⟨i, e1⟩
  cases g with
  | starts => exact .inl (back h fun _ j => ⟨nofun, nofun⟩)
  | tells => exact .inl (back h fun _ j => ⟨nofun, nofun⟩)
  | @grants c l j m e b i =>
    by_cases q : z = c
    · subst q; exact .inr ⟨l, e, i, by unfold ord; rw [i, b]; rfl⟩
    · exact .inl (back h fun e => absurd e q)
  | @listens s f hs => exact .inl (back h fun _ j => ⟨nofun, nofun⟩)
  | learns => exact .inl (back h fun _ j => ⟨nofun, nofun⟩)
  | @gets j w f =>
    by_cases q : z = x
    · subst q; exact .inl ⟨j, .inl ⟨w, f⟩⟩
    · exact .inl (back h fun e => absurd e q)
  | asks => exact .inl (back h fun _ j => ⟨nofun, nofun⟩)
  | @letter j i f =>
    by_cases q : z = x
    · subst q; exact .inl ⟨j, .inr ⟨i, f⟩⟩
    · exact .inl (back h fun e => absurd e q)
  | newline => exact .inl (back h fun _ j => ⟨nofun, nofun⟩)
  | frees => exact .inl (back h fun _ j => ⟨nofun, nofun⟩)
  | leaves =>
    obtain ⟨j, h⟩ := h
    refine .inl ⟨j, h.imp (fun ⟨w, h⟩ => ?_) fun ⟨i, h⟩ => ?_⟩ <;> rcases fset_cases h with ⟨_, e1⟩ | ⟨_, e1⟩
    · cases e1
    · exact ⟨w, e1⟩
    · cases e1
    · exact ⟨i, e1⟩
  | _ => exact .inl h
/-- how the order changes: the next one gets the lock, or somebody comes at the end -/
theorem Turn_.ord_ (A : Abs q0 kk C n O P) (q16 : q0 < 16) (g : Turn_ q0 kk P x d o P') : (∃ v, ord P' = ord P ++ v) ∨ ∃ c l, x = kk ∧ P.ks = .grant c l ∧ ord P = c :: ord P' ∧ P.f c = some (.wait c kk (match P.f c with | some (.wait _ _ j, _) => j | _ => 0), .open_) := by
  have I := A.shop
  have same : ∀ {P' : Plan}, P'.ks = P.ks → P'.kb = P.kb → ∃ v, ord P' = ord P ++ v := fun a b => ⟨[], by unfold ord; rw [a, b, List.append_nil]⟩
  cases g with
  | opens _ b => exact .inl ⟨[], by show _ ++ Mutex.asks .open_ = (_ ++ Mutex.asks P.kb) ++ []; rw [b, List.append_nil]; rfl⟩
  | @looks h l w _ _ b i =>
    refine .inl ⟨[], ?_⟩
    show KSt.line (if 16 ≤ w then settle false l else settle h (if l.length < 15 then l ++ [w] else l)) ++ [] = (KSt.line P.ks ++ Mutex.asks P.kb) ++ []
    rw [b, i, List.append_nil, List.append_nil]
    by_cases hw : 16 ≤ w
    · rw [if_pos hw, line_settle, show Mutex.asks (.full w) = [] from if_neg (by omega), List.append_nil]; rfl
    · have len := pend_len I q16 A.k16 A.ne A.f0 A.fk I.once fun m hm => (I.asked hm).imp fun _ h => h.1
      rw [b, i, pend_small (by omega)] at len
      simp only [List.length_cons, KSt.line] at len
      rw [if_neg hw, if_pos (by omega), line_settle, show Mutex.asks (.full w) = [w] from if_pos (by omega)]; rfl
  | @grants c l j m e b i f => exact .inr ⟨c, l, e, i, by unfold ord; rw [i, b]; rfl, by rw [f]⟩
  | asks f _ b =>
    refine .inl ⟨[x], ?_⟩
    show _ ++ Mutex.asks (.full x) = (_ ++ Mutex.asks P.kb) ++ [x]
    rw [b, show Mutex.asks (.full x) = [x] from if_pos (I.cl f).1, show Mutex.asks .open_ = [] from rfl, List.append_nil]
  | frees f b =>
    refine .inl ⟨[], ?_⟩
    show _ ++ Mutex.asks (.full (16 + x)) = (_ ++ Mutex.asks P.kb) ++ []
    rw [b, show Mutex.asks (.full (16 + x)) = [] from if_neg (by omega), show Mutex.asks .open_ = [] from rfl]; simp only [List.append_nil]
  | _ => exact .inl (same rfl rfl)
/-- letters aren't ends of lines -/
theorem part_count (y : Nat) (s : WSt) : (part y s).count 10 = 0 := by
  refine List.count_eq_zero.2 fun m => ?_
  cases s with
  | hold _ _ _ i => have := (List.mem_replicate.1 m).2; omega
  | _ => cases m
theorem line_count (y : Nat) : (line y).count 10 = 1 := by
  unfold line
  rw [List.count_append, show (List.replicate 20 (97 + y)).count 10 = 0 from List.count_eq_zero.2 fun m => by have := (List.mem_replicate.1 m).2; omega]; rfl
/-- what is written is a letter, or the end of a line, by the one that has the lock -/
theorem Turn_.out (g : Turn_ q0 kk P x d o P') : o = [] ∨ (∃ j i, P.f x = some (.hold x kk j i, .shut) ∧ i < 20 ∧ o = [97 + x] ∧ P'.f x = some (.hold x kk j (i + 1), .shut)) ∨ ∃ j, P.f x = some (.hold x kk j 20, .shut) ∧ o = [10] := by
  cases g with
  | letter f l => exact .inr (.inl ⟨_, _, f, l, rfl, fset_same⟩)
  | newline f => exact .inr (.inr ⟨_, f, rfl⟩)
  | _ => exact .inl rfl
theorem Turn_.ends (g : Turn_ q0 kk P x d o P') (h : o = [10]) : ∃ j, P'.f x = some (.free x kk j, .shut) := by
  cases g with
  | newline => exact ⟨_, fset_same⟩
  | letter => exact absurd (List.cons.inj h).1 (by omega)
  | _ => cases h
/-- **A step keeps the order**, and if a line is finished in it, there is one less before -/
theorem Waits.step {y N m : Nat} {O0 : List Nat} (A : Abs q0 kk C n O P) (A' : Abs q0 kk C' n' O' P') (q16 : q0 < 16) (h : Waits kk y O0 N (if o = [10] then m + 1 else m) P O) (g : Turn_ q0 kk P x d o P') : Waits kk y O0 N m P' (O ++ o) := by
  have I := A.shop
  have pre : O0 <+: O → O0 <+: O ++ o := fun h => h.trans (List.prefix_append _ _)
  cases h with
  | @done B v e a b => exact .done (by rw [e, List.append_assoc]) a b
  | @has s b B fy wy e a m1 cn =>
    obtain ⟨s', b', fy', hy⟩ := wy.holds
    cases fy.symm.trans fy'
    rcases g.out with rfl | ⟨j, i, fx, i20, rfl, fx'⟩ | ⟨j, fx, rfl⟩
    · -- nothing is written
      rw [if_neg nofun] at m1
      rw [List.append_nil]
      have yk : y ≠ kk := fun e => by rw [e, A.fk] at fy; cases fy
      have bo : b ≠ .open_ := by obtain ⟨j, ⟨w, h⟩ | ⟨i, h⟩⟩ := wy <;> (rw [fy] at h; cases h; nofun)
      by_cases e' : x = y
      · subst e'
        have fk := A.fk; have f0 := A.f0
        have stay : P'.f x = P.f x → Waits kk x O0 N m P' O := fun e2 => .has (e2.trans fy) (by unfold Writes; rw [e2]; exact wy) e a m1 cn
        cases g with
        | @gets j w f =>
          rw [fy] at f; cases f
          exact .has (s := .hold x kk j 0) (b := .shut) fset_same ⟨j, .inr ⟨0, fset_same⟩⟩ e a m1 cn
        | starts e => subst e; rw [f0] at fy; cases fy
        | tells e => subst e; rw [f0] at fy; cases fy
        | grants e => exact absurd e yk
        | listens f hs => rw [fy] at f; cases f; rcases hs with rfl | ⟨_, rfl⟩; exact hy.elim; (obtain ⟨_, h⟩ := hy; cases h)
        | learns f => rw [fy] at f; cases f; exact hy.elim
        | asks f => rw [fy] at f; cases f; exact hy.elim
        | frees f => obtain ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩ := wy <;> (rw [f] at h; cases h)
        | leaves f => rw [fy] at f; cases f; exact hy.elim
        | _ => exact stay rfl
      · obtain ⟨f', _⟩ := g.other A.toRaw (Ne.symm e') fy bo
        exact .has f' (by unfold Writes; rw [f', ← fy]; exact wy) e a m1 cn
    · -- a letter
      obtain rfl : y = x := I.uniq fy hy fx trivial
      cases fy.symm.trans fx
      rw [if_neg (by simp; omega)] at m1
      refine .has fx' ⟨j, .inr ⟨_, fx'⟩⟩ ?_ a m1 cn
      show O ++ [97 + y] = B ++ List.replicate (i + 1) (97 + y)
      rw [e, List.append_assoc]; exact congrArg (B ++ ·) List.replicate_succ'.symm
    · -- its line is finished
      obtain rfl : y = x := I.uniq fy hy fx trivial
      cases fy.symm.trans fx
      refine .done (v := []) ?_ a cn
      rw [e, List.append_nil, List.append_assoc]; rfl
  | @queue j b u v fy nf od l1 l2 a cn =>
    have yk : y ≠ kk := fun e => by rw [e, A.fk] at fy; cases fy
    have y0 : y ≠ q0 := fun e => by rw [e, A.f0] at fy; cases fy
    have nh : ¬ holds (.wait y kk j) b := fun ⟨w, h⟩ => nf w h
    -- it still waits, unless it gets the lock
    have stays : ∀ {b'}, P'.f y = some (.wait y kk j, b') → (∀ w, b' ≠ .full w) → (x = kk → ∀ l, P.ks ≠ .grant y l) → Waits kk y O0 N m P' (O ++ o) := fun {b'} f' nf' ng => by
      rcases g.out with rfl | ⟨j', i, fx, i20, rfl, fx'⟩ | ⟨j', fx, rfl⟩
      · rw [if_neg nofun] at l1 l2 cn
        rw [List.append_nil]
        rcases g.ord_ A q16 with ⟨z, e⟩ | ⟨c, l, xk, i, e, _⟩
        · refine .queue f' nf' (v := v ++ z) (by rw [e, od, List.append_assoc]; rfl) l1 (fun z wz => ?_) a cn
          rcases g.writes wz with wz | ⟨l, xk, i, e2⟩
          · exact l2 z wz
          · -- nobody has got the lock, since nobody has left the order
            have := congrArg List.length e2
            rw [e] at this
            simp only [List.length_append, List.length_cons] at this
            omega
        · have cy : c ≠ y := fun e => ng xk l (by rw [i, e])
          rw [od] at e
          cases u with
          | nil => exact absurd (List.cons.inj e).1.symm cy
          | cons c' u =>
            simp only [List.length_cons] at l1 l2
            exact .queue f' nf' (List.cons.inj e).2.symm (by omega) (fun _ _ => by omega) a cn
      · rw [if_neg (by simp; omega)] at l1 l2 cn
        have n10 : [97 + x].count 10 = 0 := List.count_eq_zero.2 fun m => by have := List.mem_singleton.1 m; omega
        rcases g.ord_ A q16 with ⟨z, e⟩ | ⟨c, l, xk, i, e, _⟩
        · exact .queue f' nf' (v := v ++ z) (by rw [e, od, List.append_assoc]; rfl) l1 (fun _ _ => l2 x ⟨j', .inr ⟨i, fx⟩⟩) (pre a) (by rw [List.count_append, n10]; exact cn)
        · rw [xk, A.fk] at fx; cases fx
      · rw [if_pos rfl] at l1 l2 cn
        have := l2 x ⟨j', .inr ⟨20, fx⟩⟩
        rcases g.ord_ A q16 with ⟨z, e⟩ | ⟨c, l, xk, i, e, _⟩
        · refine .queue f' nf' (v := v ++ z) (by rw [e, od, List.append_assoc]; rfl) (by omega) (fun z wz => ?_) (pre a) (by rw [List.count_append, show [10].count 10 = 1 from rfl]; omega)
          exfalso
          obtain ⟨j2, f2⟩ := g.ends rfl
          rcases g.writes wz with w | ⟨_, xk, _, _⟩
          · obtain ⟨_, _, fz, hz⟩ := w.holds
            obtain rfl := I.uniq fz hz fx trivial
            obtain ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩ := wz <;> exact absurd (Option.some.inj (f2.symm.trans h)) nofun
          · rw [xk, A.fk] at fx; cases fx
        · rw [xk, A.fk] at fx; cases fx
    by_cases e : x = y
    · subst e
      have ng : x = kk → ∀ l, P.ks ≠ .grant x l := fun e => absurd e yk
      cases g with
      | starts e => exact absurd e y0
      | tells e => exact absurd e y0
      | grants e => exact absurd e yk
      | listens f hs => exact stays (b' := .open_) (by rw [fy] at f; cases f; exact fset_same) nofun ng
      | learns f => rw [fy] at f; cases f
      | gets f => rw [fy] at f; cases f; exact absurd rfl (nf _)
      | asks f => rw [fy] at f; cases f
      | letter f => rw [fy] at f; cases f
      | newline f => rw [fy] at f; cases f
      | frees f => rw [fy] at f; cases f
      | leaves f => rw [fy] at f; cases f
      | _ => exact stays fy nf ng
    by_cases xk : x = kk
    · subst xk
      have fk := A.fk
      have ne := A.ne
      cases g with
      | @grants c l j' m' _ bk i f m1 =>
        by_cases cy : c = y
        · -- it gets the lock
          subst cy
          rw [fy] at f; cases f
          rw [if_neg nofun] at l1 cn
          have f' : P.f.set c (some (.wait c x j, .full 1)) c = _ := fset_same
          exact .has (B := O) (s := .wait c x j) f' ⟨j, .inl ⟨1, f'⟩⟩ rfl a (by omega) (by omega)
        · exact stays ((fset_ne (Ne.symm cy)).trans fy) nf fun _ l h => by rw [i] at h; cases h; exact cy rfl
      | grants_not _ bk i f nb => 
        rw [if_neg nofun] at l1 l2 cn; rw [List.append_nil]; exact .queue fy nf od l1 l2 a cn
      | still => rw [if_neg nofun] at l1 l2 cn; rw [List.append_nil]; exact .queue fy nf od l1 l2 a cn
      | waits => rw [if_neg nofun] at l1 l2 cn; rw [List.append_nil]; exact .queue fy nf od l1 l2 a cn
      | less => rw [if_neg nofun] at l1 l2 cn; rw [List.append_nil]; exact .queue fy nf od l1 l2 a cn
      | opens _ _ i => exact stays fy nf fun _ l h => by rw [i] at h; cases h
      | looks _ _ _ i => exact stays fy nf fun _ l h => by rw [i] at h; cases h
      | _ => clash
    · exact stays (g.other2 A.toRaw (Ne.symm e) xk fy nofun).1 nf fun h => absurd h xk
/-! ## Part 6. The theorems -/
/-- **What one waits for**: `Tr kk m P O` says that it is there when `m` more lines are finished; `Al m`: the same while there is only the first program -/
structure Awaits (q0 : Nat) (Al : Nat → Prop) (Tr : Nat → Nat → Plan → List Nat → Prop) : Prop where
  start : ∀ {m kk n}, Al m → Tr kk m ⟨none, .idle false [], .shut, fun _ => none, n⟩ []
  step : ∀ {kk x : Nat} {C C' : Crew} {n n' : Nat → Nat} {O O' o : List Nat} {P P' : Plan} {d : Deed} {m : Nat}, Abs q0 kk C n O P → Abs q0 kk C' n' O' P' → Tr kk (if o = [10] then m + 1 else m) P O → Turn_ q0 kk P x d o P' → Tr kk m P' (O ++ o)
/-- there is only the first program, and it hasn't started the lock server -/
structure Alone (q0 : Nat) (s : Scene) : Prop where
  first : ∃ X, s.C q0 = some X ∧ X.k = 0 ∧ X.whole = true ∧ X.box = .shut ∧ starterP.run (evs X.A) = some .new
  no : ∀ x, x ≠ q0 → s.C x = none
  out : s.O = []
  small : ∀ x, s.n x ≤ 2
/-- **What is always true of the three programs**, on every fair run -/
inductive Shops (q0 : Nat) (s : Scene) : Prop
  | alone : Alone q0 s → Shops q0 s
  | shop {kk : Nat} {P : Plan} : State q0 s.O s.C → Abs q0 kk s.C s.n s.O P → Tidy q0 kk P → Shops q0 s
/-- it is there -/
def There (q0 : Nat) (Al : Nat → Prop) (Tr : Nat → Nat → Plan → List Nat → Prop) (s : Scene) : Prop := Alone q0 s ∧ Al 0 ∨ ∃ kk P, Abs q0 kk s.C s.n s.O P ∧ Tr kk 0 P s.O
/-- it is at most `c` calls of the kernel away: 91 for each line -/
inductive Far (q0 : Nat) (Al : Nat → Prop) (Tr : Nat → Nat → Plan → List Nat → Prop) (c : Nat) (s : Scene) : Prop
  | alone {m : Nat} : Alone q0 s → Al (m + 1) → m * 91 + s.n q0 + 39 ≤ c → Far q0 Al Tr c s
  | shop {kk : Nat} {P : Plan} {m r q : Nat} : State q0 s.O s.C → Abs q0 kk s.C s.n s.O P → Tidy q0 kk P → Tr kk (m + 1) P s.O → Rank q0 kk P r q → m * 91 + r ≤ c → Far q0 Al Tr c s
section
variable {Al : Nat → Prop} {Tr : Nat → Nat → Plan → List Nat → Prop} {s : Scene}
/-- **What the first program does while it is alone** -/
theorem Alone.step (S : Alone q0 s) (q16 : q0 < 16) (g : LStep 3 Allowed s.C s.n x d o C' n') : o = [] ∧ (Alone q0 ⟨C', n', s.O ++ o⟩ ∧ (n' q0 = s.n q0 ∧ d ≠ .call ∨ n' q0 < s.n q0) ∨
    d = .call ∧ x = q0 ∧ ∃ i, i ≠ q0 ∧ i < 16 ∧ State q0 [] C' ∧ Abs q0 i C' n' [] ⟨none, .idle false [], .shut, fun _ => none, n'⟩ ∧ n' i = 2 ∧ n' q0 = s.n q0 ∧ ∀ x, n' x ≤ 2) := by
  have S' := S
  obtain ⟨⟨X, c0, k0, w0, b0, r0⟩, no, out, small⟩ := S
  have me : ∀ {Y : Actor}, s.C x = some Y → x = q0 ∧ Y = X := fun {Y} h => by
    by_cases e : x = q0
    · subst e; cases c0.symm.trans h; exact ⟨rfl, rfl⟩
    · rw [no x e] at h; cases h
  have ok : ∀ {c : Call}, Allowed X.k (X.A ++ [c]) → ∃ s', starterP.next .new (evOf c) = some s' ∧ starterP.run (evs (X.A ++ [c])) = some s' := fun h => by rw [k0] at h; exact nx r0 h
  have bad : ∀ {c : Call}, Allowed X.k (X.A ++ [c]) → c.fn ≠ .start → False := fun h n => by obtain ⟨_, a, _⟩ := ok h; exact n (st_new a).1
  have St : State q0 [] s.C := .alone c0 k0 w0 b0 r0 no rfl
  cases g with
  | still h => exact ⟨rfl, .inl ⟨by rw [List.append_nil]; exact S', .inl ⟨rfl, h⟩⟩⟩
  | waits h b => obtain ⟨rfl, rfl⟩ := me h; rw [b0] at b; cases b
  | @less _ m h _ e =>
    obtain ⟨rfl, rfl⟩ := me h
    exact ⟨rfl, .inl ⟨⟨⟨_, c0, k0, w0, b0, r0⟩, no, (List.append_nil _).trans out, upd_small small (by have := small x; omega)⟩, .inr (by show upd s.n x m x < _; rw [upd_same]; omega)⟩⟩
  | hears h b => obtain ⟨rfl, rfl⟩ := me h; rw [b0] at b; cases b
  | put h _ _ _ p => obtain ⟨rfl, rfl⟩ := me h; exact (bad p nofun).elim
  | opens h _ _ p => obtain ⟨rfl, rfl⟩ := me h; exact (bad (p 0 (by decide)) nofun).elim
  | sends h _ _ _ _ _ _ _ p => obtain ⟨rfl, rfl⟩ := me h; exact (bad p nofun).elim
  | sends_not h _ _ _ _ _ _ p => obtain ⟨rfl, rfl⟩ := me h; exact (bad p nofun).elim
  | exits h _ _ p => obtain ⟨rfl, rfl⟩ := me h; exact (bad p nofun).elim
  | @starts_not _ y r h _ _ n16 _ full p =>
    exfalso
    obtain ⟨rfl, rfl⟩ := me h
    obtain ⟨s', a, _⟩ := ok p
    obtain ⟨_, y1, _⟩ := st_new a
    obtain rfl : y = 1 := y1
    have full := full (by unfold shelf; rw [if_pos w0, if_pos (by decide)]; nofun)
    by_cases h : x = 0
    · exact full 1 (by decide) (no 1 (by omega))
    · exact full 0 (by decide) (no 0 (by omega))
  | @starts _ y j i h b n0 sh ci i16 p =>
    have g' := CStep.starts (K := 3) (Poss := Allowed) h b sh ci i16 p
    obtain ⟨rfl, rfl⟩ := me h
    obtain ⟨s', a, r'⟩ := ok p
    obtain ⟨_, y1, e⟩ := st_new a
    rw [if_pos (show i < 16 from i16)] at e; subst e
    obtain rfl : y = 1 := y1
    have j1 : j = 1 := by unfold shelf at sh; rw [if_pos w0, if_pos (by decide)] at sh; cases sh; rfl
    subst j1
    have iq : i ≠ x := fun e => by rw [e, c0] at ci; cases ci
    have St' := St.step g'
    have R : Raw x i _ (upd s.n i 2) ⟨none, .idle false [], .shut, fun _ => none, upd s.n i 2⟩ := ⟨rfl, ⟨Actor.did _ ⟨.start, 1, 0, i⟩, (set_ne (Ne.symm iq)).trans set_same, k0, w0, rfl, r'⟩, iq, i16, ⟨⟨1, false, [], .shut⟩, set_same, rfl, rfl, rfl⟩, fun y a b => .inl ⟨(set_ne b).trans ((set_ne a).trans (no y a)), rfl⟩, rfl, rfl⟩
    exact ⟨rfl, .inr ⟨rfl, rfl, i, iq, i16, St', R.abs St', upd_same, upd_ne (Ne.symm iq), upd_small small (Nat.le_refl _)⟩⟩
theorem tidy_new {kk : Nat} {n : Nat → Nat} (h : ∀ x, n x ≤ 2) : Tidy q0 kk ⟨none, .idle false [], .shut, fun _ => none, n⟩ :=
  ⟨fun l e => by cases e; rfl, nofun, nofun, nofun, h⟩
/-- **Every step keeps it** -/
theorem Shops.step (S : Shops q0 s) (q16 : q0 < 16) (g : LStep 3 Allowed s.C s.n x d o C' n') : Shops q0 ⟨C', n', s.O ++ o⟩ := by
  cases S with
  | alone S =>
    obtain ⟨rfl, ⟨h, _⟩ | ⟨_, _, i, _, _, St, A, _, _, l⟩⟩ := S.step q16 g
    · exact .alone h
    · have e : s.O ++ [] = [] := by rw [S.out]; rfl
      exact .shop (by rw [e]; exact St) (by rw [e]; exact A) (tidy_new l)
  | shop St A T =>
    obtain ⟨P', t, A'⟩ := A.step St g
    exact .shop (St.step g.plain) A' (T.step A q16 t)
/-- it is always known how far it is -/
theorem Shops.far {m : Nat} (S : Shops q0 s) (q16 : q0 < 16) (al : Alone q0 s → Al (m + 1)) (tr : ∀ {kk P}, Abs q0 kk s.C s.n s.O P → Tidy q0 kk P → Tr kk (m + 1) P s.O) : Far q0 Al Tr ((m + 1) * 91) s := by
  cases S with
  | alone S => exact .alone S (al S) (by have := S.small q0; omega)
  | shop St A T =>
    obtain ⟨r, q, R, l⟩ := Rank.there A T q16
    exact .shop St A T (tr A T) R (by omega)
/-- **There is always one that leads** -/
theorem Far.leads {p : Nat → Prog} (al : ∀ {k A}, Poss p k A → Allowed k A) (W : Awaits q0 Al Tr) (q16 : q0 < 16) {c : Nat} (F : Far q0 Al Tr (c + 1) s) : ∃ q J, J s ∧ Leads_ 3 (Poss p) q J fun s => There q0 Al Tr s ∨ Far q0 Al Tr c s := by
  cases F with
  | @alone m S a le =>
    refine ⟨q0, fun s => Alone q0 s ∧ m * 91 + s.n q0 + 39 ≤ c + 1, ⟨S, le⟩, ?_, ?_, ?_⟩
    · rintro s ⟨S, _⟩
      obtain ⟨X, c0, k0, _, b0, r0⟩ := S.first
      refine ⟨X, c0, by rw [b0]; nofun, .inr fun p => ?_⟩
      have p := al p
      rw [k0] at p
      obtain ⟨_, a, _⟩ := nx r0 p
      cases (st_new a).1
    · rintro s x d o C' n' ⟨S, le⟩ g nc
      obtain ⟨rfl, ⟨S', h⟩ | ⟨dc, xq, _⟩⟩ := S.step q16 (g.imp al)
      · exact .inl ⟨S', by show m * 91 + n' q0 + 39 ≤ _; omega⟩
      · exact absurd dc (nc xq)
    · rintro s o C' n' ⟨S, le⟩ g
      obtain ⟨rfl, ⟨S', h⟩ | ⟨_, _, i, iq, i16, St, A, n2, n0, l⟩⟩ := S.step q16 (g.imp al)
      · exact .inr (.alone S' a (by show m * 91 + n' q0 + 39 ≤ _; rcases h with ⟨_, h⟩ | h; exact absurd rfl h; omega))
      · -- the lock server is there
        have e : s.O ++ [] = [] := by rw [S.out]; rfl
        obtain ⟨y, y0, yk, y16⟩ : ∃ y, y ≠ q0 ∧ y ≠ i ∧ y < 16 := by
          by_cases a : 0 ≠ q0 ∧ 0 ≠ i
          · exact ⟨0, a.1, a.2, by decide⟩
          · by_cases b : 1 ≠ q0 ∧ 1 ≠ i
            · exact ⟨1, b.1, b.2, by decide⟩
            · exact ⟨2, by omega, by omega, by decide⟩
        have R : Rank q0 i ⟨none, .idle false [], .shut, fun _ => none, n'⟩ _ _ := .empty_shut rfl rfl (.run (c := y) rfl rfl y0 yk y16)
        refine .inr (.shop (kk := i) (m := m) (by rw [e]; exact St) (by rw [e]; exact A) (tidy_new l) (by rw [e]; exact W.start a) R ?_)
        show m * 91 + (n' i + (n' q0 + 7) + 29) ≤ c
        have := S.small q0
        cases g with
        | @starts _ _ _ i' _ _ h => omega
        | _ => first | omega | (exfalso; rename_i h; omega)
  | @shop kk P m r q St A T tr R le =>
    refine ⟨q, fun s => ∃ P m r, State q0 s.O s.C ∧ Abs q0 kk s.C s.n s.O P ∧ Tidy q0 kk P ∧ Tr kk (m + 1) P s.O ∧ Rank q0 kk P r q ∧ m * 91 + r ≤ c + 1, ⟨P, m, r, St, A, T, tr, R, le⟩, ?_, ?_, ?_⟩
    · rintro s ⟨P, m, r, St, A, T, tr, R, le⟩
      obtain ⟨X, c0, k0, _, b0, r0⟩ := A.first
      rcases R.who with rfl | ⟨rfl, b⟩ | ⟨t, b, f, nb⟩
      · refine ⟨X, c0, by rw [b0]; nofun, .inr fun p => ?_⟩
        have p := al p
        rw [k0] at p
        obtain ⟨_, a, _⟩ := nx r0 p
        generalize P.new = w at a
        cases w with
        | none => cases (st_run a).1
        | some c => cases (st_tell a).1
      · obtain ⟨Kp, ck, _, bk, _⟩ := A.server
        exact ⟨Kp, ck, by rw [bk]; exact b, .inl ⟨q0, X, Ne.symm A.ne, c0, by rw [b0]; nofun⟩⟩
      · have q0' : q ≠ q0 := fun e => by rw [e, A.f0] at f; cases f
        have qk : q ≠ kk := fun e => by rw [e, A.fk] at f; cases f
        rcases A.link q q0' qk with ⟨_, h⟩ | ⟨Y, _, cy, _, _, h⟩
        · rw [h] at f; cases f
        · rw [f] at h; cases h
          exact ⟨Y, cy, nb, .inl ⟨q0, X, Ne.symm q0', c0, by rw [b0]; nofun⟩⟩
    · rintro s x d o C' n' ⟨P, m, r, St, A, T, tr, R, le⟩ g nc
      have g := g.imp al
      obtain ⟨P', t, A'⟩ := A.step St g
      have St' := St.step g.plain
      have T' := T.step A q16 t
      rcases R.step A T A' T' q16 t with rfl | ⟨r', q', R', h⟩
      · have tr' := W.step (m := m) A A' (by rw [if_pos rfl]; exact tr) t
        have := R.pos
        cases m with
        | zero => exact .inr (.inl (.inr ⟨kk, P', A', tr'⟩))
        | succ m =>
          obtain ⟨r2, q2, R2, l2⟩ := Rank.there A' T' q16
          exact .inr (.inr (.shop St' A' T' tr' R2 (by omega)))
      · by_cases o10 : o = [10]
        · subst o10
          have tr' := W.step (m := m) A A' (by rw [if_pos rfl]; exact tr) t
          have := R.pos
          cases m with
          | zero => exact .inr (.inl (.inr ⟨kk, P', A', tr'⟩))
          | succ m =>
            obtain ⟨r2, q2, R2, l2⟩ := Rank.there A' T' q16
            exact .inr (.inr (.shop St' A' T' tr' R2 (by omega)))
        have tr' := W.step (m := m + 1) A A' (by rw [if_neg o10]; exact tr) t
        rcases h with h | ⟨rfl, rfl, _⟩
        · exact .inr (.inr (.shop St' A' T' tr' R' (by omega)))
        · exact .inl ⟨P', m, r', St', A', T', tr', R', le⟩
    · rintro s o C' n' ⟨P, m, r, St, A, T, tr, R, le⟩ g
      have g := g.imp al
      obtain ⟨P', t, A'⟩ := A.step St g
      have St' := St.step g.plain
      have T' := T.step A q16 t
      by_cases o10 : o = [10]
      · subst o10
        have tr' := W.step (m := m) A A' (by rw [if_pos rfl]; exact tr) t
        have := R.pos
        cases m with
        | zero => exact .inl (.inr ⟨kk, P', A', tr'⟩)
        | succ m =>
          obtain ⟨r2, q2, R2, l2⟩ := Rank.there A' T' q16
          exact .inr (.shop St' A' T' tr' R2 (by omega))
      rcases R.step A T A' T' q16 t with rfl | ⟨r', q', R', h⟩
      · exact absurd rfl o10
      have tr' := W.step (m := m + 1) A A' (by rw [if_neg o10]; exact tr) t
      rcases h with h | ⟨_, _, h⟩
      · exact .inr (.shop St' A' T' tr' R' (by omega))
      · exact absurd rfl (h rfl)
end
end
/-- **The client `y` has asked for the lock**: the last call in its history is the question, and it has arrived.  (The answer has perhaps come, but it hasn't looked at it) -/
def Asked (C : Crew) (y : Nat) : Prop := ∃ X me k j, C y = some X ∧ X.k = 2 ∧ writerP.run (evs X.A) = some (.wait me k j)
/-- **The history of a run**: the moment `a` is as `s` says, and the calls in `s` are those of a run of the machine of calls from its beginning on, in which each program follows its protocol, and `s.O` is written -/
structure History (p : Nat → Prog) (S0 : Solo.View) (q0 : Nat) (W0 : List Nat) (a : Moment) (s : Scene) : Prop where
  seen : Seen 3 p S0 q0 W0 a s
  shops : Shops q0 s
  run : CSteps 3 Allowed (one q0) [] s.O s.C
section
open Solo.Parrot (written)
variable {p : Nat → Prog} {S0 : Solo.View} {q0 : Nat} {W0 : List Nat} (Y : Ready 3 p) (Ro : Roomy S0) (al : ∀ {k A}, Poss p k A → Allowed k A) (q16 : q0 < 16)
/-- none of the three programs reads characters -/
theorem no_get (al : ∀ {k A}, Poss p k A → Allowed k A) : NoGet 3 p := fun {k A r} k3 h => by
  have h := al h
  have next : ∀ {σ : Type} {P : Proto σ}, P.Ok (evs (A ++ [⟨.get, 0, 0, r⟩])) → ∃ s s', P.next s (evOf ⟨.get, 0, 0, r⟩) = some s' := fun ⟨s', o⟩ => by
    rw [show evs (A ++ [⟨.get, 0, 0, r⟩]) = evs A ++ [evOf ⟨.get, 0, 0, r⟩] from List.map_append] at o
    obtain ⟨s, _, b⟩ := Proto.less o; exact ⟨s, s', b⟩
  match k, h with
  | 0, h =>
    obtain ⟨s, _, b⟩ := next h
    cases s with
    | new => cases (st_new b).1
    | run => cases (st_run b).1
    | tell => cases (st_tell b).1
  | 1, h =>
    obtain ⟨s, _, b⟩ := next h
    cases s with
    | idle => cases (kp_idle b).1
    | grant => cases (kp_grant b).1
  | 2, h =>
    obtain ⟨s, _, b⟩ := next h
    cases s with
    | new => cases (wr_new b).1
    | ask => rcases wr_ask b with ⟨_, h, _⟩ | ⟨_, h⟩ <;> cases h
    | wait => cases (wr_wait b).1
    | hold => cases (wr_hold b).1
    | free => cases (wr_free b).1
include Y
/-- at the beginning -/
theorem History.start {a : Moment} (B : Starts 3 p S0) (t : a.net = alone q0 S0) (u : a.up q0) (h : a.held q0 ≤ 65) : History p S0 q0 (written a.wire) a ⟨one q0, fun _ => 2, []⟩ :=
  ⟨Y.seen B t u h, .alone ⟨⟨_, if_pos rfl, rfl, rfl, rfl, rfl⟩, fun x n => if_neg n, rfl, fun _ => Nat.le_refl _⟩, .nil⟩
include Ro al in
/-- **Each program always gets to its next call of the kernel by its own instructions**, whoever's turn it is, and the first one never ends -/
theorem three_go (B : Starts 3 p S0) {es : List MIR.Calls.Paging.Process.Trap.Io} {N : Net} (g : Steps (alone q0 S0) es N) : N q0 ≠ none ∧ ∀ y T, N y = some T → Toward T := by
  obtain ⟨C, c, M⟩ := Y.calls B g
  have S := CSteps.always (J := fun _ O C => State q0 O C) (.alone (if_pos rfl) rfl rfl rfl rfl (fun x n => if_neg n) rfl) (fun _ _ _ _ _ _ _ S g => S.step g) (c.imp al)
  refine ⟨fun h => ?_, fun y T t => ?_⟩
  · have : C q0 = none := by
      rcases M q0 with ⟨_, c⟩ | ⟨_, _, t, _⟩
      · exact c
      · rw [h] at t; cases t
    cases S with
    | alone c => rw [this] at c; cases c
    | shop c => rw [this] at c; cases c
  · obtain ⟨_, _, G⟩ := M.at t
    exact G.toward Y Ro
include Ro al q16
/-- **Every step of a fair run goes on with it** -/
theorem History.step {a b : Moment} {s : Scene} {x : Nat} {d : Deed} (H : History p S0 q0 W0 a s) (c : Change x a b d) : ∃ s', History p S0 q0 W0 b s' := by
  obtain ⟨o, C', n', g, f⟩ := H.seen.step Y Ro (no_get al) c
  exact ⟨_, f, H.shops.step q16 (g.imp al), by have := H.run.snoc (g.imp al).plain; rwa [List.append_nil] at this⟩
/-- the rule, for what one waits for -/
theorem far_there {D L : Nat} {m : Nat → Moment} {run : Nat → Nat → Prop} {w : Nat → Nat → Deed} {t : Nat → Nat} (F : Fair D L m run w t) {Al : Nat → Prop} {Tr : Nat → Nat → Plan → List Nat → Prop} (W : Awaits q0 Al Tr) {c i : Nat} {s : Scene} (h : Seen 3 p S0 q0 W0 (m i) s) (f : Far q0 Al Tr c s) (rx : ∃ x, run i x) (big : t i + c * (16 * (D + 1)) < L) :
    ∃ j s', i ≤ j ∧ (∃ x, run j x) ∧ t j ≤ t i + c * (16 * (D + 1)) ∧ Seen 3 p S0 q0 W0 (m j) s' ∧ There q0 Al Tr s' :=
  F.crew Y Ro (no_get al) (Rank := Far q0 Al Tr) (Goal := There q0 Al Tr) (fun f => by
    cases f with
    | alone _ _ l => omega
    | shop _ _ _ _ R l => have := R.pos; omega) (fun f => .inr (f.leads al W q16)) c h f rx big
/-- **Lines are written again and again**: on every fair run, from every moment on, `n` more lines are finished after at most `91 n` calls of the kernel by the right processes, so after at most `16 * 91 n (D + 1)` turns -/
theorem lines_go_on {D L : Nat} {m : Nat → Moment} {run : Nat → Nat → Prop} {w : Nat → Nat → Deed} {t : Nat → Nat} (F : Fair D L m run w t) {i : Nat} {s : Scene} (H : History p S0 q0 W0 (m i) s) (rx : ∃ x, run i x) (n : Nat) (big : t i + n * 91 * (16 * (D + 1)) < L) :
    ∃ j s', i ≤ j ∧ (∃ x, run j x) ∧ t j ≤ t i + n * 91 * (16 * (D + 1)) ∧ Seen 3 p S0 q0 W0 (m j) s' ∧ s.O <+: s'.O ∧ s.O.count 10 + n ≤ s'.O.count 10 := by
  cases n with
  | zero => exact ⟨i, s, Nat.le_refl _, rx, Nat.le_add_right _ _, H.seen, List.prefix_rfl, Nat.le_refl _⟩
  | succ n =>
    have W : Awaits q0 (fun m => s.O = [] ∧ s.O.count 10 + (n + 1) ≤ m) (fun _ m _ O => s.O <+: O ∧ s.O.count 10 + (n + 1) ≤ O.count 10 + m) := by
      refine ⟨fun ⟨a, b⟩ => ⟨by rw [a]; exact List.prefix_rfl, by show _ ≤ 0 + _; omega⟩, fun {kk x C C' n' n'' O O' o P P' d m} A A' ⟨a, b⟩ g => ⟨a.trans (List.prefix_append _ _), ?_⟩⟩
      rw [List.count_append]
      split at b
      · rename_i e; subst e; rw [show [10].count 10 = 1 from rfl]; omega
      · omega
    obtain ⟨j, s', a, b, c, e, h⟩ := far_there Y Ro al q16 F W H.seen (H.shops.far (m := n) q16 (fun A => ⟨A.out, by rw [A.out]; show 0 + _ ≤ _; omega⟩) fun _ _ => ⟨List.prefix_rfl, Nat.le_refl _⟩) rx big
    rcases h with ⟨A, e1, e2⟩ | ⟨kk, P, _, e1, e2⟩
    · exfalso; omega
    · exact ⟨j, s', a, b, c, e, e1, e2⟩
/-- **Each client whose question has arrived is served, in turn**: on every fair run, after at most `14 * 91` calls of the right processes its line is there, and it begins after what had been written before; at most 13 lines are finished in between -/
theorem all_served {D L : Nat} {m : Nat → Moment} {run : Nat → Nat → Prop} {w : Nat → Nat → Deed} {t : Nat → Nat} (F : Fair D L m run w t) {i : Nat} {s : Scene} (H : History p S0 q0 W0 (m i) s) (rx : ∃ x, run i x) {y : Nat} (hy : Asked s.C y) (big : t i + 14 * 91 * (16 * (D + 1)) < L) :
    ∃ j s' B v, i ≤ j ∧ (∃ x, run j x) ∧ t j ≤ t i + 14 * 91 * (16 * (D + 1)) ∧ Seen 3 p S0 q0 W0 (m j) s' ∧ s'.O = B ++ line y ++ v ∧ s.O <+: B ∧ B.count 10 ≤ s.O.count 10 + 13 := by
  obtain ⟨X, me, k, j0, cy, k2, ry⟩ := hy
  have W : Awaits q0 (fun _ => False) (fun kk m P O => Waits kk y s.O (s.O.count 10 + 14) m P O) := ⟨False.elim, fun A A' h g => Waits.step A A' q16 h g⟩
  have wait_ : ∀ {kk P}, Abs q0 kk s.C s.n s.O P → Tidy q0 kk P → Waits kk y s.O (s.O.count 10 + 14) (13 + 1) P s.O := fun {kk P} A T => by
    have I := A.shop
    have y0 : y ≠ q0 := fun e => by
      subst e
      obtain ⟨_, c0, k0, _⟩ := A.first
      cases cy.symm.trans c0; rw [k0] at k2; cases k2
    have yk : y ≠ kk := fun e => by
      subst e
      obtain ⟨_, c0, k0, _⟩ := A.server
      cases cy.symm.trans c0; rw [k0] at k2; cases k2
    rcases A.link y y0 yk with ⟨h, _⟩ | ⟨X', s0, c', _, r', fy⟩
    · rw [cy] at h; cases h
    cases cy.symm.trans c'
    cases ry.symm.trans r'
    obtain ⟨_, cw⟩ := I.cl fy
    generalize X.box = b at fy cw
    cases cw with
    | wait =>
      by_cases h : ∃ w, b = .full w
      · obtain ⟨w, rfl⟩ := h
        exact .has (B := s.O) fy ⟨_, .inl ⟨w, fy⟩⟩ (List.append_nil _).symm List.prefix_rfl (by omega) (by omega)
      have nf : ∀ w, b ≠ .full w := fun w e => h ⟨w, e⟩
      have m := T.kept fy nf
      have perm : (ord P).Perm (pend P.kb P.ks) := List.perm_append_comm
      have asked : ∀ z ∈ pend P.kb P.ks, ∃ c, P.f z = some c := fun z h => (I.asked h).imp fun _ h => h.1
      have len := pend_len I q16 A.k16 A.ne A.f0 A.fk I.once asked
      have e := perm.length_eq
      obtain ⟨u, v, od⟩ := List.append_of_mem (perm.mem_iff.2 m)
      have e' := congrArg List.length od
      simp only [List.length_append, List.length_cons] at e'
      refine .queue fy nf od (by omega) (fun z wz => ?_) List.prefix_rfl (Nat.le_refl _)
      obtain ⟨sz, bz, fz, hz⟩ := wz.holds
      have := pend_len I q16 A.k16 A.ne A.f0 A.fk (l := z :: pend P.kb P.ks) (List.nodup_cons.2 ⟨fun h => by
        obtain ⟨c, f, a⟩ := I.asked h
        cases fz.symm.trans f
        cases sz with
        | wait => obtain ⟨w, hz⟩ := hz; exact a w hz
        | _ => exact a.elim, I.once⟩) fun m h => by
        rcases List.mem_cons.1 h with rfl | h
        · exact ⟨_, fz⟩
        · exact asked m h
      simp only [List.length_cons] at this; omega
  obtain ⟨j, s', a, b, c, e, h⟩ := far_there Y Ro al q16 F W H.seen (H.shops.far (m := 13) q16 (fun A => by
    by_cases e : y = q0
    · subst e
      obtain ⟨_, c0, k0, _⟩ := A.first
      cases cy.symm.trans c0; rw [k0] at k2; cases k2
    · rw [A.no y e] at cy; cases cy) wait_) rx big
  rcases h with ⟨_, h⟩ | ⟨kk, P, _, h⟩
  · exact h.elim
  · cases h with
    | queue _ _ _ h => omega
    | has _ _ _ _ h => omega
    | @done B v e1 e2 e3 => exact ⟨j, s', B, v, a, b, c, e, e1, e2, by omega⟩
end
end Many.Mutex
#print axioms Many.Mutex.lines_go_on
#print axioms Many.Mutex.all_served
