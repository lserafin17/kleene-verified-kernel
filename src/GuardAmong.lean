-- SPDX-License-Identifier: Apache-2.0
/-
  **A lock that no stranger can break**: what the lock server and its clients of `Guard.lean` do together, among any number of programs about which nothing is known, on the machine of calls of `Mixed.lean`.

  Of the two programs only their protocols are used; of the others nothing at all.  They may send any message to anybody at any time, start these programs again, end and be replaced by others with the same number, and have the lock themselves.
  Main theorem: `Orderly.one`, with `Orderly.steps`: of all clients, at most one has the lock of the lock server `k` at any moment (`Has`), from any moment on at which that is so and the lock server knows it (`Orderly`); for instance from the first moment of the lock server on (`orderly_first`), whatever has happened before, and with every client that begins later, whoever starts it (`Orderly.named`).

  The proof is one with the rule of `Treaty.lean`: a part for the lock server, a part for everybody else, and no part that looks at two programs.  The ghost state is the lock server as it is now.  What a client knows is this: if it has the lock, or the message that says so is in its window or has been read, **and its sender is `k`**, then the lock server thinks that it has it, and there is no message of it on its way that gives it back (`Locked`).
  Other processes can't change that: whatever they send to the lock server, they send it as themselves; and what they send to the client doesn't come from `k`.

    Part 1  who has the lock (`Has`, `Near`, `Locked`)        Part 3  the two proofs (`guard_keeps`, `other_keeps`)
    Part 2  what the programs agree on (`lock`)               Part 4  what follows, that the lock is given to somebody (`lock_can`), and that the lock of `Locks.lean` can be broken (`believing_breaks`)
-/
import Treaty
import Guard
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option autoImplicit false
set_option linter.deprecated false
namespace Many.Mixed.Guard
open MIR.Locks (Proto)
open MIR.Guard
open Many.Library (Call Fn Box none_ evs evOf)
open Many.Mixed

/-! ## Part 1. Who has the lock -/
/-- a client in this state of its protocol has the lock of the process `k`: it writes, or it has to give it back -/
def owns (k : Nat) : MSt → Prop
  | .hold _ k' _ _ => k' = k
  | .free _ k' _ => k' = k
  | _ => False
/-- **The process `c` is a client, and has the lock of `k`.**  `mp`: the page of the image with the client's program -/
def Has (mp : Nat) (C : Town) (c k : Nat) : Prop := ∃ X s, C c = some (.known X) ∧ X.k = mp ∧ memberP.run (evs X.A) = some s ∧ owns k s
/-- it has it, or the message that says so has come from `k`: it is in its window, or it has been read -/
def Near (k : Nat) (X : Guest) (s : MSt) : Prop := owns k s ∨ (∃ me n, s = .got me k n 1) ∧ X.by_ = k ∨ (∃ me n, s = .wait me k n) ∧ (∃ w, X.box = .full w ∧ w % 2 ^ 32 = 1) ∧ X.by_ = k
/-- **The lock server `G` knows that `c` has the lock**, and no message of `c` that gives it back is on its way -/
def Locked (G : Guest) (c : Nat) : Prop := (∃ l, guardP.run (evs G.A) = some (.idle c l) ∨ ∃ m : Int, guardP.run (evs G.A) = some (.got c l m) ∧ ¬ (m = 0 ∧ G.by_ = c)) ∧ ¬ ∃ w, G.box = .full w ∧ w % 2 ^ 32 = 0 ∧ G.by_ = c
/-- what is true of every process but the lock server, for itself -/
def Fine (mp k : Nat) (G : Guest) (q : Nat) : Option Who → Prop
  | some (.known X) => X.k = mp → ∀ s, memberP.run (evs X.A) = some s → Near k X s → Locked G q
  | _ => True
theorem Locked.same {G : Guest} {c d : Nat} (a : Locked G c) (b : Locked G d) : c = d := by
  obtain ⟨⟨l, a⟩, _⟩ := a
  obtain ⟨⟨l', b⟩, _⟩ := b
  rcases a with a | ⟨m, a, _⟩ <;> rcases b with b | ⟨m', b, _⟩ <;> cases a.symm.trans b <;> rfl

/-! ## Part 2. What the programs agree on -/
/-- **The treaty about the lock of `k`.**  The ghost state is the lock server.  Its steps don't take the lock from the one that has it; its message 1 is for the one that has it then.  The others change it only by sending messages to it, as themselves -/
def lock (gp mp k : Nat) : Treaty Guest where
  inv q G o := if q = k then o = some (.known G) ∧ G.k = gp else Fine mp k G q o
  wire _ _ _ := True
  may p G G' := if p = k then ∀ c, c < 16 → Locked G c → Locked G' c else G' = G
  mail p x G G' w := if p = k then (∀ c, c < 16 → Locked G c → Locked G' c) ∧ Locked G' x else if x = k then G.box = .open_ ∧ G' = G.gets p w else G' = G
  birth p _ G G' Z := p ≠ k ∧ G' = G ∧ ∃ z, Z = newcomer z
section
variable {gp mp k : Nat} {kn : Nat → Bool} {Poss : Nat → List Call → Prop}
/-- the next call is one that the protocol allows -/
theorem nx {σ : Type} {P : Proto σ} {A : List Call} {c : Call} (o : P.Ok (evs (A ++ [c]))) : ∃ s s', P.run (evs A) = some s ∧ P.next s (evOf c) = some s' ∧ P.run (evs (A ++ [c])) = some s' := by
  have e : evs (A ++ [c]) = evs A ++ [evOf c] := List.map_append
  obtain ⟨s', o⟩ := o
  obtain ⟨s, a, b⟩ := Proto.less (e ▸ o)
  exact ⟨s, s', a, b, o⟩
/-- what another process sends to the lock server doesn't take the lock from anybody else -/
theorem Locked.gets {G : Guest} {c p w : Nat} (h : Locked G c) (o : G.box = .open_) (ne : p ≠ c) : Locked (G.gets p w) c := by
  obtain ⟨⟨l, a⟩, _⟩ := h
  refine ⟨⟨l, ?_⟩, fun ⟨_, _, _, e⟩ => ne e⟩
  rcases a with a | ⟨m, a, _⟩
  · exact .inl a
  · exact .inr ⟨m, a, fun h => ne h.2⟩

/-! ## Part 3. The two proofs -/
/-- **The lock server**, by its protocol -/
theorem guard_keeps (ne : gp ≠ mp) (pg : ∀ {A}, Poss gp A → guardP.Ok (evs A)) : (lock gp mp k).Keeps kn Poss 16 k := by
  have me : ∀ {G : Guest} {o}, (lock gp mp k).inv k G o → o = some (.known G) ∧ G.k = gp := fun h => by unfold lock at h; dsimp only at h; rwa [if_pos rfl] at h
  have mk : ∀ {G : Guest}, G.k = gp → (lock gp mp k).inv k G (some (.known G)) := fun h => by unfold lock; dsimp only; rw [if_pos rfl]; exact ⟨rfl, h⟩
  constructor
  case own =>
    intro G I O C V i o V' _ h _ _ s
    obtain ⟨e, gk⟩ := me h
    cases e
    have go : ∀ {G' : Guest}, G'.k = gp → (∀ c, c < 16 → Locked G c → Locked G' c) → ∃ γ', (lock gp mp k).wire γ' (I ++ i) (O ++ o) ∧ (lock gp mp k).may k G γ' ∧ (lock gp mp k).inv k γ' (some (.known G')) := fun {G'} a b => ⟨G', trivial, by unfold lock; dsimp only; rw [if_pos rfl]; exact b, mk a⟩
    have ok : ∀ {c : Call}, Poss G.k (G.A ++ [c]) → _ := fun p => nx (pg (gk ▸ p))
    cases s with
    | stay => exact go gk fun _ _ h => h
    | got _ _ p => obtain ⟨s, s', a, b, c⟩ := ok p; cases s <;> cases b
    | put _ _ p => obtain ⟨s, s', a, b, c⟩ := ok p; cases s <;> cases b
    | exits _ p => obtain ⟨s, s', a, b, c⟩ := ok p; cases s <;> cases b
    | starts_not _ _ _ p => obtain ⟨s, s', a, b, c⟩ := ok p; cases s <;> cases b
    | knocks _ _ _ p => obtain ⟨s, s', a, b, c⟩ := ok p; cases s <;> cases b
    | called _ _ _ p => obtain ⟨s, s', a, b, c⟩ := ok p; cases s <;> cases b
    | admits _ _ p => obtain ⟨s, s', a, b, c⟩ := ok p; cases s <;> cases b
    | admits_not _ _ p => obtain ⟨s, s', a, b, c⟩ := ok p; cases s <;> cases b
    | waits _ _ p => obtain ⟨s, s', a, b, c⟩ := ok (p 0 (by decide)); cases s <;> cases b
    | waited _ _ _ _ p => obtain ⟨s, s', a, b, c⟩ := ok p; cases s <;> cases b
    | looks => exact go gk fun _ _ h => h
    | @opens _ f bx hf p =>
      obtain ⟨s, s', a, b, _⟩ := ok (p 0 (by decide))
      rcases hf with rfl | rfl
      · cases s <;> cases b
      cases s with
      | got => cases b
      | offer => cases b
      | idle h l =>
        refine go gk fun c _ ⟨⟨l', h⟩, _⟩ => ⟨⟨l', ?_⟩, nofun⟩
        rcases h with h | ⟨_, h, _⟩
        · exact .inl h
        · cases a.symm.trans h
    | @hears _ w bx hf _ nn p =>
      obtain ⟨s, s', a, b, r⟩ := ok p
      refine go (G' := G.did _) gk fun c _ ⟨⟨l', h⟩, n⟩ => ?_
      rcases h with h | ⟨_, h, _⟩ <;> cases a.symm.trans h
      · -- it has got the message, and has to ask
        have bf : s' = .got c l' ((w % 2 ^ 32 : Nat) : Int) := by
          rcases hf with hf | hf <;> rw [hf] at b <;> cases b
          rfl
        subst bf
        exact ⟨⟨l', .inr ⟨_, r, fun h => n ⟨w, bx, by have := h.1; omega, h.2⟩⟩⟩, nofun⟩
      · exfalso; rcases hf with hf | hf <;> rw [hf] at b <;> cases b
    | again bx _ =>
      refine go gk fun c lt ⟨⟨l', h⟩, _⟩ => ⟨⟨l', ?_⟩, nofun⟩
      rcases h with h | ⟨m, h, _⟩
      · exact .inl h
      · exact .inr ⟨m, h, fun h => by have : 16 = c := h.2; omega⟩
    | asks bx p =>
      obtain ⟨s, s', a, b, r⟩ := ok p
      refine go (G' := G.did _) gk fun c lt ⟨⟨l', h⟩, n⟩ => ?_
      rcases h with h | ⟨m, h, n'⟩ <;> cases a.symm.trans h
      · cases b
      · have b := Option.some.inj b
        have : (G.by_ : Int) = (c : Int) → G.by_ = c := fun h => by omega
        rw [if_neg fun h => n' ⟨h.1, this h.2⟩] at b
        unfold settle at b
        rw [if_neg (by omega)] at b
        subst b
        exact ⟨⟨_, .inl r⟩, nofun⟩
    | sends_not _ _ _ _ _ p =>
      obtain ⟨s, s', a, b, r⟩ := ok p
      refine go (G' := G.did _) gk fun c lt ⟨⟨l', h⟩, n⟩ => ?_
      rcases h with h | ⟨m, h, n'⟩ <;> cases a.symm.trans h <;> cases b
  case sends =>
    intro G I O V x Y w V' _ h xk x16 _ _ _ s
    obtain ⟨e, gk⟩ := me h
    cases e
    cases s with
    | @known _ _ _ bx _ p =>
      obtain ⟨s, s', a, b, r⟩ := nx (pg (gk ▸ p))
      cases s with
      | idle => cases b
      | got => cases b
      | offer c t l =>
        change (if ((x : Nat) : Int) = c ∧ ((w : Nat) : Int) = 1 then some (if (0 : Int) = 0 then settle c l else _) else none) = some s' at b
        split at b
        · rename_i e
          obtain rfl : x = c := by omega
          have b := Option.some.inj b
          rw [if_pos rfl] at b
          unfold settle at b
          rw [if_neg (by omega)] at b
          subst b
          refine ⟨G.did ⟨.send, x, w, 0⟩, trivial, ?_, mk gk⟩
          unfold lock; dsimp only; rw [if_pos rfl]
          refine ⟨fun c _ ⟨⟨l', h⟩, _⟩ => ?_, ⟨_, .inl r⟩, nofun⟩
          rcases h with h | ⟨m, h, _⟩ <;> cases a.symm.trans h
        · cases b
  case starts =>
    intro G I O V i Z V' _ h _ _ _ s
    obtain ⟨e, gk⟩ := me h
    cases e
    cases s with
    | known _ p => obtain ⟨s, s', a, b, c⟩ := nx (pg (gk ▸ p)); cases s <;> cases b
  case receives =>
    intro p G G' w Y pk _ m h _ _
    obtain ⟨e, gk⟩ := me h
    cases e
    unfold lock at m; dsimp only at m
    rw [if_neg pk, if_pos rfl] at m
    obtain ⟨_, rfl⟩ := m
    exact mk gk
  case begins =>
    intro p G G' Z _ _ _ h
    cases (me h).1
  case rests =>
    intro p G G' o pk _ h i
    have : G' = G := by
      unfold lock at h; dsimp only at h
      simp only [if_neg pk] at h
      rcases h with h | ⟨x, w, xk, h⟩ | ⟨_, _, _, h⟩
      · exact h
      · rwa [if_neg xk] at h
      · exact h.2.1
    rw [this]; exact i
/-- what a client knows after its own call, from what it knew before -/
theorem Fine.did {G : Guest} {q : Nat} {X : Guest} (pm : ∀ {A}, Poss mp A → memberP.Ok (evs A)) (h : Fine mp k G q (some (.known X))) {c : Call} (p : Poss X.k (X.A ++ [c]))
    (b : ∀ s s', memberP.run (evs X.A) = some s → memberP.next s (evOf c) = some s' → Near k (X.did c) s' → Near k X s) : Fine mp k G q (some (.known (X.did c))) := fun e s' r n => by
  have e : X.k = mp := e
  obtain ⟨s, s2, a, b', c'⟩ := nx (pm (e ▸ p))
  cases c'.symm.trans r
  exact h e s a (b s _ a b' n)
/-- a message is sent: whatever it is, the sender doesn't have the lock afterwards -/
theorem sent {X : Guest} {x w : Nat} {s s' : MSt} (b : memberP.next s (evOf ⟨.send, x, w, 0⟩) = some s') : ¬ Near k (X.did ⟨.send, x, w, 0⟩) s' := by
  cases s with
  | ask me k' n =>
    change (if n < 3 ∧ ((x : Nat) : Int) = k' ∧ ((w : Nat) : Int) = 1 then some (if (0 : Int) = 0 then MSt.wait me k' n else _) else none) = some s' at b
    split at b <;> cases b
    rintro (h | ⟨⟨_, _, h⟩, _⟩ | ⟨_, ⟨_, h, _⟩, _⟩)
    · exact h
    · cases h
    · cases h
  | free me k' n =>
    change (if ((x : Nat) : Int) = k' ∧ ((w : Nat) : Int) = 0 then some (if (0 : Int) = 0 then MSt.ask me k' (n + 1) else _) else none) = some s' at b
    split at b <;> cases b
    rintro (h | ⟨⟨_, _, h⟩, _⟩ | ⟨⟨_, _, h⟩, _⟩)
    · exact h
    · cases h
    · cases h
  | _ => cases b
/-- **Every other process**: a client by its protocol; any other program, known or not, because it can't speak for somebody else -/
theorem other_keeps (k16 : k < 16) {q : Nat} (q16 : q < 16) (qk : q ≠ k) (pm : ∀ {A}, Poss mp A → memberP.Ok (evs A)) : (lock gp mp k).Keeps kn Poss 16 q := by
  have iv : ∀ {G : Guest} {o}, (lock gp mp k).inv q G o = Fine mp k G q o := fun {G o} => by unfold lock; exact if_neg qk
  have left : ∀ {G : Guest} {o}, Left o → Fine mp k G q o := fun h => by rcases h with rfl | rfl <;> exact trivial
  have may : ∀ {G : Guest}, (lock gp mp k).may q G G := fun {G} => by unfold lock; dsimp only; rw [if_neg qk]
  constructor
  case own =>
    intro G I O C V i o V' _ h _ _ s
    rw [iv] at h
    refine ⟨G, trivial, may, iv ▸ ?_⟩
    cases s with
    | stay => exact h
    | wild l => exact left l
    | speaks _ l => exact left l
    | exits => exact trivial
    | got _ _ p => exact h.did pm p fun s s' _ b _ => by cases s <;> cases b
    | starts_not _ _ _ p => exact h.did pm p fun s s' _ b _ => by cases s <;> cases b
    | knocks _ _ _ p => exact h.did pm p fun s s' _ b _ => by cases s <;> cases b
    | called _ _ _ p => exact h.did pm p fun s s' _ b _ => by cases s <;> cases b
    | admits _ _ p => exact h.did pm p fun s s' _ b _ => by cases s <;> cases b
    | admits_not _ _ p => exact h.did pm p fun s s' _ b _ => by cases s <;> cases b
    | looks => exact h
    | waits _ _ p => intro e; obtain ⟨s, s', _, b, _⟩ := nx (pm (e ▸ p 0 (by decide))); cases s <;> cases b
    | waited _ _ _ _ p => intro e; obtain ⟨s, s', _, b, _⟩ := nx (pm (e ▸ p)); cases s <;> cases b
    | @put X n _ _ p =>
      refine h.did pm p fun s s' _ b n' => ?_
      cases s with
      | hold me k' m i =>
        change (if i < 20 then (if ((n : Nat) : Int) = 97 + me then some (MSt.hold me k' m (i + 1)) else none) else if ((n : Nat) : Int) = 10 then some (MSt.free me k' m) else none) = some s' at b
        refine .inl ?_
        split at b <;> split at b <;> cases b <;> rcases n' with h | ⟨⟨_, _, h⟩, _⟩ | ⟨⟨_, _, h⟩, _⟩ <;> first | exact h | cases h
      | _ => cases b
    | @opens X f bx hf p =>
      intro e s r n
      obtain ⟨s0, s', a, b, _⟩ := nx (pm (e ▸ p 0 (by decide)))
      cases a.symm.trans r
      exfalso
      rcases n with h | ⟨⟨_, _, h⟩, _⟩ | ⟨_, ⟨_, h, _⟩, _⟩
      · rcases hf with rfl | rfl <;> cases s <;> first | exact h | cases b
      · subst h; rcases hf with rfl | rfl <;> cases b
      · cases h
    | @hears X w bx hf _ nn p =>
      refine h.did pm p fun s s' _ b n => ?_
      cases s with
      | wait me k' m =>
        rcases hf with hf | hf <;> rw [hf] at b <;> cases b
        rcases n with h | ⟨⟨_, _, h⟩, e⟩ | ⟨⟨_, _, h⟩, _⟩
        · exact h.elim
        · injection h with h1 h2 h3 h4
          subst h1 h2 h3
          have h4 : ((w % 2 ^ 32 : Nat) : Int) = 1 := h4
          exact .inr (.inr ⟨⟨_, _, rfl⟩, ⟨w, bx, by omega⟩, e⟩)
        · cases h
      | new =>
        rcases hf with hf | hf <;> rw [hf] at b <;> cases b
        exfalso
        rcases n with h | ⟨⟨_, _, h⟩, e⟩ | ⟨⟨_, _, h⟩, _⟩ <;> split at h <;> first | exact h | cases h
      | _ => rcases hf with hf | hf <;> rw [hf] at b <;> cases b
    | @again X bx _ =>
      intro e s r n
      refine h e s r ?_
      rcases n with h | ⟨_, h⟩ | ⟨_, ⟨_, h, _⟩, _⟩
      · exact .inl h
      · have : 16 = k := h; omega
      · cases h
    | @asks X bx p =>
      refine h.did pm p fun s s' _ b n => ?_
      cases s with
      | got me k' m a =>
        have e1 : (if a = 1 ∧ ((X.by_ : Nat) : Int) = k' then MSt.hold me k' m 0 else .wait me k' m) = s' := Option.some.inj b
        clear b
        by_cases h : a = 1 ∧ ((X.by_ : Nat) : Int) = k'
        · rw [if_pos h] at e1
          obtain ⟨rfl, h⟩ := h
          replace n : Near k (X.did ⟨.whom, 0, 0, X.by_⟩) (.hold me k' m 0) := e1 ▸ n
          rcases n with n | ⟨⟨_, _, n⟩, _⟩ | ⟨⟨_, _, n⟩, _⟩
          · have n : k' = k := n
            subst n
            exact .inr (.inl ⟨⟨_, _, rfl⟩, by omega⟩)
          · cases n
          · cases n
        · rw [if_neg h] at e1
          replace n : Near k (X.did ⟨.whom, 0, 0, X.by_⟩) (.wait me k' m) := e1 ▸ n
          exfalso
          rcases n with n | ⟨⟨_, _, n⟩, _⟩ | ⟨_, ⟨_, n, _⟩, _⟩
          · exact n
          · cases n
          · cases n
      | _ => cases b
    | @sends_not X to w r bx _ _ _ _ p =>
      by_cases r0 : r = 0
      · subst r0
        exact h.did pm p fun s s' _ b n => absurd n (sent b)
      refine h.did pm p fun s s' _ b n => ?_
      have r0 : ((r : Nat) : Int) ≠ 0 := by omega
      cases s with
      | ask me k' m =>
        change (if m < 3 ∧ ((to : Nat) : Int) = k' ∧ ((w : Nat) : Int) = 1 then some (if ((r : Nat) : Int) = 0 then MSt.wait me k' m else .ask me k' m) else none) = some s' at b
        rw [if_neg r0] at b
        split at b <;> cases b
        rcases n with h | ⟨⟨_, _, h⟩, _⟩ | ⟨⟨_, _, h⟩, _⟩
        · exact h.elim
        · cases h
        · cases h
      | free me k' m =>
        change (if ((to : Nat) : Int) = k' ∧ ((w : Nat) : Int) = 0 then some (if ((r : Nat) : Int) = 0 then MSt.ask me k' (m + 1) else .free me k' m) else none) = some s' at b
        rw [if_neg r0] at b
        split at b <;> cases b
        rcases n with h | ⟨⟨_, _, h⟩, _⟩ | ⟨⟨_, _, h⟩, _⟩
        · exact .inl h
        · cases h
        · cases h
      | _ => cases b
  case sends =>
    intro G I O V x Y w V' _ h _ _ iY bo _ s
    rw [iv] at h
    have after : ∀ {G' : Guest}, Fine mp k G' q V' := fun {G'} => by
      cases s with
      | wild l => exact left l
      | known _ _ p =>
        intro e s r n
        obtain ⟨s0, s', _, b, c⟩ := nx (pm (e ▸ p))
        cases c.symm.trans r
        exact absurd n (sent b)
    by_cases xk : x = k
    · subst xk
      have : G.box = .open_ := by
        unfold lock at iY; dsimp only at iY
        rw [if_pos rfl] at iY
        cases iY.1; exact bo
      exact ⟨G.gets q w, trivial, by unfold lock; dsimp only; rw [if_neg qk, if_pos rfl]; exact ⟨this, rfl⟩, iv ▸ after⟩
    · exact ⟨G, trivial, by unfold lock; dsimp only; rw [if_neg qk, if_neg xk], iv ▸ after⟩
  case starts =>
    intro G I O V i Z V' _ h _ _ _ s
    rw [iv] at h
    refine ⟨G, trivial, ?_, iv ▸ ?_⟩
    · refine ⟨qk, rfl, ?_⟩
      cases s <;> exact ⟨_, rfl⟩
    · cases s with
      | wild l => exact left l
      | known _ p => exact h.did pm p fun s s' _ b _ => by cases s <;> cases b
  case receives =>
    intro p G G' w Y pq _ m h bo _
    rw [iv] at h ⊢
    intro e s r n
    unfold lock at m; dsimp only at m
    by_cases pk : p = k
    · rw [if_pos pk] at m; exact m.2
    · rw [if_neg pk, if_neg qk] at m
      subst m
      refine h e s r ?_
      rcases n with n | ⟨_, n⟩ | ⟨_, _, n⟩
      · exact .inl n
      · exact absurd n pk
      · exact absurd n pk
  case begins =>
    intro p G G' Z _ _ m _
    rw [iv]
    obtain ⟨_, _, z, rfl⟩ := m
    cases z with
    | none => exact trivial
    | some j =>
      intro _ s r n
      cases r
      rcases n with n | ⟨⟨_, _, n⟩, _⟩ | ⟨⟨_, _, n⟩, _⟩
      · exact n.elim
      · cases n
      · cases n
  case rests =>
    intro p G G' o pq p16 h i
    rw [iv] at i ⊢
    have key : Locked G q → Locked G' q := by
      unfold lock at h; dsimp only at h
      by_cases pk : p = k
      · simp only [if_pos pk] at h
        rcases h with h | ⟨x, w, xk, h⟩ | ⟨_, _, _, h⟩
        · exact h q q16
        · exact h.1 q q16
        · exact absurd pk h.1
      · simp only [if_neg pk] at h
        rcases h with h | ⟨x, w, xk, h⟩ | ⟨_, _, _, h⟩
        · rw [h]; exact id
        · split at h
          · rw [h.2]; exact fun l => l.gets h.1 pq
          · rw [h]; exact id
        · rw [h.2.1]; exact id
    cases o with
    | none => exact trivial
    | some V => cases V with
      | wild => exact trivial
      | known X => exact fun e s r n => key (i e s r n)
end

/-! ## Part 4. What follows -/
/-- **The process `k` is the lock server, and it knows who of the clients has its lock**: `gp`, `mp` are the pages of the image with the two programs -/
def Orderly (gp mp : Nat) (C : Town) (k : Nat) : Prop := ∃ G, C k = some (.known G) ∧ G.k = gp ∧ ∀ q, q < 16 → q ≠ k → Fine mp k G q (C q)
section
variable {gp mp k : Nat} {kn : Nat → Bool} {Poss : Nat → List Call → Prop} {C C' : Town} {I O : List Nat}
theorem Town.lt {c : Nat} {V : Who} (F : C.Few 16) (h : C c = some V) : c < 16 := by
  refine Decidable.byContradiction fun n => ?_
  rw [F c (by omega)] at h; cases h
/-- **At most one client has the lock** -/
theorem Orderly.one (ne : gp ≠ mp) (F : C.Few 16) (h : Orderly gp mp C k) {c d : Nat} (a : Has mp C c k) (b : Has mp C d k) : c = d := by
  obtain ⟨G, hk, gk, f⟩ := h
  have key : ∀ {c}, Has mp C c k → Locked G c := fun {c} ⟨X, s, e, m, r, o⟩ => by
    have ck : c ≠ k := fun h => by
      rw [h, hk] at e; cases e; exact ne (gk.symm.trans m)
    have := f c (Town.lt F e) ck
    rw [e] at this
    exact this m s r (.inl o)
  exact (key a).same (key b)
/-- **... and it stays like that, whatever anybody does**, known or not, and however many steps are made -/
theorem Orderly.steps (ne : gp ≠ mp) (pg : ∀ {A}, Poss gp A → guardP.Ok (evs A)) (pm : ∀ {A}, Poss mp A → memberP.Ok (evs A)) (F : C.Few 16) (h : Orderly gp mp C k) (S : MSteps kn Poss C I O C') : Orderly gp mp C' k := by
  obtain ⟨G, hk, gk, f⟩ := h
  have k16 := Town.lt F hk
  have iv : ∀ {q G o}, q ≠ k → (lock gp mp k).inv q G o = Fine mp k G q o := fun h => if_neg h
  have ik : ∀ {G o}, (lock gp mp k).inv k G o = (o = some (.known G) ∧ G.k = gp) := if_pos rfl
  obtain ⟨G', _, i, _⟩ := Treaty.holds (P := lock gp mp k) (kn := kn) (Poss := Poss) (n := 16) (Nat.le_refl _) (fun q lt => by
      by_cases e : q = k
      · subst e; exact guard_keeps ne pg
      · exact other_keeps k16 lt e pm) (γ0 := G) (I0 := []) (O0 := []) trivial F (fun q lt => by
      by_cases e : q = k
      · subst e; rw [ik]; exact ⟨hk, gk⟩
      · rw [iv e]; exact f q lt e) S
  have a := i k k16
  rw [ik] at a
  exact ⟨G', a.1, a.2, fun q lt e => by have := i q lt; rwa [iv e] at this⟩
/-- a process that has just begun doesn't have the lock -/
theorem fine_new {G : Guest} {q j : Nat} {w : Bool} : Fine mp k G q (some (.known (fresh j w))) := fun _ s r n => by
  cases r
  rcases n with n | ⟨⟨_, _, n⟩, _⟩ | ⟨⟨_, _, n⟩, _⟩
  · exact n.elim
  · cases n
  · cases n
/-- **From the first moment of the lock server on**, whatever has happened before: all others may be taken for strangers then -/
theorem orderly_first (N : Net) {w : Bool} : Orderly gp mp ((strangers N).set k (some (.known (fresh gp w)))) k :=
  ⟨_, set_same, rfl, fun q _ ne => by
    rw [set_ne ne]; unfold strangers
    cases N q <;> exact trivial⟩
/-- **... and a client that begins can be taken for one**, whoever has started it -/
theorem Orderly.named (h : Orderly gp mp C k) {c j : Nat} {w : Bool} (ne : c ≠ k) : Orderly gp mp (C.set c (some (.known (fresh j w)))) k := by
  obtain ⟨G, hk, gk, f⟩ := h
  refine ⟨G, (set_ne (Ne.symm ne)).trans hk, gk, fun q lt qk => ?_⟩
  by_cases e : q = c
  · subst e; rw [set_same]; exact fine_new
  · rw [set_ne e]; exact f q lt qk
end
/-- what the two programs can do, in the pages 1 and 2 -/
def both : Nat → List Call → Prop := fun k A => k = 1 ∧ guardP.Ok (evs A) ∨ k = 2 ∧ memberP.Ok (evs A)
/-- a lock server with the number 1, a client with the number 2, and a stranger with the number 3; nothing has happened yet -/
def three : Town := fun x => if x = 1 then some (.known (fresh 1 false)) else if x = 2 then some (.known (fresh 2 false)) else if x = 3 then some .wild else none
/-- **The lock is given to somebody**: there are steps in which the stranger tells the client where the lock server is, the client asks, and gets the lock.  So `Orderly.one` isn't true only because nobody ever has it -/
theorem lock_can (kn : Nat → Bool) : ∃ C, MSteps kn both three [] [] C ∧ Has 2 C 2 1 := by
  have s0 : MSteps kn both three [] [] three := .nil
  have s1 := s0.snoc (.own (q := 2) (V := .known (fresh 2 false)) rfl (.opens (f := .take) rfl (.inr rfl) fun w _ => .inr ⟨rfl, _, rfl⟩))
  have s2 := s1.snoc (.mail (q := 3) (x := 2) (w := 17) (V := .wild) rfl (by decide) rfl rfl (.wild (.inr rfl) (by decide)))
  have s3 := s2.snoc (.own (q := 2) rfl (.hears (w := 17) rfl (.inr rfl) (by decide) (by decide) (.inr ⟨rfl, _, rfl⟩)))
  have s4 := s3.snoc (.own (q := 1) (V := .known (fresh 1 false)) rfl (.opens (f := .take) rfl (.inr rfl) fun w _ => .inl ⟨rfl, _, rfl⟩))
  have s5 := s4.snoc (.mail (q := 2) (x := 1) (w := 1) rfl (by decide) rfl rfl (.known rfl (by decide) (.inr ⟨rfl, _, rfl⟩)))
  have s6 := s5.snoc (.own (q := 2) rfl (.opens (f := .take) rfl (.inr rfl) fun w _ => .inr ⟨rfl, _, rfl⟩))
  have s7 := s6.snoc (.own (q := 1) rfl (.hears (w := 1) rfl (.inr rfl) (by decide) (by decide) (.inl ⟨rfl, _, rfl⟩)))
  have s8 := s7.snoc (.own (q := 1) rfl (.asks rfl (.inl ⟨rfl, _, rfl⟩)))
  have s9 := s8.snoc (.mail (q := 1) (x := 2) (w := 1) rfl (by decide) rfl rfl (.known rfl (by decide) (.inl ⟨rfl, _, rfl⟩)))
  have s10 := s9.snoc (.own (q := 2) rfl (.hears (w := 1) rfl (.inr rfl) (by decide) (by decide) (.inr ⟨rfl, _, rfl⟩)))
  have s11 := s10.snoc (.own (q := 2) rfl (.asks rfl (.inr ⟨rfl, _, rfl⟩)))
  exact ⟨_, s11, _, _, rfl, rfl, rfl, rfl⟩
/-! ### The lock server that believes what a message says -/
/-- the lock server and the client of `Locks.lean`, in the pages 1 and 2 -/
def believing : Nat → List Call → Prop := fun k A => k = 1 ∧ MIR.Locks.keeperP.Ok (evs A) ∨ k = 2 ∧ MIR.Locks.writerP.Ok (evs A)
/-- that lock server with the number 1, two clients with the numbers 2 and 3, and a stranger with the number 4 -/
def four : Town := fun x => if x = 1 then some (.known (fresh 1 false)) else if x = 2 then some (.known (fresh 2 false)) else if x = 3 then some (.known (fresh 2 false)) else if x = 4 then some .wild else none
/-- **One message of a stranger breaks the lock of `Locks.lean`**: it says 16, which there gives the lock back, whoever sends it, and then both clients write at the same time.  So `lines_whole` in `Mutex.lean` needs that all programs are known -/
theorem believing_breaks (kn : Nat → Bool) : ∃ C X Y, MSteps kn believing four [] [] C ∧ C 2 = some (.known X) ∧ C 3 = some (.known Y) ∧ MIR.Locks.writerP.run (evs X.A) = some (.hold 2 1 0 0) ∧ MIR.Locks.writerP.run (evs Y.A) = some (.hold 3 1 0 0) := by
  have s0 : MSteps kn believing four [] [] four := .nil
  -- both learn who they are
  have s1 := s0.snoc (.own (q := 2) (V := .known (fresh 2 false)) rfl (.opens (f := .recv) rfl (.inl rfl) fun w _ => .inr ⟨rfl, _, rfl⟩))
  have s2 := s1.snoc (.mail (q := 4) (x := 2) (w := 18) (V := .wild) rfl (by decide) rfl rfl (.wild (.inr rfl) (by decide)))
  have s3 := s2.snoc (.own (q := 2) rfl (.hears (w := 18) rfl (.inl rfl) (by decide) (by decide) (.inr ⟨rfl, _, rfl⟩)))
  have s4 := s3.snoc (.own (q := 3) (V := .known (fresh 2 false)) rfl (.opens (f := .recv) rfl (.inl rfl) fun w _ => .inr ⟨rfl, _, rfl⟩))
  have s5 := s4.snoc (.mail (q := 4) (x := 3) (w := 19) (V := .wild) rfl (by decide) rfl rfl (.wild (.inr rfl) (by decide)))
  have s6 := s5.snoc (.own (q := 3) rfl (.hears (w := 19) rfl (.inl rfl) (by decide) (by decide) (.inr ⟨rfl, _, rfl⟩)))
  -- the first one gets the lock
  have a1 := s6.snoc (.own (q := 1) (V := .known (fresh 1 false)) rfl (.opens (f := .recv) rfl (.inl rfl) fun w _ => .inl ⟨rfl, _, rfl⟩))
  have a2 := a1.snoc (.mail (q := 2) (x := 1) (w := 2) rfl (by decide) rfl rfl (.known rfl (by decide) (.inr ⟨rfl, _, rfl⟩)))
  have a3 := a2.snoc (.own (q := 2) rfl (.opens (f := .recv) rfl (.inl rfl) fun w _ => .inr ⟨rfl, _, rfl⟩))
  have a4 := a3.snoc (.own (q := 1) rfl (.hears (w := 2) rfl (.inl rfl) (by decide) (by decide) (.inl ⟨rfl, _, rfl⟩)))
  have a5 := a4.snoc (.mail (q := 1) (x := 2) (w := 1) rfl (by decide) rfl rfl (.known rfl (by decide) (.inl ⟨rfl, _, rfl⟩)))
  have a6 := a5.snoc (.own (q := 2) rfl (.hears (w := 1) rfl (.inl rfl) (by decide) (by decide) (.inr ⟨rfl, _, rfl⟩)))
  -- the second one waits
  have b1 := a6.snoc (.own (q := 1) rfl (.opens (f := .recv) rfl (.inl rfl) fun w _ => .inl ⟨rfl, _, rfl⟩))
  have b2 := b1.snoc (.mail (q := 3) (x := 1) (w := 3) rfl (by decide) rfl rfl (.known rfl (by decide) (.inr ⟨rfl, _, rfl⟩)))
  have b3 := b2.snoc (.own (q := 3) rfl (.opens (f := .recv) rfl (.inl rfl) fun w _ => .inr ⟨rfl, _, rfl⟩))
  have b4 := b3.snoc (.own (q := 1) rfl (.hears (w := 3) rfl (.inl rfl) (by decide) (by decide) (.inl ⟨rfl, _, rfl⟩)))
  -- until the stranger says 16
  have c1 := b4.snoc (.own (q := 1) rfl (.opens (f := .recv) rfl (.inl rfl) fun w _ => .inl ⟨rfl, _, rfl⟩))
  have c2 := c1.snoc (.mail (q := 4) (x := 1) (w := 16) (V := .wild) rfl (by decide) rfl rfl (.wild (.inr rfl) (by decide)))
  have c3 := c2.snoc (.own (q := 1) rfl (.hears (w := 16) rfl (.inl rfl) (by decide) (by decide) (.inl ⟨rfl, _, rfl⟩)))
  have c4 := c3.snoc (.mail (q := 1) (x := 3) (w := 1) rfl (by decide) rfl rfl (.known rfl (by decide) (.inl ⟨rfl, _, rfl⟩)))
  have c5 := c4.snoc (.own (q := 3) rfl (.hears (w := 1) rfl (.inl rfl) (by decide) (by decide) (.inr ⟨rfl, _, rfl⟩)))
  exact ⟨_, _, _, c5, rfl, rfl, rfl, rfl⟩
end Many.Mixed.Guard
#print axioms Many.Mixed.Guard.Orderly.one
#print axioms Many.Mixed.Guard.Orderly.steps
#print axioms Many.Mixed.Guard.lock_can
#print axioms Many.Mixed.Guard.believing_breaks
