-- SPDX-License-Identifier: Apache-2.0
/-
  **What a program puts into the store it finds there again, whoever else is there**: the store of `Store.lean` and its clients among any number of programs about which nothing is known, on the machine of calls of `Mixed.lean`.

  Of the store only its protocol is used.  A client may be any known program, as long as it waits for each answer that it uses, and looks at who has sent it (`Client`); `scribe` is one.  Of the others nothing is used at all: they may send any message to anybody at any time, be clients themselves, end, and be replaced by others with the same number.
  Main theorems, from the first moment of the store `k` on (`tidy_first`), with every client that begins later, whoever starts it (`Tidy.named`), and after any number of steps of anybody (`Tidy.steps`):
    * `Tidy.right`: whenever a client has asked for one of its own words, and has got an answer from `k`, the answer is what it has put there last (`Right`);
    * `Tidy.kept`: what a client has put into its words is in the memory of the store, or in the message that the store is about to look at, and there is nothing else in the words in which it has put something;
    * `Tidy.writes`: what `scribe` writes is the beginning of its text, though it gets every letter from the store, and its protocol doesn't say that it gets the right ones.

  The proof is one with the rule of `Treaty.lean`, as for the lock in `GuardAmong.lean`: a part for the store (`store_keeps`), a part for everybody else (`other_keeps`), and no part that looks at two programs.  The ghost state is the store as it is now.
  Two things make it true.  A message of somebody else can't change the words of a client, since the kernel says who has sent it.  And the answer that a client waits for is the only message of the store that is on its way to it: the store takes a question only when it has nothing to say any more.

    Part 1  clients, and what they know from their calls      Part 4  the two proofs
    Part 2  what will be in the store                         Part 5  what follows
    Part 3  what the programs agree on (`keeps`)              Part 6  `scribe`, and that it can write its whole text (`store_can`)
-/
import Treaty
import Store
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option autoImplicit false
set_option linter.deprecated false
namespace Many.Mixed.Store
open MIR.Locks (Proto)
open MIR.Store
open Many.Library (Call Fn Box none_ evs evOf)
open Many.Mixed

/-! ## Part 1. Clients, and what they know from their calls -/
/-- what a client is doing: nothing that matters here; it has sent the question `w` to the process `k`, and waits for the answer; or the message `a` has come, and it has to ask who has sent it -/
inductive Mode | free | waits (k w : Nat) | got (k w a : Nat)
/-- **A program that uses a store as it should**: after a question it waits for a message, asks who has sent it, and takes it for the answer if that is the process that it has asked; else it waits again.  Before that it does nothing else.  `mode`: what it is doing, seen from its protocol -/
structure Client {σ : Type} (P : Proto σ) (mode : σ → Mode) : Prop where
  start : mode P.start = .free
  free : ∀ {s s' c}, mode s = .free → P.next s (evOf c) = some s' → mode s' = .free ∨ ∃ k w, c = ⟨.send, k, w, 0⟩ ∧ mode s' = .waits k w
  waits : ∀ {s s' c k w}, mode s = .waits k w → P.next s (evOf c) = some s' → c.fn = .take ∧ mode s' = .got k w c.r
  got : ∀ {s s' c k w a}, mode s = .got k w a → P.next s (evOf c) = some s' → c.fn = .whom ∧ mode s' = if c.r = k then .free else .waits k w
/-- `w` is a question for a word of the one who asks, and for which one -/
def own (w : Nat) : Prop := w / 16777216 = 1
def slot (w : Nat) : Nat := w / 65536 % 16
/-- one more call: a message for `k` that has arrived, and that changes a word -/
def note (k : Nat) (N : Nat → Option Nat) (c : Call) : Nat → Option Nat :=
  if c.fn = .send ∧ c.a = k ∧ c.r = 0 ∧ c.b / 16777216 = 0 then fun i => if i = slot c.b then some (c.b % 65536) else N i else N
/-- **What a program has put into its words in the store `k`**, last, by its calls `A`; nothing, if it has never changed this word -/
def notes (k : Nat) (A : List Call) : Nat → Option Nat := A.foldl (note k) fun _ => none
theorem notes_snoc {k : Nat} {A : List Call} {c : Call} : notes k (A ++ [c]) = note k (notes k A) c := by unfold notes; rw [List.foldl_append]; rfl
/-- **Every answer was right**: whenever the program, after the calls `B`, had asked `k` for a word of its own, had got the message `a`, and was told that `k` has sent it, then `a` is what it had put there last, if it had put something there -/
def Right {σ : Type} (P : Proto σ) (mode : σ → Mode) (k : Nat) (A : List Call) : Prop :=
  ∀ B c s w a v, B ++ [c] <+: A → P.run (evs B) = some s → mode s = .got k w a → c.fn = .whom → c.r = k → own w → notes k B (slot w) = some v → a = v
section
variable {σ : Type} {P : Proto σ} {mode : σ → Mode} {k : Nat} {A : List Call}
theorem Right.nil : Right P mode k [] := fun B c s w a v h => by
  have := h.length_le
  rw [List.length_append] at this
  exact absurd this (Nat.not_succ_le_zero _)
theorem Right.snoc (h : Right P mode k A) {c : Call} (g : ∀ s w a v, P.run (evs A) = some s → mode s = .got k w a → c.fn = .whom → c.r = k → own w → notes k A (slot w) = some v → a = v) : Right P mode k (A ++ [c]) := fun B d s w a v b => by
  rcases List.prefix_concat_iff.1 b with e | b
  · obtain ⟨e1, e2⟩ := List.append_inj' e rfl
    cases e1
    cases List.singleton_inj.1 e2
    exact g s w a v
  · exact h B d s w a v b
theorem Right.cut {B : List Call} (h : Right P mode k A) (b : B <+: A) : Right P mode k B := fun B' c s w a v b' => h B' c s w a v (b'.trans b)
/-- the next call is one that the protocol allows -/
theorem nx {c : Call} (o : P.Ok (evs (A ++ [c]))) : ∃ s s', P.run (evs A) = some s ∧ P.next s (evOf c) = some s' ∧ P.run (evs (A ++ [c])) = some s' := by
  have e : evs (A ++ [c]) = evs A ++ [evOf c] := List.map_append
  obtain ⟨s', o⟩ := o
  obtain ⟨s, a, b⟩ := Proto.less (e ▸ o)
  exact ⟨s, s', a, b, o⟩
end

/-! ## Part 2. What will be in the store -/
/-- the store is in this state of its protocol -/
def St (G : Guest) (t : SSt) : Prop := storeP.run (evs G.A) = some t
theorem St.one {G : Guest} {t t' : SSt} (a : St G t) (b : St G t') : t = t' := Option.some.inj (a.symm.trans b)
/-- the words `M` after the message `m` of the process `p` -/
def gives (p m : Nat) (M : Nat → Nat) : Nat → Nat := if p < 16 ∧ m / 16777216 = 0 then MIR.Calls.upd M (cell p m) (m % 65536) else M
/-- **What is in the store when it has looked at the message that it has now**, if there is one -/
def soon (G : Guest) : SSt → Nat → Nat
  | .idle M => match G.box with | .full w => gives G.by_ (w % 2 ^ 32) M | _ => M
  | .got M m => gives G.by_ m M
  | .tell M _ _ _ => M
/-- what the process `q` may still hear from the store is the answer `v`, or the answer to the question for its word `j` -/
def Owes (G : Guest) (q j v : Nat) : SSt → Prop
  | .idle _ => ∀ w, G.box = .full w → G.by_ = q → own (w % 2 ^ 32) ∧ slot (w % 2 ^ 32) = j
  | .got _ m => G.by_ = q → own m ∧ slot m = j
  | .tell _ c a _ => c = q → a = v
/-- **The store becomes `G'`, and the process `q` doesn't notice**: its words stay, and so does what it may still hear -/
def Same (q : Nat) (G G' : Guest) : Prop :=
  ∀ t', St G' t' → ∃ t, St G t ∧ (∀ i, i < 16 → soon G' t' (16 * q + i) = soon G t (16 * q + i)) ∧ ∀ j v, j < 16 → soon G t (16 * q + j) = v → Owes G q j v t → Owes G' q j v t'
theorem Same.refl {q : Nat} {G : Guest} : Same q G G := fun t h => ⟨t, h, fun _ _ => rfl, fun _ _ _ _ h => h⟩
theorem gives_own {p m i : Nat} {M : Nat → Nat} (l : p < 16) (i16 : i < 16) : gives p m M (16 * p + i) = if m / 16777216 = 0 ∧ i = slot m then m % 65536 else M (16 * p + i) := by
  unfold gives slot
  by_cases h : m / 16777216 = 0
  · rw [if_pos ⟨l, h⟩]
    have c : cell p m = 16 * p + m / 65536 % 16 := by unfold cell; rw [if_pos (by omega)]
    rw [c]
    by_cases e : i = m / 65536 % 16
    · rw [if_pos ⟨h, e⟩, ← e]; exact MIR.Calls.upd_same _ _ _
    · rw [if_neg fun h => e h.2]; exact MIR.Calls.upd_ne _ _ (by omega)
  · rw [if_neg fun x => h x.2, if_neg fun x => h x.1]
/-- **A message of somebody else doesn't change a word of `q`** -/
theorem gives_ne {p q m i : Nat} {M : Nat → Nat} (ne : p ≠ q) (i16 : i < 16) : gives p m M (16 * q + i) = M (16 * q + i) := by
  unfold gives
  split
  · rename_i h
    have c : cell p m = 16 * p + m / 65536 % 16 := by unfold cell; rw [if_pos (by omega)]
    rw [c]; exact MIR.Calls.upd_ne _ _ (by omega)
  · rfl

/-! ## Part 3. What the programs agree on -/
section
variable {σ : Nat → Type} (P : ∀ j, Proto (σ j)) (mode : ∀ j, σ j → Mode) (cl : Nat → Prop)
/-- **What is true of a client `X` with the number `q`**, in the state `s` of its protocol, if `G` is the store `k` -/
structure Trusts (k : Nat) (G : Guest) (q : Nat) (X : Guest) (s : σ X.k) : Prop where
  /-- all answers so far were right -/
  right : Right (P X.k) (mode X.k) k X.A
  quiet : ∀ {w a}, mode X.k s = .got k w a → X.box = .shut
  /-- what it has put into its words is there, or will be when the store has looked at its message -/
  kept : ∀ {t i v}, St G t → i < 16 → notes k X.A i = some v → soon G t (16 * q + i) = v
  /-- what it will hear is the answer that it waits for -/
  owed : ∀ {t w v}, St G t → (mode X.k s = .waits k w ∨ ∃ a, mode X.k s = .got k w a) → own w → notes k X.A (slot w) = some v → Owes G q (slot w) v t
  /-- what has come from `k` is right -/
  came : ∀ {w v u}, mode X.k s = .waits k w → own w → notes k X.A (slot w) = some v → X.box = .full u → X.by_ = k → u % 2 ^ 32 = v
  read : ∀ {w v a}, mode X.k s = .got k w a → own w → notes k X.A (slot w) = some v → X.by_ = k → a = v
/-- what is true of every process but the store, for itself; of strangers, and of known programs that aren't clients, nothing -/
def Fine (k : Nat) (G : Guest) (q : Nat) : Option Who → Prop
  | some (.known X) => cl X.k → ∃ s, (P X.k).run (evs X.A) = some s ∧ Trusts P mode k G q X s
  | _ => True
/-- the store listens only when it has nothing to say -/
def Ready (G : Guest) : Prop := G.box ≠ .shut → ∃ M, St G (.idle M)
/-- **The treaty about the store `k`**, whose program is in the page `gp`.  The ghost state is the store.  Nobody notices its steps, and what it says to `x` is what `x` waits for.  The others change it only by sending messages to it, as themselves -/
def keeps (gp k : Nat) : Treaty Guest where
  inv q G o := if q = k then o = some (.known G) ∧ G.k = gp ∧ Ready G else Fine P mode cl k G q o
  wire _ _ _ := True
  may p G G' := if p = k then ∀ q, q ≠ k → Same q G G' else G' = G
  mail p x G G' w := if p = k then (∀ q, q ≠ k → Same q G G') ∧ ∃ t, St G t ∧ ∀ j v, Owes G x j v t → w % 2 ^ 32 = v else if x = k then G' = G.gets p w ∧ G.box = .open_ ∧ ∃ M, St G (.idle M) else G' = G
  birth p _ G G' Z := p ≠ k ∧ G' = G ∧ ∃ z, Z = newcomer z
end

/-! ## Part 4. The two proofs -/
section
variable {σ : Nat → Type} {P : ∀ j, Proto (σ j)} {mode : ∀ j, σ j → Mode} {cl : Nat → Prop}
variable {gp k : Nat} {kn : Nat → Bool} {Poss : Nat → List Call → Prop}
theorem slot_lt (w : Nat) : slot w < 16 := Nat.mod_lt _ (by decide)
theorem nones : none_ % 2 ^ 32 / 16777216 ≠ 0 := by decide
/-- **The store**, by its protocol -/
theorem store_keeps (pg : ∀ {A}, Poss gp A → storeP.Ok (evs A)) : (keeps P mode cl gp k).Keeps kn Poss 16 k := by
  have me : ∀ {G : Guest} {o}, (keeps P mode cl gp k).inv k G o → o = some (.known G) ∧ G.k = gp ∧ Ready G := fun h => by unfold keeps at h; dsimp only at h; rwa [if_pos rfl] at h
  have mk : ∀ {G : Guest}, G.k = gp → Ready G → (keeps P mode cl gp k).inv k G (some (.known G)) := fun h r => by unfold keeps; dsimp only; rw [if_pos rfl]; exact ⟨rfl, h, r⟩
  have shut : ∀ {G : Guest} {c}, Ready (G.did c) := fun h => absurd rfl h
  constructor
  case own =>
    intro G I O C V i o V' _ h _ _ s
    obtain ⟨e, gk, rd⟩ := me h
    cases e
    have go : ∀ {G' : Guest}, G'.k = gp → Ready G' → (∀ q, q ≠ k → Same q G G') → ∃ γ', (keeps P mode cl gp k).wire γ' (I ++ i) (O ++ o) ∧ (keeps P mode cl gp k).may k G γ' ∧ (keeps P mode cl gp k).inv k γ' (some (.known G')) := fun {G'} a r b => ⟨G', trivial, by unfold keeps; dsimp only; rw [if_pos rfl]; exact b, mk a r⟩
    have ok : ∀ {c : Call}, Poss G.k (G.A ++ [c]) → _ := fun p => nx (pg (gk ▸ p))
    cases s with
    | stay => exact go gk rd fun _ _ => .refl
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
    | looks => exact go gk rd fun _ _ => .refl
    | @opens _ f bx hf p =>
      obtain ⟨s, s', a, b, _⟩ := ok (p 0 (by decide))
      rcases hf with rfl | rfl
      · cases s <;> cases b
      cases s with
      | got => cases b
      | tell => cases b
      | idle M =>
        refine go gk (fun _ => ⟨M, a⟩) fun q _ t' h => ?_
        cases St.one h a
        exact ⟨_, a, fun i _ => by unfold soon; rw [bx]; rfl, fun _ _ _ _ _ => nofun⟩
    | @hears _ w bx hf _ nn p =>
      obtain ⟨s, s', a, b, r⟩ := ok p
      refine go (G' := G.did _) gk shut fun q _ t' h => ?_
      cases St.one h r
      cases s with
      | got => exfalso; rcases hf with hf | hf <;> rw [hf] at b <;> cases b
      | tell => exfalso; rcases hf with hf | hf <;> rw [hf] at b <;> cases b
      | idle M =>
        have bf : s' = .got M (w % 2 ^ 32) := by rcases hf with hf | hf <;> rw [hf] at b <;> cases b; rfl
        subst bf
        exact ⟨_, a, fun i _ => by unfold soon; rw [bx]; rfl, fun _ _ _ _ o => o w bx⟩
    | again bx _ =>
      obtain ⟨M, a⟩ := rd (by rw [bx]; nofun)
      refine go gk (fun _ => ⟨M, a⟩) fun q _ t' h => ?_
      cases St.one h a
      exact ⟨_, a, fun i _ => by unfold soon; rw [bx]; show M _ = gives _ _ M _; unfold gives; rw [if_neg fun h => nones h.2], fun _ _ _ _ _ => nofun⟩
    | asks bx p =>
      obtain ⟨s, s', a, b, r⟩ := ok p
      cases s with
      | idle => cases b
      | tell => cases b
      | got M m =>
        have b : act M G.by_ m = s' := Option.some.inj b
        refine go (G' := G.did _) gk shut fun q _ t' h => ?_
        cases St.one h r
        subst b
        refine ⟨_, a, fun i _ => ?_, fun j v j16 e o => ?_⟩
        · show soon _ (act M G.by_ m) _ = gives G.by_ m M _
          unfold act gives
          by_cases l : G.by_ < 16
          · by_cases m0 : m / 16777216 = 0
            · rw [if_pos l, if_pos m0, if_pos ⟨l, m0⟩]; rfl
            · rw [if_pos l, if_neg m0, if_neg fun h => m0 h.2]; rfl
          · rw [if_neg l, if_neg fun h => l h.1]; rfl
        · unfold act
          split
          · split
            · exact nofun
            · rename_i l m0
              intro c
              obtain ⟨o1, o2⟩ := o c
              have e : gives G.by_ m M (16 * q + j) = v := e
              unfold gives at e
              rw [if_neg fun h => m0 h.2] at e
              unfold own at o1; unfold slot at o2
              unfold cell
              rw [if_pos (by omega), o2, c]; exact e
          · exact nofun
    | sends_not _ _ _ _ _ p =>
      obtain ⟨s, s', a, b, r⟩ := ok p
      cases s with
      | idle => cases b
      | got => cases b
      | tell M c x t =>
        refine go (G' := G.did _) gk shut fun q _ t' h => ?_
        cases St.one h r
        change (if ((_ : Nat) : Int) = (c : Nat) ∧ ((_ : Nat) : Int) = (x : Nat) then some (if ((_ : Nat) : Int) = 0 then SSt.idle M else still M c x (t - 1)) else none) = some s' at b
        split at b <;> cases b
        refine ⟨_, a, fun i _ => ?_, fun j v _ _ o => ?_⟩
        · split
          · rfl
          · unfold still; split <;> rfl
        · split
          · exact nofun
          · unfold still; split
            · exact nofun
            · exact o
  case sends =>
    intro G I O V x Y w V' _ h xk x16 _ _ _ s
    obtain ⟨e, gk, rd⟩ := me h
    cases e
    cases s with
    | @known _ _ _ bx lt p =>
      obtain ⟨s, s', a, b, r⟩ := nx (pg (gk ▸ p))
      cases s with
      | idle => cases b
      | got => cases b
      | tell M c y t =>
        change (if ((x : Nat) : Int) = (c : Nat) ∧ ((w : Nat) : Int) = (y : Nat) then some (if (0 : Int) = 0 then SSt.idle M else still M c y (t - 1)) else none) = some s' at b
        split at b
        · rename_i e
          obtain rfl : x = c := by omega
          obtain rfl : w = y := by omega
          have b := Option.some.inj b
          rw [if_pos rfl] at b
          subst b
          refine ⟨G.did ⟨.send, x, w, 0⟩, trivial, ?_, mk gk shut⟩
          unfold keeps; dsimp only; rw [if_pos rfl]
          refine ⟨fun q _ t' h => ?_, _, a, fun j v o => ?_⟩
          · cases St.one h r
            exact ⟨_, a, fun _ _ => rfl, fun _ _ _ _ _ => nofun⟩
          · rw [Nat.mod_eq_of_lt lt]; exact o rfl
        · cases b
  case starts =>
    intro G I O V i Z V' _ h _ _ _ s
    obtain ⟨e, gk, _⟩ := me h
    cases e
    cases s with
    | known _ p => obtain ⟨s, s', a, b, c⟩ := nx (pg (gk ▸ p)); cases s <;> cases b
  case receives =>
    intro p G G' w Y pk _ m h _ _
    obtain ⟨e, gk, _⟩ := me h
    cases e
    unfold keeps at m; dsimp only at m
    rw [if_neg pk, if_pos rfl] at m
    obtain ⟨rfl, _, M, a⟩ := m
    exact mk gk fun _ => ⟨M, a⟩
  case begins =>
    intro p G G' Z _ _ _ h
    cases (me h).1
  case rests =>
    intro p G G' o pk _ h i
    have : G' = G := by
      unfold keeps at h; dsimp only at h
      simp only [if_neg pk] at h
      rcases h with h | ⟨x, w, xk, h⟩ | ⟨_, _, _, h⟩
      · exact h
      · rwa [if_neg xk] at h
      · exact h.2.1
    rw [this]; exact i
/-- **A client makes a call** that isn't a message which arrives at the store.  If it reads a message, that is the one in its window; if it asks who has sent it, it is told so -/
theorem Trusts.did {G X : Guest} {q : Nat} {s s' : σ X.k} (T : Client (P X.k) (mode X.k)) (h : Trusts P mode k G q X s) {c : Call} (a : (P X.k).run (evs X.A) = some s) (b : (P X.k).next s (evOf c) = some s')
    (nk : ¬ (c.fn = .send ∧ c.a = k ∧ c.r = 0)) (rd : c.fn = .take → ∃ u, X.box = .full u ∧ c.r = u % 2 ^ 32) (wh : c.fn = .whom → c.r = X.by_) : Trusts P mode k G q (X.did c) s' := by
  have N : notes k (X.did c).A = notes k X.A := by
    show notes k (X.A ++ [c]) = _
    rw [notes_snoc]; unfold note; rw [if_neg fun h => nk ⟨h.1, h.2.1, h.2.2.1⟩]
  have R : Right (P X.k) (mode X.k) k (X.A ++ [c]) := h.right.snoc fun s1 w x v a' m cf cr o n => by
    cases Option.some.inj (a.symm.trans a')
    exact h.read m o n ((wh cf).symm.trans cr)
  have K : ∀ {t i v}, St G t → i < 16 → notes k (X.did c).A i = some v → soon G t (16 * q + i) = v := fun a b e => h.kept a b (N ▸ e)
  have M : ∀ {w v t}, St G t → (mode X.k s = .waits k w ∨ ∃ a, mode X.k s = .got k w a) → own w → notes k (X.did c).A (slot w) = some v → Owes G q (slot w) v t := fun a b o e => h.owed a b o (N ▸ e)
  cases m : mode X.k s with
  | free =>
    have no : ∀ {w}, mode X.k s' ≠ .waits k w ∧ ∀ a, mode X.k s' ≠ .got k w a := fun {w} => by
      rcases T.free m b with e | ⟨k', w', e, e'⟩
      · rw [e]; exact ⟨nofun, nofun⟩
      · rw [e']; refine ⟨fun h => ?_, nofun⟩
        cases h; rw [e] at nk; exact nk ⟨rfl, rfl, rfl⟩
    exact ⟨R, fun _ => rfl, K, fun _ b => (b.elim (fun e => absurd e no.1) fun ⟨_, e⟩ => absurd e (no.2 _)), fun e => absurd e no.1, fun e => absurd e (no.2 _)⟩
  | waits k' w' =>
    obtain ⟨f, e⟩ := T.waits m b
    refine ⟨R, fun _ => rfl, K, fun {t w v} x y o n => ?_, fun e' => ?_, fun {w v a} e' o n by' => ?_⟩
    · refine M x (.inl ?_) o n
      rcases y with y | ⟨_, y⟩ <;> cases e.symm.trans y; exact m
    · cases e.symm.trans e'
    · cases e.symm.trans e'
      obtain ⟨u, bx, r⟩ := rd f
      rw [r]; exact h.came m o (N ▸ n) bx by'
  | got k' w' a' =>
    obtain ⟨f, e⟩ := T.got m b
    have y' : ∀ {w}, (mode X.k s' = .waits k w ∨ ∃ a, mode X.k s' = .got k w a) → mode X.k s = .got k w a' := fun {w} y => by
      rw [e] at y
      split at y
      · rcases y with y | ⟨_, y⟩ <;> cases y
      · rcases y with y | ⟨_, y⟩ <;> cases y; exact m
    refine ⟨R, fun _ => rfl, K, fun {t w v} x y o n => M x (.inr ⟨_, y' y⟩) o n, fun _ _ _ => nofun, fun {w v a} e' => ?_⟩
    have e' : mode X.k s' = _ := e'
    rw [e] at e'
    split at e' <;> cases e'
/-- **A message of a client arrives at the store** -/
theorem Trusts.told {G X : Guest} {q w : Nat} {s s' : σ X.k} (T : Client (P X.k) (mode X.k)) (h : Trusts P mode k G q X s) (q16 : q < 16) (a : (P X.k).run (evs X.A) = some s) (b : (P X.k).next s (evOf ⟨.send, k, w, 0⟩) = some s')
    (lt : w < 2 ^ 32) (bo : G.box = .open_) {M : Nat → Nat} (i : St G (.idle M)) : Trusts P mode k (G.gets q w) q (X.did ⟨.send, k, w, 0⟩) s' := by
  have fr : mode X.k s = .free := by
    cases m : mode X.k s with
    | free => rfl
    | waits => cases (T.waits m b).1
    | got => cases (T.got m b).1
  have i' : St (G.gets q w) (.idle M) := i
  have N : notes k (X.did ⟨.send, k, w, 0⟩).A = note k (notes k X.A) ⟨.send, k, w, 0⟩ := notes_snoc
  have no : ∀ {k' w' a}, mode X.k s' ≠ .got k' w' a := fun {k' w' a} => by
    rcases T.free fr b with e | ⟨_, _, _, e⟩ <;> rw [e] <;> nofun
  refine ⟨h.right.snoc fun s1 w x v a' m cf => (by cases cf), fun _ => rfl, fun {t j v} x y n => ?_, fun {t w' v} x y o n => ?_, fun _ _ _ => nofun, fun e => absurd e no⟩
  · cases x.one i'
    show gives q (w % 2 ^ 32) M (16 * q + j) = v
    rw [Nat.mod_eq_of_lt lt, gives_own q16 y]
    have old : ∀ {v}, notes k X.A j = some v → M (16 * q + j) = v := fun e => by
      have := h.kept i y e
      unfold soon at this; rwa [bo] at this
    rw [N] at n
    unfold note at n
    by_cases c : w / 16777216 = 0
    · rw [if_pos ⟨rfl, rfl, rfl, c⟩] at n
      dsimp only at n
      by_cases c' : j = slot w
      · rw [if_pos c'] at n; rw [if_pos ⟨c, c'⟩]; exact Option.some.inj n
      · rw [if_neg c'] at n; rw [if_neg fun h => c' h.2]; exact old n
    · rw [if_neg fun h => c h.2.2.2] at n; rw [if_neg fun h => c h.1]; exact old n
  · cases x.one i'
    intro u bx _
    cases bx
    rw [Nat.mod_eq_of_lt lt]
    rcases y with y | ⟨_, y⟩
    · rcases T.free fr b with e | ⟨_, _, e1, e⟩
      · cases e.symm.trans y
      · cases e1; cases e.symm.trans y; exact ⟨o, rfl⟩
    · exact absurd y no
/-- the store makes a step that it doesn't notice -/
theorem Trusts.move {G G' X : Guest} {q : Nat} {s : σ X.k} (h : Trusts P mode k G q X s) (S : Same q G G') : Trusts P mode k G' q X s :=
  ⟨h.right, h.quiet, fun a b n => by obtain ⟨t, x, y, _⟩ := S _ a; rw [y _ b]; exact h.kept x b n,
    fun a b o n => by obtain ⟨t, x, _, z⟩ := S _ a; exact z _ _ (slot_lt _) (h.kept x (slot_lt _) n) (h.owed x b o n), h.came, h.read⟩
theorem Fine.move {G G' : Guest} {q : Nat} {o : Option Who} (h : Fine P mode cl k G q o) (S : Same q G G') : Fine P mode cl k G' q o := by
  cases o with
  | none => exact trivial
  | some V => cases V with
    | wild => exact trivial
    | known X => exact fun c => let ⟨s, r, H⟩ := h c; ⟨s, r, H.move S⟩
/-- a message of `p` doesn't matter to `q` -/
theorem same_gets {G : Guest} {p q w : Nat} (ne : p ≠ q) (bo : G.box = .open_) {M : Nat → Nat} (i : St G (.idle M)) : Same q G (G.gets p w) := fun t' h => by
  cases St.one h (show St (G.gets p w) (.idle M) from i)
  refine ⟨_, i, fun j l => ?_, fun _ _ _ _ _ _ _ e => absurd e ne⟩
  show gives p (w % 2 ^ 32) M _ = soon G (.idle M) _
  rw [gives_ne ne l]; unfold soon; rw [bo]
/-- a process that has just begun -/
theorem fine_new (T : ∀ {j}, cl j → Client (P j) (mode j)) {G : Guest} {q j : Nat} {w : Bool} : Fine P mode cl k G q (some (.known (fresh j w))) := fun c => by
  have c : cl j := c
  have m := (T c).start
  exact ⟨(P j).start, rfl, .nil, fun e => (by cases m.symm.trans e), fun _ _ => nofun, fun _ e => (by rcases e with e | ⟨_, e⟩ <;> cases m.symm.trans e), fun e => (by cases m.symm.trans e), fun e => (by cases m.symm.trans e)⟩
/-- **Every other process**: a client by its protocol; any other program, known or not, because it can't speak for somebody else -/
theorem other_keeps (T : ∀ {j}, cl j → Client (P j) (mode j)) (pm : ∀ {j A}, cl j → Poss j A → (P j).Ok (evs A)) (k16 : k < 16) {q : Nat} (q16 : q < 16) (qk : q ≠ k) : (keeps P mode cl gp k).Keeps kn Poss 16 q := by
  have iv : ∀ {G : Guest} {o}, (keeps P mode cl gp k).inv q G o = Fine P mode cl k G q o := fun {G o} => by unfold keeps; exact if_neg qk
  have ik : ∀ {G : Guest} {o}, (keeps P mode cl gp k).inv k G o → o = some (.known G) ∧ G.k = gp ∧ Ready G := fun h => by unfold keeps at h; dsimp only at h; rwa [if_pos rfl] at h
  have left : ∀ {G : Guest} {o}, Left o → Fine P mode cl k G q o := fun h => by rcases h with rfl | rfl <;> exact trivial
  have may : ∀ {G : Guest}, (keeps P mode cl gp k).may q G G := fun {G} => by unfold keeps; dsimp only; rw [if_neg qk]
  -- a call that isn't a message for the store
  have did : ∀ {G X : Guest} {c : Call}, Fine P mode cl k G q (some (.known X)) → Poss X.k (X.A ++ [c]) → ¬ (c.fn = .send ∧ c.a = k ∧ c.r = 0) → (c.fn = .take → ∃ u, X.box = .full u ∧ c.r = u % 2 ^ 32) → (c.fn = .whom → c.r = X.by_) →
      Fine P mode cl k G q (some (.known (X.did c))) := fun {G X c} h p nk rd wh e => by
    have e : cl X.k := e
    obtain ⟨s, s2, a, b, c'⟩ := nx (pm e p)
    obtain ⟨s0, a', H⟩ := h e
    cases Option.some.inj (a.symm.trans a')
    exact ⟨s2, c', H.did (T e) a b nk rd wh⟩
  constructor
  case own =>
    intro G I O C V i o V' _ h _ oth s
    rw [iv] at h
    refine ⟨G, trivial, may, iv ▸ ?_⟩
    cases s with
    | stay => exact h
    | wild l => exact left l
    | speaks _ l => exact left l
    | exits => exact trivial
    | got _ _ p => exact did h p (fun h => nomatch h.1) nofun nofun
    | put _ _ p => exact did h p (fun h => nomatch h.1) nofun nofun
    | starts_not _ _ _ p => exact did h p (fun h => nomatch h.1) nofun nofun
    | knocks _ _ _ p => exact did h p (fun h => nomatch h.1) nofun nofun
    | called _ _ _ p => exact did h p (fun h => nomatch h.1) nofun nofun
    | admits _ _ p =>
      intro e
      obtain ⟨s, r, H⟩ := did h p (fun h => nomatch h.1) nofun nofun e
      exact ⟨s, r, H.right, H.quiet, H.kept, H.owed, H.came, H.read⟩
    | admits_not _ _ p => exact did h p (fun h => nomatch h.1) nofun nofun
    | looks =>
      intro e
      obtain ⟨s, r, H⟩ := h e
      exact ⟨s, r, H.right, H.quiet, H.kept, H.owed, H.came, H.read⟩
    | @waits X n bx _ p =>
      intro e
      have e : cl X.k := e
      obtain ⟨s, r, H⟩ := h e
      obtain ⟨s0, s', a, b, _⟩ := nx (pm e (p 0 (by decide)))
      cases Option.some.inj (a.symm.trans r)
      have no : ∀ {k' w a}, mode X.k s ≠ .got k' w a := fun m => by cases ((T e).got m b).1
      exact ⟨s, r, H.right, fun m => absurd m no, H.kept, H.owed, fun _ _ _ => nofun, fun m => absurd m no⟩
    | @waited X w _ _ _ _ p =>
      intro e
      obtain ⟨s, r, H⟩ := did h p (fun h => nomatch h.1) nofun nofun e
      exact ⟨s, r, H.right, H.quiet, H.kept, H.owed, fun _ _ _ => nofun, fun _ _ _ by' => absurd by' (by show ¬ (16 = k); omega)⟩
    | @opens X f bx hf p =>
      intro e
      have e : cl X.k := e
      obtain ⟨s, r, H⟩ := h e
      obtain ⟨s0, s', a, b, _⟩ := nx (pm e (p 0 (by decide)))
      cases Option.some.inj (a.symm.trans r)
      have no : ∀ {k' w a}, mode X.k s ≠ .got k' w a := fun m => by
        have := ((T e).got m b).1
        rcases hf with rfl | rfl <;> cases this
      exact ⟨s, r, H.right, fun m => absurd m no, H.kept, H.owed, fun _ _ _ => nofun, fun m => absurd m no⟩
    | @hears X w bx hf _ nn p => exact did h p (fun h => by rcases hf with hf | hf <;> cases hf.symm.trans h.1) (fun _ => ⟨w, bx, rfl⟩) (fun h => by rcases hf with hf | hf <;> cases hf.symm.trans h)
    | @again X bx _ =>
      intro e
      obtain ⟨s, r, H⟩ := h e
      have no : ∀ {w a}, mode X.k s ≠ .got k w a := fun m => by cases bx.symm.trans (H.quiet m)
      exact ⟨s, r, H.right, fun m => absurd m no, H.kept, H.owed, fun _ _ _ => nofun, fun m => absurd m no⟩
    | asks bx p => exact did h p (fun h => nomatch h.1) nofun fun _ => rfl
    | @sends_not X to w r bx _ _ st _ p =>
      refine did h p (fun ⟨_, e1, e2⟩ => ?_) nofun nofun
      have e1 : to = k := e1
      have := (ik (oth k k16)).1
      rw [← e1, (st e2).2] at this; cases this
  case sends =>
    intro G I O V x Y w V' _ h xq _ iY bo _ s
    rw [iv] at h
    by_cases xk : x = k
    · subst xk
      obtain ⟨e, _, rd⟩ := ik iY
      cases e
      obtain ⟨M, i⟩ := rd (by rw [bo]; nofun)
      refine ⟨G.gets q w, trivial, by unfold keeps; dsimp only; rw [if_neg qk, if_pos rfl]; exact ⟨rfl, bo, M, i⟩, iv ▸ ?_⟩
      cases s with
      | wild l => exact left l
      | @known X _ _ _ lt p =>
        intro e
        have e : cl X.k := e
        obtain ⟨s0, s', a, b, c⟩ := nx (pm e p)
        obtain ⟨s1, a', H⟩ := h e
        cases Option.some.inj (a.symm.trans a')
        exact ⟨s', c, H.told (T e) q16 a b lt bo i⟩
    · refine ⟨G, trivial, by unfold keeps; dsimp only; rw [if_neg qk, if_neg xk], iv ▸ ?_⟩
      cases s with
      | wild l => exact left l
      | known _ _ p => exact did h p (fun h => xk h.2.1) nofun nofun
  case starts =>
    intro G I O V i Z V' _ h _ _ _ s
    rw [iv] at h
    refine ⟨G, trivial, ⟨qk, rfl, by cases s <;> exact ⟨_, rfl⟩⟩, iv ▸ ?_⟩
    cases s with
    | wild l => exact left l
    | known _ p => exact did h p (fun h => nomatch h.1) nofun nofun
  case receives =>
    intro p G G' w Y pq _ m h bo _
    rw [iv] at h ⊢
    intro e
    obtain ⟨s, r, H⟩ := h e
    have no : ∀ {w a}, mode Y.k s ≠ .got k w a := fun m => by cases bo.symm.trans (H.quiet m)
    unfold keeps at m; dsimp only at m
    by_cases pk : p = k
    · rw [if_pos pk] at m
      obtain ⟨S, t, i, v'⟩ := m
      have H' := H.move (S q qk)
      refine ⟨s, r, H'.right, fun m => absurd m no, H'.kept, H'.owed, fun {w' v u} m o n bx _ => ?_, fun m => absurd m no⟩
      cases bx
      exact v' _ _ (H.owed i (.inl m) o n)
    · rw [if_neg pk, if_neg qk] at m
      subst m
      exact ⟨s, r, H.right, fun m => absurd m no, H.kept, H.owed, fun _ _ _ _ by' => absurd by' pk, fun m => absurd m no⟩
  case begins =>
    intro p G G' Z _ _ m _
    rw [iv]
    obtain ⟨_, _, z, rfl⟩ := m
    cases z with
    | none => exact trivial
    | some j => exact fine_new T
  case rests =>
    intro p G G' o pq p16 h i
    rw [iv] at i ⊢
    unfold keeps at h; dsimp only at h
    by_cases pk : p = k
    · simp only [if_pos pk] at h
      rcases h with h | ⟨x, w, xk, h⟩ | ⟨_, _, _, h⟩
      · exact i.move (h q qk)
      · exact i.move (h.1 q qk)
      · exact absurd pk h.1
    · simp only [if_neg pk] at h
      rcases h with h | ⟨x, w, xk, h⟩ | ⟨_, _, _, h⟩
      · rw [h]; exact i
      · split at h
        · obtain ⟨rfl, bo, M, j⟩ := h; exact i.move (same_gets pq bo j)
        · rw [h]; exact i
      · rw [h.2.1]; exact i
end

/-! ## Part 5. What follows -/
section
variable {σ : Nat → Type} (P : ∀ j, Proto (σ j)) (mode : ∀ j, σ j → Mode) (cl : Nat → Prop)
/-- **The process `k` is the store, and its words are in order**: every client finds there what it has put there.  `gp`: the page of the image with its program; `cl`: those with the clients -/
def Tidy (gp k : Nat) (C : Town) : Prop := ∃ G, C k = some (.known G) ∧ G.k = gp ∧ Ready G ∧ ∀ q, q < 16 → q ≠ k → Fine P mode cl k G q (C q)
end
section
variable {σ : Nat → Type} {P : ∀ j, Proto (σ j)} {mode : ∀ j, σ j → Mode} {cl : Nat → Prop}
variable {gp k : Nat} {kn : Nat → Bool} {Poss : Nat → List Call → Prop} {C C' : Town} {I O : List Nat}
theorem Town.lt {c : Nat} {V : Who} (F : C.Few 16) (h : C c = some V) : c < 16 := by
  refine Decidable.byContradiction fun n => ?_
  rw [F c (by omega)] at h; cases h
/-- **They stay in order, whatever anybody does**, known or not, and however many steps are made -/
theorem Tidy.steps (T : ∀ {j}, cl j → Client (P j) (mode j)) (pg : ∀ {A}, Poss gp A → storeP.Ok (evs A)) (pm : ∀ {j A}, cl j → Poss j A → (P j).Ok (evs A)) (F : C.Few 16) (h : Tidy P mode cl gp k C) (S : MSteps kn Poss C I O C') : Tidy P mode cl gp k C' := by
  obtain ⟨G, hk, gk, rd, f⟩ := h
  have k16 := Town.lt F hk
  have iv : ∀ {q G o}, q ≠ k → (keeps P mode cl gp k).inv q G o = Fine P mode cl k G q o := fun h => if_neg h
  have ik : ∀ {G o}, (keeps P mode cl gp k).inv k G o = (o = some (.known G) ∧ G.k = gp ∧ Ready G) := if_pos rfl
  obtain ⟨G', _, i, _⟩ := Treaty.holds (P := keeps P mode cl gp k) (kn := kn) (Poss := Poss) (n := 16) (Nat.le_refl _) (fun q lt => by
      by_cases e : q = k
      · subst e; exact store_keeps pg
      · exact other_keeps T pm k16 lt e) (γ0 := G) (I0 := []) (O0 := []) trivial F (fun q lt => by
      by_cases e : q = k
      · subst e; rw [ik]; exact ⟨hk, gk, rd⟩
      · rw [iv e]; exact f q lt e) S
  have a := i k k16
  rw [ik] at a
  exact ⟨G', a.1, a.2.1, a.2.2, fun q lt e => by have := i q lt; rwa [iv e] at this⟩
/-- **From the first moment of the store on**, whatever has happened before: all others may be taken for strangers then -/
theorem tidy_first (N : Net) {w : Bool} : Tidy P mode cl gp k ((strangers N).set k (some (.known (fresh gp w)))) :=
  ⟨_, set_same, rfl, fun h => absurd rfl h, fun q _ ne => by
    rw [set_ne ne]; unfold strangers
    cases N q <;> exact trivial⟩
/-- **... and a client that begins can be taken for one**, whoever has started it, and whatever a process with the same number has left in the store -/
theorem Tidy.named (T : ∀ {j}, cl j → Client (P j) (mode j)) (h : Tidy P mode cl gp k C) {c j : Nat} {w : Bool} (ne : c ≠ k) : Tidy P mode cl gp k (C.set c (some (.known (fresh j w)))) := by
  obtain ⟨G, hk, gk, rd, f⟩ := h
  refine ⟨G, (set_ne (Ne.symm ne)).trans hk, gk, rd, fun q lt qk => ?_⟩
  by_cases e : q = c
  · subst e; rw [set_same]; exact fine_new T
  · rw [set_ne e]; exact f q lt qk
/-- **Every answer that a client has got from the store about one of its own words was right** -/
theorem Tidy.right (F : C.Few 16) (h : Tidy P mode cl gp k C) {c : Nat} {X : Guest} (e : C c = some (.known X)) (ck : c ≠ k) (l : cl X.k) : Right (P X.k) (mode X.k) k X.A := by
  obtain ⟨G, hk, gk, rd, f⟩ := h
  have := f c (Town.lt F e) ck
  rw [e] at this
  obtain ⟨s, r, H⟩ := this l
  exact H.right
/-- **What a client has put into its words is in the store**, as soon as the store has looked at the message that it has now -/
theorem Tidy.kept (F : C.Few 16) (h : Tidy P mode cl gp k C) {c : Nat} {X G : Guest} (e : C c = some (.known X)) (ck : c ≠ k) (l : cl X.k) (g : C k = some (.known G)) {t : SSt} (i : St G t) {j v : Nat} (j16 : j < 16)
    (n : notes k X.A j = some v) : soon G t (16 * c + j) = v := by
  obtain ⟨G', hk, gk, rd, f⟩ := h
  cases hk.symm.trans g
  have := f c (Town.lt F e) ck
  rw [e] at this
  obtain ⟨s, r, H⟩ := this l
  exact H.kept i j16 n
end

/-! ## Part 6. `scribe` -/
/-- what `scribe` is doing, seen from its protocol -/
def busy : CSt → Mode
  | .wait _ k _ i => .waits k (16777216 + 65536 * i)
  | .got _ k _ i a => .got k (16777216 + 65536 * i) a
  | _ => .free
/-- **`scribe` uses the store as it should** -/
theorem scribe_client : Client scribeP busy where
  start := rfl
  free := fun {s s' c} m h => by
    obtain ⟨f, a, b, r⟩ := c
    cases s with
    | new =>
      cases f with
      | take => left; cases h; split <;> rfl
      | _ => cases h
    | put me k n i =>
      left
      cases f with
      | send =>
        unfold scribeP at h; simp only [evOf] at h
        split at h <;> cases h
        split
        · unfold MIR.Store.puts; split <;> rfl
        · rfl
      | exit =>
        unfold scribeP at h; simp only [evOf] at h
        split at h <;> cases h; rfl
      | _ => cases h
    | get me k n i =>
      cases f with
      | send =>
        change (if i < 10 ∧ ((a : Nat) : Int) = (k : Nat) ∧ ((b : Nat) : Int) = (16777216 + 65536 * i : Nat) then some (if ((r : Nat) : Int) = 0 then CSt.wait me k n i else .get me k n i) else none) = some s' at h
        split at h
        · rename_i e
          obtain ⟨_, e1, e2⟩ := e
          cases h
          split
          · right; exact ⟨a, b, by congr 1; omega, by unfold busy; dsimp only; congr 1 <;> omega⟩
          · left; rfl
        · cases h
      | put =>
        left
        unfold scribeP at h; simp only [evOf] at h
        split at h <;> cases h; rfl
      | _ => cases h
    | wait => cases m
    | got => cases m
    | say me k n i a =>
      left
      cases f with
      | put =>
        unfold scribeP at h; simp only [evOf] at h
        split at h <;> cases h; rfl
      | _ => cases h
  waits := fun {s s' c k w} m h => by
    obtain ⟨f, a, b, r⟩ := c
    cases s with
    | wait =>
      cases m
      cases f with
      | take => cases h; exact ⟨rfl, rfl⟩
      | _ => cases h
    | _ => cases m
  got := fun {s s' c k w x} m h => by
    obtain ⟨f, a, b, r⟩ := c
    cases s with
    | got me k n i a =>
      cases m
      cases f with
      | whom =>
        have h : (if ((r : Nat) : Int) = (k : Nat) then CSt.say me k n i x else .wait me k n i) = s' := Option.some.inj h
        refine ⟨rfl, ?_⟩
        rw [← h]
        by_cases e : r = k
        · rw [if_pos e, if_pos (by omega)]; rfl
        · rw [if_neg e, if_neg (by omega)]; rfl
      | _ => cases h
    | _ => cases m
/-- what a program has written, by its calls -/
def wrote (A : List Call) : List Nat := A.flatMap fun c => if c.fn = .put then [c.a % 256] else []
/-- the first `i` letters of the line `n` -/
def part (me n i : Nat) : List Nat := (List.range i).map (letter me n)
/-- the first `n` lines -/
def lines (me n : Nat) : List Nat := (List.range n).flatMap fun m => part me m 10 ++ [10]
/-- **The text**: three lines of ten letters -/
def text (me : Nat) : List Nat := lines me 3
theorem wrote_snoc {A : List Call} {c : Call} : wrote (A ++ [c]) = wrote A ++ if c.fn = .put then [c.a % 256] else [] := by unfold wrote; rw [List.flatMap_append]; simp
theorem part_succ (me n i : Nat) : part me n (i + 1) = part me n i ++ [letter me n i] := by unfold part; rw [List.range_succ, List.map_append]; rfl
theorem lines_succ (me n : Nat) : lines me (n + 1) = lines me n ++ (part me n 10 ++ [10]) := by unfold lines; rw [List.range_succ, List.flatMap_append]; simp
/-- how far it is, if its answers were right -/
def Far (k : Nat) (A : List Call) : CSt → Prop
  | .new => wrote A = []
  | .put me k' n i => me < 16 ∧ (k' = k → wrote A = lines me n ∧ i < 10 ∧ n ≤ 3 ∧ ∀ j, j < i → notes k A j = some (letter me n j))
  | .get me k' n i => me < 16 ∧ (k' = k → wrote A = lines me n ++ part me n i ∧ i ≤ 10 ∧ n < 3 ∧ ∀ j, j < 10 → notes k A j = some (letter me n j))
  | .wait me k' n i => me < 16 ∧ (k' = k → wrote A = lines me n ++ part me n i ∧ i < 10 ∧ n < 3 ∧ ∀ j, j < 10 → notes k A j = some (letter me n j))
  | .got me k' n i _ => me < 16 ∧ (k' = k → wrote A = lines me n ++ part me n i ∧ i < 10 ∧ n < 3 ∧ ∀ j, j < 10 → notes k A j = some (letter me n j))
  | .say me k' n i a => me < 16 ∧ (k' = k → wrote A = lines me n ++ part me n i ∧ i < 10 ∧ n < 3 ∧ (∀ j, j < 10 → notes k A j = some (letter me n j)) ∧ a = letter me n i)
theorem slot_ask (i : Nat) (h : i < 10) : own (16777216 + 65536 * i) ∧ slot (16777216 + 65536 * i) = i := ⟨by unfold own; omega, by unfold slot; omega⟩
theorem scribe_far {k : Nat} {A : List Call} : ∀ {s}, scribeP.run (evs A) = some s → Right scribeP busy k A → Far k A s := by
  have key : ∀ (v : List Call) {A s}, A = v.reverse → scribeP.run (evs A) = some s → Right scribeP busy k A → Far k A s := fun v => by
    induction v with
    | nil => intro A s e h _; subst e; cases h; exact rfl
    | cons c v ih =>
      intro A s' e h R
      rw [List.reverse_cons] at e; subst e
      generalize v.reverse = A at ih h R
      obtain ⟨s, s2, a, b, e⟩ := nx ⟨_, h⟩
      cases Option.some.inj (e.symm.trans h)
      have W := ih rfl a (R.cut (List.prefix_append _ _))
      have quiet : c.fn ≠ .send → notes k (A ++ [c]) = notes k A := fun h => by rw [notes_snoc]; unfold note; rw [if_neg fun x => h x.1]
      have mute : c.fn ≠ .put → wrote (A ++ [c]) = wrote A := fun h => by rw [wrote_snoc, if_neg h, List.append_nil]
      obtain ⟨f, x, y, r⟩ := c
      cases s with
      | new =>
        cases f with
        | take =>
          cases b
          have n := quiet nofun; have m := mute nofun
          split
          · exact m.trans W
          · exact ⟨Nat.mod_lt _ (by decide), fun _ => ⟨m.trans W, by decide, by decide, nofun⟩⟩
        | _ => cases b
      | put me k' n i =>
        obtain ⟨l, W⟩ := W
        cases f with
        | send =>
          change (if n < 3 ∧ ((x : Nat) : Int) = (k' : Nat) ∧ ((y : Nat) : Int) = (65536 * i + letter me n i : Nat) then some (if ((r : Nat) : Int) = 0 then MIR.Store.puts me k' n (i + 1) else CSt.put me k' n i) else none) = some _ at b
          split at b
          · rename_i c
            obtain ⟨c1, c2, c3⟩ := c
            obtain rfl : x = k' := by omega
            obtain rfl : y = 65536 * i + letter me n i := by omega
            have m := mute nofun
            by_cases r0 : r = 0
            · subst r0
              rw [if_pos (show ((0 : Nat) : Int) = 0 from rfl)] at b
              have N : x = k → ∀ j, j < i + 1 → notes k (A ++ [⟨.send, x, 65536 * i + letter me n i, 0⟩]) j = some (letter me n j) := fun e j lt => by
                obtain ⟨_, i10, _, W⟩ := W e
                have l2 : letter me n i < 65536 := by unfold letter; omega
                rw [notes_snoc]; unfold note
                rw [if_pos ⟨rfl, e, rfl, by dsimp only; omega⟩]
                dsimp only
                have s : slot (65536 * i + letter me n i) = i := by unfold slot; omega
                rw [s]
                by_cases c : j = i
                · subst c; rw [if_pos rfl]; exact congrArg some (by omega)
                · rw [if_neg c]; exact W j (by omega)
              cases b
              unfold MIR.Store.puts
              split
              · exact ⟨l, fun e => ⟨m.trans (W e).1, by assumption, by omega, N e⟩⟩
              · exact ⟨l, fun e => ⟨by rw [m, (W e).1]; exact (List.append_nil _).symm, by decide, c1, fun j lt => N e j (by omega)⟩⟩
            · rw [if_neg (by omega)] at b
              cases b
              have n' : notes k (A ++ [⟨.send, x, 65536 * i + letter me n i, r⟩]) = notes k A := by rw [notes_snoc]; unfold note; rw [if_neg fun h => r0 h.2.2.1]
              exact ⟨l, fun e => by rw [n', m]; exact W e⟩
          · cases b
        | exit =>
          change (if n < 3 then none else some (CSt.put me k' n i)) = some _ at b
          split at b <;> cases b
          exact ⟨l, fun e => by rw [quiet nofun, mute nofun]; exact W e⟩
        | _ => cases b
      | get me k' n i =>
        obtain ⟨l, W⟩ := W
        cases f with
        | send =>
          change (if i < 10 ∧ ((x : Nat) : Int) = (k' : Nat) ∧ ((y : Nat) : Int) = (16777216 + 65536 * i : Nat) then some (if ((r : Nat) : Int) = 0 then CSt.wait me k' n i else .get me k' n i) else none) = some _ at b
          split at b
          · rename_i c
            obtain ⟨c1, c2, c3⟩ := c
            have n' : notes k (A ++ [⟨.send, x, y, r⟩]) = notes k A := by rw [notes_snoc]; unfold note; rw [if_neg fun h => by have := h.2.2.2; dsimp only at this; omega]
            have m := mute nofun
            cases b
            split
            · exact ⟨l, fun e => by rw [n', m]; obtain ⟨a, _, b⟩ := W e; exact ⟨a, c1, b⟩⟩
            · exact ⟨l, fun e => by rw [n', m]; exact W e⟩
          · cases b
        | put =>
          change (if i = 10 ∧ ((x : Nat) : Int) = 10 then some (CSt.put me k' (n + 1) 0) else none) = some _ at b
          split at b <;> cases b
          rename_i c
          obtain ⟨rfl, c⟩ := c
          obtain rfl : x = 10 := by omega
          exact ⟨l, fun e => by
            obtain ⟨a, _, b, _⟩ := W e
            exact ⟨by rw [wrote_snoc, a, lines_succ, List.append_assoc]; rfl, by decide, b, nofun⟩⟩
        | _ => cases b
      | wait me k' n i =>
        cases f with
        | take => cases b; exact ⟨W.1, fun e => by rw [quiet nofun, mute nofun]; exact W.2 e⟩
        | _ => cases b
      | got me k' n i x' =>
        obtain ⟨l, W⟩ := W
        cases f with
        | whom =>
          have b : (if ((r : Nat) : Int) = (k' : Nat) then CSt.say me k' n i x' else .wait me k' n i) = _ := Option.some.inj b
          rw [← b]
          split
          · rename_i c
            obtain rfl : r = k' := by omega
            refine ⟨l, fun e => ?_⟩
            obtain ⟨a1, a2, a3, a4⟩ := W e
            rw [quiet nofun, mute nofun]
            refine ⟨a1, a2, a3, a4, ?_⟩
            obtain ⟨o1, o2⟩ := slot_ask i a2
            subst e
            exact R A _ _ _ _ _ (List.prefix_refl _) a rfl rfl rfl o1 (by rw [o2]; exact a4 i a2)
          · exact ⟨l, fun e => by rw [quiet nofun, mute nofun]; exact W e⟩
        | _ => cases b
      | say me k' n i x' =>
        obtain ⟨l, W⟩ := W
        cases f with
        | put =>
          change (if ((x : Nat) : Int) = (x' % 256 : Nat) then some (CSt.get me k' n (i + 1)) else none) = some _ at b
          split at b <;> cases b
          rename_i c
          refine ⟨l, fun e => ?_⟩
          obtain ⟨a1, a2, a3, a4, a5⟩ := W e
          refine ⟨?_, by omega, a3, fun j h => by rw [quiet nofun]; exact a4 j h⟩
          have : x % 256 = letter me n i := by
            have : letter me n i < 256 := by unfold letter; omega
            omega
          rw [wrote_snoc, a1, part_succ, List.append_assoc, if_pos rfl]
          show _ ++ (_ ++ [x % 256]) = _
          rw [this]
        | _ => cases b
  exact fun {s} h => key A.reverse (List.reverse_reverse A).symm h
/-- the program knows its store, `k`, and its first letter -/
def Uses (me k : Nat) : CSt → Prop
  | .new => False
  | .put me' k' _ _ | .get me' k' _ _ | .wait me' k' _ _ | .got me' k' _ _ _ | .say me' k' _ _ _ => me' = me ∧ k' = k
theorem text_big (me : Nat) : ∀ {n i : Nat}, i ≤ 10 → n < 3 → lines me n ++ part me n i <+: text me := fun {n i} a b => by
  have h1 : part me n i <+: part me n 10 := ⟨(List.range' i (10 - i)).map (letter me n), by
    unfold part; rw [← List.map_append]; congr 1
    rw [List.range_eq_range', List.range_eq_range']
    have := @List.range'_append 0 i (10 - i) 1
    rw [Nat.one_mul, Nat.zero_add, show i + (10 - i) = 10 by omega] at this
    exact this⟩
  have h2 : ∀ {n m : Nat}, n ≤ m → lines me n <+: lines me m := fun {n m} h => by
    induction h with
    | refl => exact List.prefix_rfl
    | step _ ih => rw [lines_succ]; exact ih.trans (List.prefix_append _ _)
  refine List.IsPrefix.trans ?_ (h2 (show n + 1 ≤ 3 by omega))
  rw [lines_succ]
  exact List.prefix_append_right_inj _ |>.2 (h1.trans (List.prefix_append _ _))
/-- what it has written is the beginning of its text, if its answers were right -/
theorem scribe_text {me k : Nat} {A : List Call} {s : CSt} (r : scribeP.run (evs A) = some s) (R : Right scribeP busy k A) (u : Uses me k s) : wrote A <+: text me := by
  have W := scribe_far r R
  have h2 : ∀ {n : Nat}, n ≤ 3 → lines me n <+: text me := fun {n} h => by
    by_cases c : n = 3
    · subst c; exact List.prefix_rfl
    · have := text_big me (n := n) (i := 0) (by decide) (by omega)
      rwa [show part me n 0 = [] from rfl, List.append_nil] at this
  cases s with
  | new => exact u.elim
  | put me' k' n i => obtain ⟨rfl, rfl⟩ := u; obtain ⟨a, _, b, _⟩ := W.2 rfl; rw [a]; exact h2 b
  | get me' k' n i => obtain ⟨rfl, rfl⟩ := u; obtain ⟨a, c, b, _⟩ := W.2 rfl; rw [a]; exact text_big _ c b
  | wait me' k' n i => obtain ⟨rfl, rfl⟩ := u; obtain ⟨a, c, b, _⟩ := W.2 rfl; rw [a]; exact text_big _ (Nat.le_of_lt c) b
  | got me' k' n i => obtain ⟨rfl, rfl⟩ := u; obtain ⟨a, c, b, _⟩ := W.2 rfl; rw [a]; exact text_big _ (Nat.le_of_lt c) b
  | say me' k' n i => obtain ⟨rfl, rfl⟩ := u; obtain ⟨a, c, b, _⟩ := W.2 rfl; rw [a]; exact text_big _ (Nat.le_of_lt c) b
/-- **A store `k` with its clients, all with the program `scribe`**: `gp`, `mp` are the pages of the image with the two programs -/
abbrev InOrder (gp mp : Nat) (C : Town) (k : Nat) : Prop := Tidy (fun _ => scribeP) (fun _ => busy) (· = mp) gp k C
/-- **What a client writes is the beginning of its text**, though it gets each letter from the store, and whatever the others have sent to the store or to the client -/
theorem Tidy.writes {gp mp k c me : Nat} {C : Town} {X : Guest} {s : CSt} (F : C.Few 16) (h : InOrder gp mp C k) (e : C c = some (.known X)) (ck : c ≠ k) (l : X.k = mp) (r : scribeP.run (evs X.A) = some s) (u : Uses me k s) : wrote X.A <+: text me :=
  scribe_text r (Tidy.right F h e ck l) u

/-! ### It can write its whole text -/
/-- what the store and `scribe` can do, in the pages 1 and 2 -/
def both : Nat → List Call → Prop := fun k A => k = 1 ∧ storeP.Ok (evs A) ∨ k = 2 ∧ scribeP.Ok (evs A)
/-- it waits for nothing, and takes messages from everybody -/
def Free (X : Guest) : Prop := X.box = .shut ∧ X.only = 16
/-- the store has the number 1 and waits for nothing yet, with the words `M`; `scribe` has the number 2 and is in the state `s` -/
structure Now (C : Town) (M : Nat → Nat) (s : CSt) : Prop where
  store : ∃ G, C 1 = some (.known G) ∧ G.k = 1 ∧ Free G ∧ St G (.idle M)
  scribe : ∃ X, C 2 = some (.known X) ∧ X.k = 2 ∧ Free X ∧ scribeP.run (evs X.A) = some s
section
variable {kn : Nat → Bool} {C0 C : Town} {M : Nat → Nat} {O : List Nat} {me n i : Nat} {s : CSt}
theorem run_more {σ : Type} {P : Proto σ} {A : List Call} {s s' : σ} {c : Call} (h : P.run (evs A) = some s) (n : P.next s (evOf c) = some s') : P.run (evs (A ++ [c])) = some s' := by
  rw [show evs (A ++ [c]) = evs A ++ [evOf c] from List.map_append]; exact Proto.more h n
/-- a message `w` of `scribe` reaches the store, which asks who has sent it -/
theorem Now.sends (h : Now C M s) (S : MSteps kn both C0 [] O C) {w : Nat} {s' : CSt} (lt : w < 2 ^ 32) (nx : scribeP.next s ("msg_send", [1, (w : Int)], 0) = some s') : ∃ C' G X, MSteps kn both C0 [] O C' ∧
    C' 1 = some (.known G) ∧ G.k = 1 ∧ Free G ∧ St G (act M 2 w) ∧ C' 2 = some (.known X) ∧ X.k = 2 ∧ Free X ∧ scribeP.run (evs X.A) = some s' := by
  obtain ⟨⟨G, g1, g2, g3, g4⟩, X, x1, x2, x3, x4⟩ := h
  have r1 : ∀ m : Nat, storeP.run (evs (G.A ++ [⟨.take, 0, 0, m⟩])) = some (.got M m) := fun m => run_more g4 rfl
  have s1 := S.snoc (.own (q := 1) g1 (.opens (f := .take) g3.1 (.inr rfl) fun m _ => .inl ⟨g2, _, r1 m⟩))
  have r2 : scribeP.run (evs (X.A ++ [⟨.send, 1, w, 0⟩])) = some s' := run_more x4 nx
  have s2 := s1.snoc (.mail (q := 2) (x := 1) (w := w) ((set_ne (by decide)).trans x1) (by decide) set_same rfl (.known x3.1 lt (.inr ⟨x2, _, r2⟩)) fun h => h.1 g3.2)
  have nn : w ≠ none_ := by have : none_ = 18446744073709551615 := rfl; omega
  have s3 := s2.snoc (.own (q := 1) set_same (.hears (w := w) rfl (.inr rfl) (by omega) nn (.inl ⟨g2, _, r1 _⟩)))
  rw [Nat.mod_eq_of_lt lt] at s3
  have r3 := run_more (c := ⟨.whom, 0, 0, 2⟩) (r1 w) rfl
  have s4 := s3.snoc (.own (q := 1) set_same (.asks rfl (.inl ⟨g2, _, r3⟩)))
  simp only [List.append_nil] at s4
  exact ⟨_, _, _, s4, set_same, g2, ⟨rfl, g3.2⟩, r3, (set_ne (by decide)).trans ((set_ne (by decide)).trans ((set_ne (by decide)).trans set_same)), x2, ⟨rfl, x3.2⟩, r2⟩
/-- a letter is put into the store -/
theorem Now.puts (h : Now C M (.put me 1 n i)) (S : MSteps kn both C0 [] O C) (m16 : me < 16) (n3 : n < 3) (i10 : i < 10) :
    ∃ C', MSteps kn both C0 [] O C' ∧ Now C' (MIR.Calls.upd M (32 + i) (letter me n i)) (MIR.Store.puts me 1 n (i + 1)) := by
  have l : letter me n i < 65536 := by unfold letter; omega
  obtain ⟨C', G, X, a, b1, b2, b3, b4, c⟩ := h.sends S (w := 65536 * i + letter me n i) (s' := MIR.Store.puts me 1 n (i + 1)) (by omega) (by
    show (if _ then some _ else none) = _
    rw [if_pos ⟨n3, rfl, rfl⟩, if_pos rfl])
  refine ⟨C', a, ⟨G, b1, b2, b3, ?_⟩, X, c⟩
  have e : act M 2 (65536 * i + letter me n i) = .idle (MIR.Calls.upd M (32 + i) (letter me n i)) := by
    unfold act cell
    rw [if_pos (by decide), if_pos (by omega), if_pos (by omega), show 16 * 2 + (65536 * i + letter me n i) / 65536 % 16 = 32 + i by omega, show (65536 * i + letter me n i) % 65536 = letter me n i by omega]
  exact e ▸ b4
/-- ... and written -/
theorem Now.gets (h : Now C M (.get me 1 n i)) (S : MSteps kn both C0 [] O C) (i10 : i < 10) (l : M (32 + i) < 256) : ∃ C', MSteps kn both C0 [] (O ++ [M (32 + i)]) C' ∧ Now C' M (.get me 1 n (i + 1)) := by
  obtain ⟨C1, G, X, S1, b1, b2, b3, b4, c1, c2, c3, c4⟩ := h.sends S (w := 16777216 + 65536 * i) (s' := .wait me 1 n i) (by omega) (by
    show (if _ then some _ else none) = _
    rw [if_pos ⟨i10, rfl, rfl⟩, if_pos rfl])
  have e : act M 2 (16777216 + 65536 * i) = .tell M 2 (M (32 + i)) 64 := by
    unfold act cell
    rw [if_pos (by decide), if_neg (by omega), if_pos (by omega), show 16 * 2 + (16777216 + 65536 * i) / 65536 % 16 = 32 + i by omega]
  rw [e] at b4
  clear e
  generalize M (32 + i) = a at b4 l ⊢
  have r1 : ∀ m : Nat, scribeP.run (evs (X.A ++ [⟨.take, 0, 0, m⟩])) = some (.got me 1 n i m) := fun m => run_more c4 rfl
  have s1 := S1.snoc (.own (q := 2) c1 (.opens (f := .take) c3.1 (.inr rfl) fun m _ => .inr ⟨c2, _, r1 m⟩))
  have r2 : storeP.run (evs (G.A ++ [⟨.send, 2, a, 0⟩])) = some (.idle M) := run_more b4 (by show (if _ then some _ else none) = _; rw [if_pos ⟨rfl, rfl⟩]; rfl)
  have s2 := s1.snoc (.mail (q := 1) (x := 2) (w := a) ((set_ne (by decide)).trans b1) (by decide) set_same rfl (.known b3.1 (by omega) (.inl ⟨b2, _, r2⟩)) fun h => h.1 c3.2)
  have nn : a ≠ none_ := by have : none_ = 18446744073709551615 := rfl; omega
  have s3 := s2.snoc (.own (q := 2) set_same (.hears (w := a) rfl (.inr rfl) (by omega) nn (.inr ⟨c2, _, r1 _⟩)))
  rw [Nat.mod_eq_of_lt (show a < 2 ^ 32 by omega)] at s3
  have r3 := run_more (c := ⟨.whom, 0, 0, 1⟩) (r1 a) (show _ = some (CSt.say me 1 n i a) from rfl)
  have s4 := s3.snoc (.own (q := 2) set_same (.asks rfl (.inr ⟨c2, _, r3⟩)))
  have r4 := run_more (c := ⟨.put, a, 0, 0⟩) r3 (show (if ((a : Nat) : Int) = (a % 256 : Nat) then some (CSt.get me 1 n (i + 1)) else none) = some _ by rw [if_pos (by omega)])
  have s5 := s4.snoc (.own (q := 2) set_same (.put (n := a) rfl (by omega) (.inr ⟨c2, _, r4⟩)))
  simp only [List.append_nil] at s5
  rw [Nat.mod_eq_of_lt l] at s5
  exact ⟨_, s5, ⟨_, (set_ne (by decide)).trans ((set_ne (by decide)).trans ((set_ne (by decide)).trans ((set_ne (by decide)).trans set_same))), b2, ⟨rfl, b3.2⟩, r2⟩, _, set_same, c2, ⟨rfl, c3.2⟩, r4⟩
/-- the end of a line -/
theorem Now.ends (h : Now C M (.get me 1 n 10)) (S : MSteps kn both C0 [] O C) : ∃ C', MSteps kn both C0 [] (O ++ [10]) C' ∧ Now C' M (.put me 1 (n + 1) 0) := by
  obtain ⟨⟨G, g1, g⟩, X, x1, x2, x3, x4⟩ := h
  have r := run_more (c := ⟨.put, 10, 0, 0⟩) x4 (show _ = some (CSt.put me 1 (n + 1) 0) from rfl)
  have s := S.snoc (.own (q := 2) x1 (.put (n := 10) x3.1 (by decide) (.inr ⟨x2, _, r⟩)))
  exact ⟨_, s, ⟨G, (set_ne (by decide)).trans g1, g⟩, _, set_same, x2, ⟨rfl, x3.2⟩, r⟩
/-- a line -/
theorem Now.line (h : Now C M (.put me 1 n 0)) (S : MSteps kn both C0 [] O C) (m16 : me < 16) (n3 : n < 3) : ∃ C' M', MSteps kn both C0 [] (O ++ (part me n 10 ++ [10])) C' ∧ Now C' M' (.put me 1 (n + 1) 0) := by
  have a : ∀ i, i ≤ 10 → ∃ C' M', MSteps kn both C0 [] O C' ∧ Now C' M' (MIR.Store.puts me 1 n i) ∧ ∀ j, j < i → M' (32 + j) = letter me n j := fun i => by
    induction i with
    | zero => exact fun _ => ⟨C, M, S, h, nofun⟩
    | succ i ih =>
      intro l
      obtain ⟨C', M', a, b, c⟩ := ih (by omega)
      unfold MIR.Store.puts at b; rw [if_pos (by omega)] at b
      obtain ⟨C2, a2, b2⟩ := b.puts a m16 n3 (by omega)
      refine ⟨C2, _, a2, b2, fun j h => ?_⟩
      by_cases e : j = i
      · subst e; exact MIR.Calls.upd_same _ _ _
      · rw [MIR.Calls.upd_ne _ _ (by omega)]; exact c j (by omega)
  obtain ⟨C1, M1, a1, b1, c1⟩ := a 10 (Nat.le_refl _)
  have b1 : Now C1 M1 (.get me 1 n 0) := b1
  have b : ∀ i, i ≤ 10 → ∃ C', MSteps kn both C0 [] (O ++ part me n i) C' ∧ Now C' M1 (.get me 1 n i) := fun i => by
    induction i with
    | zero => exact fun _ => ⟨C1, by rw [show part me n 0 = [] from rfl, List.append_nil]; exact a1, b1⟩
    | succ i ih =>
      intro l
      obtain ⟨C', a, b⟩ := ih (by omega)
      have e := c1 i (by omega)
      obtain ⟨C2, a2, b2⟩ := b.gets a (by omega) (by rw [e]; unfold letter; omega)
      exact ⟨C2, by rw [part_succ, ← List.append_assoc, ← e]; exact a2, b2⟩
  obtain ⟨C2, a2, b2⟩ := b 10 (Nat.le_refl _)
  obtain ⟨C3, a3, b3⟩ := b2.ends a2
  exact ⟨C3, M1, by rw [← List.append_assoc]; exact a3, b3⟩
end
/-- the store with the number 1, `scribe` with the number 2, and a stranger with the number 3; nothing has happened yet -/
def three : Town := fun x => if x = 1 then some (.known (fresh 1 false)) else if x = 2 then some (.known (fresh 2 false)) else if x = 3 then some .wild else none
/-- **The whole text can be written**: there are steps in which the stranger tells `scribe` who the store is, and then the text goes out, letter by letter, by way of the store.  So `Tidy.writes` isn't true only because nothing is ever written -/
theorem store_can (kn : Nat → Bool) {me : Nat} (h : me < 16) : ∃ C X, MSteps kn both three [] (text me) C ∧ C 2 = some (.known X) ∧ scribeP.run (evs X.A) = some (.put me 1 3 0) := by
  have s0 : MSteps kn both three [] [] three := .nil
  have s1 := s0.snoc (.own (q := 2) (V := .known (fresh 2 false)) rfl (.opens (f := .take) rfl (.inr rfl) fun w _ => .inr ⟨rfl, _, rfl⟩))
  have s2 := s1.snoc (.mail (q := 3) (x := 2) (w := 257 + 16 * me) (V := .wild) rfl (by decide) set_same rfl (.wild (.inr rfl) (by omega)))
  have r : scribeP.run (evs ([] ++ [⟨.take, 0, 0, (257 + 16 * me) % 2 ^ 32⟩])) = some (.put me 1 0 0) := by
    show some (if (((257 + 16 * me) % 2 ^ 32 : Nat) : Int) < 16 then CSt.new else CSt.put (((257 + 16 * me) % 2 ^ 32 : Nat) / 16 % 16) (((257 + 16 * me) % 2 ^ 32 : Nat) % 16) 0 0) = _
    rw [if_neg (by omega), show (257 + 16 * me) % 2 ^ 32 / 16 % 16 = me by omega, show (257 + 16 * me) % 2 ^ 32 % 16 = 1 by omega]
  have s3 := s2.snoc (.own (q := 2) set_same (.hears (w := 257 + 16 * me) rfl (.inr rfl) (by omega) (by have : none_ = 18446744073709551615 := rfl; omega) (.inr ⟨rfl, .put me 1 0 0, show scribeP.run (evs ((((fresh 2 false).opens .take).gets 3 (257 + 16 * me)).A ++ [⟨.take, 0, 0, (257 + 16 * me) % 2 ^ 32⟩])) = _ from r⟩)))
  obtain ⟨C0, s3, n0⟩ : ∃ C0, MSteps kn both three [] ((([] ++ []) ++ []) ++ []) C0 ∧ Now C0 (fun _ => 0) (.put me 1 0 0) := ⟨_, s3, ⟨⟨fresh 1 false, rfl, rfl, ⟨rfl, rfl⟩, rfl⟩, _, set_same, rfl, ⟨rfl, rfl⟩, r⟩⟩
  obtain ⟨C1, M1, a1, b1⟩ := n0.line s3 h (by decide)
  obtain ⟨C2, M2, a2, b2⟩ := b1.line a1 h (by decide)
  obtain ⟨C3, M3, a3, b3⟩ := b2.line a2 h (by decide)
  obtain ⟨_, X, x1, x2, x3, x4⟩ := b3
  refine ⟨C3, X, ?_, x1, x4⟩
  have e : text me = ((((([] ++ []) ++ []) ++ []) ++ (part me 0 10 ++ [10])) ++ (part me 1 10 ++ [10])) ++ (part me 2 10 ++ [10]) := by
    unfold text; rw [lines_succ, lines_succ, lines_succ]; rfl
  rw [e]; exact a3
end Many.Mixed.Store
#print axioms Many.Mixed.Store.Tidy.steps
#print axioms Many.Mixed.Store.Tidy.right
#print axioms Many.Mixed.Store.Tidy.kept
#print axioms Many.Mixed.Store.Tidy.writes
#print axioms Many.Mixed.Store.store_can
