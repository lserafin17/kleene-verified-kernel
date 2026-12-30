-- SPDX-License-Identifier: Apache-2.0
/-
  A verified decision procedure for Kleene algebra with tests, and for FailKAT.

  Terms are those of FailKAT.lean without exceptions, `Tm S P Empty`; `FK` is then provability in KAT.

  Main results
    equiv_iff      : `equiv s t = true`  iff  s = t is provable in KAT        (the check decides KAT)
    equiv_sound    : `equiv s t = true`  gives  s = t in every KAT            (used by the tactic `kat`)
    incl_sound     : the same for  s ≼ t
    language_complete   : s = t is provable  iff  s and t accept the same guarded strings (Kozen, Smith)
    relational_complete : s = t is provable  iff  it holds in all algebras of relations
    fail_iff, failDec   : the same check, after the translation `T`, decides provability in FailKAT
                          (without try-catch, finitely many exceptions)
    incl_zero_hyps : the check with hypotheses  h = 0, such as Hoare triples

  Method.  Partial derivatives (Antimirov): `lf f e` lists the pairs (a, e') such that e can do the
  action a from states where the primitive tests have the truth values f, and continue as e'.
  `explore` searches for a simulation of the derivatives of s by sets of derivatives of t.
  That a simulation gives an inequality in EVERY KAT is `sim_sound`.  Its proof needs no matrices:
  `closure` solves a finite system of linear inequalities by eliminating one unknown at a time, and
  `least` shows that a term is the least solution of the system of its derivatives.

  No axioms beyond Lean's three, and nothing is trusted: the check runs in Lean's kernel.
-/
import FailKAT
namespace FailKAT
namespace Dec
open TOps
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-! ## Equality of terms, computable in the kernel -/
section eqb
variable {S P : Type} [DecidableEq S] [DecidableEq P]
def teq : Tst P → Tst P → Bool
  | .prim p, .prim q => decide (p = q)
  | .tt, .tt => true | .ff, .ff => true
  | .neg a, .neg b => teq a b
  | .and a b, .and c d => teq a c && teq b d
  | .or a b, .or c d => teq a c && teq b d
  | _, _ => false
theorem teq_iff : ∀ a b : Tst P, teq a b = true ↔ a = b := by
  intro a
  induction a with
  | prim | tt | ff => intro b; cases b <;> simp [teq]
  | neg a i => intro b; cases b <;> simp [teq, i]
  | and a a' i j => intro b; cases b <;> simp [teq, i, j]
  | or a a' i j => intro b; cases b <;> simp [teq, i, j]
def eqb : Tm S P Empty → Tm S P Empty → Bool
  | .act a, .act b => decide (a = b)
  | .tst a, .tst b => teq a b
  | .add a b, .add c d => eqb a c && eqb b d
  | .mul a b, .mul c d => eqb a c && eqb b d
  | .str a, .str b => eqb a b
  | _, _ => false
theorem eqb_iff : ∀ a b : Tm S P Empty, eqb a b = true ↔ a = b := by
  intro a
  induction a with
  | act => intro b; cases b <;> simp [eqb]
  | tst => intro b; cases b <;> simp [eqb, teq_iff]
  | fail e => exact e.elim
  | add a a' i j => intro b; cases b <;> simp [eqb, i, j]
  | mul a a' i j => intro b; cases b <;> simp [eqb, i, j]
  | str a i => intro b; cases b <;> simp [eqb, i]
instance : DecidableEq (Tm S P Empty) := fun a b => decidable_of_iff _ (eqb_iff a b)
end eqb

/-! ## Atoms and derivatives -/
section syn
variable {S P : Type}

/-- truth value of a test, given those of the primitive tests -/
def holds (f : P → Bool) : Tst P → Bool
  | .prim p => f p | .tt => true | .ff => false
  | .neg a => !holds f a | .and a b => holds f a && holds f b | .or a b => holds f a || holds f b
/-- can `e` stop at once? -/
def o (f : P → Bool) : Tm S P Empty → Bool
  | .act _ => false | .tst b => holds f b
  | .add s t => o f s || o f t | .mul s t => o f s && o f t | .str _ => true
/-- `r * t`, but `t` when `r` is 1 -/
def mk : Tm S P Empty → Tm S P Empty → Tm S P Empty
  | .tst .tt, t => t
  | r, t => .mul r t
/-- one-step derivatives -/
def lf (f : P → Bool) : Tm S P Empty → List (S × Tm S P Empty)
  | .act a => [(a, .one)] | .tst _ => []
  | .add s t => lf f s ++ lf f t
  | .mul s t => (lf f s).map (fun x => (x.1, mk x.2 t)) ++ if o f s then lf f t else []
  | .str s => (lf f s).map fun x => (x.1, mk x.2 (.str s))
/-- all derivatives, after one or more steps -/
def dv : Tm S P Empty → List (Tm S P Empty)
  | .act _ => [.one] | .tst _ => []
  | .add s t => dv s ++ dv t
  | .mul s t => (dv s).map (mk · t) ++ dv t
  | .str s => (dv s).map (mk · (.str s))
/-- primitive tests that occur -/
def prT : Tst P → List P
  | .prim p => [p] | .tt => [] | .ff => [] | .neg a => prT a
  | .and a b => prT a ++ prT b | .or a b => prT a ++ prT b
def pr : Tm S P Empty → List P
  | .act _ => [] | .tst b => prT b
  | .add s t => pr s ++ pr t | .mul s t => pr s ++ pr t | .str s => pr s

theorem mk_cases (r t : Tm S P Empty) : (r = .one ∧ mk r t = t) ∨ mk r t = .mul r t := by
  unfold mk; split
  · exact .inl ⟨rfl, rfl⟩
  · exact .inr rfl
theorem o_mk (f : P → Bool) (r t : Tm S P Empty) : o f (mk r t) = (o f r && o f t) := by
  rcases mk_cases r t with ⟨rfl, h⟩ | h <;> rw [h] <;> simp [o, holds]
theorem lf_mk (f : P → Bool) (r t : Tm S P Empty) :
    lf f (mk r t) = (lf f r).map (fun x => (x.1, mk x.2 t)) ++ if o f r then lf f t else [] := by
  rcases mk_cases r t with ⟨rfl, h⟩ | h <;> rw [h] <;> simp [lf, o, holds]
theorem pr_mk (r t : Tm S P Empty) {p : P} (h : p ∈ pr (mk r t)) : p ∈ pr r ∨ p ∈ pr t := by
  rcases mk_cases r t with ⟨rfl, e⟩ | e <;> rw [e] at h
  · exact .inr h
  · simpa [pr] using h
theorem lf_dv (f : P → Bool) : ∀ e : Tm S P Empty, ∀ x ∈ lf f e, x.2 ∈ dv e := by
  intro e
  induction e with
  | act a => intro x h; simp [lf] at h; subst h; simp [dv]
  | tst b => intro x h; simp [lf] at h
  | fail e => exact e.elim
  | add s t i j =>
    intro x h; simp only [lf, List.mem_append] at h; simp only [dv, List.mem_append]
    exact h.imp (i x) (j x)
  | mul s t i j =>
    intro x h; simp only [lf, List.mem_append, List.mem_map] at h
    simp only [dv, List.mem_append, List.mem_map]
    rcases h with ⟨y, hy, rfl⟩ | h
    · exact .inl ⟨_, i y hy, rfl⟩
    · split at h
      · exact .inr (j x h)
      · cases h
  | str s i =>
    intro x h; simp only [lf, List.mem_map] at h; simp only [dv, List.mem_map]
    obtain ⟨y, hy, rfl⟩ := h; exact ⟨_, i y hy, rfl⟩
/-- the set of derivatives is closed -/
theorem dv_closed (f : P → Bool) : ∀ e : Tm S P Empty, ∀ r ∈ dv e, ∀ x ∈ lf f r, x.2 ∈ dv e := by
  intro e
  induction e with
  | act a => intro r hr x h; simp [dv] at hr; subst hr; simp [lf] at h
  | tst b => intro r hr; simp [dv] at hr
  | fail e => exact e.elim
  | add s t i j =>
    intro r hr x h; simp only [dv, List.mem_append] at hr ⊢
    exact hr.imp (fun q => i r q x h) (fun q => j r q x h)
  | mul s t i j =>
    intro r hr x h; simp only [dv, List.mem_append, List.mem_map] at hr ⊢
    rcases hr with ⟨r', hr, rfl⟩ | hr
    · rw [lf_mk] at h; simp only [List.mem_append, List.mem_map] at h
      rcases h with ⟨y, hy, rfl⟩ | h
      · exact .inl ⟨_, i r' hr y hy, rfl⟩
      · split at h
        · exact .inr (lf_dv f t x h)
        · cases h
    · exact .inr (j r hr x h)
  | str s i =>
    intro r hr x h; simp only [dv, List.mem_map] at hr ⊢
    obtain ⟨r', hr, rfl⟩ := hr
    rw [lf_mk] at h; simp only [List.mem_append, List.mem_map] at h
    rcases h with ⟨y, hy, rfl⟩ | h
    · exact ⟨_, i r' hr y hy, rfl⟩
    · split at h
      · simp only [lf, List.mem_map] at h
        obtain ⟨y, hy, rfl⟩ := h; exact ⟨_, lf_dv f s y hy, rfl⟩
      · cases h
theorem dv_pr : ∀ e : Tm S P Empty, ∀ r ∈ dv e, ∀ p ∈ pr r, p ∈ pr e := by
  intro e
  induction e with
  | act a => intro r hr p h; simp [dv] at hr; subst hr; simp [pr, prT] at h
  | tst b => intro r hr; simp [dv] at hr
  | fail e => exact e.elim
  | add s t i j =>
    intro r hr p h; simp only [dv, List.mem_append] at hr; simp only [pr, List.mem_append]
    exact hr.imp (fun q => i r q p h) (fun q => j r q p h)
  | mul s t i j =>
    intro r hr p h; simp only [dv, List.mem_append, List.mem_map] at hr
    simp only [pr, List.mem_append]
    rcases hr with ⟨r', hr, rfl⟩ | hr
    · exact (pr_mk _ _ h).imp (i r' hr p) id
    · exact .inr (j r hr p h)
  | str s i =>
    intro r hr p h; simp only [dv, List.mem_map] at hr
    obtain ⟨r', hr, rfl⟩ := hr
    exact (pr_mk _ _ h).elim (i r' hr p) id

theorem holds_congr {f g : P → Bool} : ∀ b : Tst P, (∀ p ∈ prT b, f p = g p) → holds f b = holds g b := by
  intro b
  induction b with
  | prim p => intro h; exact h p (by simp [prT])
  | tt | ff => intro _; rfl
  | neg a i => intro h; simp only [holds, i h]
  | and a b i j | or a b i j =>
    intro h; simp only [prT, List.mem_append] at h
    simp only [holds, i fun p q => h p (.inl q), j fun p q => h p (.inr q)]
theorem o_congr {f g : P → Bool} : ∀ e : Tm S P Empty, (∀ p ∈ pr e, f p = g p) → o f e = o g e := by
  intro e
  induction e with
  | act | str => intro _; rfl
  | tst b => exact holds_congr b
  | fail e => exact e.elim
  | add a b i j | mul a b i j =>
    intro h; simp only [pr, List.mem_append] at h
    simp only [o, i fun p q => h p (.inl q), j fun p q => h p (.inr q)]
theorem lf_congr {f g : P → Bool} : ∀ e : Tm S P Empty, (∀ p ∈ pr e, f p = g p) → lf f e = lf g e := by
  intro e
  induction e with
  | act | tst => intro _; rfl
  | fail e => exact e.elim
  | str a i => intro h; simp only [lf, i h]
  | add a b i j =>
    intro h; simp only [pr, List.mem_append] at h
    simp only [lf, i fun p q => h p (.inl q), j fun p q => h p (.inr q)]
  | mul a b i j =>
    intro h; simp only [pr, List.mem_append] at h
    simp only [lf, i fun p q => h p (.inl q), j fun p q => h p (.inr q),
      o_congr a fun p q => h p (.inl q)]

/-- an atom: a truth value for each primitive test in a list -/
abbrev At (P : Type) := List (P × Bool)
def atoms : List P → List (At P)
  | [] => [[]]
  | p :: ps => (atoms ps).flatMap fun α => [(p, true) :: α, (p, false) :: α]
def look [DecidableEq P] : At P → P → Bool
  | [], _ => false
  | (q, b) :: α, p => if q = p then b else look α p
theorem mem_atoms {p : P} {ps : List P} {α : At P} :
    α ∈ atoms (p :: ps) ↔ ∃ β ∈ atoms ps, ∃ b, α = (p, b) :: β := by
  simp only [atoms, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨β, h, e | e⟩ <;> exact ⟨β, h, _, e⟩
  · rintro ⟨β, h, b, e⟩; exact ⟨β, h, by cases b <;> simp [e]⟩
theorem keys : ∀ (ps : List P) (α), α ∈ atoms ps → α.map Prod.fst = ps
  | [], α, h => by simp [atoms] at h; subst h; rfl
  | p :: ps, α, h => by
      obtain ⟨β, g, b, rfl⟩ := mem_atoms.1 h; simp [keys ps β g]
theorem restrict_mem (f : P → Bool) : ∀ ps : List P, ps.map (fun p => (p, f p)) ∈ atoms ps
  | [] => by simp [atoms]
  | p :: ps => mem_atoms.2 ⟨_, restrict_mem f ps, f p, rfl⟩
theorem look_restrict [DecidableEq P] (f : P → Bool) :
    ∀ (ps : List P) (p), p ∈ ps → look (ps.map fun p => (p, f p)) p = f p
  | q :: ps, p, h => by
      simp only [List.map, look]
      split
      · rename_i e; rw [e]
      · rename_i e
        exact look_restrict f ps p ((List.mem_cons.1 h).resolve_left fun h => e h.symm)
end syn

/-! ## Values in a KAT -/
section alg
variable {K B : Type} [TOps B] [KAT K B]

def sm : List K → K
  | [] => 0
  | x :: l => x + sm l
theorem z_le (a : K) : 0 ≼ a := z_add a
theorem sm_le {w : K} : ∀ {l : List K}, (∀ x ∈ l, x ≼ w) → sm l ≼ w
  | [], _ => z_le w
  | x :: l, h => add_le (h x (by simp)) (sm_le fun y hy => h y (by simp [hy]))
theorem le_sm {x : K} : ∀ {l : List K}, x ∈ l → x ≼ sm l
  | y :: l, h => by
      rcases List.mem_cons.1 h with rfl | h
      · exact le_add_l _ _
      · exact le_trans (le_sm h) (le_add_r _ _)
theorem mul_sm_le {c w : K} : ∀ {l : List K}, (∀ x ∈ l, c * x ≼ w) → c * sm l ≼ w
  | [], _ => by show c * (0 : K) ≼ w; rw [mul_z]; exact z_le w
  | x :: l, h => by
      show c * (x + sm l) ≼ w
      rw [mul_add]; exact add_le (h x (by simp)) (mul_sm_le fun y hy => h y (by simp [hy]))
theorem sm_mul_le {c w : K} : ∀ {l : List K}, (∀ x ∈ l, x * c ≼ w) → sm l * c ≼ w
  | [], _ => by show (0 : K) * c ≼ w; rw [z_mul]; exact z_le w
  | x :: l, h => by
      show (x + sm l) * c ≼ w
      rw [add_mul]; exact add_le (h x (by simp)) (sm_mul_le fun y hy => h y (by simp [hy]))

/-- **Solving finite linear systems.**  `N` is the transitive closure of the matrix `M` through
    the unknowns in `l`, and it is the least one, for rows and for columns. -/
theorem closure {Q : Type} (M : Q → Q → K) : ∀ l : List Q, ∃ N : Q → Q → K,
    (∀ i j, M i j ≼ N i j) ∧ (∀ k ∈ l, ∀ i j, N i k * N k j ≼ N i j) ∧
    (∀ x : Q → K, (∀ i j, x i * M i j ≼ x j) → ∀ i j, x i * N i j ≼ x j) ∧
    (∀ x : Q → K, (∀ i j, M i j * x j ≼ x i) → ∀ i j, N i j * x j ≼ x i)
  | [] => ⟨M, fun _ _ => le_refl _, fun k h => by simp at h, fun _ h => h, fun _ h => h⟩
  | k :: l => by
      obtain ⟨N, h1, h2, h3, h4⟩ := closure M l
      let s := star (N k k)
      have ks : N k k * s ≼ s := mul_star_le _
      have sk : s * N k k ≼ s := star_l (add_le (le_star _) (mul_star_le _))
      have ss : s * s ≼ s := star_star_le _
      have s1 : 1 ≼ s := one_le_star _
      -- a product around `s` is below `N i k * s * N k j`
      refine ⟨fun i j => N i j + N i k * (s * N k j), fun i j => le_trans (h1 i j) (le_add_l _ _),
        ?_, ?_, ?_⟩
      · intro m hm i j
        have A : ∀ i, N i k + N i k * (s * N k k) ≼ N i k * s := fun i => by
          refine add_le ?_ (mul_le_l _ sk)
          have := mul_le_l (N i k) s1; rwa [mul_o] at this
        have B : ∀ j, N k j + N k k * (s * N k j) ≼ s * N k j := fun j => by
          refine add_le ?_ ?_
          · have := mul_le_r (N k j) s1; rwa [o_mul] at this
          · rw [← mul_assoc]; exact mul_le_r _ ks
        rcases List.mem_cons.1 hm with rfl | hm
        · refine le_trans (mul_le (A i) (B j)) (le_trans ?_ (le_add_r _ _))
          rw [mul_assoc, ← mul_assoc s s]; exact mul_le_l _ (mul_le_r _ ss)
        · show (N i m + N i k * (s * N k m)) * (N m j + N m k * (s * N k j)) ≼ _
          rw [add_mul, mul_add, mul_add]
          refine add_le (add_le (le_trans (h2 m hm i j) (le_add_l _ _)) ?_)
            (le_trans ?_ (le_add_r _ _))
          · refine le_trans ?_ (le_add_r _ _)
            rw [← mul_assoc]; exact mul_le_r _ (h2 m hm i k)
          · refine add_le ?_ ?_
            · rw [mul_assoc, mul_assoc]; exact mul_le_l _ (mul_le_l _ (h2 m hm k j))
            · have e : N i k * (s * N k m) * (N m k * (s * N k j))
                  = N i k * (s * (N k m * N m k) * (s * N k j)) := by simp only [mul_assoc]
              rw [e]
              refine mul_le_l _ (le_trans (mul_le_r _ (mul_le_l s (h2 m hm k k))) ?_)
              rw [← mul_assoc]
              exact mul_le_r _ (le_trans (mul_le_r _ sk) ss)
      · intro x h i j
        have h := h3 x h
        show x i * (N i j + N i k * (s * N k j)) ≼ x j
        rw [mul_add]
        refine add_le (h i j) ?_
        have a : x k * s ≼ x k := star_r (add_le (le_refl _) (h k k))
        rw [← mul_assoc, ← mul_assoc]
        exact le_trans (mul_le_r _ (le_trans (mul_le_r _ (h i k)) a)) (h k j)
      · intro x h i j
        have h := h4 x h
        show (N i j + N i k * (s * N k j)) * x j ≼ x i
        rw [add_mul]
        refine add_le (h i j) ?_
        have a : s * x k ≼ x k := star_l (add_le (le_refl _) (h k k))
        rw [mul_assoc, mul_assoc]
        exact le_trans (mul_le_l _ (le_trans (mul_le_l _ (h k j)) a)) (h i k)

variable {S P : Type} (va : S → K) (vp : P → B)
/-- the value of a term (the same as `ev`, see `val_ev`) -/
def val : Tm S P Empty → K
  | .act a => va a | .tst b => KAT.ι (evT vp b)
  | .add s t => val s + val t | .mul s t => val s * val t | .str s => star (val s)
theorem val_ev (t : Tm S P Empty) : ev va vp t = val va vp t := by
  induction t with
  | act | tst => rfl
  | fail e => exact e.elim
  | add _ _ i j => simp only [ev, val, i, j]
  | mul _ _ i j => simp only [ev, val, i, j]
  | str _ i => simp only [ev, val, i]
theorem val_one : val va vp (.one : Tm S P Empty) = 1 := KAT.ι_tt
theorem val_mk (r t : Tm S P Empty) : val va vp (mk r t) = val va vp r * val va vp t := by
  rcases mk_cases r t with ⟨rfl, h⟩ | h <;> rw [h]
  · rw [val_one, o_mul]
  · rfl

/-- the test that an atom stands for -/
def atT : At P → B
  | [] => tt
  | (p, b) :: α => and (cond b (vp p) (neg (vp p))) (atT α)
abbrev aV (α : At P) : K := KAT.ι (atT vp α)
theorem aV_idem (α : At P) : (aV vp α : K) * aV vp α = aV vp α := ok_ok _
theorem test_le_one (b : B) : (KAT.ι b : K) ≼ 1 := by
  rw [show (1 : K) = KAT.ι b + KAT.ι (neg b) from (KAT.ι_em b).symm]; exact le_add_l _ _
theorem aV_le (α : At P) (x : K) : aV vp α * x ≼ x := by
  have := mul_le_r x (test_le_one (K := K) (atT vp α)); rwa [o_mul] at this
theorem cover {z w : K} : ∀ ps : List P, (∀ α ∈ atoms ps, aV vp α * z ≼ w) → z ≼ w
  | [], h => by
      have := h [] (by simp [atoms])
      rwa [show (aV vp ([] : At P) : K) = 1 from KAT.ι_tt, o_mul] at this
  | p :: ps, h => by
      refine cover ps fun α hα => ?_
      have a := h _ (mem_atoms.2 ⟨α, hα, true, rfl⟩)
      have b := h _ (mem_atoms.2 ⟨α, hα, false, rfl⟩)
      have e : ∀ c, (aV vp ((p, c) :: α) : K) = KAT.ι (cond c (vp p) (neg (vp p))) * aV vp α :=
        fun c => KAT.ι_and _ _
      rw [e, mul_assoc] at a b
      have := add_le a b
      rw [← add_mul] at this
      have em : (KAT.ι (cond true (vp p) (neg (vp p))) : K)
          + KAT.ι (cond false (vp p) (neg (vp p))) = 1 := KAT.ι_em (vp p)
      rwa [em, o_mul] at this
theorem disj : ∀ (ps : List P) (α β : At P), α ∈ atoms ps → β ∈ atoms ps → α ≠ β →
    (aV vp α : K) * aV vp β = 0
  | [], α, β, h, g, n => by simp [atoms] at h g; exact (n (h.trans g.symm)).elim
  | p :: ps, α, β, h, g, n => by
      obtain ⟨α, h', a, rfl⟩ := mem_atoms.1 h
      obtain ⟨β, g', b, rfl⟩ := mem_atoms.1 g
      have e : ∀ c (α : At P), (aV vp ((p, c) :: α) : K)
        = KAT.ι (cond c (vp p) (neg (vp p))) * aV vp α := fun c α => KAT.ι_and _ _
      by_cases hab : a = b
      · subst hab
        have := disj ps α β h' g' fun e => n (by rw [e])
        rw [e, e, mul_assoc, KAT.ι_comm (cond a (vp p) (neg (vp p))) (atT vp β),
          ← mul_assoc (aV vp α), this, z_mul, mul_z]
      · have q : (KAT.ι (cond a (vp p) (neg (vp p))) : K) * KAT.ι (cond b (vp p) (neg (vp p))) = 0 := by
          cases a <;> cases b <;> first | exact (hab rfl).elim | exact KAT.ι_nc _ | exact flt_ok _
        rw [e, e, KAT.ι_comm (cond a (vp p) (neg (vp p))) (atT vp α), mul_assoc,
          ← mul_assoc (KAT.ι (cond a (vp p) (neg (vp p)))), q, z_mul, mul_z]

variable [DecidableEq P]
theorem at_neg {x : K} {b : B} (h : x * KAT.ι b = x) : x * KAT.ι (neg b) = 0 := by
  rw [← h, mul_assoc, KAT.ι_nc]; exact mul_z x
theorem at_pos {x : K} {b : B} (h : x * KAT.ι b = 0) : x * KAT.ι (neg b) = x := by
  have : x * (KAT.ι b + KAT.ι (neg b)) = x := by rw [KAT.ι_em]; exact mul_o x
  rwa [mul_add, h, z_add] at this
theorem at_prim : ∀ (α : At P) (p : P), p ∈ α.map Prod.fst →
    (aV vp α : K) * KAT.ι (cond (look α p) (vp p) (neg (vp p))) = aV vp α
  | (q, b) :: α, p, h => by
      have e : (aV vp ((q, b) :: α) : K) = KAT.ι (cond b (vp q) (neg (vp q))) * aV vp α :=
        KAT.ι_and _ _
      rw [e]; simp only [look]
      by_cases hq : q = p
      · subst hq; rw [if_pos rfl, mul_assoc, KAT.ι_comm (atT vp α), ← mul_assoc]
        exact congrArg (· * _) (ok_ok _)
      · rw [if_neg hq, mul_assoc, at_prim α p]
        simp only [List.map, List.mem_cons] at h
        exact h.resolve_left fun h => hq h.symm
/-- an atom decides every test over its primitive tests -/
theorem at_tst (α : At P) : ∀ b : Tst P, (∀ p ∈ prT b, p ∈ α.map Prod.fst) →
    (aV vp α : K) * KAT.ι (evT vp b) = cond (holds (look α) b) (aV vp α) 0 := by
  intro b
  induction b with
  | prim p =>
    intro h
    have := at_prim (K := K) vp α p (h p (by simp [prT]))
    simp only [holds, evT]
    cases e : look α p with
    | true => rw [e] at this; exact this
    | false =>
      rw [e] at this
      have this : (aV vp α : K) * KAT.ι (neg (vp p)) = aV vp α := this
      rw [← this, mul_assoc]
      exact (congrArg _ (flt_ok (M := K) (vp p))).trans (mul_z _)
  | tt => intro _; simp only [holds, evT]; exact (congrArg _ KAT.ι_tt).trans (mul_o _)
  | ff => intro _; simp only [holds, evT]; exact (congrArg _ KAT.ι_ff).trans (mul_z _)
  | neg a i =>
    intro h
    have i := i h
    simp only [holds, evT]
    cases e : holds (look α) a with
    | true => rw [e] at i; exact at_neg i
    | false => rw [e] at i; exact at_pos i
  | and a b i j =>
    intro h; simp only [prT, List.mem_append] at h
    have i := i fun p q => h p (.inl q)
    have j := j fun p q => h p (.inr q)
    simp only [holds, evT]; rw [KAT.ι_and, ← mul_assoc, i]
    cases e : holds (look α) a with
    | true => simpa using j
    | false => simp [z_mul]
  | or a b i j =>
    intro h; simp only [prT, List.mem_append] at h
    have i := i fun p q => h p (.inl q)
    have j := j fun p q => h p (.inr q)
    simp only [holds, evT]; rw [KAT.ι_or, mul_add, i, j]
    cases holds (look α) a <;> cases holds (look α) b <;> simp [z_add, add_z, add_idem]

/-! ### Every term is above its derivatives ... -/
variable {ps : List P}
theorem out_le {α : At P} (hα : α ∈ atoms ps) : ∀ e : Tm S P Empty, (∀ p ∈ pr e, p ∈ ps) →
    o (look α) e = true → (aV vp α : K) ≼ val va vp e := by
  intro e
  induction e with
  | act a => intro _ h; simp [o] at h
  | fail e => exact e.elim
  | tst b =>
    intro hp h
    have := at_tst (K := K) vp α b (by rw [keys ps α hα]; exact hp)
    rw [show holds (look α) b = true from h] at this
    have := (congrArg (· ≼ KAT.ι (evT vp b)) this).mp (aV_le vp α _); exact this
  | str s i => intro _ _; exact le_trans (test_le_one _) (one_le_star _)
  | add s t i j =>
    intro hp h; simp only [pr, List.mem_append] at hp; simp only [o, Bool.or_eq_true] at h
    rcases h with h | h
    · exact le_trans (i (fun p q => hp p (.inl q)) h) (le_add_l _ _)
    · exact le_trans (j (fun p q => hp p (.inr q)) h) (le_add_r _ _)
  | mul s t i j =>
    intro hp h; simp only [pr, List.mem_append] at hp; simp only [o, Bool.and_eq_true] at h
    rw [← aV_idem]
    exact mul_le (i (fun p q => hp p (.inl q)) h.1) (j (fun p q => hp p (.inr q)) h.2)
theorem der_le {α : At P} (hα : α ∈ atoms ps) : ∀ e : Tm S P Empty, (∀ p ∈ pr e, p ∈ ps) →
    ∀ x ∈ lf (look α) e, aV vp α * (va x.1 * val va vp x.2) ≼ val va vp e := by
  intro e
  induction e with
  | act a =>
    intro _ x h; simp [lf] at h; subst h
    show aV vp α * (va a * val va vp .one) ≼ va a
    rw [val_one, mul_o]; exact aV_le vp α _
  | fail e => exact e.elim
  | tst b => intro _ x h; simp [lf] at h
  | add s t i j =>
    intro hp x h; simp only [pr, List.mem_append] at hp; simp only [lf, List.mem_append] at h
    rcases h with h | h
    · exact le_trans (i (fun p q => hp p (.inl q)) x h) (le_add_l _ _)
    · exact le_trans (j (fun p q => hp p (.inr q)) x h) (le_add_r _ _)
  | mul s t i j =>
    intro hp x h; simp only [pr, List.mem_append] at hp
    simp only [lf, List.mem_append, List.mem_map] at h
    rcases h with ⟨y, hy, rfl⟩ | h
    · have := mul_le_r (val va vp t) (i (fun p q => hp p (.inl q)) y hy)
      rw [mul_assoc, mul_assoc] at this
      rw [val_mk]; exact this
    · split at h
      · rename_i hs
        rw [← aV_idem, mul_assoc]
        exact mul_le (out_le va vp hα s (fun p q => hp p (.inl q)) hs) (j (fun p q => hp p (.inr q)) x h)
      · cases h
  | str s i =>
    intro hp x h
    simp only [lf, List.mem_map] at h
    obtain ⟨y, hy, rfl⟩ := h
    have := mul_le_r (star (val va vp s)) (i hp y hy)
    rw [mul_assoc, mul_assoc] at this
    rw [val_mk]; exact le_trans this (mul_star_le _)

/-! ### ... and the least such thing -/
/-- **A term is the least solution of the system of its derivatives.** -/
theorem least : ∀ (e : Tm S P Empty), (∀ p ∈ pr e, p ∈ ps) → ∀ (y : Tm S P Empty → K) (z : K),
    (∀ r ∈ dv e, ∀ β ∈ atoms ps, (o (look β) r = true → aV vp β * z ≼ y r) ∧
      ∀ x ∈ lf (look β) r, aV vp β * (va x.1 * y x.2) ≼ y r) →
    ∀ α ∈ atoms ps, ∀ w : K, (o (look α) e = true → aV vp α * z ≼ w) →
      (∀ x ∈ lf (look α) e, aV vp α * (va x.1 * y x.2) ≼ w) → aV vp α * (val va vp e * z) ≼ w := by
  intro e
  induction e with
  | act a =>
    intro _ y z H α hα w _ h
    have : z ≼ y .one := cover vp ps fun β hβ => (H .one (by simp [dv]) β hβ).1 (by simp [o, holds])
    exact le_trans (mul_le_l _ (mul_le_l _ this)) (h (a, .one) (by simp [lf]))
  | tst b =>
    intro hp y z H α hα w h _
    show aV vp α * (KAT.ι (evT vp b) * z) ≼ w
    rw [← mul_assoc, at_tst vp α b (by rw [keys ps α hα]; exact hp)]
    cases e : holds (look α) b with
    | true => exact h e
    | false => exact (z_mul z).symm ▸ z_le w
  | fail e => exact e.elim
  | add s t i j =>
    intro hp y z H α hα w h g
    simp only [pr, List.mem_append] at hp
    simp only [dv, List.mem_append] at H; simp only [lf, List.mem_append] at g
    simp only [o, Bool.or_eq_true] at h
    show aV vp α * ((val va vp s + val va vp t) * z) ≼ w
    rw [add_mul, mul_add]
    exact add_le
      (i (fun p q => hp p (.inl q)) y z (fun r hr => H r (.inl hr)) α hα w (fun q => h (.inl q)) fun x hx => g x (.inl hx))
      (j (fun p q => hp p (.inr q)) y z (fun r hr => H r (.inr hr)) α hα w (fun q => h (.inr q)) fun x hx => g x (.inr hx))
  | mul s t i j =>
    intro hp y z H α hα w h g
    simp only [pr, List.mem_append] at hp
    simp only [dv, List.mem_append, List.mem_map] at H
    simp only [lf, List.mem_append, List.mem_map] at g
    simp only [o, Bool.and_eq_true] at h
    have J := j (fun p q => hp p (.inr q)) y z fun r hr => H r (.inr hr)
    show aV vp α * (val va vp s * val va vp t * z) ≼ w
    rw [mul_assoc]
    refine i (fun p q => hp p (.inl q)) (fun r => y (mk r t)) (val va vp t * z) ?_ α hα w ?_ ?_
    · intro r hr β hβ
      have q := H (mk r t) (.inl ⟨r, hr, rfl⟩) β hβ
      rw [o_mk, lf_mk] at q
      refine ⟨fun hr => J β hβ _ (fun ht => q.1 (by rw [hr, ht]; rfl)) fun x hx => q.2 x ?_,
        fun x hx => q.2 (x.1, mk x.2 t) (List.mem_append.2 (.inl (List.mem_map.2 ⟨x, hx, rfl⟩)))⟩
      rw [hr]; exact List.mem_append.2 (.inr hx)
    · intro hs
      refine J α hα w (fun ht => h ⟨hs, ht⟩) fun x hx => g x (.inr ?_)
      rw [hs]; exact hx
    · intro x hx; exact g (x.1, mk x.2 t) (.inl ⟨x, hx, rfl⟩)
  | str s i =>
    intro hp y z H α hα w h g
    simp only [dv, List.mem_map] at H; simp only [lf, List.mem_map] at g
    let X : K := sm ((atoms ps).flatMap fun β =>
      (aV vp β * z) :: (lf (look β) s).map fun x => aV vp β * (va x.1 * y (mk x.2 (.str s))))
    have X1 : ∀ β ∈ atoms ps, aV vp β * z ≼ X := fun β hβ =>
      le_sm (List.mem_flatMap.2 ⟨β, hβ, by simp⟩)
    have X2 : ∀ β ∈ atoms ps, ∀ x ∈ lf (look β) s, aV vp β * (va x.1 * y (mk x.2 (.str s))) ≼ X :=
      fun β hβ x hx => le_sm (List.mem_flatMap.2 ⟨β, hβ, by
        simp only [List.mem_cons, List.mem_map]; exact .inr ⟨x, hx, rfl⟩⟩)
    have X3 : ∀ β ∈ atoms ps, ∀ u : K, aV vp β * z ≼ u →
        (∀ x ∈ lf (look β) s, aV vp β * (va x.1 * y (mk x.2 (.str s))) ≼ u) → aV vp β * X ≼ u := by
      intro β hβ u h1 h2
      refine mul_sm_le fun c hc => ?_
      obtain ⟨γ, hγ, hc⟩ := List.mem_flatMap.1 hc
      by_cases e : β = γ
      · subst e
        rcases List.mem_cons.1 hc with rfl | hc
        · rw [← mul_assoc, aV_idem]; exact h1
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hc
          rw [← mul_assoc, aV_idem]; exact h2 x hx
      · have d := disj (K := K) vp ps β γ hβ hγ e
        have : ∃ c', c = aV vp γ * c' := by
          rcases List.mem_cons.1 hc with rfl | hc
          · exact ⟨_, rfl⟩
          · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hc; exact ⟨_, rfl⟩
        obtain ⟨c', rfl⟩ := this
        rw [← mul_assoc, d, z_mul]; exact z_le u
    have key : star (val va vp s) * z ≼ X := by
      refine star_l (add_le (cover vp ps X1) (cover vp ps fun β hβ => ?_))
      refine i hp (fun r => y (mk r (.str s))) X ?_ β hβ X (fun _ => aV_le vp β X) (X2 β hβ)
      intro r hr γ hγ
      have q := H (mk r (.str s)) ⟨r, hr, rfl⟩ γ hγ
      rw [o_mk, lf_mk] at q
      refine ⟨fun hr => X3 γ hγ _ (q.1 (by rw [hr]; rfl)) fun x hx => q.2 (x.1, mk x.2 (.str s)) ?_,
        fun x hx => q.2 (x.1, mk x.2 (.str s)) (List.mem_append.2 (.inl (List.mem_map.2 ⟨x, hx, rfl⟩)))⟩
      rw [hr]; exact List.mem_append.2 (.inr (List.mem_map.2 ⟨x, hx, rfl⟩))
    exact le_trans (mul_le_l _ key) (X3 α hα w (h rfl) fun x hx => g _ ⟨x, hx, rfl⟩)

/-! ## Simulations give inequalities in every KAT -/
abbrev Node (S P : Type) := Tm S P Empty × List (Tm S P Empty)
/-- `C` relates terms to sets of terms that can do whatever they can -/
structure Sim (ps : List P) (C : List (Node S P)) : Prop where
  prims : ∀ i ∈ C, ∀ q ∈ i.2, ∀ p ∈ pr q, p ∈ ps
  out : ∀ i ∈ C, ∀ α ∈ atoms ps, o (look α) i.1 = true → ∃ q ∈ i.2, o (look α) q = true
  step : ∀ i ∈ C, ∀ α ∈ atoms ps, ∀ x ∈ lf (look α) i.1, ∃ F, (x.2, F) ∈ C ∧
    ∀ q' ∈ F, ∃ q ∈ i.2, (x.1, q') ∈ lf (look α) q

open Classical in
/-- **Theorem.** If a simulation relates `e` to the set `F`, then `e ≤ ΣF` in every KAT. -/
theorem sim_sound {C : List (Node S P)} (H : Sim ps C) {e : Tm S P Empty} {F : List (Tm S P Empty)}
    (he : (e, F) ∈ C) (hp : ∀ p ∈ pr e, p ∈ ps) :
    val va vp e ≼ sm (F.map (val va vp)) := by
  -- the system of the derivatives of `e`, and that of the simulation
  let MA : Tm S P Empty → Tm S P Empty → K := fun r r' =>
    sm ((atoms ps).flatMap fun α => (lf (look α) r).map fun x =>
      if x.2 = r' then aV vp α * va x.1 else 0)
  let rel (i j : Node S P) (α : At P) (x : S × Tm S P Empty) : Prop :=
    i ∈ C ∧ x.2 = j.1 ∧ ∀ q' ∈ j.2, ∃ q ∈ i.2, (x.1, q') ∈ lf (look α) q
  let MC : Node S P → Node S P → K := fun i j =>
    sm ((atoms ps).flatMap fun α => (lf (look α) i.1).map fun x =>
      if rel i j α x then aV vp α * va x.1 else 0)
  obtain ⟨NA, a1, a2, a3, _⟩ := closure MA (e :: dv e)
  obtain ⟨NC, c1, c2, _, c4⟩ := closure MC C
  let V : Node S P → K := fun i => sm (i.2.map (val va vp))
  let i0 : Node S P := (e, F)
  -- sets of terms solve the system of the simulation
  have hV : ∀ i j, NC i j * V j ≼ V i := by
    refine c4 V fun i j => sm_mul_le fun c hc => ?_
    obtain ⟨α, hα, hc⟩ := List.mem_flatMap.1 hc
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hc
    split
    · rename_i h
      refine mul_sm_le fun c hc => ?_
      obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hc
      obtain ⟨q, hq, hl⟩ := h.2.2 q' hq'
      rw [mul_assoc]
      exact le_trans (der_le va vp hα q (H.prims i h.1 q hq) _ hl) (le_sm (List.mem_map.2 ⟨q, hq, rfl⟩))
    · rw [z_mul]; exact z_le _
  have outV : ∀ i ∈ C, ∀ α ∈ atoms ps, o (look α) i.1 = true → (aV vp α : K) ≼ V i := by
    intro i hi α hα h
    obtain ⟨q, hq, h⟩ := H.out i hi α hα h
    exact le_trans (out_le va vp hα q (H.prims i hi q hq) h) (le_sm (List.mem_map.2 ⟨q, hq, rfl⟩))
  -- paths in the derivatives of `e` are covered by paths in the simulation
  let I0 : Node S P → K := fun j => if j = i0 then 1 else 0
  let R : Tm S P Empty → K := fun r =>
    sm (C.map fun j => if j.1 = r then I0 j + NC i0 j else 0)
  have hR : ∀ r r', R r * NA r r' ≼ R r' := by
    refine a3 R fun r r' => sm_mul_le fun c hc => ?_
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hc
    split
    · rename_i hr; subst hr
      refine mul_sm_le fun c hc => ?_
      obtain ⟨α, hα, hc⟩ := List.mem_flatMap.1 hc
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hc
      split
      · rename_i hr; subst hr
        obtain ⟨F', hF, hs⟩ := H.step j hj α hα x hx
        let j' : Node S P := (x.2, F')
        have m : aV vp α * va x.1 ≼ NC j j' := by
          refine le_trans ?_ (c1 j j')
          have rr : rel j j' α x := ⟨hj, rfl, hs⟩
          refine le_sm (List.mem_flatMap.2 ⟨α, hα, List.mem_map.2 ⟨x, hx, ?_⟩⟩)
          exact if_pos rr
        have t : NC i0 j' ≼ R x.2 := by
          refine le_trans (le_add_r (I0 j') _) (le_sm (List.mem_map.2 ⟨j', hF, ?_⟩))
          exact if_pos rfl
        refine le_trans ?_ t
        rw [add_mul]
        refine add_le ?_ (le_trans (mul_le_l _ m) (c2 j hj i0 j'))
        show (if j = i0 then (1 : K) else 0) * _ ≼ _
        split
        · rename_i h; rw [o_mul]; rw [h] at m; exact m
        · rw [z_mul]; exact z_le _
      · rw [mul_z]; exact z_le _
    · rw [z_mul]; exact z_le _
  have hR1 : (1 : K) ≼ R e := by
    have a : (1 : K) = I0 i0 := (if_pos rfl).symm
    refine le_trans (le_trans (a ▸ le_refl (1 : K)) (le_add_l (I0 i0) (NC i0 i0))) (le_sm (List.mem_map.2 ⟨i0, he, ?_⟩))
    exact if_pos rfl
  -- `e` is below the least solution of its own system
  let out : Tm S P Empty → K := fun r =>
    sm ((atoms ps).map fun α => if o (look α) r = true then aV vp α else 0)
  have out1 : ∀ r, ∀ α ∈ atoms ps, o (look α) r = true → (aV vp α : K) ≼ out r := fun r α hα h =>
    le_sm (List.mem_map.2 ⟨α, hα, if_pos h⟩)
  let Y : Tm S P Empty → K := fun r => out r + sm ((e :: dv e).map fun r' => NA r r' * out r')
  have pre : ∀ r, ∀ β ∈ atoms ps, ∀ x ∈ lf (look β) r, x.2 ∈ dv e →
      aV vp β * (va x.1 * Y x.2) ≼ Y r := by
    intro r β hβ x hx hd
    have m : aV vp β * va x.1 ≼ NA r x.2 := by
      refine le_trans ?_ (a1 r x.2)
      exact le_sm (List.mem_flatMap.2 ⟨β, hβ, List.mem_map.2 ⟨x, hx, if_pos rfl⟩⟩)
    have hd' : x.2 ∈ e :: dv e := List.mem_cons_of_mem _ hd
    rw [← mul_assoc]
    refine le_trans (mul_le_r _ m) (le_trans ?_ (le_add_r _ _))
    show NA r x.2 * (out x.2 + sm _) ≼ _
    rw [mul_add]
    refine add_le (le_sm (List.mem_map.2 ⟨x.2, hd', rfl⟩)) (mul_sm_le fun c hc => ?_)
    obtain ⟨r', hr', rfl⟩ := List.mem_map.1 hc
    rw [← mul_assoc]
    exact le_trans (mul_le_r _ (a2 x.2 hd' r r')) (le_sm (List.mem_map.2 ⟨r', hr', rfl⟩))
  have eY : val va vp e ≼ Y e := by
    refine cover vp ps fun α hα => ?_
    have := least va vp e hp Y 1 (fun r hr β hβ => ⟨fun h => by
        rw [mul_o]; exact le_trans (out1 r β hβ h) (le_add_l _ _),
      fun x hx => pre r β hβ x hx (dv_closed _ e r hr x hx)⟩) α hα (Y e)
      (fun h => by rw [mul_o]; exact le_trans (out1 e α hα h) (le_add_l _ _))
      (fun x hx => pre e α hα x hx (lf_dv _ e x hx))
    rwa [mul_o] at this
  refine le_trans eY (add_le (sm_le fun c hc => ?_) (sm_le fun c hc => ?_))
  · obtain ⟨α, hα, rfl⟩ := List.mem_map.1 hc
    split
    · exact outV i0 he α hα (by assumption)
    · exact z_le _
  · obtain ⟨r', hr', rfl⟩ := List.mem_map.1 hc
    have : NA e r' ≼ R r' := by
      refine le_trans ?_ (hR e r')
      have := mul_le_r (NA e r') hR1; rwa [o_mul] at this
    refine le_trans (mul_le_r _ this) (sm_mul_le fun c hc => ?_)
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hc
    split
    · rename_i hr; subst hr
      have oV : out j.1 ≼ V j := sm_le fun c hc => by
        obtain ⟨α, hα, rfl⟩ := List.mem_map.1 hc
        split
        · exact outV j hj α hα (by assumption)
        · exact z_le _
      refine le_trans (mul_le_l _ oV) ?_
      rw [add_mul]
      refine add_le ?_ (hV i0 j)
      show (if j = i0 then (1 : K) else 0) * _ ≼ _
      split
      · rename_i h; rw [o_mul, h]; exact le_refl _
      · rw [z_mul]; exact z_le _
    · rw [z_mul]; exact z_le _
end alg

/-! ## The search -/
section search
variable {S P : Type} [DecidableEq S] [DecidableEq P]

/-- remove duplicates -/
def dd {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | x :: l => if x ∈ l then dd l else x :: dd l
theorem mem_dd {α : Type} [DecidableEq α] {x : α} : ∀ {l : List α}, x ∈ dd l ↔ x ∈ l
  | [] => Iff.rfl
  | y :: l => by
      unfold dd; split
      · rename_i h; rw [mem_dd (l := l), List.mem_cons]
        exact ⟨.inr, fun g => g.elim (fun e => e ▸ h) id⟩
      · simp only [List.mem_cons, mem_dd (l := l)]
/-- the successors of the set `F` under `a`, listed in the order of `U` -/
def nxt (U : List (Tm S P Empty)) (f : P → Bool) (a : S) (F : List (Tm S P Empty)) :
    List (Tm S P Empty) :=
  let L := F.flatMap fun q => (lf f q).filterMap fun x => if x.1 = a then some x.2 else none
  U.filter fun q' => decide (q' ∈ L)
theorem mem_nxt {U : List (Tm S P Empty)} {f a F q'} :
    q' ∈ nxt U f a F ↔ q' ∈ U ∧ ∃ q ∈ F, (a, q') ∈ lf f q := by
  simp only [nxt, List.mem_filter, decide_eq_true_eq, List.mem_flatMap, List.mem_filterMap]
  refine and_congr_right fun _ => exists_congr fun q => and_congr_right fun _ => ?_
  constructor
  · rintro ⟨⟨b, r⟩, h, e⟩
    split at e
    · rename_i hb; cases e; cases hb; exact h
    · cases e
  · intro h; exact ⟨_, h, if_pos rfl⟩
def succs (U : List (Tm S P Empty)) (As : List (At P)) (i : Node S P) : List (Node S P) :=
  As.flatMap fun α => (lf (look α) i.1).map fun x => (x.2, nxt U (look α) x.1 i.2)
def okout (As : List (At P)) (i : Node S P) : Bool :=
  As.all fun α => !o (look α) i.1 || i.2.any (o (look α))
theorem okout_iff {As : List (At P)} {i : Node S P} : okout As i = true ↔
    ∀ α ∈ As, o (look α) i.1 = true → ∃ q ∈ i.2, o (look α) q = true := by
  simp only [okout, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.any_eq_true]
  refine forall_congr' fun α => imp_congr_right fun _ => ?_
  cases o (look α) i.1 <;> simp
/-- breadth-first search, one level at a time; `none` if some pair of outputs doesn't match -/
def explore (U : List (Tm S P Empty)) (As : List (At P)) :
    Nat → List (Node S P) → List (Node S P) → Option (List (Node S P))
  | 0, _, _ => none
  | n + 1, fr, seen =>
    match dd (fr.filter fun i => decide (i ∉ seen)) with
    | [] => some seen
    | i :: new =>
      if (i :: new).all (okout As) then
        explore U As n ((i :: new).flatMap (succs U As)) ((i :: new) ++ seen)
      else none
/-- the primitive tests, the derivatives of `t`, and the first node -/
def prims (s t : Tm S P Empty) : List P := dd (pr s ++ pr t)
def univ (t : Tm S P Empty) : List (Tm S P Empty) := dd (t :: dv t)
def start (s t : Tm S P Empty) : Node S P := (s, (univ t).filter fun q => decide (q = t))
def fuel (s t : Tm S P Empty) : Nat := ((dv s).length + 1) * 2 ^ (univ t).length + 1
/-- **The check** for `s ≼ t` -/
def incl (s t : Tm S P Empty) : Bool :=
  (explore (univ t) (atoms (prims s t)) (fuel s t) [start s t] []).isSome
/-- **The check** for `s = t` -/
def equiv (s t : Tm S P Empty) : Bool := incl s t && incl t s

/-! ### Correctness -/
theorem explore_inv {U : List (Tm S P Empty)} {As : List (At P)} : ∀ (n fr seen C),
    (∀ i ∈ seen, okout As i = true ∧ ∀ j ∈ succs U As i, j ∈ seen ∨ j ∈ fr) →
    explore U As n fr seen = some C →
    (∀ i ∈ seen, i ∈ C) ∧ (∀ i ∈ fr, i ∈ C) ∧
      ∀ i ∈ C, okout As i = true ∧ ∀ j ∈ succs U As i, j ∈ C
  | 0, _, _, _, _, h => by simp [explore] at h
  | n + 1, fr, seen, C, H, h => by
      unfold explore at h
      have hm : ∀ i, i ∈ dd (fr.filter fun i => decide (i ∉ seen)) ↔ i ∈ fr ∧ i ∉ seen := fun i => by
        rw [mem_dd, List.mem_filter, decide_eq_true_eq]
      split at h
      · rename_i e
        cases h
        have a : ∀ i ∈ fr, i ∈ seen := fun i hi => Classical.byContradiction fun hn => by
          have := (hm i).2 ⟨hi, hn⟩; rw [e] at this; cases this
        exact ⟨fun _ h => h, a, fun i hi => ⟨(H i hi).1, fun j hj => ((H i hi).2 j hj).elim id (a j)⟩⟩
      · rename_i i0 new e
        rw [e] at hm
        split at h
        · rename_i ho
          rw [List.all_eq_true] at ho
          have a : ∀ i ∈ fr, i ∈ (i0 :: new) ++ seen := fun i hi => by
            by_cases q : i ∈ seen
            · exact List.mem_append.2 (.inr q)
            · exact List.mem_append.2 (.inl ((hm i).2 ⟨hi, q⟩))
          have r := explore_inv n _ _ C (fun i hi => by
            rcases List.mem_append.1 hi with hi | hi
            · exact ⟨ho i hi, fun j hj => .inr (List.mem_flatMap.2 ⟨i, hi, hj⟩)⟩
            · refine ⟨(H i hi).1, fun j hj => .inl ?_⟩
              rcases (H i hi).2 j hj with q | q
              · exact List.mem_append.2 (.inr q)
              · exact a j q) h
          exact ⟨fun i hi => r.1 i (List.mem_append.2 (.inr hi)), fun i hi => r.1 i (a i hi), r.2.2⟩
        · cases h
theorem mem_univ {t q : Tm S P Empty} : q ∈ univ t ↔ q = t ∨ q ∈ dv t := by
  simp [univ, mem_dd]
theorem univ_closed {t q : Tm S P Empty} (hq : q ∈ univ t) (f : P → Bool) {x} (hx : x ∈ lf f q) :
    x.2 ∈ univ t := by
  rcases mem_univ.1 hq with rfl | hq
  · exact mem_univ.2 (.inr (lf_dv f _ x hx))
  · exact mem_univ.2 (.inr (dv_closed f t q hq x hx))
theorem univ_pr {t q : Tm S P Empty} (hq : q ∈ univ t) {p} (h : p ∈ pr q) : p ∈ pr t := by
  rcases mem_univ.1 hq with rfl | hq
  · exact h
  · exact dv_pr t q hq p h
theorem mem_start {s t q : Tm S P Empty} : q ∈ (start s t).2 ↔ q = t := by
  simp only [start, List.mem_filter, decide_eq_true_eq]
  exact ⟨fun h => h.2, fun h => ⟨mem_univ.2 (.inl h), h⟩⟩

/-- **Soundness**: the check gives the inequality in every KAT. -/
theorem incl_sound {s t : Tm S P Empty} (h : incl s t = true) {K B : Type} [TOps B] [KAT K B]
    (va : S → K) (vp : P → B) : val va vp s ≼ val va vp t := by
  unfold incl at h
  obtain ⟨C, hC⟩ := Option.isSome_iff_exists.1 h
  obtain ⟨_, h1, h2⟩ := explore_inv _ _ _ C (fun i hi => by cases hi) hC
  -- keep the nodes whose second component is a set of derivatives of `t`
  let C' := C.filter fun i => i.2.all fun q => decide (q ∈ univ t)
  have mC : ∀ i, i ∈ C' ↔ i ∈ C ∧ ∀ q ∈ i.2, q ∈ univ t := fun i => by
    simp [C', List.mem_filter, List.all_eq_true]
  have H : Sim (prims s t) C' := {
    prims := fun i hi q hq p hp => by
      unfold prims; rw [mem_dd, List.mem_append]
      exact .inr (univ_pr (((mC i).1 hi).2 q hq) hp)
    out := fun i hi => okout_iff.1 (h2 i ((mC i).1 hi).1).1
    step := fun i hi α hα x hx => by
      refine ⟨nxt (univ t) (look α) x.1 i.2, (mC _).2 ⟨(h2 i ((mC i).1 hi).1).2 _ ?_, ?_⟩, ?_⟩
      · exact List.mem_flatMap.2 ⟨α, hα, List.mem_map.2 ⟨x, hx, rfl⟩⟩
      · exact fun q hq => (mem_nxt.1 hq).1
      · exact fun q hq => (mem_nxt.1 hq).2 }
  have st : (s, (start s t).2) ∈ C' :=
    (mC _).2 ⟨h1 _ (by simp [start]), fun q hq => mem_univ.2 (.inl (mem_start.1 hq))⟩
  refine le_trans (sim_sound va vp H st fun p hp => ?_) (sm_le fun c hc => ?_)
  · unfold prims; rw [mem_dd, List.mem_append]; exact .inl hp
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hc
    rw [mem_start.1 hq]; exact le_refl _
theorem equiv_sound {s t : Tm S P Empty} (h : equiv s t = true) {K B : Type} [TOps B] [KAT K B]
    (va : S → K) (vp : P → B) : val va vp s = val va vp t := by
  unfold equiv at h; rw [Bool.and_eq_true] at h
  exact le_antisymm (incl_sound h.1 va vp) (incl_sound h.2 va vp)
end search

/-! ## Guarded strings -/
section lang
variable {S P : Type} [DecidableEq P]
/-- `acc w f e`: `e` accepts the guarded string that starts with the truth values `f` and goes on
    with the actions and truth values in `w` -/
def acc : List (S × (P → Bool)) → (P → Bool) → Tm S P Empty → Prop
  | [], f, e => o f e = true
  | (a, g) :: w, f, e => ∃ e', (a, e') ∈ lf f e ∧ acc w g e'

/-- states of the model: what remains of a guarded string -/
abbrev Gs (S P : Type) := (P → Bool) × List (S × (P → Bool))
def gA (a : S) : Rel (Gs S P) := fun s t => s.2 = (a, t.1) :: t.2
def gP (p : P) : Gs S P → Prop := fun s => s.1 p = true
def last : (P → Bool) → List (S × (P → Bool)) → P → Bool
  | f, [] => f
  | _, (_, g) :: w => last g w

/-- the value of a term in this algebra of relations -/
def gV (e : Tm S P Empty) : Rel (Gs S P) := letI := relKAT (Gs S P); val gA gP e
theorem gat (α : At P) (s t : Gs S P) : (letI := relKAT (Gs S P); (aV gP α : Rel (Gs S P)) s t)
    ↔ s = t ∧ ∀ q ∈ α, s.1 q.1 = q.2 := by
  show (s = t ∧ atT gP α s) ↔ _
  refine and_congr_right fun _ => ?_
  induction α with
  | nil => simp [atT]; exact trivial
  | cons q α i =>
    obtain ⟨p, b⟩ := q
    simp only [List.mem_cons, forall_eq_or_imp, ← i]
    show ((cond b (gP p) (TOps.neg (gP p))) s ∧ atT gP α s) ↔ _
    refine and_congr_left fun _ => ?_
    cases b
    · show (¬ s.1 p = true) ↔ _; simp
    · show (s.1 p = true) ↔ _; simp
theorem gV_iff (e : Tm S P Empty) (f : P → Bool) (w : List (S × (P → Bool))) (t : Gs S P) :
    gV e (f, w) t ↔ (o f e = true ∧ (f, w) = t) ∨
      ∃ x ∈ lf f e, ∃ g w', w = (x.1, g) :: w' ∧ gV x.2 (g, w') t := by
  letI := relKAT (Gs S P)
  let α : At P := (pr e).map fun p => (p, f p)
  have hα : α ∈ atoms (pr e) := restrict_mem f _
  have ho : o (look α) e = o f e := o_congr e fun p hp => look_restrict f _ p hp
  have hl : lf (look α) e = lf f e := lf_congr e fun p hp => look_restrict f _ p hp
  have hf : ∀ s : Gs S P, s.1 = f → (aV gP α : Rel (Gs S P)) s s := fun s hs =>
    (gat α s s).2 ⟨rfl, fun q hq => by
      obtain ⟨p, _, rfl⟩ := List.mem_map.1 hq; rw [hs]⟩
  constructor
  · intro h
    let W : Rel (Gs S P) := fun s t => (o f e = true ∧ s = t) ∨
      ∃ x ∈ lf f e, ∃ g w', s.2 = (x.1, g) :: w' ∧ gV x.2 (g, w') t
    have L := least (K := Rel (Gs S P)) gA gP (ps := pr e) e (fun _ h => h) (val gA gP) 1
      (fun r hr β hβ => ⟨fun h => by
          rw [mul_o]; exact out_le gA gP hβ r (dv_pr e r hr) h,
        fun x hx => der_le gA gP hβ r (dv_pr e r hr) x hx⟩) α hα W
      (fun h => by
        rw [mul_o]; refine rel_le.2 fun s t q => ?_
        exact .inl ⟨ho ▸ h, ((gat α s t).1 q).1⟩)
      (fun x hx => rel_le.2 fun s t q => by
        obtain ⟨m, q1, n, q2, q3⟩ := q
        have := ((gat α s m).1 q1).1; subst this
        exact .inr ⟨x, hl ▸ hx, n.1, n.2, q2, q3⟩)
    exact rel_le.1 L (f, w) t ⟨(f, w), hf _ rfl, t, h, rfl⟩
  · rintro (⟨h, rfl⟩ | ⟨x, hx, g, w', rfl, h⟩)
    · exact rel_le.1 (out_le (K := Rel (Gs S P)) gA gP hα e (fun _ h => h) (ho.trans h)) _ _ (hf _ rfl)
    · exact rel_le.1 (der_le (K := Rel (Gs S P)) gA gP hα e (fun _ h => h) x (hl.symm ▸ hx)) _ _
        ⟨_, hf _ rfl, (g, w'), rfl, h⟩
/-- the relation contains exactly the accepted strings -/
theorem gV_acc : ∀ (w : List (S × (P → Bool))) (f : P → Bool) (e : Tm S P Empty),
    gV e (f, w) (last f w, []) ↔ acc w f e
  | [], f, e => by
      rw [gV_iff]; constructor
      · rintro (⟨h, _⟩ | ⟨_, _, _, _, h, _⟩)
        · exact h
        · cases h
      · intro h; exact .inl ⟨h, rfl⟩
  | (a, g) :: w, f, e => by
      rw [gV_iff]; constructor
      · rintro (⟨_, h⟩ | ⟨x, hx, g', w', h, q⟩)
        · cases congrArg Prod.snd h
        · cases h; exact ⟨x.2, hx, (gV_acc w g x.2).1 q⟩
      · rintro ⟨e', h, q⟩
        exact .inr ⟨(a, e'), h, g, w, rfl, (gV_acc w g e').2 q⟩
/-- provable inequalities and equations hold for guarded strings -/
theorem acc_mono {s t : Tm S P Empty}
    (h : letI := relKAT (Gs S P); val (K := Rel (Gs S P)) gA gP s ≼ val gA gP t) (w f) :
    acc w f s → acc w f t := fun q => (gV_acc w f t).1 (rel_le.1 h _ _ ((gV_acc w f s).2 q))
end lang

/-! ## The search always succeeds when it should -/
section complete
variable {S P : Type} [DecidableEq S] [DecidableEq P]
def subs {α : Type} : List α → List (List α)
  | [] => [[]]
  | x :: l => subs l ++ (subs l).map (x :: ·)
theorem subs_len {α : Type} : ∀ l : List α, (subs l).length = 2 ^ l.length
  | [] => rfl
  | x :: l => by simp [subs, subs_len l, Nat.pow_succ]; omega
theorem filter_subs {α : Type} (p : α → Bool) : ∀ l : List α, l.filter p ∈ subs l
  | [] => by simp [subs]
  | x :: l => by
      simp only [subs, List.filter, List.mem_append, List.mem_map]
      split
      · exact .inr ⟨_, filter_subs p l, rfl⟩
      · exact .inl (filter_subs p l)
theorem filter_len {α : Type} {p q : α → Bool} (h : ∀ x, q x = true → p x = true) :
    ∀ l : List α, (l.filter q).length ≤ (l.filter p).length
  | [] => Nat.le_refl _
  | x :: l => by
      have := filter_len h l
      simp only [List.filter]
      cases hq : q x with
      | true => rw [h x hq]; exact Nat.succ_le_succ this
      | false => cases p x <;> simp <;> omega
theorem filter_lt {α : Type} {p q : α → Bool} (h : ∀ x, q x = true → p x = true) {a : α}
    (hp : p a = true) (hq : q a = false) : ∀ l : List α, a ∈ l →
    (l.filter q).length < (l.filter p).length
  | x :: l, ha => by
      simp only [List.filter]
      rcases List.mem_cons.1 ha with rfl | ha
      · rw [hp, hq]; exact Nat.lt_succ_of_le (filter_len h l)
      · have := filter_lt h hp hq l ha
        cases hq' : q x with
        | true => rw [h x hq']; exact Nat.succ_lt_succ this
        | false => cases p x <;> simp <;> omega

/-- the pairs that can occur -/
def pairs (s t : Tm S P Empty) : List (Node S P) :=
  (s :: dv s).flatMap fun r => (subs (univ t)).map fun F => (r, F)
theorem pairs_len (s t : Tm S P Empty) :
    (pairs s t).length = ((dv s).length + 1) * 2 ^ (univ t).length := by
  have : ∀ l : List (Tm S P Empty), (l.flatMap fun r => (subs (univ t)).map fun F => (r, F)).length
      = l.length * 2 ^ (univ t).length := by
    intro l; induction l with
    | nil => simp
    | cons x l i => simp [i, subs_len, Nat.succ_mul]; omega
  exact this (s :: dv s)
/-- every string of `i.1` is one of some member of `i.2` -/
def Incl (i : Node S P) : Prop := ∀ w f, acc w f i.1 → ∃ q ∈ i.2, acc w f q
theorem explore_complete {s t : Tm S P Empty} {ps : List P} : ∀ (n fr seen),
    ((pairs s t).filter fun i => decide (i ∉ seen)).length < n →
    (∀ i ∈ fr, i ∈ pairs s t ∧ (∀ q ∈ i.2, q ∈ univ t) ∧ Incl i) →
    (explore (univ t) (atoms ps) n fr seen).isSome = true
  | 0, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, fr, seen, h, H => by
      unfold explore
      have hm : ∀ i, i ∈ dd (fr.filter fun i => decide (i ∉ seen)) ↔ i ∈ fr ∧ i ∉ seen := fun i => by
        rw [mem_dd, List.mem_filter, decide_eq_true_eq]
      split
      · rfl
      · rename_i i0 new e
        rw [e] at hm
        have ho : (i0 :: new).all (okout (atoms ps)) = true := by
          rw [List.all_eq_true]; intro i hi
          exact okout_iff.2 fun α _ q => (H i ((hm i).1 hi).1).2.2 [] (look α) q
        rw [if_pos ho]
        refine explore_complete (s := s) n _ _ ?_ fun j hj => ?_
        · have hi := (hm i0).1 (by simp)
          have := filter_lt (p := fun i => decide (i ∉ seen))
            (q := fun i => decide (i ∉ (i0 :: new) ++ seen)) (a := i0)
            (fun x hx => by simp at hx ⊢; exact hx.2.2) (by simpa using hi.2) (by simp)
            (pairs s t) (H i0 hi.1).1
          omega
        · obtain ⟨i, hi, hj⟩ := List.mem_flatMap.1 hj
          obtain ⟨α, hα, hj⟩ := List.mem_flatMap.1 hj
          obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hj
          obtain ⟨hp, hU, hI⟩ := H i ((hm i).1 hi).1
          refine ⟨?_, fun q hq => (mem_nxt.1 hq).1, fun w f hw => ?_⟩
          · obtain ⟨r, hr, hp⟩ := List.mem_flatMap.1 hp
            obtain ⟨F, _, rfl⟩ := List.mem_map.1 hp
            refine List.mem_flatMap.2 ⟨x.2, ?_, List.mem_map.2 ⟨_, filter_subs _ _, rfl⟩⟩
            rcases List.mem_cons.1 hr with rfl | hr
            · exact List.mem_cons_of_mem _ (lf_dv _ _ x hx)
            · exact List.mem_cons_of_mem _ (dv_closed _ s r hr x hx)
          · obtain ⟨q, hq, q', hl, ha⟩ := hI ((x.1, f) :: w) (look α) ⟨x.2, hx, hw⟩
            exact ⟨q', mem_nxt.2 ⟨univ_closed (hU q hq) _ hl, q, hq, hl⟩, ha⟩
/-- **Completeness of the check** for inclusion of guarded strings -/
theorem incl_complete {s t : Tm S P Empty} (h : ∀ w f, acc w f s → acc w f t) :
    incl s t = true := by
  refine explore_complete (s := s) _ _ _ ?_ fun i hi => ?_
  · refine Nat.lt_of_le_of_lt (List.length_filter_le _ _) ?_
    rw [pairs_len]; exact Nat.lt_succ_self _
  · simp only [List.mem_singleton] at hi; subst hi
    refine ⟨List.mem_flatMap.2 ⟨s, by simp, List.mem_map.2 ⟨_, filter_subs _ _, rfl⟩⟩,
      fun q hq => mem_univ.2 (.inl (mem_start.1 hq)), fun w f q => ⟨t, mem_start.2 rfl, h w f q⟩⟩

/-! ## Main theorems -/
theorem val_cls (r : Tm S P Empty) :
    (val (K := FFpart (Q S P Empty)) (fun a => ⟨cls (.act a), .act a, trivial, rfl⟩) Tst.prim r).1
      = cls r := by
  rw [← ev_cls r]
  induction r with
  | act | tst => rfl
  | fail e => exact e.elim
  | add _ _ i j => simp only [val, ev, ← i, ← j]; rfl
  | mul _ _ i j => simp only [val, ev, ← i, ← j]; rfl
  | str _ i => simp only [val, ev, ← i]; rfl
omit [DecidableEq S] [DecidableEq P] in
theorem FK_val {s t : Tm S P Empty} (h : FK s t) {K B : Type} [TOps B] [KAT K B]
    (va : S → K) (vp : P → B) : val va vp s = val va vp t := by
  rw [← val_ev, ← val_ev]; exact sound (A := K) va vp (fun _ => trivial) h
/-- **The check decides provability in KAT.** -/
theorem equiv_iff (s t : Tm S P Empty) : equiv s t = true ↔ FK s t := by
  constructor
  · intro h
    exact cls_eq.1 ((val_cls s).symm.trans
      ((congrArg Subtype.val (equiv_sound h (K := FFpart (Q S P Empty)) _ _)).trans (val_cls t)))
  · intro h
    letI := relKAT (Gs S P)
    have e := FK_val h (K := Rel (Gs S P)) gA gP
    unfold equiv; rw [Bool.and_eq_true]
    exact ⟨incl_complete (acc_mono (e ▸ le_refl _)), incl_complete (acc_mono (e ▸ le_refl _))⟩
instance katDec (s t : Tm S P Empty) : Decidable (FK s t) := decidable_of_iff _ (equiv_iff s t)
/-- **Completeness of KAT for guarded strings** (Kozen and Smith 1996). -/
theorem language_complete (s t : Tm S P Empty) :
    FK s t ↔ ∀ w f, acc w f s ↔ acc w f t := by
  constructor
  · intro h w f
    letI := relKAT (Gs S P)
    have e := FK_val h (K := Rel (Gs S P)) gA gP
    exact ⟨acc_mono (e ▸ le_refl _) w f, acc_mono (e ▸ le_refl _) w f⟩
  · intro h
    refine (equiv_iff s t).1 ?_
    unfold equiv; rw [Bool.and_eq_true]
    exact ⟨incl_complete fun w f => (h w f).1, incl_complete fun w f => (h w f).2⟩
/-- **Completeness of KAT for relations**: programs as relations on states satisfy no further
    equations.  So where an equation fails to be provable, some relational model refutes it. -/
theorem relational_complete (s t : Tm S P Empty) :
    FK s t ↔ ∀ (X : Type) (va : S → Rel X) (vp : P → X → Prop),
      letI := relKAT X; val va vp s = val va vp t := by
  constructor
  · intro h X va vp; letI := relKAT X; exact FK_val h va vp
  · intro h
    letI := relKAT (Gs S P)
    have e := h (Gs S P) gA gP
    exact (language_complete s t).2 fun w f =>
      ⟨acc_mono (e ▸ le_refl _) w f, acc_mono (e ▸ le_refl _) w f⟩
/-- **FailKAT is decidable**: through the translation `T`, for terms without try-catch over
    finitely many exceptions. -/
theorem fail_iff {E : Type} [DecidableEq E] (l : List E) (hl : ∀ e, e ∈ l) (s t : Tm S P E) :
    equiv (T s) (T t) = true ↔ FK s t :=
  (equiv_iff _ _).trans (embedding_syntactic l hl s t).symm
@[reducible] def failDec {E : Type} [DecidableEq E] (l : List E) (hl : ∀ e, e ∈ l) (s t : Tm S P E) :
    Decidable (FK s t) := decidable_of_iff _ (fail_iff l hl s t)
end complete

/-! ## Hypotheses of the form `h = 0` -/
section hyps
variable {S P : Type} [DecidableEq S] [DecidableEq P]
/-- `t + Σ ⊤ h ⊤`, where `⊤` repeats the given actions -/
def withHyps (acts : List S) (hs : List (Tm S P Empty)) (t : Tm S P Empty) : Tm S P Empty :=
  let top : Tm S P Empty := .str (acts.foldr (fun a r => .add (.act a) r) .zero)
  hs.foldr (fun h r => .add (.mul top (.mul h top)) r) t
theorem withHyps_val {K B : Type} [TOps B] [KAT K B] (va : S → K) (vp : P → B) (acts : List S)
    (t : Tm S P Empty) : ∀ hs : List (Tm S P Empty), (∀ h ∈ hs, val va vp h = 0) →
    val va vp (withHyps acts hs t) = val va vp t
  | [], _ => rfl
  | h :: hs, H => by
      have i := withHyps_val va vp acts t hs fun x hx => H x (by simp [hx])
      show val va vp _ * (val va vp h * val va vp _) + val va vp (withHyps acts hs t) = _
      rw [i, H h (by simp), z_mul, mul_z, z_add]
/-- **The check under hypotheses.**  Triples `b p ¬c = 0` are hypotheses of this form. -/
theorem incl_zero_hyps {s t : Tm S P Empty} (acts : List S) (hs : List (Tm S P Empty))
    (h : incl s (withHyps acts hs t) = true) {K B : Type} [TOps B] [KAT K B] (va : S → K) (vp : P → B)
    (H : ∀ h ∈ hs, val va vp h = 0) : val va vp s ≼ val va vp t := by
  rw [← withHyps_val va vp acts t hs H]; exact incl_sound h va vp
theorem equiv_zero_hyps {s t : Tm S P Empty} (acts : List S) (hs : List (Tm S P Empty))
    (h : (incl s (withHyps acts hs t) && incl t (withHyps acts hs s)) = true)
    {K B : Type} [TOps B] [KAT K B] (va : S → K) (vp : P → B)
    (H : ∀ h ∈ hs, val va vp h = 0) : val va vp s = val va vp t := by
  rw [Bool.and_eq_true] at h
  exact le_antisymm (incl_zero_hyps acts hs h.1 va vp H) (incl_zero_hyps acts hs h.2 va vp H)
end hyps

#print axioms closure
#print axioms least
#print axioms sim_sound
#print axioms incl_sound
#print axioms equiv_sound
#print axioms equiv_iff
#print axioms language_complete
#print axioms relational_complete
#print axioms fail_iff
#print axioms incl_zero_hyps
#print axioms equiv_zero_hyps
end Dec
end FailKAT
