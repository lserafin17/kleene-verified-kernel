-- SPDX-License-Identifier: Apache-2.0
/-
  Shares of the memory: how many frames each process has, counted, and when it may have more.  Trap.lean uses this for the
  limits in the kernel.  Nothing here is about code.

    Part 1  the frames of an address space, counted (`St.held`), and that these are the ones that its page tables lead to (`held_is`)
    Part 2  how the numbers change with what each service does (`Served.held`), and what a page costs exactly (`Served.cost`)
    Part 3  room: when a process may have so many frames more, so that every other one can still have 12 (`Grants`)

  Main theorems: held_is, held_sum (every frame in use is counted exactly once), Served.held, Served.cost, Answered.room, Answered.cost.
-/
import Process
open FailKAT
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace MIR.Calls.Paging.Process
open MIR X86 Discard

/-! ## Part 1. Counting -/
/-- how many frames process `q` has: its pages and its tables; 0 if there is no such process -/
def St.held (S : St) (q : Nat) : Nat := if S.root q = 0 then 0 else size S.own (S.root q - 1) 256
/-- how many frames process `q` needs for the page at `va`, the page and the tables that aren't there yet; 0 if it has that page or there is no such address -/
def St.need (S : St) (q va : Nat) : Nat := Paging.need S.m (S.root q - 1) va
/-- `Leads M r l f`: from the top table in frame `r`, going from table to table, one gets to frame `f`, a table of level `l`, or for `l = 0` a page.
    The last entry of the top table doesn't count: it is the kernel's. -/
inductive Leads (M : PMem) (r : Nat) : Nat → Nat → Prop
  | top : Leads M r 4 r
  | down {l t i : Nat} : Leads M r (l + 1) t → i < 512 → (l = 3 → i ≠ 511) → (M (t * 512 + i)).testBit 0 = true → Leads M r l (frame (M (t * 512 + i)))
theorem frame_ent {l g w} (h : g < 256) : frame (ent l g w) = g + 4096 := by
  rw [ent_low]; unfold frame; rcases low_or l w with e | e | e <;> rw [e] <;> omega
section
variable {own own' : Nat → Option Role} {m m' : Nat → Nat} {s r : Nat}
theorem leads_own (G : Good own m) (S : Space own r) (X) {l f} (L : Leads (phys X m) (r + 4096) l f) : ∃ g π w, g < 256 ∧ f = g + 4096 ∧ own g = some ⟨r, l, π, w⟩ := by
  induction L with
  | top => obtain ⟨h, w, o⟩ := S; exact ⟨r, 0, w, h, rfl, o⟩
  | @down l t i _ hi n b ih =>
    obtain ⟨g, π, w, hg, rfl, o⟩ := ih
    have e : phys X m ((g + 4096) * 512 + i) = m (g * 512 + i) := by rw [show (g + 4096) * 512 + i = 2097152 + (g * 512 + i) by omega]; exact phys_in (by omega)
    rw [e] at b ⊢
    rcases G.down g _ l i hg o rfl hi n with z | ⟨g', w', hg', o', z⟩
    · rw [z] at b; simp at b
    · exact ⟨g', _, w', hg', by rw [z]; exact frame_ent hg', o'⟩
theorem own_leads (G : Good own m) (X) : ∀ k g l π w, g < 256 → own g = some ⟨r, l, π, w⟩ → l + k = 4 → Leads (phys X m) (r + 4096) l (g + 4096)
  | 0, g, l, π, w, hg, o, e => by
    obtain rfl : l = 4 := by omega
    obtain rfl : r = g := ((G.top g _ hg o).2 rfl).1
    exact .top
  | k + 1, g, l, π, w, hg, o, e => by
    obtain ⟨t, w', ht, ot, z⟩ := G.up g _ hg o (by dsimp only; omega)
    dsimp only at ot z
    have L := own_leads G X k t (l + 1) _ _ ht ot (by omega)
    have en : phys X m ((t + 4096) * 512 + π % 512) = ent l g w := by rw [show (t + 4096) * 512 + π % 512 = 2097152 + (t * 512 + π % 512) by omega, phys_in (by omega)]; exact z
    have n : l = 3 → π % 512 ≠ 511 := fun h c => by
      subst h
      have q := G.kernel t _ ht ot rfl
      rw [← c, z] at q
      have a := frame_ent (l := 3) (w := w) hg
      rw [q] at a
      have : frame kent = 4094 := by decide
      omega
    have := L.down (i := π % 512) (by omega) n (by rw [en]; exact (ent_facts hg).2.1)
    rwa [en, frame_ent hg] at this
/-- **The frames of an address space are those that its page tables lead to** -/
theorem leads_iff (G : Good own m) (S : Space own r) (X) {g} (hg : g < 256) : (∃ l, Leads (phys X m) (r + 4096) l (g + 4096)) ↔ ∃ Q, own g = some Q ∧ Q.r = r := by
  constructor
  · rintro ⟨l, L⟩
    obtain ⟨g', π, w, _, e, o⟩ := leads_own G S X L
    obtain rfl : g = g' := by omega
    exact ⟨_, o, rfl⟩
  · rintro ⟨⟨r', l, π, w⟩, o, rfl⟩
    exact ⟨l, own_leads G X (4 - l) g l π w hg o (by have := (G.top g _ hg o).1; dsimp only at this; omega)⟩
theorem size_succ (own : Nat → Option Role) (s n : Nat) : size own s (n + 1) = size own s n + match own n with | some Q => if Q.r = s then 1 else 0 | none => 0 := rfl
theorem used_succ (own : Nat → Option Role) (n : Nat) : used own (n + 1) = used own n + if (own n).isSome then 1 else 0 := rfl
theorem size_count (P : Nat → Bool) : ∀ n, (∀ g, g < n → (P g = true ↔ ∃ Q, own g = some Q ∧ Q.r = r)) → (List.range n).countP P = size own r n
  | 0, _ => rfl
  | n + 1, h => by
    rw [List.range_succ, List.countP_append, List.countP_singleton, size_count P n fun g l => h g (by omega)]
    have h := h n (Nat.lt_succ_self n)
    simp only [size_succ]
    cases o : own n with
    | none => rw [o] at h; have : P n = false := by cases q : P n <;> simp_all
              rw [this]; rfl
    | some Q =>
      rw [o] at h
      by_cases c : Q.r = r
      · rw [h.2 ⟨Q, rfl, c⟩]; simp [c]
      · have : P n = false := by cases q : P n with
          | false => rfl
          | true => obtain ⟨_, e, c'⟩ := h.1 q; cases e; exact absurd c' c
        rw [this]; simp [c]

/-- frames only get new roles, all in the address space `s` -/
theorem size_grew (k : ∀ g R, g < 256 → own g = some R → own' g = some R) (O : Only s own own') : ∀ n, n ≤ 256 → size own' s n + used own n = size own s n + used own' n
  | 0, _ => rfl
  | n + 1, l => by
    have ih := size_grew k O n (by omega)
    simp only [size_succ, used_succ]
    cases o : own n with
    | some R => rw [k n R (by omega) o]; simp; omega
    | none =>
      cases o' : own' n with
      | none => simp; omega
      | some Q =>
        have := (O n Q (by omega) o').resolve_left (by rw [o]; nofun)
        simp [this]; omega
/-- every other address space has as many as before -/
theorem size_other {t} (k : ∀ g R, g < 256 → own g = some R → own' g = some R) (O : Only s own own') (n : t ≠ s) : ∀ n, n ≤ 256 → size own' t n = size own t n
  | 0, _ => rfl
  | j + 1, l => by
    simp only [size_succ]
    rw [size_other k O n j (by omega)]
    cases o : own j with
    | some R => rw [k j R (by omega) o]
    | none =>
      cases o' : own' j with
      | none => rfl
      | some Q =>
        have := (O j Q (by omega) o').resolve_left (by rw [o]; nofun)
        simp [this, Ne.symm n]
theorem size_take {g Q} (o : own g = some Q) (t) : ∀ n, size (Unmap.take own g) t n + (if g < n ∧ Q.r = t then 1 else 0) = size own t n
  | 0 => by simp [size]
  | n + 1 => by
    have ih := size_take o t n
    simp only [size_succ]
    by_cases c : n = g
    · subst c
      rw [o, show Unmap.take own n n = none from upd_same _ _ _]
      simp only [Nat.lt_irrefl, false_and, if_false] at ih
      by_cases d : Q.r = t <;> simp [d] <;> omega
    · rw [Unmap.take_ne c, ← ih]
      by_cases d : Q.r = t <;> by_cases e : g < n <;> simp [d, e, show (g < n + 1) = (g < n) from propext ⟨fun h => by omega, fun h => by omega⟩] <;> omega
theorem size_without {t} (n : t ≠ s) : ∀ j, size (without own s) t j = size own t j
  | 0 => rfl
  | j + 1 => by
    simp only [size_succ]
    rw [size_without n j]
    cases o : own j with
    | none => rw [show without own s j = none by unfold without; rw [o]]
    | some Q =>
      by_cases c : Q.r = s
      · rw [show without own s j = none by unfold without; rw [o]; exact if_pos c]; simp [c, Ne.symm n]
      · rw [show without own s j = some Q from without_some.2 ⟨o, c⟩]
theorem size_le (own : Nat → Option Role) (s) : ∀ n, size own s n ≤ used own n
  | 0 => Nat.le_refl _
  | n + 1 => by
    have := size_le own s n
    simp only [size_succ, used_succ]
    cases own n with
    | none => simpa using this
    | some Q => simp only [Option.isSome_some, if_true]; split <;> omega
/-- if no more frames are in use than before, every frame has the role that it had -/
theorem own_keep (k : ∀ g R, g < 256 → own g = some R → own' g = some R) (u : used own' 256 = used own 256) : ∀ g, g < 256 → own' g = own g := by
  have le : ∀ n, n ≤ 256 → used own n ≤ used own' n := fun n => by
    induction n with
    | zero => exact fun _ => Nat.le_refl _
    | succ n ih =>
      intro l; have := ih (by omega); simp only [used_succ]
      cases o : own n with
      | none => simp; omega
      | some R => rw [k n R (by omega) o]; simp; omega
  -- from above: the rest can't make up for a new frame
  have eq : ∀ j, j ≤ 256 → used own' (256 - j) = used own (256 - j) := fun j => by
    induction j with
    | zero => exact fun _ => u
    | succ j ih =>
      intro l
      have a := ih (by omega); have b := le (256 - (j + 1)) (by omega)
      rw [show 256 - j = 256 - (j + 1) + 1 by omega] at a
      have hx : 256 - (j + 1) < 256 := by omega
      generalize 256 - (j + 1) = x at a b hx ⊢
      rw [used_succ, used_succ] at a
      cases o : own x with
      | none => rw [o] at a; simp at a; omega
      | some R => rw [o, k _ R hx o] at a; simp at a; omega
  exact fun g hg => by
    cases o : own g with
    | some R => exact k g R hg o
    | none =>
      have a := eq (256 - (g + 1)) (by omega); have b := eq (256 - g) (by omega)
      rw [show 256 - (256 - (g + 1)) = g + 1 by omega] at a; rw [show 256 - (256 - g) = g by omega] at b
      rw [used_succ, used_succ] at a; rw [o, b] at a
      cases o' : own' g with
      | none => rfl
      | some Q => rw [o'] at a; simp at a
/-- ... and every address space has as many as before -/
theorem size_keep (k : ∀ g R, g < 256 → own g = some R → own' g = some R) (u : used own' 256 = used own 256) (t) : ∀ n, n ≤ 256 → size own' t n = size own t n := by
  have same := own_keep k u
  intro n
  induction n with
  | zero => exact fun _ => rfl
  | succ n ih => intro l; rw [size_succ, size_succ, ih (by omega), same n (by omega)]
theorem size_new (n : own s = none) (G : Good own m) : ∀ j, j ≤ 256 → size own s j = 0
  | 0, _ => rfl
  | j + 1, l => by
    simp only [size_succ]
    rw [size_new n G j (by omega)]
    cases o : own j with
    | none => rfl
    | some Q =>
      have : Q.r ≠ s := fun e => by obtain ⟨_, w, o'⟩ := G.no_leak (show j < 256 by omega) o; rw [e, n] at o'; cases o'
      simp [this]
end

/-- `f 0 + ... + f (n - 1)` -/
def sums (f : Nat → Nat) : Nat → Nat | 0 => 0 | n + 1 => sums f n + f n
theorem sums_succ (f : Nat → Nat) (n : Nat) : sums f (n + 1) = sums f n + f n := rfl
theorem sums_congr {f g : Nat → Nat} : ∀ n, (∀ i, i < n → f i = g i) → sums f n = sums g n
  | 0, _ => rfl
  | n + 1, h => by unfold sums; rw [sums_congr n fun i l => h i (by omega), h n (by omega)]
theorem sums_add (f g : Nat → Nat) : ∀ n, sums (fun i => f i + g i) n = sums f n + sums g n
  | 0 => rfl
  | n + 1 => by unfold sums; rw [sums_add f g n]; omega
theorem sums_zero : ∀ n, sums (fun _ => 0) n = 0 | 0 => rfl | n + 1 => by unfold sums; rw [sums_zero n]
theorem sums_one {c : Nat} : ∀ n, sums (fun i => if i = c then 1 else 0) n = if c < n then 1 else 0
  | 0 => rfl
  | n + 1 => by
    unfold sums; rw [sums_one n]
    by_cases e : n = c
    · subst e; simp
    · rw [if_neg e]; split <;> split <;> omega
section
variable {S S' : St}
theorem held_live {q} (l : S.live q) : S.held q = size S.own (S.root q - 1) 256 := if_neg l.2
theorem held_dead {q} (h : q < 16) (n : ¬ S.live q) : S.held q = 0 := if_pos (Classical.not_not.1 fun z => n ⟨h, z⟩)
/-- **Every frame in use is counted once**, for exactly one process -/
theorem held_sum (T : Tab S) (G : Good S.own S.m) : sums S.held 16 = used S.own 256 := by
  have : ∀ N, N = 16 → ∀ n, n ≤ 256 → sums (fun q => if S.root q = 0 then 0 else size S.own (S.root q - 1) n) N = used S.own n := fun N eN n => by
    induction n with
    | zero => exact fun _ => (sums_congr N fun q _ => by simp [size]).trans (sums_zero N)
    | succ n ih =>
      intro hn
      simp only [used_succ]
      rw [← ih (by omega)]
      cases o : S.own n with
      | none => exact sums_congr N fun q _ => by rw [size_succ, o]; rfl
      | some Q =>
        obtain ⟨i, l, e⟩ := T.all _ (G.no_leak (show n < 256 by omega) o)
        have := sums_one (c := i) N
        rw [if_pos (eN ▸ l.1)] at this
        rw [show ∀ a, a + (if (some Q).isSome = true then 1 else 0) = a + sums (fun q => if q = i then 1 else 0) N from fun a => by rw [this]; rfl, ← sums_add]
        refine sums_congr N fun q hq => ?_
        subst eN
        rw [size_succ, o]
        by_cases z : S.root q = 0
        · rw [if_pos z, if_pos z, if_neg fun c : q = i => l.2 (c ▸ z)]
        · rw [if_neg z, if_neg z]; dsimp only
          by_cases c : q = i
          · subst c; rw [if_pos rfl, if_pos (by omega)]
          · rw [if_neg c, if_neg fun h => c (T.diff q i ⟨hq, z⟩ l (by omega))]
  have e : S.held = fun q => if S.root q = 0 then 0 else size S.own (S.root q - 1) 256 := rfl
  rw [e]; exact this 16 rfl 256 (Nat.le_refl _)
/-- when there is only one process, all frames in use are its own -/
theorem held_only (T : Tab S) (G : Good S.own S.m) {a} (l : S.live a) (only : ∀ q, S.live q → q = a) : S.held a = used S.own 256 := by
  rw [held_live l]
  have : ∀ n, n ≤ 256 → size S.own (S.root a - 1) n = used S.own n := fun n => by
    induction n with
    | zero => exact fun _ => rfl
    | succ n ih =>
      intro hn
      rw [size_succ, used_succ, ih (by omega)]
      cases o : S.own n with
      | none => rfl
      | some Q =>
        obtain ⟨i, l', e⟩ := T.all _ (G.no_leak (show n < 256 by omega) o)
        obtain rfl := only i l'
        simp [show Q.r = S.root i - 1 by omega]
  exact this 256 (Nat.le_refl _)
/-- **`held` in terms of the processor**: the number of frames that the page tables of process `q` lead to -/
theorem held_is (T : Tab S) (G : Good S.own S.m) {q} (l : S.live q) (X) (P : Nat → Bool) (h : ∀ g, g < 256 → (P g = true ↔ ∃ l, Leads (phys X S.m) (S.root q - 1 + 4096) l (g + 4096))) :
    (List.range 256).countP P = S.held q := by
  rw [held_live l]
  exact size_count P 256 fun g hg => (h g hg).trans (leads_iff G (T.space q l) X hg)

/-! ## Part 2. What the services change -/
/-- the same roles, the same numbers -/
theorem held_same {q} (r : S'.root q = S.root q) (o : S'.own = S.own) : S'.held q = S.held q := by unfold St.held; rw [r, o]
/-- one process has got frames -/
theorem held_grew {me k} (T : Tab S) (l : S.live me) (r : S'.root = S.root) (E : Ext S.own S.m S'.own S'.m) (W : Grew k (S.root me - 1) S.own S'.own) :
    (∀ q, S.live q → q ≠ me → S'.held q = S.held q) ∧ S'.held me + used S.own 256 = S.held me + used S'.own 256 ∧ S'.held me ≤ S.held me + k := by
  have a := size_grew E.keep W.2 256 (Nat.le_refl _)
  have l' : S'.live me := ⟨l.1, by rw [r]; exact l.2⟩
  refine ⟨fun q lq n => ?_, by rw [held_live l, held_live l', r]; exact a, ?_⟩
  · rw [held_live lq, held_live (S := S') ⟨lq.1, by rw [r]; exact lq.2⟩, r]
    exact size_other E.keep W.2 (T.other lq l (Ne.symm n)) 256 (Nat.le_refl _)
  · rw [held_live l, held_live l', r]
    have := W.1; unfold Few at this; omega
/-- **What a service does to the numbers of frames.**  Only that of the caller changes, by as many frames as are in use now and weren't before, or the other way round, and it grows by four at most, and
    only with services 1 and 4; or the caller starts a process (service 0), which has all the new frames, at most five. -/
theorem Served.held {me nr x y z : Nat} {r : Int} (H : Served S me nr x y z r S') (T : Tab S) (G : Good S.own S.m) (l : S.live me) :
    (∀ q, S.live q → q ≠ me → S'.held q = S.held q) ∧
    (nr ≠ 0 → S'.held me + used S.own 256 = S.held me + used S'.own 256 ∧ S'.held me ≤ S.held me + 4 ∧ (nr = 1 ∨ nr = 4 ∨ S'.held me ≤ S.held me)) ∧
    (nr = 0 → S'.held me = S.held me ∧ ∀ a : Nat, a < 16 → r = a → S'.held a + used S.own 256 = used S'.own 256 ∧ S'.held a ≤ 5) := by
  have triv : ∀ {S' : St}, S'.root = S.root → S'.own = S.own → nr ≠ 0 → (∀ q, S.live q → q ≠ me → S'.held q = S.held q) ∧
      (nr ≠ 0 → S'.held me + used S.own 256 = S.held me + used S'.own 256 ∧ S'.held me ≤ S.held me + 4 ∧ (nr = 1 ∨ nr = 4 ∨ S'.held me ≤ S.held me)) ∧
      (nr = 0 → S'.held me = S.held me ∧ ∀ a : Nat, a < 16 → r = a → S'.held a + used S.own 256 = used S'.own 256 ∧ S'.held a ≤ 5) := fun {S'} e1 e2 n0 => by
    have h : ∀ q, S'.held q = S.held q := fun q => held_same (congrFun e1 q) e2
    exact ⟨fun q _ _ => h q, fun _ => ⟨by rw [h, e2], by rw [h]; omega, .inr (.inr (by rw [h]; exact Nat.le_refl _))⟩, fun z => absurd z n0⟩
  unfold Served at H
  split at H
  · refine And.imp id (fun h => ⟨fun n => absurd rfl n, fun _ => h⟩) ?_
    rcases H with ⟨e, rfl, _⟩ | ⟨e, rfl, _⟩ | ⟨e, e1, e2, e3, E, _, u, _⟩ | ⟨_, _, i, f, hi, e, ni, e1, _, _, E, _, ⟨nf, W⟩, _⟩
    · exact ⟨fun _ _ _ => rfl, rfl, fun a _ _ => by omega⟩
    · exact ⟨fun _ _ _ => rfl, rfl, fun a _ _ => by omega⟩
    · -- nothing is new, because as many frames are in use as before
      have k : ∀ q, S.live q → S'.held q = S.held q := fun q lq => by
        rw [held_live lq, held_live (S := S') ⟨lq.1, by rw [e1]; exact lq.2⟩, e1]
        exact size_keep E.keep u _ 256 (Nat.le_refl _)
      exact ⟨fun q lq _ => k q lq, k me l, fun a _ _ => by omega⟩
    · have k : ∀ q, S.live q → S'.held q = S.held q := fun q lq => by
        have c : q ≠ i := fun c => ni (c ▸ lq)
        have er : S'.root q = S.root q := by rw [e1]; exact upd_ne _ _ c
        rw [held_live lq, held_live (S := S') ⟨lq.1, by rw [er]; exact lq.2⟩, er]
        exact size_other E.keep W.2 (fun h => by obtain ⟨_, w, o⟩ := T.space q lq; rw [h, nf] at o; cases o) 256 (Nat.le_refl _)
      refine ⟨fun q lq _ => k q lq, k me l, fun a ha ea => ?_⟩
      obtain rfl : a = i := by omega
      have ra : S'.root a = f + 1 := by rw [e1]; exact upd_same _ _ _
      have h := size_grew E.keep W.2 256 (Nat.le_refl _)
      rw [size_new nf G 256 (Nat.le_refl _)] at h
      have w := W.1; unfold Few at w
      rw [held_live (S := S') ⟨ha, by rw [ra]; exact Nat.succ_ne_zero _⟩, ra, Nat.add_sub_cancel]
      omega
  · rcases H with ⟨_, rfl, _⟩ | ⟨_, e1, _, _, E, W, _⟩
    · exact triv rfl rfl (by decide)
    · have h := held_grew T l e1 E W.1
      exact ⟨h.1, fun _ => ⟨h.2.1, h.2.2, .inl rfl⟩, nofun⟩
  · rcases H with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, _, _, _, rfl⟩ <;> exact triv rfl rfl (by decide)
  · rcases H with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, _, _, _, _, m', rfl, _⟩ <;> exact triv rfl rfl (by decide)
  · rcases H with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, e1, _, _, h⟩
    · exact triv rfl rfl (by decide)
    · exact triv rfl rfl (by decide)
    · have : Ext S.own S.m S'.own S'.m ∧ Grew 4 (S.root me - 1) S.own S'.own := by
        rcases h with ⟨_, E, W, _⟩ | ⟨_, v, _, E, W, _⟩ <;> exact ⟨E, W.1⟩
      have h := held_grew T l e1 this.1 this.2
      exact ⟨h.1, fun _ => ⟨h.2.1, h.2.2, .inr (.inl rfl)⟩, nofun⟩
  · rcases H with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, _, e1, _, _, _, _, U⟩
    · exact triv rfl rfl (by decide)
    · exact triv rfl rfl (by decide)
    · have f := U.frees rfl
      rcases U with ⟨e, _⟩ | ⟨e, _⟩ | ⟨_, _, g, w, hg, og, eo, _⟩
      · cases e
      · cases e
      have h := fun t => size_take og t 256
      have l' : S'.live me := ⟨l.1, by rw [e1]; exact l.2⟩
      have hm := h (S.root me - 1)
      rw [if_pos ⟨hg, rfl⟩, ← eo] at hm
      refine ⟨fun q lq n => ?_, fun _ => ?_, nofun⟩
      · rw [held_live lq, held_live (S := S') ⟨lq.1, by rw [e1]; exact lq.2⟩, e1]
        have h := h (S.root q - 1)
        rwa [if_neg fun c => T.other lq l (Ne.symm n) c.2.symm, ← eo, Nat.add_zero] at h
      · rw [held_live l, held_live l', e1]; exact ⟨by omega, by omega, .inr (.inr (by omega))⟩
  · obtain ⟨_, rfl⟩ := H; rename_i n _ _ _ _ _; exact triv rfl rfl (by omega)
/-- **What a page costs**: if a request for a page (services 1 and 4) is answered with 0, the caller has exactly the frames more that were missing for it, and with any other answer but 3 none. -/
theorem Served.cost {me nr x y z : Nat} {r : Int} (H : Served S me nr x y z r S') (T : Tab S) (G : Good S.own S.m) (l : S.live me) (h : nr = 1 ∨ nr = 4) (n : r ≠ 3) :
    S'.held me = S.held me + if r = 0 then S.need me x else 0 := by
  have h1 := ((H.held T G l).2.1 (by omega)).1
  have same : S' = S → r ≠ 0 → S'.held me = S.held me + if r = 0 then S.need me x else 0 := by rintro rfl n; rw [if_neg n]; rfl
  have done : used S'.own 256 = used S.own 256 + (if r = 0 then S.need me x else 0) → S'.held me = S.held me + if r = 0 then S.need me x else 0 := fun u => by omega
  rcases h with rfl | rfl
  · rcases (show Mmapped S me x _ r S' from H) with ⟨e, q, _⟩ | ⟨_, _, _, _, M⟩
    · exact same q (by omega)
    · exact done (M.cost G (T.space me l) n)
  · rcases (show Published S me x y r S' from H) with ⟨e, q, _⟩ | ⟨e, q, _⟩ | ⟨_, _, _, _, ⟨_, M⟩ | ⟨rfl, _, _, L⟩⟩
    · exact same q (by omega)
    · exact same q (by omega)
    · exact done (M.cost G (T.space me l) n)
    · exact done L.2.1.2
/-- what is missing on the way to an address depends only on the frames of this address space -/
theorem miss_roles {own own' : Nat → Option Role} {m m' : Nat → Nat} {r : Nat} (G : Good own m) (G' : Good own' m') (e : ∀ g Q, g < 256 → Q.r = r → (own' g = some Q ↔ own g = some Q)) (va) :
    ∀ l t π w, t < 256 → own t = some ⟨r, l, π, w⟩ → (l = 4 → ix va 3 ≠ 511) → miss m' l t va = miss m l t va
  | 0, _, _, _, _, _, _ => rfl
  | l + 1, t, π, w, ht, o, nk => by
    have i := ix_lt va l
    have l4 := (G.top t _ ht o).1
    have o' := (e t _ ht rfl).2 o
    have n3 : l = 3 → ix va l ≠ 511 := fun e => by subst e; exact nk rfl
    rcases G.down t _ l _ ht o rfl i n3 with z | ⟨g, w', hg, og, _⟩
    · rcases G'.down t _ l _ ht o' rfl i n3 with z' | ⟨g, w', hg, og, _⟩
      · rw [miss_zero ht z, miss_zero ht z']
      · exact absurd ((e g _ hg rfl).1 og) (G.free_place ht o i z hg)
    · rw [G.miss_role ht o hg og rfl, G'.miss_role ht o' hg ((e g _ hg rfl).2 og) rfl]
      exact miss_roles G G' e va l g _ w' hg og fun h => by dsimp only at l4; omega
/-- **What the others do doesn't change the frames of a process**: the same frames, in the same roles -/
theorem Served.roles {me nr x y z : Nat} {r : Int} (H : Served S me nr x y z r S') (T : Tab S) (G : Good S.own S.m) (l : S.live me) {q : Nat} (lq : S.live q) (n : q ≠ me) :
    ∀ g Q, g < 256 → Q.r = S.root q - 1 → (S'.own g = some Q ↔ S.own g = some Q) := by
  have grew : ∀ {s own' m'}, Ext S.own S.m own' m' → Only s S.own own' → s ≠ S.root q - 1 → ∀ g Q, g < 256 → Q.r = S.root q - 1 → (own' g = some Q ↔ S.own g = some Q) := fun E O ns g Q hg e =>
    ⟨fun o => (O g Q hg o).resolve_right fun h => ns (h.symm.trans e), E.keep g Q hg⟩
  have same : S' = S → ∀ g Q, g < 256 → Q.r = S.root q - 1 → (S'.own g = some Q ↔ S.own g = some Q) := by rintro rfl; exact fun _ _ _ _ => .rfl
  have ns := T.other l lq n
  unfold Served at H
  split at H
  · rcases H with ⟨_, e, _⟩ | ⟨_, e, _⟩ | ⟨_, _, _, _, E, _, u, _⟩ | ⟨_, _, i, f, _, _, _, _, _, _, E, _, ⟨nf, W⟩, _⟩
    · exact same e
    · exact same e
    · exact fun g Q hg _ => by rw [own_keep E.keep u g hg]
    · exact grew E W.2 fun h => by obtain ⟨_, w, o⟩ := T.space q lq; rw [← h, nf] at o; cases o
  · rcases H with ⟨_, e, _⟩ | ⟨_, _, _, _, E, W, _⟩
    · exact same e
    · exact grew E W.1.2 ns
  · rcases H with ⟨_, e, _⟩ | ⟨_, e, _⟩ | ⟨_, e, _⟩ | ⟨_, _, _, _, e⟩
    iterate 3 exact same e
    rw [e]; exact fun _ _ _ _ => .rfl
  · rcases H with ⟨_, e, _⟩ | ⟨_, e, _⟩ | ⟨_, e, _⟩ | ⟨_, _, _, _, _, m', e, _⟩
    iterate 3 exact same e
    rw [e]; exact fun _ _ _ _ => .rfl
  · rcases H with ⟨_, e, _⟩ | ⟨_, e, _⟩ | ⟨_, _, _, _, ⟨_, E, W, _⟩ | ⟨_, v, _, E, W, _⟩⟩
    · exact same e
    · exact same e
    · exact grew E W.1.2 ns
    · exact grew E W.1.2 ns
  · rcases H with ⟨_, e, _⟩ | ⟨_, e, _⟩ | ⟨_, _, _, _, _, _, _, U⟩
    · exact same e
    · exact same e
    · rcases U with ⟨e, _⟩ | ⟨e, _⟩ | ⟨_, _, g, w, hg, og, eo, _⟩
      · cases e
      · cases e
      intro g' Q hg' e
      rw [eo]
      by_cases c : g' = g
      · subst c; rw [og, show Unmap.take S.own g' g' = none from upd_same _ _ _]
        exact ⟨nofun, fun h => by cases h; exact absurd e ns⟩
      · rw [Unmap.take_ne c]
  · exact same H.2
theorem Quitted.roles {me : Nat} (H : Quitted S me S') (T : Tab S) {q : Nat} (lq : S.live q) (n : q ≠ me) : ∀ g Q, g < 256 → Q.r = S.root q - 1 → (S'.own g = some Q ↔ S.own g = some Q) := fun g Q hg e => by
  rcases H with ⟨rfl, _⟩ | ⟨lm, _, _, _, _, D⟩
  · exact .rfl
  · rw [D.1, without_some]
    exact ⟨fun h => h.1, fun h => ⟨h, fun c => T.other lm lq n (c.symm.trans e)⟩⟩
/-- so a page costs as much as before -/
theorem need_same {q : Nat} (T : Tab S) (G : Good S.own S.m) (G' : Good S'.own S'.m) (lq : S.live q) (r : S'.root q = S.root q) (e : ∀ g Q, g < 256 → Q.r = S.root q - 1 → (S'.own g = some Q ↔ S.own g = some Q)) (va) :
    S'.need q va = S.need q va := by
  obtain ⟨hs, w, o⟩ := T.space q lq
  unfold St.need Paging.need; rw [r]; split
  · exact miss_roles G G' e va 4 _ 0 w hs o fun _ => low_ix ‹_›
  · rfl
/-- the services other than 0, 1, 4 and 5 leave all numbers as they are -/
theorem Served.same {me nr x y z : Nat} {r : Int} (H : Served S me nr x y z r S') (h : nr = 2 ∨ nr = 3 ∨ 5 < nr) (q) : S'.held q = S.held q := by
  unfold Served at H
  split at H
  · omega
  · omega
  · rcases H with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, _, _, _, rfl⟩ <;> rfl
  · rcases H with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, _, _, _, _, m', rfl, _⟩ <;> rfl
  · omega
  · omega
  · obtain ⟨_, rfl⟩ := H; rfl
/-- every number but the caller's and that of a new process is as before -/
theorem Served.old {me nr x y z : Nat} {r : Int} (H : Served S me nr x y z r S') (T : Tab S) (G : Good S.own S.m) (l : S.live me) {q : Nat} (hq : q < 16) (n : q ≠ me)
    (c : ¬ (nr = 0 ∧ r = q)) : S'.held q = S.held q := by
  by_cases lq : S.live q
  · exact (H.held T G l).1 q lq n
  · rw [held_dead hq lq, held_dead hq fun l' => (H.born l').elim lq fun h => c ⟨h.1, h.2.1⟩]
/-- the end of a process -/
theorem Quitted.held {me : Nat} (H : Quitted S me S') (T : Tab S) : ∀ q, q < 16 → S'.held q = upd S.held me 0 q := fun q hq => by
  by_cases c : q = me
  · subst c; rw [upd_same]; exact held_dead hq H.gone
  · rw [upd_ne _ _ c]
    by_cases lq : S.live q
    · have k := H.live (Ne.symm c)
      rcases H with ⟨rfl, _⟩ | ⟨lm, _, _, _, _, D⟩
      · rfl
      · rw [held_live lq, held_live (S := S') (k.1.2 lq), k.2, D.1]
        exact size_without (T.other lq lm (Ne.symm c)) 256
    · rw [held_dead hq lq, held_dead hq fun h => lq ((H.live (Ne.symm c)).1.1 h)]

/-! ## Part 3. Room for everybody -/
/-- `f q` or 12, whichever is more, for the first `n` processes, added up -/
def total (f : Nat → Nat) : Nat → Nat := sums fun q => max (f q) 12
/-- the same without process `me` -/
def others (f : Nat → Nat) (me : Nat) : Nat → Nat := sums fun q => if q = me then 0 else max (f q) 12
/-- **Process `me` may have `d` more frames**: after that every other process, also one that doesn't exist yet, could still have 12.  (`f q` is what process `q` has now.) -/
def Grants (f : Nat → Nat) (me d : Nat) : Prop := f me + d + others f me 16 ≤ 256
theorem others_total (f : Nat → Nat) {me : Nat} : ∀ n, others f me n + (if me < n then max (f me) 12 else 0) = total f n
  | 0 => rfl
  | n + 1 => by
    have ih := others_total f (me := me) n
    unfold others total at *
    rw [sums_succ, sums_succ]
    by_cases c : n = me
    · subst c; rw [if_neg (Nat.lt_irrefl _)] at ih; rw [if_pos rfl, if_pos (Nat.lt_succ_self _)]; omega
    · rw [if_neg c, ← ih]
      by_cases d : me < n
      · rw [if_pos d, if_pos (by omega)]; omega
      · rw [if_neg d, if_neg (by omega)]; omega
theorem others_congr {f g : Nat → Nat} {me : Nat} (h : ∀ q, q < 16 → q ≠ me → f q = g q) : others f me 16 = others g me 16 := sums_congr 16 fun q hq => by
  by_cases c : q = me
  · rw [if_pos c, if_pos c]
  · rw [if_neg c, if_neg c, h q hq c]
/-- one number changes -/
theorem total_change {f g : Nat → Nat} {me : Nat} (hm : me < 16) (h : ∀ q, q < 16 → q ≠ me → f q = g q) : total g 16 + max (f me) 12 = total f 16 + max (g me) 12 := by
  have a := others_total f (me := me) 16; have b := others_total g (me := me) 16
  rw [if_pos hm] at a b; rw [others_congr h] at a; omega
theorem sums_le {f g : Nat → Nat} : ∀ n, (∀ q, q < n → f q ≤ g q) → sums f n ≤ sums g n
  | 0, _ => Nat.le_refl _
  | n + 1, h => by unfold sums; have := sums_le n fun q l => h q (by omega); have := h n (by omega); omega
/-- the numbers in the kernel are right, and there is room for 12 frames for everybody -/
def Shares (S : St) (f : Nat → Nat) : Prop := (∀ q, q < 16 → f q = S.held q) ∧ total f 16 ≤ 256
/-- the first process: it may have up to 76 frames -/
theorem Shares.first (T : Tab S) (G : Good S.own S.m) {a} (l : S.live a) (only : ∀ q, S.live q → q = a) (h : used S.own 256 ≤ 76) : Shares S (upd (fun _ => 0) a (used S.own 256)) := by
  refine ⟨fun q hq => ?_, ?_⟩
  · by_cases c : q = a
    · subst c; rw [upd_same]; exact (held_only T G l only).symm
    · rw [upd_ne _ _ c]; exact (held_dead hq fun l' => c (only q l')).symm
  · have ch := total_change (f := fun _ => 0) (g := upd (fun _ => 0) a (used S.own 256)) l.1 fun q _ n => by rw [upd_ne _ _ n]
    rw [upd_same, show total (fun _ => 0) 16 = 192 from rfl] at ch; omega
/-- **whoever has no more than 12 frames afterwards may have them**, whatever the others have; and to ask for none is always allowed -/
theorem Shares.grants {f me d} (H : Shares S f) (hm : me < 16) (h : f me + d ≤ 12 ∨ d = 0) : Grants f me d := by
  have a := others_total f (me := me) 16
  rw [if_pos hm] at a
  have := H.2; unfold Grants; omega
/-- **Room**: for each process up to 12 frames, less those that it has, are free -/
theorem Shares.free {f} (H : Shares S f) (T : Tab S) (G : Good S.own S.m) : used S.own 256 + sums (fun q => 12 - f q) 16 ≤ 256 := by
  rw [← held_sum T G, ← sums_congr 16 H.1, ← sums_add]
  exact Nat.le_trans (sums_le 16 fun q _ => by omega) H.2
theorem Shares.free_one {f} (H : Shares S f) (T : Tab S) (G : Good S.own S.m) {q} (hq : q < 16) : used S.own 256 + (12 - f q) ≤ 256 := by
  have h := H.free T G
  have : ∀ n, q < n → 12 - f q ≤ sums (fun q => 12 - f q) n := fun n => by
    induction n with
    | zero => omega
    | succ n ih =>
      intro l; unfold sums
      by_cases c : q = n
      · subst c; omega
      · have := ih (by omega); omega
  have := this 16 hq; omega
/-- whoever may have `d` more frames finds as many that are free -/
theorem Shares.enough {f me d} (H : Shares S f) (T : Tab S) (G : Good S.own S.m) (hm : me < 16) (g : Grants f me d) : used S.own 256 + d ≤ 256 := by
  rw [← held_sum T G, ← sums_congr 16 H.1]
  have : ∀ n, sums f n ≤ others f me n + if me < n then f me else 0 := fun n => by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      unfold others at *
      rw [sums_succ, sums_succ]
      by_cases c : n = me
      · subst c; rw [if_neg (Nat.lt_irrefl _)] at ih; rw [if_pos rfl, if_pos (Nat.lt_succ_self _)]; omega
      · rw [if_neg c]
        by_cases d : me < n
        · rw [if_pos d] at ih; rw [if_pos (by omega)]; omega
        · rw [if_neg d] at ih; rw [if_neg (by omega)]; omega
  have := this 16
  rw [if_pos hm] at this
  unfold Grants at g; omega
/-- nobody has more than 76 -/
theorem Shares.most {f me} (H : Shares S f) (hm : me < 16) : f me ≤ 76 := by
  have ch := total_change (f := f) (g := upd f me 0) hm fun q _ n => (upd_ne _ _ n).symm
  have b : total (fun _ => 0) 16 ≤ total (upd f me 0) 16 := sums_le 16 fun q _ => Nat.max_le.2 ⟨Nat.zero_le _, Nat.le_max_right _ _⟩
  rw [upd_same] at ch; rw [show total (fun _ => 0) 16 = 192 from rfl] at b
  have := H.2; omega
/-- **What the kernel answers and does**: a request to write a character (service 7) or to read one (8) is answered with 0, and nothing changes (what is written or read: `Talks` in `Trap.lean`); a request for a page (services 1 and 4) is
    refused with 3 if the process may not have the frames that are missing for it; else the service is as in `Process.lean`. -/
def Answered (S : St) (f : Nat → Nat) (me nr x y z : Nat) (a : Int) (S' : St) : Prop :=
  (nr = 7 ∨ nr = 8) ∧ a = 0 ∧ S' = S ∨ (nr = 1 ∨ nr = 4) ∧ ¬ Grants f me (S.need me x) ∧ a = 3 ∧ S' = S ∨ (¬ (nr = 7 ∨ nr = 8) ∧ ((nr = 1 ∨ nr = 4) → Grants f me (S.need me x))) ∧ Served S me nr x y z a S'
/-- it is the service itself, unless it was refused -/
theorem Answered.served {f} {me nr x y z : Nat} {a : Int} (A : Answered S f me nr x y z a S') (h : nr ≠ 1 ∧ nr ≠ 4 ∨ a ≠ 3) (n7 : ¬ (nr = 7 ∨ nr = 8) := by decide) : Served S me nr x y z a S' := by
  rcases A with ⟨h, _⟩ | ⟨h1, _, h2, _⟩ | ⟨_, A⟩
  · exact absurd h n7
  · omega
  · exact A
theorem Answered.kept {f} {me nr x y z : Nat} {a : Int} {q va} (A : Answered S f me nr x y z a S') (T : Tab S) (G : Good S.own S.m)
    (l : S.live q) (n : me ≠ q) (o : Outside (S.buf q) (S.len q) va) : Kept S S' q va := by
  rcases A with ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, A⟩
  · exact .refl _ _ _
  · exact .refl _ _ _
  · exact A.kept T G l n o
theorem Answered.faults {f} {me nr x y z : Nat} {r : Int} {q : Nat} (A : Answered S f me nr x y z r S') (T : Tab S) (G : Good S.own S.m)
    (l : S.live q) (n : me ≠ q) (X va a) : S'.view X q va a = none ↔ S.view X q va a = none := by
  rcases A with ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, A⟩
  · exact .rfl
  · exact .rfl
  · exact A.faults T G l n X va a
theorem Answered.live {f} {me nr x y z : Nat} {r : Int} (A : Answered S f me nr x y z r S') {q} (l : S.live q) : S'.live q ∧ S'.root q = S.root q := by
  rcases A with ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, A⟩
  · exact ⟨l, rfl⟩
  · exact ⟨l, rfl⟩
  · exact A.live l
theorem Answered.text {f} {me nr x y z : Nat} {r : Int} {q va v : Nat} {X} (A : Answered S f me nr x y z r S') (T : Tab S) (G : Good S.own S.m) (l : S.live q)
    (e : S.view X q va .exec = some v) : S'.view X q va .exec = some v := by
  rcases A with ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, A⟩
  · exact e
  · exact e
  · exact A.text T G l e
theorem Answered.born {f} {me nr x y z : Nat} {r : Int} {q : Nat} (A : Answered S f me nr x y z r S') (l : S'.live q) : S.live q ∨ nr = 0 ∧ r = q ∧ x < 2 ^ 47 := by
  rcases A with ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, A⟩
  · exact .inl l
  · exact .inl l
  · exact A.born l
theorem Answered.new {f} {me x y z a : Nat} (A : Answered S f me 0 x y z a S') (l : a < 16) : ¬ S.live a ∧ S'.live a ∧ x < 2 ^ 47 :=
  Launched.new (A.served (.inl (by decide))) l
/-- the first `n` summands are at most all of them -/
theorem others_mono (f : Nat → Nat) (me : Nat) {i} : ∀ n, i ≤ n → others f me i ≤ others f me n
  | 0, h => by obtain rfl : i = 0 := by omega
               exact Nat.le_refl _
  | n + 1, h => by
    by_cases c : i = n + 1
    · rw [c]; exact Nat.le_refl _
    · exact Nat.le_trans (others_mono f me n (by omega)) (by unfold others; rw [sums_succ]; exact Nat.le_add_right _ _)
/-- **3 is the answer exactly if the process may not have the frames that are missing**, since otherwise they are always free -/
theorem Answered.refused {f} {me nr x y z : Nat} {a : Int} (A : Answered S f me nr x y z a S') (h : nr = 1 ∨ nr = 4) (H : Shares S f) (T : Tab S) (G : Good S.own S.m) (l : S.live me) : a = 3 ↔ ¬ Grants f me (S.need me x) := by
  rcases A with ⟨c, _⟩ | ⟨_, g, e, _⟩ | ⟨⟨_, gr⟩, A⟩
  · omega
  · exact ⟨fun _ => g, fun _ => e⟩
  have g := gr h
  refine ⟨fun e => ?_, fun n => absurd g n⟩
  have u := H.enough T G l.1 g
  subst e
  rcases h with rfl | rfl
  · rcases (show Mmapped S me x _ 3 S' from A) with ⟨e, _⟩ | ⟨_, _, _, _, M⟩
    · cases e
    · exact absurd rfl (M.enough u)
  · rcases (show Published S me x y 3 S' from A) with ⟨e, _⟩ | ⟨e, _⟩ | ⟨_, _, _, _, ⟨_, M⟩ | ⟨e, _⟩⟩
    · cases e
    · cases e
    · exact absurd rfl (M.enough u)
    · cases e
/-- **A page costs the frames that are missing for it, and a request that fails costs nothing.** -/
theorem Answered.cost {f} {me nr x y z : Nat} {a : Int} (A : Answered S f me nr x y z a S') (h : nr = 1 ∨ nr = 4) (H : Shares S f) (T : Tab S) (G : Good S.own S.m) (l : S.live me) :
    S'.held me = S.held me + if a = 0 then S.need me x else 0 := by
  have e := A.refused h H T G l
  rcases A with ⟨c, _⟩ | ⟨_, g, rfl, rfl⟩ | ⟨⟨_, gr⟩, A⟩
  · omega
  · rfl
  · exact A.cost T G l h fun c => e.1 c (gr h)
/-- **Afterwards there is still room for everybody.** -/
theorem Answered.room {f} {me nr x y z : Nat} {a : Int} (A : Answered S f me nr x y z a S') (H : Shares S f) (T : Tab S) (G : Good S.own S.m) (l : S.live me) : Shares S' S'.held := by
  refine ⟨fun _ _ => rfl, ?_⟩
  have e0 : total S.held 16 = total f 16 := (sums_congr 16 fun q hq => by rw [H.1 q hq]).symm
  have H2 := H.2
  have co := fun h => A.cost h H T G l
  rcases A with ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨⟨_, gr⟩, A⟩
  · omega
  · omega
  obtain ⟨h1, h2, h3⟩ := A.held T G l
  -- a process that isn't there afterwards wasn't there before, or it is the new one
  have d : ∀ q, q < 16 → q ≠ me → ¬ (nr = 0 ∧ a = q) → S.held q = S'.held q := fun q hq n c => (A.old T G l hq n c).symm
  by_cases z : nr = 0
  · obtain ⟨h5, h4⟩ := h3 z
    by_cases c : ∃ i : Nat, i < 16 ∧ a = i
    · obtain ⟨i, hi, rfl⟩ := c
      have ni : ¬ S.live i := by subst z; exact (Launched.new A hi).1
      have ch := total_change (f := S.held) (g := S'.held) hi fun q hq n => by
        by_cases c : q = me
        · subst c; exact h5.symm
        · exact d q hq c fun h => n (by have := h.2; omega)
      have := (h4 i hi rfl).2
      rw [held_dead hi ni] at ch; omega
    · have : total S'.held 16 = total S.held 16 := sums_congr 16 fun q hq => by
        by_cases e : q = me
        · subst e; rw [h5]
        · rw [d q hq e fun h => c ⟨q, hq, h.2⟩]
      omega
  · obtain ⟨_, h5, h6⟩ := h2 z
    have ch := total_change (f := S.held) (g := S'.held) l.1 fun q hq n => d q hq n fun h => z h.1
    by_cases c : nr = 1 ∨ nr = 4
    · have g := gr c
      have o := others_total f (me := me) 16
      rw [if_pos l.1] at o
      have := H.1 me l.1
      have co := co c
      unfold Grants at g; split at co <;> omega
    · have := h6.resolve_left (fun h => c (.inl h)) |>.resolve_left (fun h => c (.inr h))
      omega
/-- **There is always room for a new process**: `launch` doesn't fail for want of memory, if there is a number for it -/
theorem Answered.launched {f} {me x y z : Nat} {a : Int} (A : Answered S f me 0 x y z a S') (H : Shares S f) (T : Tab S) (G : Good S.own S.m) : a ≠ 17 := by
  have A : Launched S me x y a S' := A.served (.inl (by decide))
  rintro rfl
  rcases A with ⟨e, _⟩ | ⟨e, _⟩ | ⟨_, _, _, _, _, _, _, u, F⟩ | ⟨_, _, i, f, _, e, _⟩
  · cases e
  · cases e
  · obtain ⟨i, hi, n⟩ := F
    have := H.free_one T G hi; rw [H.1 i hi, held_dead hi n] at this; omega
  · omega
theorem Quitted.room {f} {me : Nat} (Q : Quitted S me S') (H : Shares S f) (T : Tab S) (hm : me < 16) : Shares S' (upd f me 0) := by
  refine ⟨fun q hq => ?_, ?_⟩
  · rw [Q.held T q hq]; unfold upd; split
    · rfl
    · exact H.1 q hq
  · have ch := total_change (f := f) (g := upd f me 0) hm fun q _ n => (upd_ne _ _ n).symm
    rw [upd_same] at ch; have := H.2; omega
end
end MIR.Calls.Paging.Process
