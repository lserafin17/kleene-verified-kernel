-- SPDX-License-Identifier: Apache-2.0
/-
  The lock server and its clients do write: there are steps of the machine of `Many.lean` in which any number of lines are written, three by each client, one client after the other (`gets_lines`).  So `lines_whole` in `Mutex.lean` isn't true just because nothing happens.

  This is about one way in which the processes can have their turns.  It isn't true on every fair run that the lines go on: see the limits in claude/services.md.
-/
import Goes
import Mutex
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option autoImplicit false
set_option linter.deprecated false
namespace Many.Mutex
open MIR.Locks
open Many.Library
open Solo (View)
open Solo.Parrot (read written written_app)
/-- the process `x` runs the program `k`, its protocol `P` is in the state `s`, and its window in the state `b` -/
def Is {σ : Type} (P : Proto σ) (k : Nat) (C : Crew) (x : Nat) (s : σ) (b : Box) : Prop := ∃ X, C x = some X ∧ (X.k = k ∧ X.whole = decide (k = 0)) ∧ X.box = b ∧ P.run (evs X.A) = some s
section
variable {p : Nat → Prog} {S0 : View} {q : Nat}
/-- there are steps of the small machine, in which `O` is written, to processes as `C` says -/
def Gets (p : Nat → Prog) (S0 : View) (q : Nat) (O : List Nat) (C : Crew) : Prop := ∃ es N, Steps (alone q S0) es N ∧ written es = O ∧ Matches 3 p S0 N C
variable (Y : Ready 3 p) (Ro : Roomy S0) (al : ∀ {k A}, Poss p k A → Allowed k A) {O : List Nat} {C : Crew} {x y k : Nat} {σ τ : Type} {P : Proto σ} {P2 : Proto τ} {k2 : Nat} {s : σ} {s2 : τ}
theorem Is.same {X : Actor} {b : Box} (a : X.k = k ∧ X.whole = decide (k = 0)) (c : X.box = b) (r : P.run (evs X.A) = some s) : Is P k (C.set x (some X)) x s b := ⟨X, set_same, a, c, r⟩
theorem Is.other {b : Box} {Z} (h : Is P k C x s b) (n : x ≠ y) : Is P k (C.set y Z) x s b := by obtain ⟨X, a, r⟩ := h; exact ⟨X, (set_ne n).trans a, r⟩
include Y Ro al
omit Y Ro al in
theorem Gets.more {C' : Crew} {o : List Nat} (g : Gets p S0 q O C) (h : ∀ {N}, Matches 3 p S0 N C → Leads 3 p S0 N [] o C') : Gets p S0 q (O ++ o) C' := by
  obtain ⟨es, N, s, w, m⟩ := g
  obtain ⟨es', N', s', _, w', m'⟩ := h m
  exact ⟨_, N', s.trans s', by rw [written_app, w, w'], m'⟩
omit Y Ro in
/-- the calls that a process has made follow its protocol -/
theorem Gets.ok (g : Gets p S0 q O C) {X : Actor} (c : C x = some X) (n : X.A ≠ []) : Allowed X.k X.A := by
  obtain ⟨es, N, _, _, m⟩ := g
  rcases m x with ⟨_, h⟩ | ⟨T, X', t, c', G⟩
  · rw [c] at h; cases h
  cases c.symm.trans c'
  cases G.life with
  | mail _ a => exact absurd a n
  | data _ a => exact absurd a n
  | run _ _ _ w => exact al (has_state w)
  | waits _ b => exact al ⟨_, b⟩
/-- the next call of a process whose window is closed -/
theorem Gets.next (g : Gets p S0 q O C) (hk : ∀ {A}, Allowed k A → P.Ok (evs A)) (h : Is P k C x s .shut) : ∃ X f a b, C x = some X ∧ (X.k = k ∧ X.whole = decide (k = 0)) ∧ X.box = .shut ∧ P.run (evs X.A) = some s ∧
    (∀ r, f.can r → ∃ s', P.next s (evOf ⟨f, a, b, r⟩) = some s' ∧ P.run (evs (X.A ++ [⟨f, a, b, r⟩])) = some s') ∧ ∀ {o C'}, (∀ {N}, Library.Next 3 p S0 N C x X a b f → Leads 3 p S0 N [] o C') → Gets p S0 q (O ++ o) C' := by
  obtain ⟨X, c, xk, b, r⟩ := h
  obtain ⟨es, N, st, w, m⟩ := g
  obtain ⟨f, a, b', ps, nx_⟩ := m.next Y Ro c b
  refine ⟨X, f, a, b', c, xk, b, r, fun r' ok => nx r (hk (xk.1 ▸ al (ps r' ok))), fun {o C'} h => ?_⟩
  obtain ⟨es', N', s', _, w', m'⟩ := h nx_
  exact ⟨_, N', st.trans s', by rw [written_app, w, w'], m'⟩
/-- it opens its window -/
theorem Gets.recvs (g : Gets p S0 q O C) (hk : ∀ {A}, Allowed k A → P.Ok (evs A)) (h : Is P k C x s .shut) (f : ∀ {c s'}, P.next s (evOf c) = some s' → c.fn = .recv) : ∃ C', Gets p S0 q O C' ∧ Is P k C' x s .open_ ∧ ∀ y, y ≠ x → C' y = C y := by
  obtain ⟨X, fn, a, b, c, xk, bx, r, ps, go⟩ := g.next Y Ro al hk h
  obtain ⟨_, n, _⟩ := ps 0 (fn.zero)
  obtain rfl : fn = .recv := f n
  have := go (o := []) fun h => h
  rw [List.append_nil] at this
  exact ⟨_, this, .same xk rfl r, fun y n => set_ne n⟩
/-- a message has come, and it looks at it -/
theorem Gets.hears {w : Nat} (g : Gets p S0 q O C) (hk : ∀ {A}, Allowed k A → P.Ok (evs A)) (h : Is P k C x s (.full w)) : ∃ s', P.next s (evOf ⟨.recv, 0, 0, w⟩) = some s' ∧ ∃ C', Gets p S0 q O C' ∧ Is P k C' x s' .shut ∧ ∀ y, y ≠ x → C' y = C y := by
  obtain ⟨X, c, xk, b, r⟩ := h
  have g' := g.more (o := []) fun m => m.hear Y Ro c b
  rw [List.append_nil] at g'
  obtain ⟨s', a, r'⟩ := nx (c := ⟨.recv, 0, 0, w⟩) r (hk (by have := g'.ok al (x := x) set_same (by unfold Actor.did; simp); rw [show (X.did _).k = k from xk.1] at this; exact this))
  exact ⟨s', a, _, g', .same xk rfl r', fun y n => set_ne n⟩
/-- it sends a message, which arrives -/
theorem Gets.sends {w : Nat} (g : Gets p S0 q O C) (hk : ∀ {A}, Allowed k A → P.Ok (evs A)) (h : Is P k C x s .shut) (h2 : Is P2 k2 C y s2 .open_) (ne : y ≠ x) (f : ∀ {c s'}, P.next s (evOf c) = some s' → c.fn = .send ∧ c.a = y ∧ c.b = w) :
    ∃ s', P.next s (evOf ⟨.send, y, w, 0⟩) = some s' ∧ ∃ C', Gets p S0 q O C' ∧ Is P k C' x s' .shut ∧ Is P2 k2 C' y s2 (.full w) ∧ ∀ z, z ≠ x → z ≠ y → C' z = C z := by
  obtain ⟨X, fn, a, b, c, xk, bx, r, ps, go⟩ := g.next Y Ro al hk h
  obtain ⟨Z, c2, zk, bz, r2⟩ := h2
  obtain ⟨s', n, r'⟩ := ps 0 (fn.zero)
  obtain ⟨e1, e2, e3⟩ := f n
  dsimp only at e1 e2 e3
  subst e1 e2 e3
  have := go (o := []) fun h => h Z ne c2 bz
  rw [List.append_nil] at this
  exact ⟨s', n, _, this, .other (.same (X := X.did _) xk rfl r') (Ne.symm ne), .same (X := { Z with box := .full b }) zk rfl r2, fun z n1 n2 => (set_ne n2).trans (set_ne n1)⟩
/-- it writes a character -/
theorem Gets.puts {a : Nat} (g : Gets p S0 q O C) (hk : ∀ {A}, Allowed k A → P.Ok (evs A)) (h : Is P k C x s .shut) (f : ∀ {c s'}, P.next s (evOf c) = some s' → c.fn = .put ∧ c.a = a) :
    ∃ s', P.next s (evOf ⟨.put, a, 0, 0⟩) = some s' ∧ ∃ C', Gets p S0 q (O ++ [a % 256]) C' ∧ Is P k C' x s' .shut ∧ ∀ z, z ≠ x → C' z = C z := by
  obtain ⟨X, fn, a, b, c, xk, bx, r, ps, go⟩ := g.next Y Ro al hk h
  obtain ⟨s', n, r'⟩ := ps 0 (fn.zero)
  obtain ⟨e1, e2⟩ := f n
  dsimp only at e1 e2
  subst e1 e2
  refine ⟨s', n, _, go fun h => h, .same (X := X.did _) xk rfl ?_, fun z n => set_ne n⟩
  rw [show evs (X.did ⟨.put, a, 0, 0⟩).A = evs (X.A ++ [⟨.put, a, b, 0⟩]) by show evs (X.A ++ _) = _; unfold evs; rw [List.map_append, List.map_append]; rfl]; exact r'
/-- it starts a process -/
theorem Gets.starts {a i j : Nat} (g : Gets p S0 q O C) (hk : ∀ {A}, Allowed k A → P.Ok (evs A)) (h : Is P k C x s .shut) (f : ∀ {c s'}, P.next s (evOf c) = some s' → c.fn = .start ∧ c.a = a) (no : C i = none) (i16 : i < 16) (k0 : k = 0) (a3 : a < 3) (ja : j = a) :
    ∃ s', P.next s (evOf ⟨.start, a, 0, i⟩) = some s' ∧ ∃ C', Gets p S0 q O C' ∧ Is P k C' x s' .shut ∧ C' i = some ⟨j, false, [], .shut⟩ ∧ ∀ z, z ≠ x → z ≠ i → C' z = C z := by
  obtain ⟨X, fn, a, b, c, xk, bx, r, ps, go⟩ := g.next Y Ro al hk h
  obtain ⟨_, n, _⟩ := ps 0 (fn.zero)
  obtain ⟨e1, e2⟩ := f n
  dsimp only at e1 e2
  subst e1 e2
  obtain ⟨s', n, r'⟩ := ps i (show i < 100 by omega)
  have ne : x ≠ i := fun e => by rw [← e, c] at no; cases no
  have := go (o := []) fun h => h i j no i16 (by subst k0 ja; unfold shelf; rw [xk.2, if_pos (by decide), if_pos a3])
  rw [List.append_nil] at this
  refine ⟨s', n, _, this, .other (.same (X := X.did _) xk rfl ?_) ne, set_same, fun z n1 n2 => (set_ne n2).trans (set_ne n1)⟩
  rw [show evs (X.did ⟨.start, a, 0, i⟩).A = evs (X.A ++ [⟨.start, a, b, i⟩]) by show evs (X.A ++ _) = _; unfold evs; rw [List.map_append, List.map_append]; rfl]; exact r'
/-- it is over -/
theorem Gets.exits (g : Gets p S0 q O C) (hk : ∀ {A}, Allowed k A → P.Ok (evs A)) (h : Is P k C x s .shut) (f : ∀ {c s'}, P.next s (evOf c) = some s' → c.fn = .exit) : ∃ C', Gets p S0 q O C' ∧ C' x = none ∧ ∀ y, y ≠ x → C' y = C y := by
  obtain ⟨X, fn, a, b, c, xk, bx, r, ps, go⟩ := g.next Y Ro al hk h
  obtain ⟨_, n, _⟩ := ps 0 (fn.zero)
  obtain rfl : fn = .exit := f n
  have := go (o := []) fun h => h
  rw [List.append_nil] at this
  exact ⟨_, this, set_same, fun y n => set_ne n⟩
/-! ## A client writes a line -/
/-- **One line**: a client that is about to ask for the lock, while nobody has it -/
theorem Gets.line_ {kk c n : Nat} (g : Gets p S0 q O C) (ne : kk ≠ c) (c16 : c < 16) (n3 : n < 3) (hs : Is keeperP 1 C kk (.idle false []) .shut) (hc : Is writerP 2 C c (.ask c kk n) .shut) :
    ∃ C', Gets p S0 q (O ++ line c) C' ∧ Is keeperP 1 C' kk (.idle false []) .shut ∧ Is writerP 2 C' c (.ask c kk (n + 1)) .shut ∧ ∀ z, z ≠ kk → z ≠ c → C' z = C z := by
  have keep : ∀ {σ : Type} {P : Proto σ} {k x s b} {C C' : Crew}, C' x = C x → Is P k C x s b → Is P k C' x s b := fun e ⟨X, a, r⟩ => ⟨X, e.trans a, r⟩
  -- it asks
  obtain ⟨C1, g, hs, o1⟩ := g.recvs Y Ro al (k := 1) id hs fun h => (kp_idle h).1
  have hc := keep (o1 c (Ne.symm ne)) hc
  obtain ⟨s1, e, C2, g, hc, hs, o2⟩ := g.sends Y Ro al (k := 2) (w := c) id hc hs ne fun {c0 s'} h => by
    rcases wr_ask h with ⟨_, a, b, c, _⟩ | ⟨a, _⟩
    · exact ⟨a, by omega, by omega⟩
    · omega
  obtain ⟨_, _, _, _, e⟩ | ⟨a, _⟩ := wr_ask e
  rotate_left
  · omega
  rw [if_pos rfl] at e; subst e
  obtain ⟨C3, g, hc, o3⟩ := g.recvs Y Ro al (k := 2) id hc fun h => (wr_wait h).1
  have hs := keep (o3 kk ne) hs
  -- it gets the lock
  obtain ⟨s2, e, C4, g, hs, o4⟩ := g.hears Y Ro al (k := 1) id hs
  obtain ⟨_, e⟩ := kp_idle e
  rw [if_neg (by dsimp only; omega), if_pos (by decide)] at e
  replace e : s2 = .grant c [] := e
  subst e
  have hc := keep (o4 c (Ne.symm ne)) hc
  obtain ⟨s3, e, C5, g, hs, hc, o5⟩ := g.sends Y Ro al (k := 1) (w := 1) id hs hc (Ne.symm ne) fun {c0 s'} h => by
    obtain ⟨a, b, c, _⟩ := kp_grant h
    exact ⟨a, b, c⟩
  obtain ⟨_, _, _, e⟩ := kp_grant e
  rw [if_pos rfl] at e; subst e
  obtain ⟨s4, e, C6, g, hc, o6⟩ := g.hears Y Ro al (k := 2) id hc
  obtain ⟨_, e⟩ := wr_wait e
  subst e
  have hs := keep (o6 kk ne) hs
  -- it writes
  have letters : ∀ i, i ≤ 20 → ∃ C', Gets p S0 q (O ++ List.replicate i (97 + c)) C' ∧ Is writerP 2 C' c (.hold c kk n i) .shut ∧ ∀ z, z ≠ c → C' z = C6 z := fun i => by
    induction i with
    | zero => exact fun _ => ⟨C6, by rw [show List.replicate 0 (97 + c) = [] from rfl, List.append_nil]; exact g, hc, fun _ _ => rfl⟩
    | succ i ih =>
      intro l
      obtain ⟨C', g, hc, o⟩ := ih (by omega)
      obtain ⟨s', e, C'', g, hc, o'⟩ := g.puts Y Ro al (k := 2) (a := 97 + c) id hc fun {c0 s'} h => by
        obtain ⟨a, ⟨_, b, _⟩ | ⟨b, _⟩⟩ := wr_hold h
        · exact ⟨a, by omega⟩
        · omega
      obtain ⟨_, ⟨_, _, e⟩ | ⟨b, _⟩⟩ := wr_hold e
      · subst e
        refine ⟨C'', ?_, hc, fun z n => (o' z n).trans (o z n)⟩
        rw [Nat.mod_eq_of_lt (by omega), List.append_assoc, ← List.replicate_succ'] at g; exact g
      · omega
  obtain ⟨C7, g, hc, o7⟩ := letters 20 (Nat.le_refl _)
  have hs := keep (o7 kk ne) hs
  obtain ⟨s', e, C8, g, hc, o8⟩ := g.puts Y Ro al (k := 2) (a := 10) id hc fun {c0 s'} h => by
    obtain ⟨a, ⟨b, _⟩ | ⟨_, b, _⟩⟩ := wr_hold h
    · omega
    · exact ⟨a, b⟩
  obtain ⟨_, ⟨b, _⟩ | ⟨_, _, e⟩⟩ := wr_hold e
  · omega
  subst e
  have hs := keep (o8 kk ne) hs
  -- it gives the lock back
  obtain ⟨C9, g, hs, o9⟩ := g.recvs Y Ro al (k := 1) id hs fun h => (kp_idle h).1
  have hc := keep (o9 c (Ne.symm ne)) hc
  obtain ⟨s1, e, C10, g, hc, hs, o10⟩ := g.sends Y Ro al (k := 2) (w := 16 + c) id hc hs ne fun {c0 s'} h => by
    obtain ⟨a, b, c, _⟩ := wr_free h
    exact ⟨a, by omega, by omega⟩
  obtain ⟨_, _, _, e⟩ := wr_free e
  rw [if_pos rfl] at e; subst e
  obtain ⟨s2, e, C11, g, hs, o11⟩ := g.hears Y Ro al (k := 1) id hs
  obtain ⟨_, e⟩ := kp_idle e
  rw [if_pos (by dsimp only; omega)] at e
  replace e : s2 = .idle false [] := e
  subst e
  refine ⟨C11, ?_, hs, keep (o11 c (Ne.symm ne)) hc, fun z a b => ?_⟩
  · rw [List.append_assoc] at g; exact g
  · rw [o11 z a, o10 z b a, o9 z a, o8 z b, o7 z b, o6 z b, o5 z a b, o4 z a, o3 z b, o2 z b a, o1 z a]
/-! ## One client after the other -/
/-- the first program is about to start a client, the lock server waits, and the number `c` is free -/
structure Calm (C : Crew) (q kk c : Nat) : Prop where
  first : Is starterP 0 C q (.run kk) .shut
  server : Is keeperP 1 C kk (.idle false []) .shut
  free : C c = none
theorem Gets.three_ {kk c : Nat} (g : Gets p S0 q O C) (ne : kk ≠ c) (c16 : c < 16) (k16 : kk < 16) (qk : q ≠ kk) (qc : q ≠ c) (h : Calm C q kk c) : ∃ C', Gets p S0 q (O ++ (List.replicate 3 c).flatMap line) C' ∧ Calm C' q kk c := by
  have keep : ∀ {σ : Type} {P : Proto σ} {k x s b} {C C' : Crew}, C' x = C x → Is P k C x s b → Is P k C' x s b := fun e ⟨X, a, r⟩ => ⟨X, e.trans a, r⟩
  obtain ⟨hq, hs, fr⟩ := h
  -- it starts
  obtain ⟨s1, e, C1, g, hq, c1, o1⟩ := g.starts Y Ro al (k := 0) (a := 2) (i := c) (j := 2) id hq (fun h => ⟨(st_run h).1, (st_run h).2.1⟩) fr c16 rfl (by decide) rfl
  obtain ⟨_, _, e⟩ := st_run e
  rw [if_pos c16] at e; subst e
  have hs := keep (o1 kk (Ne.symm qk) ne) hs
  have hc : Is writerP 2 C1 c .new .shut := ⟨_, c1, ⟨rfl, rfl⟩, rfl, rfl⟩
  -- it learns who it is
  obtain ⟨C2, g, hc, o2⟩ := g.recvs Y Ro al (k := 2) id hc fun h => (wr_new h).1
  have hq := keep (o2 q qc) hq
  obtain ⟨s1, e, C3, g, hq, hc, o3⟩ := g.sends Y Ro al (k := 0) (w := c + 16 * kk) id hq hc (Ne.symm qc) fun {c0 s'} h => by
    obtain ⟨a, b, d, _⟩ := st_tell h
    dsimp only at b d
    exact ⟨a, by omega, by omega⟩
  obtain ⟨_, _, _, e⟩ := st_tell e
  rw [if_pos rfl] at e; subst e
  have hs := keep ((o3 kk (Ne.symm qk) ne).trans (o2 kk ne)) hs
  obtain ⟨s2, e, C4, g, hc, o4⟩ := g.hears Y Ro al (k := 2) id hc
  obtain ⟨_, e⟩ := wr_new e
  rw [show ((Call.mk .recv 0 0 (c + 16 * kk)).r : Int) % 16 = c by dsimp only; omega, show ((Call.mk .recv 0 0 (c + 16 * kk)).r : Int) / 16 = kk by dsimp only; omega] at e
  subst e
  have hq := keep (o4 q qc) hq
  have hs := keep (o4 kk ne) hs
  -- three lines
  obtain ⟨C5, g, hs, hc, o5⟩ := g.line_ Y Ro al ne c16 (n := 0) (by decide) hs hc
  obtain ⟨C6, g, hs, hc, o6⟩ := g.line_ Y Ro al ne c16 (n := 1) (by decide) hs hc
  obtain ⟨C7, g, hs, hc, o7⟩ := g.line_ Y Ro al ne c16 (n := 2) (by decide) hs hc
  have hq := keep ((o7 q qk qc).trans ((o6 q qk qc).trans (o5 q qk qc))) hq
  -- and it is over
  obtain ⟨C8, g, no, o8⟩ := g.exits Y Ro al (k := 2) id hc fun {c0 s'} h => by
    rcases wr_ask h with ⟨a, _⟩ | ⟨_, a⟩
    · exact absurd a (by decide)
    · exact a
  refine ⟨C8, ?_, keep (o8 q qc) hq, keep (o8 kk ne) hs, no⟩
  rw [List.append_assoc, List.append_assoc] at g
  exact g
/-- **There are steps in which any number of lines are written**, three by each client: so the protocols, and the compiled programs, don't bring each other to a halt, at least not always -/
theorem gets_lines (B : Starts 3 p S0) {kk c : Nat} (ne : kk ≠ c) (c16 : c < 16) (k16 : kk < 16) (qk : q ≠ kk) (qc : q ≠ c) (n : Nat) : ∃ C', Gets p S0 q ((List.replicate (3 * n) c).flatMap line) C' ∧ Calm C' q kk c := by
  have keep : ∀ {σ : Type} {P : Proto σ} {k x s b} {C C' : Crew}, C' x = C x → Is P k C x s b → Is P k C' x s b := fun e ⟨X, a, r⟩ => ⟨X, e.trans a, r⟩
  induction n with
  | zero =>
    have m1 : Matches 3 p S0 (alone q S0) (one q) := Y.begun B
    have g : Gets p S0 q [] (one q) := ⟨[], _, .nil, rfl, m1⟩
    have hq : Is starterP 0 (one q) q .new .shut := ⟨_, if_pos rfl, ⟨rfl, rfl⟩, rfl, rfl⟩
    obtain ⟨s1, e, C1, g, hq, c1, o1⟩ := g.starts Y Ro al (k := 0) (a := 1) (i := kk) (j := 1) id hq (fun h => ⟨(st_new h).1, (st_new h).2.1⟩) (if_neg (Ne.symm qk)) k16 rfl (by decide) rfl
    obtain ⟨_, _, e⟩ := st_new e
    rw [if_pos k16] at e; subst e
    exact ⟨C1, g, hq, ⟨_, c1, ⟨rfl, rfl⟩, rfl, rfl⟩, (o1 c (Ne.symm qc) (Ne.symm ne)).trans (if_neg (Ne.symm qc))⟩
  | succ n ih =>
    obtain ⟨C, g, h⟩ := ih
    obtain ⟨C', g, h⟩ := g.three_ Y Ro al ne c16 k16 qk qc h
    refine ⟨C', ?_, h⟩
    rw [← List.flatMap_append, List.replicate_append_replicate] at g
    exact g
end
end Many.Mutex
#print axioms Many.Mutex.gets_lines
