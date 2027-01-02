-- SPDX-License-Identifier: Apache-2.0
/-
  What a process with the library of `Library.lean` can do next.  `Library.lean` says that nothing else happens than what the machine of calls allows; here is that it can happen.

  `Matches.next`: a process whose window is closed gets to its next call by itself, whatever that is, and can make it: a character is written, the window is open, a message arrives if the other window is open, a process is started if there is a number, the process is over.  (Nothing is said about `con_get`.)
  `Matches.hear`: a process to which a message has come gets to look at it, wherever it waits.
  This is about steps that are possible, not about every run: for that see `Fair.lean`.
-/
import Library
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option autoImplicit false
set_option linter.deprecated false
namespace Many.Library
open Machine (Word Reg Flags St Op Env rdN wrN may exec)
open MIR.Calls.Paging.Process.Trap (Io)
open Solo (View Code)
open Solo.Hosted (codeL codeL_next codeL_in Ways Near Returned backTo dat top mainA exec_any)
open Solo.Parrot (base read written read_app written_app)
open OneCpu (W wd)
open Many.Relay (test0 not_true lt16)
open Many.Piped (M sk Dressed Loop AskP word Rich Rts P1 P2 nb On ip2 arg_W page_is back0 rts_back rts_page at_reg go_there)
section
variable {K : Nat} {p : Nat → Prog} {S0 : View}
/-- what the first process has in its memory when it begins: the 16 pages of the image, to read, and nothing where the other pages will be -/
structure Roomy (S0 : View) : Prop where
  ro : ∀ a, S0.wr a = false
  free : ∀ a : Word, a.toNat / 4096 = M / 4096 ∨ a.toNat / 4096 = dat / 4096 → S0.rd a = false
  image : ∀ a : Word, 1024 ≤ a.toNat / 4096 → a.toNat / 4096 < 1040 → S0.rd a = true
/-- **From `N`, in which the processes are as `C` says, one can get to where they are as `C'` says**, and `I` is read and `O` is written on the way -/
def Leads (K : Nat) (p : Nat → Prog) (S0 : View) (N : Net) (I O : List Nat) (C' : Crew) : Prop := ∃ es N', Steps N es N' ∧ read es = I ∧ written es = O ∧ Matches K p S0 N' C'
section
variable {N : Net} {C : Crew} {q : Nat} {X : Actor} {T : Task} (Y : Ready K p) (Ro : Roomy S0)
include Y Ro
/-- a process that is on its way gets to the end of it -/
theorem along {Q : St × Word → Prop} {R0 : View} (t : N q = some T) (G : Good K p S0 T X) (w : On (p X.k).l Q T.v) (R : Rts T.v R0) (h : R0 = org S0 X ∨ R0 = P1 (org S0 X) ∨ R0 = P2 (org S0 X)) :
    ∃ v, Steps N [] (N.put q (some ⟨v, T.at_, T.len, T.only⟩)) ∧ Q (v.st, v.ip) ∧ Rts v R0 ∧ Codes K p X v := by
  have R' : Rts T.v (org S0 X) ∨ Rts T.v (P1 (org S0 X)) ∨ Rts T.v (P2 (org S0 X)) := by
    rcases h with rfl | rfl | rfl
    · exact .inl R
    · exact .inr (.inl R)
    · exact .inr (.inr R)
  have hb : base = 4194304 := rfl
  have len := (Y.dressed G.k).len
  obtain ⟨v, s, ⟨q', k⟩, R1, _⟩ := go_there t G.code (fun j l => shelf_ro Ro.ro R' (by rw [OneCpu.W_nat (by omega)]; omega)) (Solo.Hosted.Ways.frame w)
  exact ⟨v, s, q', R1.trans R, Codes.keep Y (fun y j => shelf_k G.k) G.codes fun a l => ⟨congrFun R1.2.2 a, k a (shelf_ro Ro.ro R' l)⟩⟩
omit Y in
theorem org_free {X : Actor} {a : Word} (h : a.toNat / 4096 = M / 4096 ∨ a.toNat / 4096 = dat / 4096) : (org S0 X).rd a = false := by
  have hd : dat / 4096 = 1040 := rfl
  have hM : M / 4096 = 1056 := rfl
  have hb : base / 4096 = 1024 := rfl
  unfold org; split
  · exact Ro.free a h
  · exact decide_eq_false (by omega)
/-- **A process whose window is closed gets to its next call**, by itself -/
theorem Matches.reach (m : Matches K p S0 N C) (c : C q = some X) (b : X.box = .shut) :
    ∃ N' T, Steps N [] N' ∧ Matches K p S0 N' C ∧ N' q = some T ∧ Good K p S0 T X ∧ T.len = 0 ∧ Rts T.v (P2 (org S0 X)) ∧ AtCall (p X.k).rd (p X.k).B X.A (T.v.st, T.v.ip) := by
  have hd : dat / 4096 = 1040 := rfl
  have hM : M / 4096 = 1056 := rfl
  -- when it runs
  have run : ∀ {N T}, Matches K p S0 N C → N q = some T → Good K p S0 T X → T.len = 0 → Rts T.v (P2 (org S0 X)) → On (p X.k).l (AtCall (p X.k).rd (p X.k).B X.A) T.v →
      ∃ N' T, Steps N [] N' ∧ Matches K p S0 N' C ∧ N' q = some T ∧ Good K p S0 T X ∧ T.len = 0 ∧ Rts T.v (P2 (org S0 X)) ∧ AtCall (p X.k).rd (p X.k).B X.A (T.v.st, T.v.ip) := fun {N T} m t G z R w => by
    obtain ⟨v, s, h, R', cd⟩ := along Y Ro t G w R (.inr (.inr rfl))
    have G' : Good K p S0 ⟨v, T.at_, T.len, T.only⟩ X := ⟨G.k, G.all, G.own, cd, .run z b R' (.here h)⟩
    exact ⟨_, _, s, m.stay c G', put_same, G', z, R', h⟩
  -- when it still needs its second page
  have data : ∀ {N T}, Matches K p S0 N C → N q = some T → Good K p S0 T X → T.len = 0 → X.A = [] → Rts T.v (P1 (org S0 X)) → On (p X.k).l (AskP 3606 dat fun _ => True) T.v →
      ∃ N' T, Steps N [] N' ∧ Matches K p S0 N' C ∧ N' q = some T ∧ Good K p S0 T X ∧ T.len = 0 ∧ Rts T.v (P2 (org S0 X)) ∧ AtCall (p X.k).rd (p X.k).B X.A (T.v.st, T.v.ip) := fun {N T} m t G z a R w => by
    obtain ⟨v, s, h, R', cd⟩ := along Y Ro t G w R (.inr (.inl rfl))
    have G' : Good K p S0 ⟨v, T.at_, T.len, T.only⟩ X := ⟨G.k, G.all, G.own, cd, .data z a b R' (.here h)⟩
    have o := Step.own (N := N.put q (some ⟨v, T.at_, T.len, T.only⟩)) (q := q) put_same (.page ((Y.dressed G.k).calls G'.code h.1 (by decide +kernel) (by decide +kernel)) h.2.1 (by rw [show v.st.g 5 = _ from h.2.2.1]; decide) fun a e => by
      have e : a.toNat / 4096 = dat / 4096 := e.trans (by rw [show v.st.g 5 = _ from h.2.2.1]; decide)
      rw [show v.rd = _ from R'.1]; exact (if_neg (by omega)).trans (org_free Ro (.inr e)))
    have e := page_is h (by decide); unfold arg at e
    dsimp only at o
    rw [e, put_put] at o
    have G2 := G'.page2 Y z a b R' h
    have R2 : Rts ((v.back 0).page (dat / 4096) true) (P2 (org S0 X)) := rts_page (rts_back R')
    have w2 : On (p X.k).l (AtCall (p X.k).rd (p X.k).B X.A) ((v.back 0).page (dat / 4096) true) := by
      show Ways _ _ _ _ (_, v.ip + 2)
      rw [ip2 h.1, a]
      exact (loops (Y.dressed G.k)).2.out rfl fun fl => begins (Y.dressed G.k) (Y.able G.k) (rich (Y.able G.k) R2) fun a e => if_pos e
    obtain ⟨N', T', s', r⟩ := run (m.stay c G2) put_same G2 z R2 w2
    exact ⟨N', T', (s.snoc o).trans s', r⟩
  rcases m q with ⟨_, h⟩ | ⟨T, X', t, c', G⟩
  · rw [c] at h; cases h
  cases c.symm.trans c'
  cases G.life with
  | waits _ _ _ _ _ _ w => rw [b] at w; exact w.elim
  | run z _ R w => exact run m t G z R w
  | data z a _ R w => exact data m t G z a R w
  | mail z a _ R w =>
    obtain ⟨v, s, h, R', cd⟩ := along Y Ro t G w R (.inl rfl)
    have G' : Good K p S0 ⟨v, T.at_, T.len, T.only⟩ X := ⟨G.k, G.all, G.own, cd, .mail z a b R' (.here h)⟩
    have o := Step.own (N := N.put q (some ⟨v, T.at_, T.len, T.only⟩)) (q := q) put_same (.page ((Y.dressed G.k).calls G'.code h.1 (by decide +kernel) (by decide +kernel)) h.2.1 (by rw [show v.st.g 5 = _ from h.2.2.1]; decide) fun a e => by
      have e : a.toNat / 4096 = M / 4096 := e.trans (by rw [show v.st.g 5 = _ from h.2.2.1]; decide)
      rw [show v.rd = _ from R'.1]; exact org_free Ro (.inl e))
    have e := page_is h (by decide); unfold arg at e
    dsimp only at o
    rw [e, put_put] at o
    have G2 := G'.page1 Y z a b R' h
    have R2 : Rts ((v.back 0).page (M / 4096) true) (P1 (org S0 X)) := rts_page (rts_back R')
    have w2 : On (p X.k).l (AskP 3606 dat fun _ => True) ((v.back 0).page (M / 4096) true) := by
      show Ways _ _ _ _ (_, v.ip + 2)
      rw [ip2 h.1]
      exact (loops (Y.dressed G.k)).1.out rfl fun fl => (loops (Y.dressed G.k)).2.into (by decide) trivial
    obtain ⟨N', T', s', r⟩ := data (m.stay c G2) put_same G2 z a R2 w2
    exact ⟨N', T', (s.snoc o).trans s', r⟩
/-- what a process can do next, if its next call is that of `f` with these arguments (nothing is said about `get`) -/
def Next (K : Nat) (p : Nat → Prog) (S0 : View) (N : Net) (C : Crew) (q : Nat) (X : Actor) (a b : Nat) : Fn → Prop
  | .get => True
  | .put => Leads K p S0 N [] [a % 256] (C.set q (some (X.did ⟨.put, a, 0, 0⟩)))
  | .recv => Leads K p S0 N [] [] (C.set q (some { X with box := .open_ }))
  -- a message to a process whose window is open arrives
  | .send => ∀ Z, a ≠ q → C a = some Z → Z.box = .open_ → Leads K p S0 N [] [] ((C.set q (some (X.did ⟨.send, a, b, 0⟩))).set a (some { Z with box := .full b }))
  -- there is a new process, if it has the program and there is a number
  | .start => ∀ i j, C i = none → i < 16 → shelf K X a = some j → Leads K p S0 N [] [] ((C.set q (some (X.did ⟨.start, a, 0, i⟩))).set i (some ⟨j, false, [], .shut⟩))
  | .exit => Leads K p S0 N [] [] (C.set q none)
  -- these six aren't called (`Ready.plain`)
  | .take => False
  | .whom => False
  | .knock => False
  | .hear => False
  | .only => False
  | .wait => False
/-- **Whatever its next call is, a process can make it** -/
theorem Matches.next (m : Matches K p S0 N C) (c : C q = some X) (b : X.box = .shut) : ∃ f a b', (∀ r, f.can r → Poss p X.k (X.A ++ [⟨f, a, b', r⟩])) ∧ Next K p S0 N C q X a b' f := by
  obtain ⟨N1, T, s1, m1, t, G, z, R, y, f, B, r8, Nr, h⟩ := m.reach Y Ro c b
  have D := Y.dressed G.k
  have H := Y.able G.k
  have C0 := G.code
  have ri := rich H R
  have hM : M = 4325376 := rfl
  have hb : base = 4194304 := rfl
  refine ⟨f, if 1 ≤ f.ar then low (y.g 5) else 0, if 2 ≤ f.ar then low (y.g 4) else 0, fun r ok => let ⟨_, r'⟩ := returns y (W r); ⟨_, H.call f B ok r'⟩, ?_⟩
  have did : ∀ {v : View} {n at_ : Nat} {c : Call}, n = 0 → Rts v (P2 (org S0 X)) → Codes K p X v → On (p X.k).l (AtCall (p X.k).rd (p X.k).B (X.A ++ [c])) v → Good K p S0 ⟨v, at_, n, T.only⟩ (X.did c) := fun z R C w => ⟨G.k, G.all, G.own, C, .run z rfl R w⟩
  cases f with
  | get => exact trivial
  | put =>
    obtain ⟨ip, g0, g5⟩ := h
    have o := Step.own t (.out (D.calls C0 ip (by decide +kernel) (by decide +kernel)) g0)
    refine ⟨_, _, s1.snoc o, rfl, ?_, m1.put (did z R G.codes (after_put D H ri r8 Nr B ip))⟩
    show [(T.v.st.g 5).toNat % 256] = [low (y.g 5) % 256]
    rw [show T.v.st.g 5 = y.g 5 from g5]; unfold low
    rw [show (y.g 5).toNat % 2 ^ 32 % 256 = (y.g 5).toNat % 256 by omega]
  | recv =>
    obtain ⟨ip, g0, g5, g4, wo⟩ := h
    dsimp only at Nr ip g0 g5 g4 wo
    have a5 : arg T.v 5 = M := arg_W g5 (by decide)
    have a4 : arg T.v 4 = 1 := by unfold arg; rw [g4]; rfl
    have o := Step.opens t (D.calls C0 ip (by decide +kernel) (by decide +kernel)) g0 (by rw [a5]; decide) (by rw [a5]; decide) (by rw [a4]; decide)
    rw [a5, a4] at o
    exact ⟨_, _, s1.snoc o, rfl, rfl, m1.put (T := ⟨T.v.back 0, M, 1, T.only⟩) ⟨G.k, G.all, G.own, G.codes, .waits R B r8 (Solo.Hosted.Near.set Nr 0 (0 : Word) (by decide)) g5 (.inl (ip2 ip)) ⟨rfl, rfl, wo⟩⟩⟩
  | send =>
    obtain ⟨ip, g0, g5, g4, g3, wo⟩ := h
    dsimp only at Nr ip g0 g5 g4 g3 wo
    intro Z ne cz oz
    change low (y.g 5) ≠ q at ne
    change C (low (y.g 5)) = some Z at cz
    have l5 := low_lt (y.g 5)
    have l4 := low_lt (y.g 4)
    have a5 : arg T.v 5 = low (y.g 5) := arg_W g5 (by omega)
    have a4 : arg T.v 4 = M := arg_W g4 (by decide)
    have a3 : arg T.v 3 = 1 := by unfold arg; rw [g3]; rfl
    obtain ⟨Rr, to, G2⟩ : ∃ Rr, N1 (low (y.g 5)) = some Rr ∧ Good K p S0 Rr Z := by
      rcases m1 (low (y.g 5)) with ⟨_, n⟩ | ⟨T2, Z', t2, c3, G2⟩
      · rw [cz] at n; cases n
      · cases cz.symm.trans c3; exact ⟨_, t2, G2⟩
    obtain ⟨rl, ra, rw_⟩ : Rr.len = 1 ∧ Rr.at_ = M ∧ ∀ i, i < 8 → Rr.v.wr (W (M + i)) = true := by
      rcases G2.win Y with ⟨_, h⟩ | ⟨_, h⟩
      · exact absurd oz h
      · exact h
    have o := Step.sends (j := 1) (a := 0) t (D.calls C0 ip (by decide +kernel) (by decide +kernel)) g0 (by rw [a5]; exact ne) (by rw [a5]; exact to) (by rw [a4]; decide) (by rw [a4]; decide) (by rw [a3]; decide) (by rw [a3, rl]; exact Nat.le_refl _) (Task.bars_all G2.all q) (by decide) (.inl ⟨rfl, a3.symm⟩)
      (fun i hi => ⟨by rw [a4]; exact (ri.m _ (by rw [OneCpu.W_nat (by omega)]; omega)).1, by rw [ra]; exact rw_ i hi⟩)
    rw [a5, a4, ra] at o
    have G3 := G2.mailed (s := q) Y oz (v := T.v) (by rw [wo]; exact l4)
    rw [wo] at G3
    exact ⟨_, _, s1.snoc o, rfl, rfl, (m1.put (q := q) (T := ⟨T.v.back 0, T.at_, T.len, T.only⟩) (did z R G.codes (after_send D H ri r8 Nr B ip (by decide)))).put G3⟩
  | start =>
    obtain ⟨ip, g0, g5, g4⟩ := h
    dsimp only at Nr ip g0 g5 g4
    intro i j ci i16 sj
    change shelf K X (low (y.g 5)) = some j at sj
    have y16 := shelf_lt Y.le sj
    have a5 : arg T.v 5 = base := arg_W g5 (by decide)
    have a4 : arg T.v 4 = base + 4096 * low (y.g 5) := arg_W g4 (by omega)
    have pg : arg T.v 4 / 4096 = 1024 + low (y.g 5) := by rw [a4]; omega
    have ni : N1 i = none := by
      rcases m1 i with ⟨h, _⟩ | ⟨_, _, _, h, _⟩
      · exact h
      · rw [ci] at h; cases h
    have o := Step.starts t (D.calls C0 ip (by decide +kernel) (by decide +kernel)) g0 i16 ni (by rw [a5]; decide) fun a e => by
      rw [pg] at e
      rw [show T.v.rd = _ from R.1]
      have x : (P2 (org S0 X)).rd a = (org S0 X).rd a := (if_neg (by show ¬ a.toNat / 4096 = 1040; omega)).trans (if_neg (by show ¬ a.toNat / 4096 = 1056; omega))
      rw [x]
      unfold org
      by_cases wh : X.whole = true
      · rw [if_pos wh]; exact Ro.image a (by omega) (by omega)
      · rw [if_neg wh]
        unfold shelf at sj
        rw [if_neg wh] at sj
        split at sj
        · exact decide_eq_true (by omega)
        · cases sj
    have NG := G.born Y sj
    rw [← pg, ← a5] at NG
    exact ⟨_, _, s1.snoc o, rfl, rfl, (m1.put (q := q) (T := ⟨T.v.back (W i), T.at_, T.len, T.only⟩) (did z R G.codes (after_start D H ri r8 Nr B ip (by omega)))).put NG⟩
  | exit =>
    obtain ⟨ip, g0⟩ := h
    exact ⟨_, _, s1.snoc (.quits t (D.calls C0 ip (by decide +kernel) (by decide +kernel)) g0), rfl, rfl, m1.gone⟩
  | take => exact absurd (Y.plain (f := .take) G.k B) (by decide)
  | whom => exact absurd (Y.plain (f := .whom) G.k B) (by decide)
  | knock => exact absurd (Y.plain (f := .knock) G.k B) (by decide)
  | hear => exact absurd (Y.plain (f := .hear) G.k B) (by decide)
  | only => exact absurd (Y.plain (f := .only) G.k B) (by decide)
  | wait => exact absurd (Y.plain (f := .wait) G.k B) (by decide)
/-- **... and if a message has come, it looks at it** -/
theorem Matches.hear (m : Matches K p S0 N C) (c : C q = some X) {w : Nat} (b : X.box = .full w) : Leads K p S0 N [] [] (C.set q (some (X.did ⟨.recv, 0, 0, w⟩))) := by
  rcases m q with ⟨_, h⟩ | ⟨T, X', t, c', G⟩
  · rw [c] at h; cases h
  cases c.symm.trans c'
  have D := Y.dressed G.k
  have H := Y.able G.k
  cases G.life with
  | mail _ _ b' => rw [b] at b'; cases b'
  | data _ _ b' => rw [b] at b'; cases b'
  | run _ b' => rw [b] at b'; cases b'
  | @waits y R B r8 Nr g5 pl wm =>
    rw [b] at wm
    obtain ⟨z, wo, lt⟩ := wm
    -- what stays
    let Keep : St → Prop := fun s => Near s y ∧ s.g 5 = W M ∧ word s.mem = w
    have look : ∀ {N : Net} {v : View}, Matches K p S0 N C → N q = some ⟨v, T.at_, T.len, T.only⟩ → Good K p S0 ⟨v, T.at_, T.len, T.only⟩ X → Rts v (P2 (org S0 X)) → Keep v.st → v.ip = W (base + 3702) → Leads K p S0 N [] [] (C.set q (some (X.did ⟨.recv, 0, 0, w⟩))) := fun {N v} m t G R ⟨Nr, g5, wo⟩ ip => by
      have ri := rich H R
      have lk : exec ⟨v.rd, v.wr, v.st.fl⟩ (W (base + 3705)) (.load .q false 0 ⟨some 5, none, 0⟩) v.st = some (v.st.put 0 (Machine.extend false (BitVec.ofNat (8 * 8) (rdN v.st.mem 8 (W M)))), W (base + 3705)) := by
        show (if may v.rd 8 ((⟨some 5, none, 0⟩ : Machine.Addr).at v.st) = true then some (v.st.put 0 (Machine.extend false (BitVec.ofNat (8 * 8) (rdN v.st.mem 8 ((⟨some 5, none, 0⟩ : Machine.Addr).at v.st)))), W (base + 3705)) else none) = _
        rw [at_reg g5, if_pos (ri.may_ (a := M) (by decide)).1]
      have o := Step.own t (.op (codeL_next G.code (by rw [ip]; exact cl D 27 rfl)) lk)
      exact ⟨_, _, Steps.nil.snoc o, rfl, rfl, m.put ⟨G.k, G.all, G.own, G.codes, .run z rfl R (after_recv D H ri r8 Nr B wo lt)⟩⟩
    -- from the other places back to the first one
    have walk : ∀ {N : Net} {v : View} {Q : St × Word → Prop}, Matches K p S0 N C → N q = some ⟨v, T.at_, T.len, T.only⟩ → Good K p S0 ⟨v, T.at_, T.len, T.only⟩ X → Rts v (P2 (org S0 X)) → On (p X.k).l Q v → (∀ x, Q x → Keep x.1 ∧ Place { v with st := x.1, ip := x.2 }) →
        ∃ N' v', Steps N [] N' ∧ Matches K p S0 N' C ∧ N' q = some ⟨v', T.at_, T.len, T.only⟩ ∧ Good K p S0 ⟨v', T.at_, T.len, T.only⟩ X ∧ Rts v' (P2 (org S0 X)) ∧ Q (v'.st, v'.ip) := fun {N v Q} m t G R w k => by
      obtain ⟨v', s, h, R', cd⟩ := along Y Ro t G w R (.inr (.inr rfl))
      obtain ⟨⟨n, g5, wo⟩, pl⟩ := k _ h
      have G' : Good K p S0 ⟨v', T.at_, T.len, T.only⟩ X := ⟨G.k, G.all, G.own, cd, .waits R' B r8 n g5 pl (by rw [b]; exact ⟨z, wo, lt⟩)⟩
      exact ⟨_, v', s, m.stay c G', put_same, G', R', h⟩
    have more : ∀ {N N1 : Net} {C'}, Steps N [] N1 → Leads K p S0 N1 [] [] C' → Leads K p S0 N [] [] C' := fun s ⟨es, N', s', a, b, m⟩ => ⟨es, N', s.trans s', a, b, m⟩
    have last : ∀ {N : Net} {v : View}, Matches K p S0 N C → N q = some ⟨v, T.at_, T.len, T.only⟩ → Good K p S0 ⟨v, T.at_, T.len, T.only⟩ X → Rts v (P2 (org S0 X)) → Keep v.st → v.ip = W (base + 3719) → Leads K p S0 N [] [] (C.set q (some (X.did ⟨.recv, 0, 0, w⟩))) := fun {N v} m t G R k ip => by
      obtain ⟨N', v', s, m', t', G', R', k', ip'⟩ := walk (Q := fun x => Keep x.1 ∧ x.2 = W (base + 3702)) m t G R (by unfold On; rw [ip]; exact .one (cl D 32 rfl) fun _ => ⟨_, rfl, .here ⟨k, rfl⟩⟩) fun x h => ⟨h.1, .inl h.2⟩
      exact more s (look m' t' G' R' k' ip')
    have nap : ∀ {N : Net} {v : View}, Matches K p S0 N C → N q = some ⟨v, T.at_, T.len, T.only⟩ → Good K p S0 ⟨v, T.at_, T.len, T.only⟩ X → Rts v (P2 (org S0 X)) → Keep v.st → v.ip = W (base + 3717) ∧ v.st.g 0 = 10 → Leads K p S0 N [] [] (C.set q (some (X.did ⟨.recv, 0, 0, w⟩))) := fun {N v} m t G R ⟨n, g5, wo⟩ ⟨ip, g0⟩ => by
      have o := Step.own t (.sleep (a := 0) (D.calls G.code ip (by decide +kernel) (by decide +kernel)) g0 (by decide))
      have n' : Near (v.back 0).st y := Solo.Hosted.Near.set n 0 (0 : Word) (by decide)
      have G' : Good K p S0 ⟨v.back 0, T.at_, T.len, T.only⟩ X := ⟨G.k, G.all, G.own, G.codes, .waits R B r8 n' g5 (.inr (.inr (.inr (.inr (.inr (ip2 ip)))))) (by rw [b]; exact ⟨z, wo, lt⟩)⟩
      exact more (Steps.nil.snoc o) (last (m.stay c G') put_same G' R ⟨n', g5, wo⟩ (ip2 ip))
    have sleepy : ∀ {v : View}, Keep v.st → On (p X.k).l (fun x => Keep x.1 ∧ x.2 = W (base + 3717) ∧ x.1.g 0 = 10) { v with ip := W (base + 3712) } := fun {v} ⟨n, g5, wo⟩ =>
      .one (cl D 31 rfl) fun _ => ⟨_, rfl, .here ⟨⟨Solo.Hosted.Near.set n 0 _ (by decide), g5, wo⟩, rfl, rfl⟩⟩
    have kp : Keep T.v.st := ⟨Nr, g5, wo⟩
    have at_ : ∀ {v : View} {i : Word}, v.ip = i → v = { v with ip := i } := fun h => by subst h; rfl
    have go : On (p X.k).l (fun x => Keep x.1 ∧ x.2 = W (base + 3717) ∧ x.1.g 0 = 10) T.v → Leads K p S0 N [] [] (C.set q (some (X.did ⟨.recv, 0, 0, w⟩))) := fun o => by
      obtain ⟨N', v', s, m', t', G', R', k', ip'⟩ := walk m t G R o fun x h => ⟨h.1, .inr (.inr (.inr (.inr (.inl h.2))))⟩
      exact more s (nap m' t' G' R' k' ip')
    have jump : ∀ {v : View}, Keep v.st → Machine.Cond.e.holds v.st.fl = true → On (p X.k).l (fun x => Keep x.1 ∧ x.2 = W (base + 3717) ∧ x.1.g 0 = 10) { v with ip := W (base + 3709) } := fun {v} k f =>
      .one (cl D 29 rfl) fun _ => ⟨_, congrArg (fun i => some (v.st, i)) (if_pos f), sleepy (v := v) k⟩
    rcases pl with ip | ⟨ip, g0⟩ | ⟨ip, f⟩ | ip | h | ip
    · exact look m t G R kp ip
    · refine go ?_
      rw [at_ ip]
      refine .one (cl D 28 rfl) fun _ => ⟨_, rfl, jump (v := { T.v with st := { T.v.st with fl := Machine.subFlags ((T.v.st.g 0).setWidth 64) ((W none_).setWidth 64) } }) ⟨⟨Nr.sp, Nr.g, Nr.mem⟩, g5, wo⟩ ?_⟩
      show ((T.v.st.g 0).setWidth 64 == (W none_).setWidth 64) = true
      rw [g0]; exact beq_self_eq_true _
    · exact go (by rw [at_ ip]; exact jump kp f)
    · exact go (by rw [at_ ip]; exact sleepy kp)
    · exact nap m t G R kp h
    · exact last m t G R kp ip
end
end
/-- the image of the first process leaves room -/
theorem first_roomy (img : Nat → Nat) : Roomy (Solo.first img) := by
  have hd : dat / 4096 = 1040 := rfl
  have hM : M / 4096 = 1056 := rfl
  refine ⟨fun a => ?_, fun a h => ?_, fun a h h' => ?_⟩
  · show (Solo.imageAt img _ .write).isSome = false
    unfold Solo.imageAt; rw [if_neg (by rintro ⟨_, _, h⟩; exact h rfl)]; rfl
  · show (Solo.imageAt img _ .read).isSome = false
    unfold Solo.imageAt; rw [if_neg (by omega)]; rfl
  · show (Solo.imageAt img _ .read).isSome = true
    unfold Solo.imageAt; rw [if_pos ⟨by omega, by omega, nofun⟩]; rfl
end Many.Library
#print axioms Many.Library.Matches.next
#print axioms Many.Library.Matches.hear
