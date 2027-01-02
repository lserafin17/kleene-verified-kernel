-- SPDX-License-Identifier: Apache-2.0
/-
  **A server that takes its questions as knocks doesn't sleep through one**, on the machine of calls with strangers of `Mixed.lean`, whoever the others are.

  `Mixed.lean` says what a compiled program does among strangers, call by call, and leaves open who sleeps.  The function `knocks` of the library asks the kernel who has knocked, and if nobody has, it asks for sleep and then asks again.  Between the two questions somebody may knock.  So "nobody is forgotten" isn't enough for an answer: the program could sleep, with a bit in its notes.
  Here is what is always true of a program that calls only `con_put`, `knock` and `knocks` (`Bellboy`), from its first moment on, whatever anybody does (`Vigil`):
    * **it sleeps only if there is no bit in its notes**, and only inside of `knocks`;
    * when it has been told that nobody has knocked, and is on its way to the question for sleep, then either that is still so, or the kernel has noted that something has happened, and the question is over at once.
  The number in `Vigil` is its **lag**, as in `LibFlow.lean`: how many calls of the kernel it still makes before the next one is a call of its compiled code: for its two pages, or for sleep.

    Part 1  ways to the next system call, and whether that is sleep (`Asks`, `Naps`)        Part 3  steps of others (`Ward.still`, `NBy.noted`), and its own (`Ward.op`, `Ward.calls`)
    Part 2  what is always true (`Vigil`, `Ward`), at the beginning (`Ward.first`)            Part 4  on the runs of `Ward.lean` (`Ward.toward`, `Tended`, `Tended.other`, `Tended.own`, `Tended.call`)

  Main theorems: Tended.first, Tended.shift, Tended.call.
-/
import Ward
import LibFlow
import Mixed
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option autoImplicit false
set_option linter.deprecated false
namespace Many.Mixed
open Machine (Word Reg Flags St Op Env rdN wrN may exec)
open MIR.Calls.Paging.Process.Trap (Io)
open MIR.Calls.Paging.Process.Trap.Entry.Port (onWire)
open Solo (View Code)
open Solo.Hosted (codeL codeL_next codeL_in Ways Near Returned backTo dat top mainA)
open Solo.Parrot (base read written read_app written_app)
open OneCpu (W wd)
open Many.Piped (M sk Dressed Loop AskP word Rich Rts P1 P2 nb On ip2 arg_W page_is back0 rts_back rts_page granted)
open Many.Library (Fn Call Able Prog Box Due AtCall low low_lt cl loops has_state none_ head tail returns ret_ways rich page_off)

/-! ## Part 1. Ways to the next system call -/
/-- **It calls only these three functions**: it writes, it knocks, and it asks who has knocked -/
def Bellboy (P : Prog) : Prop := ∀ {A z} {f : Fn}, P.B A (z, W (Fn.adr f)) → f = .put ∨ f = .knock ∨ f = .hear
section
variable {rd wr rd' wr' : Word → Bool} {l : List Nat} {B : List Call → St × Word → Prop}
/-- at its next system call, which isn't the question for sleep -/
def Asks (rd : Word → Bool) (B : List Call → St × Word → Prop) (A : List Call) (y : St × Word) : Prop := AtCall rd B A y ∧ y.1.g 0 ≠ 10
/-- at the question for sleep -/
def Naps (rd : Word → Bool) (B : List Call → St × Word → Prop) (A : List Call) (y : St × Word) : Prop := AtCall rd B A y ∧ y.1.g 0 = 10
theorem g_ne {st : St} {v : Word} (h : st.g 0 = v) (n : v ≠ 10) : st.g 0 ≠ 10 := fun e => n (h.symm.trans e)
/-- **From every state of the compiled code** to the next system call, and that isn't the question for sleep -/
theorem to_ask (only : ∀ {A z} {f : Fn}, B A (z, W (Fn.adr f)) → f = .put ∨ f = .knock ∨ f = .hear) (D : Dressed head tail l) (H : Able l rd wr B) (R : Rich rd wr rd' wr') {A : List Call} {z : St × Word} (b : B A z) : Ways rd' wr' (codeL l) (Asks rd B A) z := by
  refine ((H.go b).more R.r R.w).imp fun ⟨s, a⟩ ⟨b, ⟨f, h⟩, m⟩ => ?_
  dsimp only at h; subst h
  rcases only b with rfl | rfl | rfl
  · exact .one (cl D 20 rfl) fun _ => ⟨_, rfl, .here ⟨⟨s, .put, b, m, (Near.refl s).set 0 _ (by decide), rfl, rfl, rfl⟩, g_ne (v := 7) rfl (by decide)⟩⟩
  · exact .one (cl D 62 rfl) fun _ => ⟨_, rfl, .one (cl D 63 rfl) fun _ => ⟨_, rfl, .here ⟨⟨s, .knock, b, m, ((Near.refl s).set 5 _ (by decide)).set 0 _ (by decide), rfl, rfl, Many.Library.low_put (d := 5)⟩, g_ne (v := 12) rfl (by decide)⟩⟩⟩
  · exact .one (cl D 65 rfl) fun _ => ⟨_, rfl, .here ⟨⟨s, .hear, b, m, (Near.refl s).set 0 _ (by decide), .inl ⟨rfl, rfl⟩⟩, g_ne (v := 13) rfl (by decide)⟩⟩
variable (only : ∀ {A z} {f : Fn}, B A (z, W (Fn.adr f)) → f = .put ∨ f = .knock ∨ f = .hear)
include only
/-- after the call `c`, when the function has returned -/
theorem back_ask (D : Dressed head tail l) (H : Able l rd wr B) (R : Rich rd wr rd' wr') {k n : Nat} {st z : St} {A : List Call} (f : Fn) {r : Nat} (c : codeL l (W (base + k)) = some (.ret, W (base + n))) (b : B A (z, W f.adr)) (ax : st.g 0 = W r) (N : Near st z) (m : may rd 8 (z.g Machine.rsp) = true) (ok : f.can r) :
    Ways rd' wr' (codeL l) (Asks rd B (A ++ [f.call z r])) (st, W (base + k)) :=
  ret_ways H R c ax N m fun _ h => to_ask only D H R (H.call f b ok h)
/-- the page for data and stack has come, and the compiled code begins -/
theorem begins_ask (D : Dressed head tail l) (H : Able l rd wr B) (R : Rich rd wr rd' wr') {s : St} (z : ∀ a : Word, a.toNat / 4096 = dat / 4096 → s.mem a = 0) : Ways rd' wr' (codeL l) (Asks rd B []) (s, W (base + 3628)) := by
  refine .one (cl D 11 rfl) fun _ => ⟨_, rfl, .one (cl D 12 rfl) fun _ => ⟨_, rfl, to_ask only D H R (H.init _ ?_ fun j h => z _ ?_)⟩⟩
  · exact (show ((W (top - 8)).setWidth 32).setWidth 64 = W (top - 8) by decide)
  · rw [OneCpu.W_nat (by unfold dat; omega)]; unfold dat; omega
section
variable (D : Dressed head tail l) (H : Able l rd wr B) {v : View} (ri : Rich rd wr v.rd v.wr) {A : List Call} {y : St} (m : may rd 8 (y.g Machine.rsp) = true) (N : Near v.st y)
include D H ri m N
theorem put_ask (b : B A (y, W Fn.put.adr)) (ip : v.ip = W (base + 3672)) : On l (Asks rd B (A ++ [⟨.put, low (y.g 5), 0, 0⟩])) (v.back 0) := by
  show Ways _ _ _ _ (_, v.ip + 2)
  rw [ip2 ip]
  exact back_ask only D H ri .put (cl D 21 rfl) b rfl (N.set 0 (0 : Word) (by decide)) m rfl
theorem knock_ask (b : B A (y, W Fn.knock.adr)) (ip : v.ip = W (base + 3851)) {n : Nat} (l' : n = 0 ∨ n = 4) : On l (Asks rd B (A ++ [⟨.knock, low (y.g 5), 0, n⟩])) (v.back (W n)) := by
  show Ways _ _ _ _ (_, v.ip + 2)
  rw [ip2 ip]
  exact back_ask only D H ri .knock (cl D 64 rfl) b (back0 _) (N.set 0 (W n) (by decide)) m l'
/-- somebody has knocked -/
theorem hear_ask (b : B A (y, W Fn.hear.adr)) (ip : v.ip = W (base + 3859)) {n : Nat} (n0 : n ≠ 0) (l' : n < 2 ^ 16) : On l (Asks rd B (A ++ [⟨.hear, 0, 0, n⟩])) (v.back (W n)) := by
  have N' : Near (v.back (W n)).st y := N.set 0 (W n) (by decide)
  have k0 : (v.back (W n)).st.g 0 = W n := back0 _
  show Ways _ _ _ _ (_, v.ip + 2)
  rw [ip2 ip]
  refine .one (cl D 66 rfl) fun _ => ⟨_, rfl, .one (cl D 67 rfl) fun _ => ⟨_, rfl, ?_⟩⟩
  dsimp only
  rw [if_neg fun f => by
    have f := (Many.Relay.test0 ((v.back (W n)).st.g 0)).1.1 (by simpa [St.get] using f)
    have := congrArg BitVec.toNat (k0.symm.trans f)
    rw [OneCpu.W_nat (by omega)] at this
    exact n0 this]
  exact back_ask only D H ri .hear (cl D 68 rfl) b k0 (N'.fl _) m l'
omit only H ri in
/-- nobody has: the next system call is the question for sleep -/
theorem doze_naps (b : B A (y, W Fn.hear.adr)) (ip : v.ip = W (base + 3859)) : On l (Naps rd B A) (v.back (W 0)) := by
  have N' : Near (v.back (W 0)).st y := N.set 0 (W 0) (by decide)
  show Ways _ _ _ _ (_, v.ip + 2)
  rw [ip2 ip]
  refine .one (cl D 66 rfl) fun _ => ⟨_, rfl, .one (cl D 67 rfl) fun _ => ⟨_, rfl, ?_⟩⟩
  dsimp only
  rw [if_pos (by simpa [St.get] using (Many.Relay.test0 ((v.back (W 0)).st.g 0)).1.2 (back0 _))]
  exact .one (cl D 69 rfl) fun _ => ⟨_, rfl, .here ⟨⟨y, .hear, b, m, (N'.fl _).set 0 _ (by decide), .inr ⟨rfl, rfl⟩⟩, rfl⟩⟩
omit only H ri in
/-- it has slept, or not, and asks again -/
theorem nap_ask (b : B A (y, W Fn.hear.adr)) (ip : v.ip = W (base + 3872)) (a : Word) : On l (Asks rd B A) (v.back a) := by
  show Ways _ _ _ _ (_, v.ip + 2)
  rw [ip2 ip]
  exact .one (cl D 70 rfl) fun _ => ⟨_, rfl, .one (cl D 65 rfl) fun _ => ⟨_, rfl, .here ⟨⟨y, .hear, b, m, (N.set 0 a (by decide)).set 0 _ (by decide), .inl ⟨rfl, rfl⟩⟩, g_ne (v := 13) rfl (by decide)⟩⟩⟩
end
end

/-! ## Part 2. What is always true -/
section
variable {kn : Nat → Bool} {p : Nat → Prog} {S0 : View}
/-- **What is always true of such a program**, which a stranger or somebody else has started.  `up`: it is awake; `note`: the kernel has noted that something has happened since it slept the last time; `held`: its frames; `b`: its notes, who has knocked at it.  The last number is its lag.
    * `mail`, `data`: it still has to ask for two pages, or for one;
    * `run`: it is on its way to its next call, or to the question who has knocked.  **If it sleeps, nobody has knocked**, and it is inside of `knocks`;
    * `doze`: it has been told that nobody has knocked, and is about to ask for sleep.  If somebody has knocked since, that is noted, and it won't sleep -/
inductive Vigil (p : Nat → Prog) (S0 : View) (T : Task) (X : Guest) (up note : Prop) (held b : Nat) : Nat → Prop
  | mail : X.A = [] → Rts T.v (org S0 X) → On (p X.k).l (AskP 3584 M fun _ => True) T.v → up → held ≤ 5 → Vigil p S0 T X up note held b 2
  | data : X.A = [] → Rts T.v (P1 (org S0 X)) → On (p X.k).l (AskP 3606 dat fun _ => True) T.v → up → held ≤ 6 → Vigil p S0 T X up note held b 1
  | run : Rts T.v (P2 (org S0 X)) → On (p X.k).l (Asks (p X.k).rd (p X.k).B X.A) T.v → (up ∨ b = 0 ∧ ∃ z, (p X.k).B X.A (z, W Fn.hear.adr)) → Vigil p S0 T X up note held b 0
  | doze : Rts T.v (P2 (org S0 X)) → On (p X.k).l (Naps (p X.k).rd (p X.k).B X.A) T.v → (∃ z, (p X.k).B X.A (z, W Fn.hear.adr)) → up → (b ≠ 0 → note) → Vigil p S0 T X up note held b 1
/-- **A process that is such a program**, with its bytes, and its window closed -/
structure Ward (kn : Nat → Bool) (p : Nat → Prog) (S0 : View) (T : Task) (X : Guest) (up note : Prop) (held b n : Nat) : Prop where
  k : kn X.k = true
  /-- everybody may use its window: it never asks for anything else (service 14) -/
  all : T.only = 16
  who : T.sender = X.by_
  few : X.by_ ≤ 16
  part : X.whole = false
  codes : Codes kn p X T.v
  shut : T.len = 0
  box : X.box = .shut
  vigil : Vigil p S0 T X up note held b n
variable {T T' : Task} {X : Guest} {u nt u' nt' : Prop} {h h' b b' n : Nat}
theorem Ward.good (V : Ward kn p S0 T X u nt h b n) : Good kn p S0 T X := by
  refine ⟨V.k, V.all, V.who, V.few, by unfold page; rw [V.part]; rfl, V.codes, ?_⟩
  cases V.vigil with
  | mail a R w => exact .mail V.shut a V.box R w
  | data a R w => exact .data V.shut a V.box R w
  | run R w => exact .run V.shut V.box R (w.imp fun _ h => .here h.1)
  | doze R w => exact .run V.shut V.box R (w.imp fun _ h => .here h.1)
/-- **What others do**: they can't put it to sleep or take its frames, and a new bit wakes it, or is noted -/
theorem Ward.still (V : Ward kn p S0 T X u nt h b n) (hu : u → u') (hn : nt → nt') (hh : h' ≤ h) (bell : b' ≠ b → u' ∧ (u → nt')) : Ward kn p S0 T X u' nt' h' b' n := by
  refine ⟨V.k, V.all, V.who, V.few, V.part, V.codes, V.shut, V.box, ?_⟩
  cases V.vigil with
  | mail a R w up l => exact .mail a R w (hu up) (by omega)
  | data a R w up l => exact .data a R w (hu up) (by omega)
  | run R w up =>
    refine .run R w ?_
    by_cases e : b' = b
    · subst e; exact up.imp hu id
    · exact .inl (bell e).1
  | doze R w z up nn =>
    refine .doze R w z (hu up) fun b0 => ?_
    by_cases e : b' = b
    · subst e; exact hn (nn b0)
    · exact (bell e).2 up
/-- it is awake, or nobody has knocked, and it is inside of `knocks` -/
theorem Ward.awake (V : Ward kn p S0 T X u nt h b n) : u ∨ b = 0 ∧ ∃ z, (p X.k).B X.A (z, W Fn.hear.adr) := by
  cases V.vigil with
  | mail _ _ _ up => exact .inl up
  | data _ _ _ up => exact .inl up
  | run _ _ up => exact up
  | doze _ _ _ up => exact .inl up
theorem Ward.lag (V : Ward kn p S0 T X u nt h b n) : n ≤ 2 ∧ (n ≠ 0 → X.A = [] ∨ n = 1 ∧ ∃ z, (p X.k).B X.A (z, W Fn.hear.adr)) := by
  cases V.vigil with
  | mail a => exact ⟨by decide, fun _ => .inl a⟩
  | data a => exact ⟨by decide, fun _ => .inl a⟩
  | run => exact ⟨by decide, fun h => absurd rfl h⟩
  | doze _ _ z => exact ⟨by decide, fun _ => .inr ⟨rfl, z⟩⟩
/-- **At its first moment**: a process that begins with its page, awake, with at most 5 frames -/
theorem Ward.first (Y : Stock kn p) {j : Nat} (k : kn j = true) {m : Nat → BitVec 8} (e : ∀ i x, (p j).l[i]? = some x → (m i).toNat = x) (up : u) (l : h ≤ 5) : Ward kn p S0 (child base m) (fresh j false) u nt h b 2 := by
  have G := Good.born (S0 := S0) Y k e
  refine ⟨G.k, G.all, G.who, G.few, rfl, G.codes, rfl, rfl, ?_⟩
  exact .mail rfl ⟨rfl, rfl, rfl⟩ (.one (cl (Y.dressed k) 0 rfl) fun _ => ⟨_, rfl, (loops (Y.dressed k)).1.into (by decide) trivial⟩) up l
end

/-! ## Part 3. Steps -/
section
variable {kn : Nat → Bool} {p : Nat → Prog} {Pos : Nat → List Call → Prop} {S0 : View} {N N' : Net} {B B' : Notes} {C C' : Town} {q x : Nat} {e : List Io}
/-- **a known process whose window is closed is changed by nobody else** -/
theorem MStep.spares {X : Guest} {i o : List Nat} (g : MStep kn Pos C x i o C') (ne : x ≠ q) (h : C q = some (.known X)) (b : X.box = .shut) : C' q = some (.known X) := by
  cases g with
  | own => rw [set_ne (Ne.symm ne)]; exact h
  | @mail _ _ y Y w _ _ to bo =>
    have : q ≠ y := fun e => by subst e; cases to.symm.trans h; rw [b] at bo; cases bo
    rw [set_ne this, set_ne (Ne.symm ne)]; exact h
  | birth _ no => rw [set_ne (fun e => by rw [← e, h] at no; cases no), set_ne (Ne.symm ne)]; exact h
theorem NSteps.trans {C1 C2 : Town} {B1 B2 : Notes} {I O I' O' : List Nat} (h : NSteps kn Pos C B I O C1 B1) (g : NSteps kn Pos C1 B1 I' O' C2 B2) : NSteps kn Pos C B (I ++ I') (O ++ O') C2 B2 := by
  induction g with
  | nil => rw [List.append_nil, List.append_nil]; exact h
  | snoc _ s ih => rw [← List.append_assoc, ← List.append_assoc]; exact .snoc ih s
/-- **Steps of somebody else**, known or not, are steps of the machine of calls, and change nothing for `q` -/
theorem _root_.Many.NBy.noted (Y : Stock kn p) (ro : ∀ a, S0.wr a = false) {X : Guest} (F : N.Few 16) (Ft : B.Fit N) (m : Matches kn p S0 N C) (g : NBy x N B e N' B') (ne : x ≠ q) (h : C q = some (.known X)) (b : X.box = .shut) :
    ∃ C', NSteps kn (Poss p) C B (read e) (written e) C' B' ∧ Matches kn p S0 N' C' ∧ C' q = some (.known X) := by
  induction g with
  | nil => exact ⟨_, .nil, m, h⟩
  | snoc g1 g ih =>
    obtain ⟨C1, s, m1, h1⟩ := ih
    obtain ⟨F1, F2⟩ := g1.acts.fit Ft F
    obtain ⟨C2, t, m2, k⟩ := m1.step Y ro (Pact.few_act (Nat.le_refl _) F2 g.1).1 g.1
    exact ⟨_, by rw [read_app, written_app]; exact s.snoc ⟨t, k F2 F1 g.2⟩, m2, t.spares ne h1 b⟩
/-- a known program says something to the notes only with the services 6, 12 and 13 -/
theorem heed_plain {T : Task} (t : N q = some T) (kw : T.v.Known) (n : Plain T) (h : Heed N q N' B B') : B' = B := by
  cases h with
  | knocks t' cs r => cases t.symm.trans t'; exact absurd r (n cs).2.1
  | knocks_not => rfl
  | asks t' cs r => cases t.symm.trans t'; exact absurd r (n cs).2.2
  | quits t' cs r => cases t.symm.trans t'; exact absurd r (n cs).1
  | other => rfl
  | strange t' nk => cases t.symm.trans t'; exact absurd kw nk
theorem set_id {V : Option Who} (h : C q = V) : C.set q V = C := funext fun x => by unfold Town.set; split; (rename_i e; rw [e, h]); rfl
end
section
variable {kn : Nat → Bool} {p : Nat → Prog} {S0 : View} {a b : Sight} {C : Town} {q n : Nat} {T : Task} {X : Guest} {e : List Io}
/-- **Its own instructions** -/
theorem Ward.op (Y : Stock kn p) (ro : ∀ a, S0.wr a = false) (t : a.net q = some T) (V : Ward kn p S0 T X (a.up q) (a.note q) (a.held q) (a.who q) n) (nc : ¬ T.v.calls) (up : a.up q) (g : Step a.net q e b.net)
    (hu : a.up q → b.up q) (hn : a.note q → b.note q) (hh : b.held q = a.held q) (hw : b.who q = a.who q) : ∃ T', b.net = a.net.put q (some T') ∧ Ward kn p S0 T' X (b.up q) (b.note q) (b.held q) (b.who q) n := by
  have D := Y.dressed V.k
  have C0 := V.good.code
  have go_ : ∀ {st : St} {ip : Word}, (Rts T.v (org S0 X) ∨ Rts T.v (P1 (org S0 X)) ∨ Rts T.v (P2 (org S0 X))) → (∀ a, T.v.wr a = false → st.mem a = T.v.st.mem a) → Codes kn p X { T.v with st := st, ip := ip } :=
    fun R k => Codes.keep Y V.k V.codes fun a l => ⟨rfl, k a (page_ro ro R l)⟩
  have mk : ∀ {st : St} {ip : Word}, Codes kn p X { T.v with st := st, ip := ip } → Vigil p S0 { T with v := { T.v with st := st, ip := ip } } X (b.up q) (b.note q) (b.held q) (b.who q) n → Ward kn p S0 { T with v := { T.v with st := st, ip := ip } } X (b.up q) (b.note q) (b.held q) (b.who q) n :=
    fun c v => ⟨V.k, V.all, V.who, V.few, V.part, c, V.shut, V.box, v⟩
  cases V.vigil with
  | mail A0 R w _ l =>
    rcases way_opn t C0 w g with h | ⟨_, _, st, ip, e, k, w2⟩
    · exact absurd (D.calls C0 h.1 (by decide +kernel) (by decide +kernel)) nc
    · exact ⟨_, e, mk (go_ (.inl R) k) (.mail A0 R w2 (hu up) (by omega))⟩
  | data A0 R w _ l =>
    rcases way_opn t C0 w g with h | ⟨_, _, st, ip, e, k, w2⟩
    · exact absurd (D.calls C0 h.1 (by decide +kernel) (by decide +kernel)) nc
    · exact ⟨_, e, mk (go_ (.inr (.inl R)) k) (.data A0 R w2 (hu up) (by omega))⟩
  | run R w _ =>
    rcases way_opn t C0 w g with h | ⟨_, _, st, ip, e, k, w2⟩
    · exact absurd (Many.Library.AtCall.calls D C0 h.1) nc
    · exact ⟨_, e, mk (go_ (.inr (.inr R)) k) (.run R w2 (.inl (hu up)))⟩
  | doze R w z _ nn =>
    rcases way_opn t C0 w g with h | ⟨_, _, st, ip, e, k, w2⟩
    · exact absurd (Many.Library.AtCall.calls D C0 h.1) nc
    · exact ⟨_, e, mk (go_ (.inr (.inr R)) k) (.doze R w2 z (hu up) fun h => hn (nn (by rwa [hw] at h)))⟩
theorem nb_free {S : View} {x : Word} (h : x.toNat / 4096 ≠ base / 4096) : (nb S).rd x = false := decide_eq_false h
/-- **Its own calls of the kernel.**  One of three things has happened:
    * the call was for a page, which has been given, or for sleep: then the lag is smaller, and nothing else has changed;
    * it has asked who has knocked, and nobody had: then it asks for sleep next;
    * it was a call of the compiled code, and if that was the question who has knocked, the answer was what its notes were; if not, they have lost no bit -/
theorem Ward.calls (Y : Stock kn p) (only : ∀ {k}, kn k = true → Bellboy (p k)) (m : Matches kn p S0 a.net C) (F : a.net.Few 16) (Ft : a.who.Fit a.net) (t : a.net q = some T) (c : C q = some (.known X)) (V : Ward kn p S0 T X (a.up q) (a.note q) (a.held q) (a.who q) n)
    (cs : T.v.calls) (g : Step a.net q e b.net) (Mk : Marks q T a.toMoment b.toMoment) (hd : Heed a.net q b.net a.who b.who) :
    ∃ i o C' T' X' n', NStep kn (Poss p) C a.who q i o C' b.who ∧ Matches kn p S0 b.net C' ∧ b.net q = some T' ∧ C' q = some (.known X') ∧ X'.k = X.k ∧ Ward kn p S0 T' X' (b.up q) (b.note q) (b.held q) (b.who q) n' ∧
      (X' = X ∧ b.who q = a.who q ∧ n = n' + 1 ∨ X' = X ∧ a.who q = 0 ∧ (∃ z, (p X.k).B X.A (z, W Fn.hear.adr)) ∨
        n = 0 ∧ n' = 0 ∧ ∃ c, X'.A = X.A ++ [c] ∧ (c.fn = .hear ∧ c.r = a.who q ∨ c.fn ≠ .hear ∧ ∀ i, (a.who q).testBit i = true → (b.who q).testBit i = true)) := by
  have D := Y.dressed V.k
  have H := Y.able V.k
  have C0 := V.good.code
  have O : Bellboy (p X.k) := only V.k
  have kw := V.good.known Y
  have bw : (W base).toNat = 4194304 := by decide
  have pgM : M / 4096 = 1056 := rfl
  have pgd : dat / 4096 = 1040 := rfl
  have wM : (W M).toNat = 4325376 := by decide
  have wd_ : (W dat).toNat = 4259840 := by decide
  have oe : org S0 X = nb S0 := by unfold org; rw [V.part]; rfl
  have here : (org S0 X).rd (W base) = true := by rw [oe]; exact decide_eq_true (by rw [bw]; rfl)
  -- nothing that can be seen
  have quiet : ∀ {T' : Task} {n'}, b.net = a.net.put q (some T') → b.who = a.who → Ward kn p S0 T' X (b.up q) (b.note q) (b.held q) (b.who q) n' → (n = n' + 1 ∨ a.who q = 0 ∧ ∃ z, (p X.k).B X.A (z, W Fn.hear.adr)) →
      ∃ i o C' T' X' n', NStep kn (Poss p) C a.who q i o C' b.who ∧ Matches kn p S0 b.net C' ∧ b.net q = some T' ∧ C' q = some (.known X') ∧ X'.k = X.k ∧ Ward kn p S0 T' X' (b.up q) (b.note q) (b.held q) (b.who q) n' ∧
        (X' = X ∧ b.who q = a.who q ∧ n = n' + 1 ∨ X' = X ∧ a.who q = 0 ∧ (∃ z, (p X.k).B X.A (z, W Fn.hear.adr)) ∨ n = 0 ∧ n' = 0 ∧ ∃ c, X'.A = X.A ++ [c] ∧ (c.fn = .hear ∧ c.r = a.who q ∨ c.fn ≠ .hear ∧ ∀ i, (a.who q).testBit i = true → (b.who q).testBit i = true)) :=
    fun {T' n'} e w V' k => ⟨[], [], C.set q (some (.known X)), T', X, n', ⟨.own c .stay, by rw [w]; exact .other c set_same (.inl rfl)⟩, by rw [e]; exact m.put (.known V'.good), by rw [e]; exact put_same, set_same, rfl, V', k.elim (fun k => .inl ⟨rfl, by rw [w], k⟩) fun k => .inr (.inl ⟨rfl, k⟩)⟩
  have mk : ∀ {v : View} {n'}, Codes kn p X v → Vigil p S0 ⟨v, T.at_, T.len, T.only⟩ X (b.up q) (b.note q) (b.held q) (b.who q) n' → Ward kn p S0 ⟨v, T.at_, T.len, T.only⟩ X (b.up q) (b.note q) (b.held q) (b.who q) n' :=
    fun c v => ⟨V.k, V.all, V.who, V.few, V.part, c, V.shut, V.box, v⟩
  cases V.vigil with
  | mail A0 R w up l =>
    have h := Piped.On.at_call C0 cs w
    have g0 : T.v.st.g 0 = 1 := h.2.1
    have a5 : arg T.v 5 = M := arg_W h.2.2.1 (by decide)
    have up := (Mk.self (by rw [g0]; decide) (by rw [g0]; decide)).1
    obtain ⟨gr, hl⟩ := Mk.page g0 (by rw [a5]; decide) (by rw [show T.v.st.g 5 = W M from h.2.2.1, show T.v.rd = _ from R.1, oe]; exact nb_free (by rw [wM]; decide))
      ⟨W base, by rw [bw]; decide, by rw [bw, a5]; decide, by rw [show T.v.rd = _ from R.1]; exact here⟩ (.inl (by show a.held q + 1 ≤ 12; omega))
    have hl : b.held q ≤ a.held q + 1 := hl
    obtain ⟨_, ⟨_, e⟩ | ⟨r, r0, e⟩⟩ := g.call1 t cs g0
    · rw [page_is h (by decide)] at e
      refine quiet e (heed_plain t kw (plain_ g0 (by decide)) hd) (mk (Codes.keep Y V.k V.codes (page_off (v := T.v.back 0) (by decide))) (.data A0 (rts_page (rts_back R)) ?_ up (by omega))) (.inl rfl)
      show Ways _ _ _ _ (_, T.v.ip + 2)
      rw [ip2 h.1]
      exact (loops D).1.out rfl fun fl => (loops D).2.into (by decide) trivial
    · exact (granted gr r0 e).elim
  | data A0 R w up l =>
    have h := Piped.On.at_call C0 cs w
    have g0 : T.v.st.g 0 = 1 := h.2.1
    have a5 : arg T.v 5 = dat := arg_W h.2.2.1 (by decide)
    have up := (Mk.self (by rw [g0]; decide) (by rw [g0]; decide)).1
    have rd1 : ∀ y : Word, y.toNat / 4096 ≠ 1056 → T.v.rd y = (org S0 X).rd y := fun y h => by rw [show T.v.rd = _ from R.1]; exact if_neg h
    obtain ⟨gr, hl⟩ := Mk.page g0 (by rw [a5]; decide) (by rw [show T.v.st.g 5 = W dat from h.2.2.1, rd1 _ (by rw [wd_]; decide), oe]; exact nb_free (by rw [wd_]; decide))
      ⟨W base, by rw [bw]; decide, by rw [bw, a5]; decide, by rw [rd1 _ (by rw [bw]; decide)]; exact here⟩ (.inl (by show a.held q + 1 ≤ 12; omega))
    obtain ⟨_, ⟨_, e⟩ | ⟨r, r0, e⟩⟩ := g.call1 t cs g0
    · rw [page_is h (by decide)] at e
      have R2 : Rts ((T.v.back 0).page (dat / 4096) true) (P2 (org S0 X)) := rts_page (rts_back R)
      refine quiet e (heed_plain t kw (plain_ g0 (by decide)) hd) (mk (Codes.keep Y V.k V.codes (page_off (v := T.v.back 0) (by decide))) (.run R2 ?_ (.inl up))) (.inl rfl)
      show Ways _ _ _ _ (_, T.v.ip + 2)
      rw [ip2 h.1, A0]
      exact (loops D).2.out rfl fun fl => begins_ask O D H (rich H R2) fun a e => if_pos e
    · exact (granted gr r0 e).elim
  | doze R w z up nn =>
    obtain ⟨⟨y, f, B1, r8, Nr, h⟩, g0⟩ := Piped.On.at_call C0 cs w
    dsimp only at g0 Nr
    have no : ∀ {v : Word}, T.v.st.g 0 = v → v ≠ 10 → False := fun h n => n (h.symm.trans g0)
    obtain ⟨_, r, _, e⟩ := g.call10 t cs g0
    have hw := heed_plain t kw (plain_ g0 (by decide)) hd
    rcases O B1 with rfl | rfl | rfl
    · exact (no h.2.1 (by decide)).elim
    · exact (no h.2.1 (by decide)).elim
    · rcases h with ⟨_, h⟩ | ⟨ip, _⟩
      · exact (no h (by decide)).elim
      refine quiet e hw (mk V.codes (.run (rts_back R) (nap_ask D r8 Nr B1 ip r) ?_)) (.inl rfl)
      by_cases b0 : b.who q = 0
      · exact .inr ⟨b0, z⟩
      · exact .inl (Mk.nap g0 (nn (by rwa [hw] at b0)))
  | run R w up =>
    obtain ⟨⟨y, f, B1, r8, Nr, h⟩, n10⟩ := Piped.On.at_call C0 cs w
    dsimp only at n10 Nr
    have ri := rich H R
    have did : ∀ {v : View} {c : Call}, Rts v (P2 (org S0 X)) → Codes kn p X v → On (p X.k).l (Asks (p X.k).rd (p X.k).B (X.A ++ [c])) v → b.up q → Ward kn p S0 ⟨v, T.at_, T.len, T.only⟩ (X.did c) (b.up q) (b.note q) (b.held q) (b.who q) 0 :=
      fun R C w u => ⟨V.k, V.all, V.who, V.few, V.part, C, V.shut, rfl, .run R w (.inl u)⟩
    have st : ∀ {v : View} {c : Call}, On (p X.k).l (Asks (p X.k).rd (p X.k).B (X.A ++ [c])) v → Poss p X.k (X.A ++ [c]) := fun w => has_state (w.imp fun _ h => .here h.1)
    rcases O B1 with rfl | rfl | rfl
    · -- it writes
      obtain ⟨ip, g0, g5⟩ := h
      dsimp only at ip g0 g5
      have hw := heed_plain t kw (plain_ g0 (by decide)) hd
      obtain ⟨_, e⟩ := g.call7 t cs g0
      have up := (Mk.self (by rw [g0]; decide) (by rw [g0]; decide)).1
      have w' := put_ask O D H ri r8 Nr B1 ip
      have V' := did (rts_back R) V.codes w' up
      exact ⟨_, _, _, _, _, 0, ⟨.own c (.put V.box (low_lt (y.g 5)) (st w')), by rw [hw]; exact .other c set_same (.inr ⟨_, rfl, by nofun, by nofun⟩)⟩, by rw [e]; exact m.put (.known V'.good), by rw [e]; exact put_same, set_same, rfl, V', .inr (.inr ⟨rfl, rfl, _, rfl, .inr ⟨by nofun, fun i h => by rw [hw]; exact h⟩⟩)⟩
    · -- it knocks
      obtain ⟨ip, g0, g5⟩ := h
      dsimp only at ip g0 g5
      have a5 : arg T.v 5 = low (y.g 5) := arg_W g5 (by have := low_lt (y.g 5); omega)
      have up := (Mk.self (by rw [g0]; decide) (by rw [g0]; decide)).1
      have w' : ∀ n, n = 0 ∨ n = 4 → On (p X.k).l (Asks (p X.k).rd (p X.k).B (X.A ++ [⟨.knock, low (y.g 5), 0, n⟩])) (T.v.back (W n)) := fun n l => knock_ask O D H ri r8 Nr B1 ip l
      have it := m (low (y.g 5))
      have V' := fun n l => did (rts_back R) V.codes (w' n l) up
      obtain ⟨B', hb⟩ : ∃ B', b.who = B' := ⟨_, rfl⟩
      rw [hb] at hd
      cases hd with
      | @knocks T1 R1 t' _ _ to e =>
        cases t.symm.trans t'
        have e : b.net = a.net.put q (some ⟨T.v.back (W 0), T.at_, T.len, T.only⟩) := e
        refine ⟨_, _, _, _, _, 0, ⟨.own c (.knocks V.box (low_lt (y.g 5)) (.inl rfl) (st (w' 0 (.inl rfl)))), ?_⟩, by rw [e]; exact m.put (.known (V' 0 (.inl rfl)).good), by rw [e]; exact put_same, set_same, rfl, V' 0 (.inl rfl), .inr (.inr ⟨rfl, rfl, _, rfl, .inr ⟨by nofun, fun i h => ?_⟩⟩)⟩
        · rw [hb, a5]; rw [a5] at to
          exact .knocks c (fun h => by rw [h, to] at it; cases it) rfl
        · rw [hb]; show (Notes.put _ _ _ q).testBit i = true
          unfold Notes.put; split
          · rename_i h'; rw [← h', bit_or, h]; rfl
          · exact h
      | @knocks_not T1 t' _ _ to e =>
        cases t.symm.trans t'
        have e : b.net = a.net.put q (some ⟨T.v.back (W 4), T.at_, T.len, T.only⟩) := e
        refine ⟨_, _, _, _, _, 0, ⟨.own c (.knocks V.box (low_lt (y.g 5)) (.inr rfl) (st (w' 4 (.inr rfl)))), ?_⟩, by rw [e]; exact m.put (.known (V' 4 (.inr rfl)).good), by rw [e]; exact put_same, set_same, rfl, V' 4 (.inr rfl), .inr (.inr ⟨rfl, rfl, _, rfl, .inr ⟨by nofun, fun i h => by rw [hb]; exact h⟩⟩)⟩
        rw [a5] at to; rw [hb]
        refine .knocks_not c ?_ rfl
        rw [to] at it; generalize C (low (y.g 5)) = z at it; cases it; rfl
      | asks t' _ r => cases t.symm.trans t'; exact absurd (g0.symm.trans r) (by decide)
      | quits t' _ r => cases t.symm.trans t'; exact absurd (g0.symm.trans r) (by decide)
      | other t' _ h => cases t.symm.trans t'; exact absurd g0 (h cs).2.1
      | strange t' nk => cases t.symm.trans t'; exact absurd kw nk
    · -- it asks who has knocked
      rcases h with ⟨ip, g0⟩ | ⟨ip, g0⟩ <;> dsimp only at ip g0
      rotate_left
      · exact absurd g0 n10
      have up := (Mk.self (by rw [g0]; decide) (by rw [g0]; decide)).1
      obtain ⟨B', hb⟩ : ∃ B', b.who = B' := ⟨_, rfl⟩
      rw [hb] at hd
      cases hd with
      | @asks T1 t' _ _ e =>
        cases t.symm.trans t'
        have e : b.net = a.net.put q (some ⟨T.v.back (W (a.who q)), T.at_, T.len, T.only⟩) := e
        have bq : b.who q = 0 := by rw [hb]; exact note_same
        by_cases n0 : a.who q = 0
        · rw [n0] at e
          exact quiet e (funext fun x => by rw [hb]; show Notes.put _ _ _ x = _; unfold Notes.put; split; (rename_i h; rw [h, n0]); rfl) (mk V.codes (.doze (rts_back R) (doze_naps D r8 Nr B1 ip) ⟨y, B1⟩ up fun h => absurd bq h)) (.inr ⟨n0, y, B1⟩)
        · have w' := hear_ask O D H ri r8 Nr B1 ip n0 (Ft q).1
          have V' := did (rts_back R) V.codes w' up
          exact ⟨_, _, _, _, _, 0, ⟨.own c (.called V.box n0 (Ft q).1 (st w')), by rw [hb]; exact .called c n0 rfl⟩, by rw [e]; exact m.put (.known V'.good), by rw [e]; exact put_same, set_same, rfl, V', .inr (.inr ⟨rfl, rfl, _, rfl, .inl ⟨rfl, rfl⟩⟩)⟩
      | knocks t' _ r => cases t.symm.trans t'; exact absurd (g0.symm.trans r) (by decide)
      | knocks_not t' _ r => cases t.symm.trans t'; exact absurd (g0.symm.trans r) (by decide)
      | quits t' _ r => cases t.symm.trans t'; exact absurd (g0.symm.trans r) (by decide)
      | other t' _ h => cases t.symm.trans t'; exact absurd g0 (h cs).2.2
      | strange t' nk => cases t.symm.trans t'; exact absurd kw nk
/-- **It gets to its next call by its own instructions**, and that one is for sleep only if something has happened, or nobody has knocked; and never for its end -/
theorem Ward.toward (Y : Stock kn p) (only : ∀ {k}, kn k = true → Bellboy (p k)) (ro : ∀ a, S0.wr a = false) {u nt : Prop} {h b : Nat} (V : Ward kn p S0 T X u nt h b n) : Toward T ∧ (T.v.calls → T.v.st.g 0 ≠ 6 ∧ (T.v.st.g 0 = 10 → n = 1 ∧ (b ≠ 0 → nt))) := by
  have D := Y.dressed V.k
  have C0 := V.good.code
  have hb : base = 4194304 := rfl
  have O : Bellboy (p X.k) := only V.k
  have ro' : (Rts T.v (org S0 X) ∨ Rts T.v (P1 (org S0 X)) ∨ Rts T.v (P2 (org S0 X))) → ∀ j, j < (p X.k).l.length → T.v.wr (W (base + j)) = false := fun R j l => page_ro ro R (by
    have := D.len
    rw [OneCpu.W_nat (by omega)]; omega)
  have to : ∀ {Q : St × Word → Prop}, (Rts T.v (org S0 X) ∨ Rts T.v (P1 (org S0 X)) ∨ Rts T.v (P2 (org S0 X))) → On (p X.k).l Q T.v → (∀ {v' : View}, Code v' base (p X.k).l → Q (v'.st, v'.ip) → v'.calls) → Toward T := fun R w c => Piped.On.toward w rfl rfl rfl C0 (ro' R) c
  have no : ∀ {v w : Word}, T.v.st.g 0 = v → v ≠ w → T.v.st.g 0 ≠ w := fun h n e => n (h.symm.trans e)
  cases V.vigil with
  | mail _ R w =>
    refine ⟨to (.inl R) w fun C h => D.calls C h.1 (by decide +kernel) (by decide +kernel), fun cs => ?_⟩
    have h := Piped.On.at_call C0 cs w
    exact ⟨no h.2.1 (by decide), fun e => absurd e (no h.2.1 (by decide))⟩
  | data _ R w =>
    refine ⟨to (.inr (.inl R)) w fun C h => D.calls C h.1 (by decide +kernel) (by decide +kernel), fun cs => ?_⟩
    have h := Piped.On.at_call C0 cs w
    exact ⟨no h.2.1 (by decide), fun e => absurd e (no h.2.1 (by decide))⟩
  | run R w =>
    refine ⟨to (.inr (.inr R)) w fun C h => Many.Library.AtCall.calls D C h.1, fun cs => ?_⟩
    obtain ⟨⟨y, f, B1, _, _, h⟩, n10⟩ := Piped.On.at_call C0 cs w
    refine ⟨?_, fun e => absurd e n10⟩
    rcases O B1 with rfl | rfl | rfl
    · exact no h.2.1 (by decide)
    · exact no h.2.1 (by decide)
    · rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> exact no h (by decide)
  | doze R w _ _ nn =>
    refine ⟨to (.inr (.inr R)) w fun C h => Many.Library.AtCall.calls D C h.1, fun cs => ?_⟩
    obtain ⟨_, g0⟩ := Piped.On.at_call C0 cs w
    exact ⟨no g0 (by decide), fun _ => ⟨rfl, nn⟩⟩
end

/-! ## Part 4. On the runs of Ward.lean -/
section
variable {kn : Nat → Bool} {p : Nat → Prog} {S0 : View} {a b : Sight} {C : Town} {q x n : Nat} {X : Guest} {d : Deed}
/-- **The moment `a`, seen as the calls `C`**, in which the process `q` is such a program, with the calls and the page of `X`, and is never asleep when somebody has knocked; `n` is its lag -/
structure Tended (kn : Nat → Bool) (p : Nat → Prog) (S0 : View) (q : Nat) (a : Sight) (C : Town) (X : Guest) (n : Nat) : Prop where
  few : a.net.Few 16
  fit : a.who.Fit a.net
  fits : Matches kn p S0 a.net C
  here : C q = some (.known X)
  ward : ∃ T, a.net q = some T ∧ Ward kn p S0 T X (a.up q) (a.note q) (a.held q) (a.who q) n
/-- **At its first moment**, whoever has started it, and whatever has happened before -/
theorem Tended.first (Y : Stock kn p) {j : Nat} {m : Nat → BitVec 8} (F : a.net.Few 16) (Ft : a.who.Fit a.net) (M : Matches kn p S0 a.net C) (t : a.net q = some (child base m)) (k : kn j = true) (h : ∀ i x, (p j).l[i]? = some x → (m i).toNat = x) (up : a.up q) (l : a.held q ≤ 5) :
    Tended kn p S0 q a (C.set q (some (.known (fresh j false)))) (fresh j false) 2 := ⟨F, Ft, M.named Y t k h, set_same, _, t, Ward.first Y k h up l⟩
variable (Y : Stock kn p) (ro : ∀ a, S0.wr a = false)
include Y ro
/-- **Whatever somebody else does** -/
theorem Tended.other (H : Tended kn p S0 q a C X n) (g : Shift x a b d) (ne : x ≠ q) : ∃ I O C', NSteps kn (Poss p) C a.who I O C' b.who ∧ Tended kn p S0 q b C' X n := by
  obtain ⟨T, t, V⟩ := H.ward
  obtain ⟨e, s, _⟩ := g.acts
  obtain ⟨C', r, m, h⟩ := s.noted Y ro H.few H.fit H.fits ne H.here V.box
  obtain ⟨ft, fw⟩ := s.acts.fit H.fit H.few
  have hq : a.net q ≠ none := by rw [t]; nofun
  obtain ⟨o1, o2, o3⟩ := g.stirs.others q (Ne.symm ne) hq
  exact ⟨_, _, C', r, fw, ft, m, h, T, s.spares ne t V.shut, V.still o1 o2 (Nat.le_of_eq o3) (g.stirs.bell q (Ne.symm ne) hq)⟩
/-- **Its own instructions, and interrupts**: nothing that can be seen -/
theorem Tended.own (H : Tended kn p S0 q a C X n) (g : Shift q a b d) (nc : d ≠ .call) : b.who = a.who ∧ Tended kn p S0 q b C X n := by
  obtain ⟨T, t, V⟩ := H.ward
  have kw := V.good.known Y
  obtain ⟨c, h⟩ := g.known T t kw
  have hq : a.net q ≠ none := by rw [t]; nofun
  cases c with
  | device up e h1 h2 w =>
    obtain ⟨_, _, h, _⟩ := h.resolve_right fun h => h.1 rfl
    refine ⟨h, by rw [show b.net = a.net from e]; exact H.few, by rw [show b.net = a.net from e, h]; exact H.fit, by rw [show b.net = a.net from e]; exact H.fits, H.here, T, by rw [show b.net = a.net from e]; exact t, ?_⟩
    exact V.still (h1 q hq) (h2 q hq).1 (Nat.le_of_eq (h2 q hq).2) fun n => absurd (by rw [h]) n
  | @op T1 up t1 ncs st h1 h2 w =>
    cases t.symm.trans t1
    obtain ⟨_, e, n, _⟩ := h.resolve_left fun h => by cases h.1
    have hw := heed_plain t kw (fun c => absurd c ncs) n.2
    obtain ⟨T', e1, V'⟩ := V.op Y ro t ncs up st (h1 q hq) (h2 q hq).1 (h2 q hq).2 (by rw [hw])
    have e1 : b.net = a.net.put q (some T') := e1
    obtain ⟨ft, fw⟩ := (NActs.nil.snoc n).fit H.fit H.few
    exact ⟨hw, fw, ft, by rw [e1]; exact H.fits.keep (by rw [H.here]; exact .known V'.good), H.here, T', by rw [e1]; exact put_same, V'⟩
  | call => exact absurd rfl nc
omit ro in
/-- **Its own calls of the kernel**, as in `Ward.calls` -/
theorem Tended.call (only : ∀ {k}, kn k = true → Bellboy (p k)) (H : Tended kn p S0 q a C X n) (g : Shift q a b .call) : ∃ i o C' X' n', NStep kn (Poss p) C a.who q i o C' b.who ∧ Tended kn p S0 q b C' X' n' ∧ X'.k = X.k ∧
    (X' = X ∧ b.who q = a.who q ∧ n = n' + 1 ∨ X' = X ∧ a.who q = 0 ∧ (∃ z, (p X.k).B X.A (z, W Fn.hear.adr)) ∨ n = 0 ∧ n' = 0 ∧ ∃ c, X'.A = X.A ++ [c] ∧ (c.fn = .hear ∧ c.r = a.who q ∨ c.fn ≠ .hear ∧ ∀ i, (a.who q).testBit i = true → (b.who q).testBit i = true)) := by
  obtain ⟨T, t, V⟩ := H.ward
  have kw := V.good.known Y
  obtain ⟨c, h⟩ := g.known T t kw
  obtain ⟨_, e, n1, _⟩ := h.resolve_left fun h => by cases h.1
  cases c with
  | @call T1 e1 up t1 cs st w Mk =>
    cases t.symm.trans t1
    obtain ⟨i, o, C', T', X', n', s, m, t', c', k, V', r⟩ := V.calls Y only H.fits H.few H.fit t H.here cs st Mk n1.2
    obtain ⟨ft, fw⟩ := (NActs.nil.snoc n1).fit H.fit H.few
    exact ⟨i, o, C', X', n', s, ⟨fw, ft, m, c', T', t', V'⟩, k, r⟩
/-- **Whatever anybody does, it stays so** -/
theorem Tended.shift (only : ∀ {k}, kn k = true → Bellboy (p k)) (H : Tended kn p S0 q a C X n) (g : Shift x a b d) : ∃ I O C' X' n', NSteps kn (Poss p) C a.who I O C' b.who ∧ Tended kn p S0 q b C' X' n' ∧ X'.k = X.k := by
  by_cases ne : x = q
  rotate_left
  · obtain ⟨I, O, C', s, h⟩ := H.other Y ro g ne; exact ⟨I, O, C', X, n, s, h, rfl⟩
  subst ne
  by_cases dc : d = .call
  · subst dc
    obtain ⟨i, o, C', X', n', s, h, k, _⟩ := H.call Y only g
    exact ⟨_, _, C', X', n', NSteps.nil.snoc s, h, k⟩
  · obtain ⟨w, h⟩ := H.own Y ro g dc
    exact ⟨[], [], C, X, n, by rw [w]; exact .nil, h, rfl⟩
end
end Many.Mixed
#print axioms Many.Mixed.Tended.first
#print axioms Many.Mixed.Tended.shift
#print axioms Many.Mixed.Tended.call
