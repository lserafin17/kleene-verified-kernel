-- SPDX-License-Identifier: Apache-2.0
/-
  The pipe of `Piped.lean` gets on: what the first program has read comes out of the second one, after a known number of turns, on every fair run (`Fair.lean`).

  The two programs wait for each other.  The first one sends a character again and again until the window of the second one is open; the second one opens its window, looks, and sleeps until a message has come.  So one of them always has to do something by itself, and the other one can't keep it from that:
    * as long as the window is closed, it is the second one: it writes what is to be written, and opens its window; or it finds the character that has come, perhaps after it has asked to sleep, which then is over at once, since the kernel has noted the message;
    * when the window is open, it is the first one: if it still has something to send, its next call sends it, and wakes the other one.

    Part 1  compiled programs that do what a function on lists says (`Says`), and the two programs while they run (`Front`, `Back`)
    Part 2  both processes, from the beginning on: the first one asks for two pages and starts the second one, which asks for its own (`One`, `Two`); what is asked for is given
    Part 3  what is always true (`Tells`), and how many calls are missing (`Far`): the right ones bring it nearer, and the others don't undo that (`Far.step`)
    Part 4  the theorem (`Pipe.flows`), from every moment on (`Tells.far`); and both programs get to a call by their own instructions (`Pipe.toward`)

  Main theorem: Pipe.flows.  `asm/KernelFlow.lean` has the same about the kernel in the finished file.
-/
import Piped
import Fair
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option autoImplicit false
set_option linter.deprecated false
namespace Many.Piped
open Machine (Word Reg Flags St Op Env rdN wrN may exec)
open MIR.Calls.Paging.Process.Trap (Io)
open MIR.Calls.Paging.Process.Trap.Entry.Port (onWire)
open Solo (View Code)
open Solo.Hosted (codeL codeL_next codeL_in Ways Body Ask gots puts gots_app puts_app Near Returned backTo dat top getA putA mainA exec_any read_wire written_wire)
open Solo.Parrot (base read written read_app written_app)
open OneCpu (W wd)
open Many.Relay (alone_put pair pair_first pair_second pair_q pair_c alone_second cmp15 test0 not_true lt16 lift)

/-! ## Part 1. The two programs while they run -/
/-- **The compiled program does what the function `F` says**: it has always written the beginning of what `F` says about what it has read, and all of it when it asks for more -/
structure Says (F : List Nat → List Nat) (B : List Ask → St × Word → Prop) : Prop where
  part : ∀ {A z}, B A z → puts A <+: F (gots A)
  whole : ∀ {A z}, B A (z, W getA) → puts A = F (gots A)
  mono : ∀ {a b}, a <+: b → F a <+: F b
/-- **The first program runs**, after the calls `A` of the compiled code; `k`: the number of the second one.  If it sleeps, it has asked for a character -/
structure Front (l1 : List Nat) (rd1 : Word → Bool) (B1 : List Ask → St × Word → Prop) (s0 : View) (q k : Nat) (v : View) (A : List Ask) (a : Moment) : Prop where
  code : Code v base l1
  rts : Rts v (P2 s0)
  on : On l1 (AtA rd1 B1 k A) v
  asks : ¬ a.up q → ∃ z, B1 A (z, W getA)
/-- what is always true of the second program while it waits for a character -/
structure Hears (rd2 : Word → Bool) (B2 : List Ask → St × Word → Prop) (s0 : View) (T : Task) (A : List Ask) : Prop where
  rts : Rts T.v (P2 (nb s0))
  z : ∃ z, B2 A (z, W getA) ∧ may rd2 8 (z.g Machine.rsp) = true ∧ Near T.v.st z
  g5 : T.v.st.g 5 = W M
/-- the places between its look at the word and its question for sleep: it has seen that nothing has come -/
def Stale (v : View) : Prop := v.ip = W (base + 3666) ∧ v.st.g 0 = 256 ∨ v.ip = W (base + 3672) ∧ Machine.Cond.a.holds v.st.fl = true ∨ v.ip = W (base + 3675) ∨ v.ip = W (base + 3680) ∧ v.st.g 0 = 10
/-- the places from there to its next look -/
def Fresh (v : View) : Prop := v.ip = W (base + 3682) ∨ v.ip = W (base + 3663)
/-- **The second program runs**, after the calls `A` of the compiled code; `x`: a character that has come, and that the compiled code hasn't got yet; the number says how many calls it makes until its window is open again, if it has nothing to write:
    * `run`: the compiled code runs, or its bytes are about to write, or to open the window;
    * `late`: a character has come since it has looked; then the kernel has noted that, and it won't sleep;
    * `soon`: a character has come, and it is about to look;
    * `waits`: its window is open.  If it sleeps, it does that at the place where it has asked to -/
inductive Back (l2 : List Nat) (rd2 : Word → Bool) (B2 : List Ask → St × Word → Prop) (s0 : View) (k : Nat) (T : Task) (a : Moment) : List Ask → List Nat → Nat → Prop
  | run {A} : T.len = 0 → a.up k → Rts T.v (P2 (nb s0)) → On l2 (AtB rd2 B2 A) T.v → Back l2 rd2 B2 s0 k T a A [] 1
  | late {A} : T.len = 0 → a.up k → a.note k → Hears rd2 B2 s0 T A → word T.v.st.mem < 256 → Stale T.v → Back l2 rd2 B2 s0 k T a A [word T.v.st.mem] 2
  | soon {A} : T.len = 0 → a.up k → Hears rd2 B2 s0 T A → word T.v.st.mem < 256 → Fresh T.v → Back l2 rd2 B2 s0 k T a A [word T.v.st.mem] 1
  | waits {A} : T.len = 1 → T.at_ = M → word T.v.st.mem = 256 → Hears rd2 B2 s0 T A → Stale T.v ∨ Fresh T.v → (¬ a.up k → T.v.ip = W (base + 3682)) → Back l2 rd2 B2 s0 k T a A [] 0
section
variable {l1 l2 : List Nat} {rd1 wr1 rd2 wr2 : Word → Bool} {B1 B2 : List Ask → St × Word → Prop} {s0 : View} {q k : Nat} {v : View} {T : Task} {A A1 A2 : List Ask} {x : List Nat} {a b : Moment} {d : Deed}
/-- on its way to a system call it gets there, by its own instructions -/
theorem On.toward {l : List Nat} {Q : St × Word → Prop} {rd wr : Word → Bool} {z : St × Word} (w : Ways rd wr (codeL l) Q z) : ∀ {v : View} {p n w_ : Nat}, v.rd = rd → v.wr = wr → (v.st, v.ip) = z → Code v base l → (∀ j, j < l.length → v.wr (W (base + j)) = false) → (∀ {v' : View}, Code v' base l → Q (v'.st, v'.ip) → v'.calls) → Toward ⟨v, p, n, w_⟩ := by
  induction w with
  | here h => intro v p n _ _ _ e C _ c; subst e; exact .call (c C h)
  | step y _ ih =>
    intro v p n _ hr hw e C ro c
    subst e hr hw
    obtain ⟨y, g⟩ := y
    cases g with
    | go c' _ =>
      have nx := codeL_next C c'
      refine .op (fun h => by rw [View.calls_next h] at nx; cases nx) fun v' st => ?_
      obtain ⟨_, any, s1, ip, x, rfl⟩ := st.known nx
      refine ih _ (.go c' x) (v := { v with st := s1, ip := ip }) rfl rfl rfl (fun j y hj => ⟨(C j y hj).1, ?_⟩) ro c
      rw [← (C j y hj).2]
      refine congrArg _ (Classical.byContradiction fun ne => ?_)
      cases (ro j (List.getElem?_eq_some_iff.1 hj).1).symm.trans (Solo.exec_where x ne)
/-- at a system call it is there -/
theorem On.at_call {l : List Nat} {Q : St × Word → Prop} (C : Code v base l) (cs : v.calls) (w : On l Q v) : Q (v.st, v.ip) := by
  unfold On at w
  generalize ez : (v.st, v.ip) = z at w
  cases w with
  | here h => exact h
  | step y _ =>
    subst ez
    obtain ⟨y, g⟩ := y
    cases g with
    | go c' _ => have := codeL_next C c'; rw [View.calls_next cs] at this; cases this
/-- a message that is refused: why -/
theorem _root_.Many.Step.refused {N N' : Net} {e : List Io} {R : Task} {r : Word} (g : Step N q e N') (t : N q = some T) (c : T.v.calls) (g0 : T.v.st.g 0 = 3) (ne : arg T.v 5 ≠ q) (to : N (arg T.v 5) = some R) (r0 : r ≠ 0) (en : N' = N.put q (some { T with v := T.v.back r })) :
    2 ^ 47 ≤ arg T.v 4 ∨ arg T.v 4 % 8 ≠ 0 ∨ arg T.v 3 = 0 ∨ R.len < arg T.v 3 ∨ R.bars q := by
  have no : ∀ {n : Word}, T.v.st.g 0 = n → n ≠ 3 → False := fun e h => h (e.symm.trans g0)
  cases g with
  | sends t' _ _ _ to' _ _ pos le =>
    cases t.symm.trans t'; cases to.symm.trans to'
    have := congrFun en (arg T.v 5)
    rw [put_same, put_ne ne, to] at this
    have : 0 = R.len := congrArg Task.len (Option.some.inj this)
    omega
  | sends_not t' _ _ h => cases t.symm.trans t'; exact h _ to
  | itself t' _ _ h => cases t.symm.trans t'; exact absurd h ne
  | own t' s =>
    cases t.symm.trans t'
    cases s with
    | op h => rw [View.calls_next c] at h; cases h
    | out _ h => exact (no h (by decide)).elim
    | inp _ _ h => exact (no h (by decide)).elim
    | sleep _ h => exact (no h (by decide)).elim
    | page _ h => exact (no h (by decide)).elim
    | full _ h => exact (no h (by decide)).elim
  | more t' s =>
    cases t.symm.trans t'
    cases s with
    | unknown _ h => unfold arg at h; rw [g0] at h; exact absurd h (by decide)
    | publish _ h => exact (no h (by decide)).elim
    | publish_not _ h => exact (no h (by decide)).elim
    | release _ h => exact (no h (by decide)).elim
    | release_not _ h => exact (no h (by decide)).elim
    | news _ h => exact (no h (by decide)).elim
    | knock _ h => exact (no h (by decide)).elim
    | knocks _ h => exact (no h (by decide)).elim
    | who _ h => exact (no h (by decide)).elim
    | hail _ h => exact (no h (by decide)).elim
  | opens t' _ h => cases t.symm.trans t'; exact (no h (by decide)).elim
  | opens_not t' _ h => cases t.symm.trans t'; exact (no h (by decide)).elim
  | starts t' _ h => cases t.symm.trans t'; exact (no h (by decide)).elim
  | starts_not t' _ h => cases t.symm.trans t'; exact (no h (by decide)).elim
  | asks t' _ h => cases t.symm.trans t'; exact (no h (by decide)).elim
  | admits t' _ h => cases t.symm.trans t'; exact (no h (by decide)).elim
  | admits_not t' _ h => cases t.symm.trans t'; exact (no h (by decide)).elim
  | quits t' _ h => cases t.symm.trans t'; exact (no h (by decide)).elim
variable (X : Pipe l1 l2 rd1 wr1 rd2 wr2 B1 B2)
include X
theorem Pipe.calls_a {c : Nat} (C : Code v base l1) (h : AtA rd1 B1 c A (v.st, v.ip)) : v.calls := by
  rcases h.2 with ⟨_, _, _, _, ⟨ip, _⟩ | ⟨ip, _⟩⟩ | ⟨_, _, _, _, ip, _⟩ <;> exact X.a.calls C ip (by decide +kernel) (by decide +kernel)
theorem Pipe.calls_b (C : Code v base l2) (h : AtB rd2 B2 A (v.st, v.ip)) : v.calls := by
  rcases h with ⟨_, _, _, _, ip, _⟩ | ⟨_, _, _, _, ip, _⟩ <;> exact X.b.calls C ip (by decide +kernel) (by decide +kernel)
/-- **What a step of the first program does**, if the second one is `T`: it gets on, and what it has read has come over the wire; or its next call sends a character into a window -/
theorem Front.step (S : Starts l1 l2 s0) (F : Front l1 rd1 B1 s0 q k v A a) (ne : k ≠ q) (lt : k < 16) (al : T.only = 16) (t : a.net = pair q v k T) (c : Change q a b d) :
    (∃ v' A', Front l1 rd1 B1 s0 q k v' A' b ∧ b.net = pair q v' k T ∧ puts A' = puts A ∧ read b.wire = read a.wire ++ (gots A').drop (gots A).length ∧ gots A <+: gots A' ∧ written b.wire = written a.wire ∧ (a.up k → b.up k) ∧ (a.note k → b.note k) ∧ (d = .call → T.len = 0 ∨ ∃ z, B1 A (z, W getA))) ∨
    d = .call ∧ ∃ z j, ∃ r : Word, B1 A (z, W putA) ∧ may rd1 8 (z.g Machine.rsp) = true ∧ Near v.st z ∧ v.ip = W (base + 3699) ∧ kid v.st.mem = k ∧ word v.st.mem = (z.g 5).toNat % 256 ∧
      1 ≤ T.len ∧ (r = 0 ∧ j = 1 ∨ r ≠ 0 ∧ j < 1 ∧ T.v.wr (W (T.at_ + 8 * j)) = false) ∧ b.net = pair q (v.back r) k ⟨got T.v v M T.at_ j, q + 1, 0, T.only⟩ ∧ b.wire = a.wire ∧ b.up q ∧ b.up k ∧ (a.up k → b.note k) := by
  have tq : a.net q = some ⟨v, 0, 0, 16⟩ := by rw [t]; exact pair_q
  have tk : a.net k = some T := by rw [t]; exact pair_c ne
  have hk : a.net k ≠ none := by rw [tk]; nofun
  have ri := p2_rich X.ha F.rts
  have ro : ∀ j, j < l1.length → v.wr (W (base + j)) = false := fun j h => code_ro X.a.len S.ro (.inr (.inr F.rts)) h
  have keep : ∀ {v' : View}, (b.up q ∨ ∃ z, B1 A (z, W getA)) → Code v' base l1 → Rts v' (P2 s0) → On l1 (AtA rd1 B1 k A) v' → Front l1 rd1 B1 s0 q k v' A b := fun u C R w => ⟨C, R, w, fun n => u.resolve_left n⟩
  have same : ∀ {n : Nat}, read a.wire = read a.wire ++ (gots A).drop (gots A).length := fun {n} => by rw [List.drop_length, List.append_nil]
  cases c with
  | device u e h1 h2 w =>
    exact .inl ⟨v, A, keep (.inl (h1 q (by rw [tq]; nofun) u)) F.code F.rts F.on, e.trans t, rfl, by rw [w]; exact same (n := 0), List.prefix_rfl, by rw [w], h1 k hk, (h2 k hk).1, nofun⟩
  | @op T' u t' nc g h1 h2 w =>
    cases tq.symm.trans t'
    rcases way_op tq F.code ro F.on g with h | ⟨_, st, ip, e, C', w'⟩
    · exact absurd (Pipe.calls_a X F.code h) nc
    · refine .inl ⟨{ v with st := st, ip := ip }, A, keep (.inl (h1 q (by rw [tq]; nofun) u)) C' F.rts w', by rw [e, t]; exact pair_first, rfl, by rw [w]; exact same (n := 0), List.prefix_rfl, by rw [w], h1 k hk, (h2 k hk).1, nofun⟩
  | @call T' e u t' cs g w Mk =>
    cases tq.symm.trans t'
    have ok := Mk.others k ne hk
    have wr : ∀ {e : List Io}, read (a.wire ++ e.filterMap onWire) = read a.wire ++ read e ∧ written (a.wire ++ e.filterMap onWire) = written a.wire ++ (written e).map (· % 256) := fun {e} => ⟨by rw [read_app, read_wire], by rw [written_app, written_wire]⟩
    obtain ⟨kd, ⟨z, b1, m, N, ⟨ip, g0⟩ | ⟨ip, g0⟩⟩ | ⟨z, b1, m, N, ip, g0, g5, g4, g3, wo⟩⟩ := F.on.at_call F.code cs
    · -- a character comes in, or not
      dsimp only at kd N ip g0
      have up := (Mk.self (by rw [show (Task.mk v 0 0 16).v.st.g 0 = _ from g0]; decide) (by rw [show (Task.mk v 0 0 16).v.st.g 0 = _ from g0]; decide)).1
      obtain ⟨y, rfl, e⟩ := g.call8 tq cs g0
      rw [t, pair_first] at e
      have N' : Near ((v.back 0).st.put 5 y) z := (Solo.Hosted.Near.set N 0 (0 : Word) (by decide)).set 5 y (by decide)
      have fl := Solo.Parrot.flag y
      by_cases l : y.toNat < 256
      · have r1 : read [Io.inp y.toNat] = [y.toNat] := List.filterMap_cons_some (if_pos l)
        refine .inl ⟨{ v.back 0 with st := (v.back 0).st.put 5 y }, A ++ [.got y.toNat], ⟨F.code, F.rts, (X.a4 F.rts kd b1 m N ip l).weak, fun n => absurd up n⟩, e, ?_, ?_, ?_, ?_, ok.1, ok.2, fun _ => .inr ⟨z, b1⟩⟩
        · rw [puts_app]; exact List.append_nil _
        · rw [w, wr.1, r1, gots_app, List.drop_left]; rfl
        · rw [gots_app]; exact List.prefix_append _ _
        · rw [w, wr.2]; exact List.append_nil _
      · have r1 : read [Io.inp y.toNat] = [] := List.filterMap_cons_none (if_neg l)
        refine .inl ⟨{ v.back 0 with st := (v.back 0).st.put 5 y }, A, ⟨F.code, F.rts, ?_, fun n => absurd up n⟩, e, rfl, ?_, List.prefix_rfl, ?_, ok.1, ok.2, fun _ => .inr ⟨z, b1⟩⟩
        · show Ways _ _ _ _ (_, v.ip + 2)
          rw [ip2 ip]
          refine .one (ca X.a 2 rfl) fun _ => ⟨_, rfl, .one (ca X.a 3 rfl) fun _ => ⟨_, rfl, ?_⟩⟩
          dsimp only
          rw [if_pos (by have := fl.2 (by omega); simpa [St.get, St.put] using this)]
          exact .one (ca X.a 6 rfl) fun _ => ⟨_, rfl, .here ⟨kd, .inl ⟨z, b1, m, (N'.fl _).set 0 _ (by decide), .inr ⟨rfl, rfl⟩⟩⟩⟩
        · rw [w, wr.1, r1, List.append_nil]; exact same (n := 0)
        · rw [w, wr.2]; exact List.append_nil _
    · -- it sleeps
      dsimp only at kd N ip g0
      obtain ⟨rfl, r, _, e⟩ := g.call10 tq cs g0
      rw [t, pair_first] at e
      refine .inl ⟨v.back r, A, ⟨F.code, rts_back F.rts, (X.a5 kd b1 m N ip r).imp fun _ h => .here h.1, fun _ => ⟨z, b1⟩⟩, e, rfl, ?_, List.prefix_rfl, ?_, ok.1, ok.2, fun _ => .inr ⟨z, b1⟩⟩
      · rw [w, wr.1]; exact (List.append_nil _).trans (same (n := 0))
      · rw [w, wr.2]; exact List.append_nil _
    · -- it sends
      dsimp only at kd N ip g0 g5 g4 g3 wo
      have up := (Mk.self (by rw [show (Task.mk v 0 0 16).v.st.g 0 = _ from g0]; decide) (by rw [show (Task.mk v 0 0 16).v.st.g 0 = _ from g0]; decide)).1
      have a5 : arg v 5 = k := arg_W g5 (by omega)
      have a4 : arg v 4 = M := arg_W g4 (by decide)
      have a3 : arg v 3 = 1 := by unfold arg; rw [g3]; rfl
      obtain ⟨rfl, ⟨j, r, l1', ans, e⟩ | ⟨r, r0, e⟩⟩ := g.call3 tq cs g0 (R := T) (by show arg v 5 ≠ q; rw [a5]; exact ne) (by show a.net (arg v 5) = _; rw [a5]; exact tk)
      · have l1' : arg v 3 ≤ T.len := l1'
        have ans : r = 0 ∧ j = arg v 3 ∨ r ≠ 0 ∧ j < arg v 3 ∧ (v.rd (W (arg v 4 + 8 * j)) = false ∨ T.v.wr (W (T.at_ + 8 * j)) = false) := ans
        rw [a3] at l1' ans; rw [a4] at ans
        rw [t, pair_first, show arg (Task.mk v 0 0 16).v 5 = k from a5, pair_second ne, show arg (Task.mk v 0 0 16).v 4 = M from a4] at e
        have ring := Mk.ring k T _ ne tk (by rw [e]; exact pair_c ne) (by show 0 ≠ _; omega)
        refine .inr ⟨rfl, z, j, r, b1, m, N, ip, kd, wo, l1', ans.imp id fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3.resolve_left fun h => ?_⟩, e, by rw [w]; exact List.append_nil _, up, ring.1, ring.2⟩
        obtain rfl : j = 0 := by omega
        exact absurd ((ri.m (W M) (by decide)).1.symm.trans h) (by decide)
      · have refused := g.refused tq cs g0 (R := T) (by show arg v 5 ≠ q; rw [a5]; exact ne) (by show a.net (arg v 5) = _; rw [a5]; exact tk) r0 e
        rw [t, pair_first] at e
        refine .inl ⟨v.back r, A, ⟨F.code, rts_back F.rts, ?_, fun n => absurd up n⟩, e, rfl, ?_, List.prefix_rfl, ?_, ok.1, ok.2, fun _ => .inl ?_⟩
        · show Ways _ _ _ _ (_, v.ip + 2)
          rw [ip2 ip]
          refine .one (ca X.a 35 rfl) fun _ => ⟨_, rfl, .one (ca X.a 36 rfl) fun _ => ⟨_, rfl, ?_⟩⟩
          dsimp only
          rw [if_pos (Classical.byContradiction fun f => r0 ((test0 r).2.1 (by simpa [St.get, View.back, St.put] using not_true f)))]
          exact (to_send X.a ri b1 m ((Solo.Hosted.Near.set N 0 r (by decide)).fl _) g4 kd wo).weak
        · rw [w, wr.1]; exact (List.append_nil _).trans (same (n := 0))
        · rw [w, wr.2]; exact List.append_nil _
        · have rf := refused
          have rf : 2 ^ 47 ≤ arg v 4 ∨ arg v 4 % 8 ≠ 0 ∨ arg v 3 = 0 ∨ T.len < arg v 3 ∨ T.bars q := rf
          have rf := rf.imp id fun h => h.imp id fun h => h.imp id fun h => h.resolve_right (Task.bars_all al q)
          rw [a4, a3] at rf
          have hM : M = 4325376 := rfl
          omega
omit X in
theorem Hears.back (h : Hears rd2 B2 s0 T A) {st : St} {ip : Word} (N : ∀ z, Near T.v.st z → Near st z) (g5 : st.g 5 = W M) {p n w_ : Nat} : Hears rd2 B2 s0 ⟨{ T.v with st := st, ip := ip }, p, n, w_⟩ A :=
  ⟨h.rts, let ⟨z, a, b, c⟩ := h.z; ⟨z, a, b, N z c⟩, g5⟩
/-- an instruction of the second program while it is between its look and its question for sleep -/
theorem Pipe.stale_op (C : Code T.v base l2) (H : Hears rd2 B2 s0 T A) (h : Stale T.v) (nc : ¬ T.v.calls) {e : List Io} {v' : View} (g : Solo.Step T.v e v') : e = [] ∧ Code v' base l2 ∧ word v'.st.mem = word T.v.st.mem ∧ Stale v' ∧ ∀ {p n w_}, Hears rd2 B2 s0 ⟨v', p, n, w_⟩ A := by
  rcases h with ⟨ip, g0⟩ | ⟨ip, f⟩ | ip | ⟨ip, g0⟩
  · obtain ⟨rfl, any, st, ip', x', rfl⟩ := g.known (codeL_next C (by rw [ip]; exact cb X.b 22 rfl)); cases x'
    exact ⟨rfl, C, rfl, .inr (.inl ⟨rfl, by have := (Solo.Parrot.flag (T.v.st.g 0)).2 (by rw [g0]; decide); simpa [St.get] using this⟩), fun {p n w_} => ⟨H.rts, let ⟨z, a, b, N⟩ := H.z; ⟨z, a, b, ⟨N.sp, N.g, N.mem⟩⟩, H.g5⟩⟩
  · obtain ⟨rfl, any, st, ip', x', rfl⟩ := g.known (codeL_next C (by rw [ip]; exact cb X.b 23 rfl)); cases x'
    exact ⟨rfl, C, rfl, .inr (.inr (.inl (if_pos f))), fun {p n w_} => H.back (fun _ N => N) (by exact H.g5)⟩
  · obtain ⟨rfl, any, st, ip', x', rfl⟩ := g.known (codeL_next C (by rw [ip]; exact cb X.b 25 rfl)); cases x'
    exact ⟨rfl, C, rfl, .inr (.inr (.inr ⟨rfl, rfl⟩)), fun {p n w_} => H.back (fun _ N => N.set 0 _ (by decide)) (by exact H.g5)⟩
  · exact absurd (X.b.calls C ip (by decide +kernel) (by decide +kernel)) nc
/-- it asks to sleep -/
theorem Pipe.stale_call (C : Code T.v base l2) (h : Stale T.v) (cs : T.v.calls) : T.v.ip = W (base + 3680) ∧ T.v.st.g 0 = 10 := by
  have no : ∀ {k n : Nat} {o : Op}, T.v.ip = W (base + k) → codeL l2 (W (base + k)) = some (o, W (base + n)) → False := fun ip c => by
    have := codeL_next C (by rw [ip]; exact c); rw [View.calls_next cs] at this; cases this
  rcases h with ⟨ip, _⟩ | ⟨ip, _⟩ | ip | h
  · exact (no ip (cb X.b 22 rfl)).elim
  · exact (no ip (cb X.b 23 rfl)).elim
  · exact (no ip (cb X.b 25 rfl)).elim
  · exact h
/-- an instruction on the way to its next look, or that look -/
theorem Pipe.fresh_op (C : Code T.v base l2) (H : Hears rd2 B2 s0 T A) (h : Fresh T.v) {e : List Io} {v' : View} (g : Solo.Step T.v e v') : e = [] ∧ Code v' base l2 ∧ word v'.st.mem = word T.v.st.mem ∧
    ((v'.ip = W (base + 3663) ∧ ∀ {p n w_}, Hears rd2 B2 s0 ⟨v', p, n, w_⟩ A) ∨ v' = looked T.v ∧ ((word T.v.st.mem = 256 → Stale v') ∧ (word T.v.st.mem < 256 → On l2 (AtB rd2 B2 (A ++ [.got (word T.v.st.mem)])) v')) ∧ ∀ {p n w_}, Hears rd2 B2 s0 ⟨v', p, n, w_⟩ A) := by
  rcases h with ip | ip
  · obtain ⟨rfl, any, st, ip', x', rfl⟩ := g.known (codeL_next C (by rw [ip]; exact cb X.b 26 rfl)); cases x'
    exact ⟨rfl, C, rfl, .inl ⟨rfl, fun {p n w_} => H.back (fun _ N => N) (by exact H.g5)⟩⟩
  · obtain ⟨rfl, any, st, ip', x', rfl⟩ := g.known (codeL_next C (by rw [ip]; exact cb X.b 21 rfl))
    cases (X.looks H.rts H.g5 any).symm.trans x'
    obtain ⟨z, b, m, N⟩ := H.z
    exact ⟨rfl, C, rfl, .inr ⟨rfl, ⟨fun wo => .inl ⟨rfl, ext_wd wo⟩, fun wo => X.b5 H.rts b m N wo⟩, fun {p n w_} => H.back (fun _ N => N.set 0 _ (by decide)) (by exact H.g5)⟩⟩
theorem Pipe.fresh_no_call (C : Code T.v base l2) (h : Fresh T.v) : ¬ T.v.calls := fun cs => by
  rcases h with ip | ip
  · have := codeL_next C (by rw [ip]; exact cb X.b 26 rfl); rw [View.calls_next cs] at this; cases this
  · have := codeL_next C (by rw [ip]; exact cb X.b 21 rfl); rw [View.calls_next cs] at this; cases this
/-- **What a step of the second program does**: it gets on, and writes what the compiled code says.  If its window is closed, each of its calls brings it nearer to the end of what it has to do: it has one call less until its window is open, or one character less to write.  If it is open, it stays open -/
theorem Back.step {n : Nat} (F : Back l2 rd2 B2 s0 k T a A x n) (C : Code T.v base l2) (ne : k ≠ q) (t : a.net = pair q v k T) (c : Change k a b d) :
    ∃ T' A' x' n', Back l2 rd2 B2 s0 k T' b A' x' n' ∧ Code T'.v base l2 ∧ b.net = pair q v k T' ∧ gots A' ++ x' = gots A ++ x ∧ read b.wire = read a.wire ∧ written b.wire = written a.wire ++ (puts A').drop (puts A).length ∧ puts A <+: puts A' ∧
      (a.up q → b.up q) ∧ n' + (puts A).length + (if T.len = 0 ∧ d = .call then 1 else 0) ≤ n + (puts A').length ∧ (T.len = 1 → T'.len = 1) ∧ (d ≠ .call → T'.len = T.len) ∧ (puts A').length ≤ (puts A).length + 1 ∧ (d ≠ .call ∨ T.len = 1 → (puts A').length = (puts A).length) ∧ b.held k ≤ a.held k ∧ T'.only = T.only := by
  have tk : a.net k = some T := by rw [t]; exact pair_c ne
  have hl : (∀ x, a.net x ≠ none → (a.note x → b.note x) ∧ b.held x = a.held x) → b.held k ≤ a.held k := fun h2 => Nat.le_of_eq (h2 k (by rw [tk]; nofun)).2
  have hq : a.net q ≠ none := by rw [t, show pair q v k T q = _ from pair_q]; nofun
  have same : written a.wire = written a.wire ++ (puts A).drop (puts A).length := by rw [List.drop_length, List.append_nil]
  have wr : ∀ {e : List Io}, read (a.wire ++ e.filterMap onWire) = read a.wire ++ read e ∧ written (a.wire ++ e.filterMap onWire) = written a.wire ++ (written e).map (· % 256) := fun {e} => ⟨by rw [read_app, read_wire], by rw [written_app, written_wire]⟩
  cases c with
  | device u e h1 h2 w =>
    have u' := h1 k (by rw [tk]; nofun) u
    refine ⟨T, A, x, n, ?_, C, e.trans t, rfl, by rw [w], by rw [w]; exact same, List.prefix_rfl, h1 q hq, by rw [if_neg (by simp)]; omega, id, fun _ => rfl, Nat.le_succ _, fun _ => rfl, hl h2, rfl⟩
    cases F with
    | run z _ R w => exact .run z u' R w
    | late z _ nt H lt p => exact .late z u' ((h2 k (by rw [tk]; nofun)).1 nt) H lt p
    | soon z _ H lt p => exact .soon z u' H lt p
    | waits o a' wo H p _ => exact .waits o a' wo H p fun n => absurd u' n
  | @op T' u t' nc g0 h1 h2 w =>
    cases tk.symm.trans t'
    obtain ⟨v', g, e⟩ := g0.own_op tk nc
    have e : b.net = pair q v k ⟨v', T.at_, T.len, T.only⟩ := by rw [e, t]; exact pair_second ne
    have u' := h1 k (by rw [tk]; nofun) u
    have le : n + (puts A).length + (if T.len = 0 ∧ Deed.op = .call then 1 else 0) ≤ n + (puts A).length := by rw [if_neg (by simp)]; omega
    cases F with
    | run z _ R w' =>
      have ro : ∀ j, j < l2.length → T.v.wr (W (base + j)) = false := fun j h => code_ro X.b.len (fun _ => rfl) (.inr (.inr R)) h
      rcases way_op tk C ro w' g0 with h | ⟨_, st, ip, e2, C', w2⟩
      · exact absurd (X.calls_b C h) nc
      · exact ⟨{ T with v := { T.v with st := st, ip := ip } }, A, _, _, .run z u' R w2, C', by rw [e2, t]; exact pair_second ne, rfl, by rw [w], by rw [w]; exact same, List.prefix_rfl, h1 q hq, le, id, fun _ => rfl, Nat.le_succ _, fun _ => rfl, hl h2, rfl⟩
    | late z _ nt H lt p =>
      obtain ⟨_, C', wo, p', H'⟩ := X.stale_op C H p nc g
      refine ⟨⟨v', T.at_, T.len, T.only⟩, A, [word v'.st.mem], _, .late z u' ((h2 k (by rw [tk]; nofun)).1 nt) H' (by rw [wo]; exact lt) p', C', e, by rw [wo], by rw [w], by rw [w]; exact same, List.prefix_rfl, h1 q hq, le, id, fun _ => rfl, Nat.le_succ _, fun _ => rfl, hl h2, rfl⟩
    | soon z _ H lt p =>
      obtain ⟨_, C', wo, ⟨ip, H'⟩ | ⟨ev, ⟨_, w'⟩, _⟩⟩ := X.fresh_op C H p g
      · exact ⟨⟨v', T.at_, T.len, T.only⟩, A, [word v'.st.mem], _, .soon z u' H' (by rw [wo]; exact lt) (.inr ip), C', e, by rw [wo], by rw [w], by rw [w]; exact same, List.prefix_rfl, h1 q hq, le, id, fun _ => rfl, Nat.le_succ _, fun _ => rfl, hl h2, rfl⟩
      · -- the character that has come
        refine ⟨⟨v', T.at_, T.len, T.only⟩, A ++ [.got (word T.v.st.mem)], [], 1, .run z u' ?_ (w' lt), C', e, ?_, by rw [w], ?_, ?_, h1 q hq, ?_, id, fun _ => rfl, ?_, fun _ => ?_, hl h2, rfl⟩
        · subst ev; exact H.rts
        · rw [gots_app, List.append_nil]; rfl
        · rw [w, puts_app, List.drop_left]; exact (List.append_nil _).symm
        · rw [puts_app]; exact List.prefix_append _ _
        · rw [puts_app, show puts [Ask.got (word T.v.st.mem)] = [] from rfl, List.append_nil]; exact le
        · rw [puts_app, show puts [Ask.got (word T.v.st.mem)] = [] from rfl, List.append_nil]; exact Nat.le_succ _
        · rw [puts_app, show puts [Ask.got (word T.v.st.mem)] = [] from rfl, List.append_nil]
    | waits o a' wo H p no =>
      rcases p with p | p
      · obtain ⟨_, C', wo', p', H'⟩ := X.stale_op C H p nc g
        exact ⟨⟨v', T.at_, T.len, T.only⟩, A, [], _, .waits o a' (wo'.trans wo) H' (.inl p') fun n => absurd u' n, C', e, rfl, by rw [w], by rw [w]; exact same, List.prefix_rfl, h1 q hq, le, id, fun _ => rfl, Nat.le_succ _, fun _ => rfl, hl h2, rfl⟩
      · obtain ⟨_, C', wo', ⟨ip, H'⟩ | ⟨_, ⟨p', _⟩, H'⟩⟩ := X.fresh_op C H p g
        · exact ⟨⟨v', T.at_, T.len, T.only⟩, A, [], _, .waits o a' (wo'.trans wo) H' (.inr (.inr ip)) fun n => absurd u' n, C', e, rfl, by rw [w], by rw [w]; exact same, List.prefix_rfl, h1 q hq, le, id, fun _ => rfl, Nat.le_succ _, fun _ => rfl, hl h2, rfl⟩
        · exact ⟨⟨v', T.at_, T.len, T.only⟩, A, [], _, .waits o a' (wo'.trans wo) H' (.inl (p' wo)) fun n => absurd u' n, C', e, rfl, by rw [w], by rw [w]; exact same, List.prefix_rfl, h1 q hq, le, id, fun _ => rfl, Nat.le_succ _, fun _ => rfl, hl h2, rfl⟩
  | @call T' e u t' cs g w Mk =>
    cases tk.symm.trans t'
    have uq := (Mk.others q (Ne.symm ne) hq).1
    have hs := Mk.held_self
    -- it asks to sleep
    have naps : ∀ {x n}, Stale T.v → Hears rd2 B2 s0 T A → (∀ r : Word, Back l2 rd2 B2 s0 k ⟨T.v.back r, T.at_, T.len, T.only⟩ b A x n) → ∃ T', Back l2 rd2 B2 s0 k T' b A x n ∧ Code T'.v base l2 ∧ b.net = pair q v k T' ∧ b.wire = a.wire ∧ T'.len = T.len ∧ T'.only = T.only := fun p H k' => by
      obtain ⟨ip, g0⟩ := X.stale_call C p cs
      obtain ⟨rfl, r, _, e⟩ := g.call10 tk cs g0
      exact ⟨_, k' r, C, by rw [e, t]; exact pair_second ne, by rw [w]; exact List.append_nil _, rfl, rfl⟩
    have hb : Stale T.v → Hears rd2 B2 s0 T A → ∀ (r : Word) {p n w_}, Hears rd2 B2 s0 ⟨T.v.back r, p, n, w_⟩ A := fun p H r p n w_ => by
      obtain ⟨z, b, m, N⟩ := H.z
      exact ⟨rts_back H.rts, ⟨z, b, m, N.set 0 r (by decide)⟩, H.g5⟩
    cases F with
    | run z _ R w' =>
      have ri := p2_rich X.hb R
      rcases On.at_call C cs w' with ⟨y, b1, m, N, ip, g0, g5, g4, wo⟩ | ⟨y, b1, m, N, ip, g0, g5⟩
      · -- it opens its window
        dsimp only at N ip g0 g5 g4 wo
        have a5 : arg T.v 5 = M := arg_W g5 (by decide)
        have a4 : arg T.v 4 = 1 := by unfold arg; rw [g4]; rfl
        obtain ⟨rfl, e⟩ := g.call2 tk cs g0 (by rw [a5]; decide) (by rw [a5]; decide) (by rw [a4]; decide)
        rw [t, pair_second ne, a5, a4] at e
        have up := (Mk.self (by rw [g0]; decide) (by rw [g0]; decide)).1
        refine ⟨⟨T.v.back 0, M, 1, T.only⟩, A, [], 0, .waits rfl rfl wo ⟨rts_back R, ⟨y, b1, m, Solo.Hosted.Near.set N 0 (0 : Word) (by decide)⟩, g5⟩ (.inr (.inr (ip2 ip))) fun n => absurd up n, C, e, rfl, by rw [w, wr.1]; exact List.append_nil _, ?_, List.prefix_rfl, uq, ?_, fun _ => rfl, fun h => absurd rfl h, Nat.le_succ _, fun _ => rfl, hs (by rw [g0]; decide), rfl⟩
        · rw [w, wr.2]; exact (List.append_nil _).trans same
        · rw [if_pos ⟨z, rfl⟩]; omega
      · -- it writes a character
        dsimp only at N ip g0 g5
        obtain ⟨rfl, e⟩ := g.call7 tk cs g0
        rw [t, pair_second ne] at e
        have up := (Mk.self (by rw [g0]; decide) (by rw [g0]; decide)).1
        have pt : puts (A ++ [.put ((y.g 5).toNat % 2 ^ 32)]) = puts A ++ [(y.g 5).toNat % 2 ^ 32 % 256] := puts_app _ _
        refine ⟨⟨T.v.back 0, T.at_, T.len, T.only⟩, A ++ [.put ((y.g 5).toNat % 2 ^ 32)], [], 1, .run z up (rts_back R) (X.b4 R b1 m N ip), C, e, ?_, by rw [w, wr.1]; exact List.append_nil _, ?_, ?_, uq, ?_, id, fun h => absurd rfl h, ?_, fun h => ?_, hs (by rw [g0]; decide), rfl⟩
        · rw [gots_app]; exact congrArg (· ++ []) (List.append_nil _)
        · rw [w, wr.2, pt, List.drop_left]
          refine congrArg (written a.wire ++ ·) ?_
          show [(T.v.st.g 5).toNat % 256 % 256] = [(y.g 5).toNat % 2 ^ 32 % 256]
          rw [g5]; congr 1; omega
        · rw [pt]; exact List.prefix_append _ _
        · rw [if_pos ⟨z, rfl⟩, pt, List.length_append]; exact Nat.le_of_eq (by simp; omega)
        · rw [pt, List.length_append]; exact Nat.le_refl _
        · exact (h.elim (fun h => h rfl) fun h => by omega).elim
    | late z _ nt H lt p =>
      obtain ⟨T', F', C', e, w', z', al⟩ := naps (x := [word T.v.st.mem]) (n := 1) p H fun r => .soon (T := ⟨T.v.back r, T.at_, T.len, T.only⟩) z (Mk.nap (X.stale_call C p cs).2 nt) (hb p H r) lt (.inl (ip2 (X.stale_call C p cs).1))
      refine ⟨T', A, _, 1, F', C', e, rfl, by rw [w'], by rw [w']; exact same, List.prefix_rfl, uq, by rw [if_pos ⟨z, rfl⟩]; omega, fun h => by omega, fun h => absurd rfl h, Nat.le_succ _, fun _ => rfl, hs (by rw [(X.stale_call C p cs).2]; decide), al⟩
    | soon z _ H lt p => exact absurd cs (X.fresh_no_call C p)
    | waits o a' wo H p no =>
      have p := p.resolve_right fun p => X.fresh_no_call C p cs
      obtain ⟨T', F', C', e, w', z', al⟩ := naps p H fun r => .waits (T := ⟨T.v.back r, T.at_, T.len, T.only⟩) o a' wo (hb p H r) (.inr (.inl (ip2 (X.stale_call C p cs).1))) fun _ => ip2 (X.stale_call C p cs).1
      exact ⟨T', A, _, 0, F', C', e, rfl, by rw [w'], by rw [w']; exact same, List.prefix_rfl, uq, by rw [if_neg (fun h => by have := h.1; omega)]; omega, fun h => by omega, fun h => absurd rfl h, Nat.le_succ _, fun _ => rfl, hs (by rw [(X.stale_call C p cs).2]; decide), al⟩

/-! ## Part 2. Both processes, from the beginning on -/
omit X in
theorem Back.len {n : Nat} (F : Back l2 rd2 B2 s0 k T a A x n) : T.len = 0 ∧ 1 ≤ n ∨ T.len = 1 ∧ n = 0 ∧ x = [] ∧ ∃ z, B2 A (z, W getA) := by
  cases F with
  | run z => exact .inl ⟨z, Nat.le_refl _⟩
  | late z => exact .inl ⟨z, by decide⟩
  | soon z => exact .inl ⟨z, Nat.le_refl _⟩
  | waits o _ _ H => obtain ⟨z, b, _⟩ := H.z; exact .inr ⟨o, rfl, rfl, z, b⟩
omit X in
theorem Back.has {n : Nat} (F : Back l2 rd2 B2 s0 k T a A x n) : ∃ z, B2 A z := by
  cases F with
  | run _ _ _ w => exact has_b w
  | late _ _ _ H => obtain ⟨z, b, _⟩ := H.z; exact ⟨_, b⟩
  | soon _ _ H => obtain ⟨z, b, _⟩ := H.z; exact ⟨_, b⟩
  | waits _ _ _ H => obtain ⟨z, b, _⟩ := H.z; exact ⟨_, b⟩
omit X in
theorem Back.still {n : Nat} (F : Back l2 rd2 B2 s0 k T a A x n) (u : a.up k → b.up k) (nt : a.note k → b.note k) : Back l2 rd2 B2 s0 k T b A x n := by
  cases F with
  | run z u0 R w => exact .run z (u u0) R w
  | late z u0 n0 H l s => exact .late z (u u0) (nt n0) H l s
  | soon z u0 H l s => exact .soon z (u u0) H l s
  | waits o a' wo H s no => exact .waits o a' wo H s fun h => no (mt u h)
omit X in
theorem Front.still (F : Front l1 rd1 B1 s0 q k v A a) (u : a.up q → b.up q) : Front l1 rd1 B1 s0 q k v A b := ⟨F.code, F.rts, F.on, fun h => F.asks (mt u h)⟩
/-- the second program gets to its next call by itself, also while it waits -/
theorem Pipe.hears_toward (C : Code T.v base l2) (H : Hears rd2 B2 s0 T A) (w : word T.v.st.mem = 256 ∨ word T.v.st.mem < 256) (p : Stale T.v ∨ Fresh T.v) : Toward T := by
  have at80 : ∀ {v : View} {p n w_ : Nat}, Code v base l2 → v.ip = W (base + 3680) → Toward ⟨v, p, n, w_⟩ := fun C ip => .call (X.b.calls C ip (by decide +kernel) (by decide +kernel))
  have nc : ∀ {v : View} {i m : Nat} {o : Op}, Code v base l2 → v.ip = W (base + i) → codeL l2 (W (base + i)) = some (o, W (base + m)) → ¬ v.calls ∧ v.next = some (o, W (base + m)) := fun C ip c => by
    have nx := codeL_next C (by rw [ip]; exact c)
    exact ⟨(fun h => by rw [View.calls_next h] at nx; cases nx), nx⟩
  have at75 : ∀ {v : View} {p n w_ : Nat}, Code v base l2 → v.ip = W (base + 3675) → Toward ⟨v, p, n, w_⟩ := fun C ip => by
    obtain ⟨a, nx⟩ := nc C ip (cb X.b 25 rfl)
    refine .op a fun v' g => ?_
    obtain ⟨_, any, st, ip', x', rfl⟩ := g.known nx; cases x'
    exact at80 C rfl
  have at72 : ∀ {v : View} {p n w_ : Nat}, Code v base l2 → v.ip = W (base + 3672) → Machine.Cond.a.holds v.st.fl = true → Toward ⟨v, p, n, w_⟩ := fun C ip f => by
    obtain ⟨a, nx⟩ := nc C ip (cb X.b 23 rfl)
    refine .op a fun v' g => ?_
    obtain ⟨_, any, st, ip', x', rfl⟩ := g.known nx; cases x'
    exact at75 C (if_pos f)
  have at66 : ∀ {v : View} {p n w_ : Nat}, Code v base l2 → v.ip = W (base + 3666) → v.st.g 0 = 256 → Toward ⟨v, p, n, w_⟩ := fun {v p n w_} C ip g0 => by
    obtain ⟨a, nx⟩ := nc C ip (cb X.b 22 rfl)
    refine .op a fun v' g => ?_
    obtain ⟨_, any, st, ip', x', rfl⟩ := g.known nx; cases x'
    exact at72 C rfl (by have := (Solo.Parrot.flag (v.st.g 0)).2 (by rw [g0]; decide); simpa [St.get] using this)
  have late : ∀ {v : View} {p n w_ : Nat}, Code v base l2 → Stale v → Toward ⟨v, p, n, w_⟩ := fun C p => by
    rcases p with ⟨ip, g⟩ | ⟨ip, f⟩ | ip | ⟨ip, _⟩
    · exact at66 C ip g
    · exact at72 C ip f
    · exact at75 C ip
    · exact at80 C ip
  have at63 : ∀ {v : View} {p n w_ : Nat}, Code v base l2 → Hears rd2 B2 s0 ⟨v, p, n, w_⟩ A → (word v.st.mem = 256 ∨ word v.st.mem < 256) → v.ip = W (base + 3663) → Toward ⟨v, p, n, w_⟩ := fun {v p n w_} C H lt ip => by
    refine .op (nc C ip (cb X.b 21 rfl)).1 fun v' g => ?_
    obtain ⟨_, C', _, ⟨ip', _⟩ | ⟨rfl, ⟨w1, w2⟩, H'⟩⟩ := X.fresh_op (T := ⟨v, p, n, w_⟩) C H (.inr ip) g
    · obtain ⟨_, any, st, ip2, x', rfl⟩ := g.known (nc C ip (cb X.b 21 rfl)).2
      cases (X.looks H.rts H.g5 any).symm.trans x'
      have hb : base = 4194304 := rfl
      have := congrArg BitVec.toNat (show W (base + 3666) = W (base + 3663) from ip')
      rw [OneCpu.W_nat (by omega), OneCpu.W_nat (by omega)] at this; omega
    · rcases lt with lt | lt
      · exact late C' (w1 lt)
      · exact On.toward (w2 lt) rfl rfl rfl C' (fun j h => code_ro X.b.len (fun _ => rfl) (.inr (.inr H.rts)) h) fun C h => X.calls_b C h
  rcases p with p | ip | ip
  · exact late C p
  · obtain ⟨a, nx⟩ := nc C ip (cb X.b 26 rfl)
    refine .op a fun v' g => ?_
    obtain ⟨_, any, st, ip', x', rfl⟩ := g.known nx; cases x'
    exact at63 C (Hears.back H (fun _ N => N) (by exact H.g5)) w rfl
  · exact at63 C H w ip
/-- ... and in particular if its window is closed -/
theorem Back.toward {n : Nat} (F : Back l2 rd2 B2 s0 k T a A x n) (C : Code T.v base l2) : Toward T := by
  cases F with
  | run _ _ R w => exact On.toward w rfl rfl rfl C (fun j h => code_ro X.b.len (fun _ => rfl) (.inr (.inr R)) h) fun C h => X.calls_b C h
  | late _ _ _ H lt p => exact X.hears_toward C H (.inr lt) (.inl p)
  | soon _ _ H lt p => exact X.hears_toward C H (.inr lt) (.inr p)
  | waits _ _ wo H p _ => exact X.hears_toward C H (.inl wo) p
omit X in
theorem wire_same {e : List Io} (h : b.wire = a.wire ++ e.filterMap onWire) (z : e = []) : b.wire = a.wire := by subst z; exact h.trans (List.append_nil _)
/-- **The first program, before it has started the second one**: it asks for its page for messages, or starts the other one.  The number: how many calls are missing until both run and the window of the second one is open -/
inductive One (l1 l2 : List Nat) (s0 : View) (q : Nat) (R0 W0 : List Nat) (v : View) (a : Moment) : Nat → Prop
  | mail : a.net = alone q v → a.up q → Code v base l1 → Rts v s0 → On l1 (AskP 3584 M (Img l2)) v → a.held q ≤ 65 → read a.wire = R0 → written a.wire = W0 → One l1 l2 s0 q R0 W0 v a 6
  | child : a.net = alone q v → a.up q → Code v base l1 → Rts v (P1 s0) → On l1 (AskC (Img l2)) v → a.held q ≤ 66 → read a.wire = R0 → written a.wire = W0 → One l1 l2 s0 q R0 W0 v a 5
/-- **The first program, once it has started the second one**: it asks for its page of data and stack (one call is missing), or it runs -/
inductive Pre1 (l1 : List Nat) (rd1 : Word → Bool) (B1 : List Ask → St × Word → Prop) (s0 : View) (q k : Nat) (v : View) (a : Moment) : List Ask → Nat → Prop
  | data : Code v base l1 → Rts v (P1 s0) → On l1 (AskP 3637 dat (kid · = k)) v → a.up q → a.held q ≤ 66 → Pre1 l1 rd1 B1 s0 q k v a [] 1
  | run {A : List Ask} : Front l1 rd1 B1 s0 q k v A a → Pre1 l1 rd1 B1 s0 q k v a A 0
/-- **The second program**: it asks for its page for messages, for that of data and stack, or it runs.  The number: how many calls are missing until its window is open, if it has nothing to write -/
inductive Pre2 (l2 : List Nat) (rd2 : Word → Bool) (B2 : List Ask → St × Word → Prop) (s0 : View) (k : Nat) (T : Task) (a : Moment) : List Ask → List Nat → Nat → Prop
  | mail : T.len = 0 → a.up k → Rts T.v (nb s0) → On l2 (AskP 3584 M fun _ => True) T.v → a.held k ≤ 5 → Pre2 l2 rd2 B2 s0 k T a [] [] 3
  | data : T.len = 0 → a.up k → Rts T.v (P1 (nb s0)) → On l2 (AskP 3606 dat fun _ => True) T.v → a.held k ≤ 6 → Pre2 l2 rd2 B2 s0 k T a [] [] 2
  | run {A : List Ask} {x : List Nat} {n : Nat} : Back l2 rd2 B2 s0 k T a A x n → a.held k ≤ 12 → Pre2 l2 rd2 B2 s0 k T a A x n
/-- **Both processes**, after the calls `A1` and `A2` of the compiled code, and what has gone over the wire: `R0` and `W0` had been read and written before the first one began, and `r` is a part of what it has read since; `m`, `n`: the numbers of `Pre1` and `Pre2` -/
structure Two (l1 l2 : List Nat) (rd1 rd2 : Word → Bool) (B1 B2 : List Ask → St × Word → Prop) (s0 : View) (q k : Nat) (r R0 W0 : List Nat) (v : View) (T : Task) (A1 A2 : List Ask) (x : List Nat) (m n : Nat) (a : Moment) : Prop where
  net : a.net = pair q v k T
  pre1 : Pre1 l1 rd1 B1 s0 q k v a A1 m
  code : Code T.v base l2
  pre2 : Pre2 l2 rd2 B2 s0 k T a A2 x n
  pass : puts A1 = gots A2 ++ x
  reads : read a.wire = R0 ++ gots A1
  writes : written a.wire = W0 ++ puts A2
  has : r <+: gots A1
  all : T.only = 16
/-- the image: the pages with the two programs can be read, and there is nothing where the programs ask for pages -/
structure Room (s0 : View) : Prop where
  code : s0.rd (W base) = true
  second : s0.rd (W 4198400) = true
  mail : s0.rd (W M) = false
  data : s0.rd (W dat) = false
variable {r R0 W0 : List Nat} {m n : Nat}
omit X in
theorem Pre2.len (F : Pre2 l2 rd2 B2 s0 k T a A x n) : T.len = 0 ∧ 1 ≤ n ∨ T.len = 1 ∧ n = 0 ∧ x = [] ∧ ∃ z, B2 A (z, W getA) := by
  cases F with
  | mail z => exact .inl ⟨z, by decide⟩
  | data z => exact .inl ⟨z, by decide⟩
  | run F => exact F.len
omit X in
theorem Pre2.up (F : Pre2 l2 rd2 B2 s0 k T a A x n) (z : T.len = 0) : a.up k := by
  cases F with
  | mail _ u => exact u
  | data _ u => exact u
  | run F =>
    cases F with
    | run _ u => exact u
    | late _ u => exact u
    | soon _ u => exact u
    | waits o => omega
omit X in
theorem Pre2.few (F : Pre2 l2 rd2 B2 s0 k T a A x n) : a.held k ≤ 12 := by
  cases F with
  | mail _ _ _ _ h => omega
  | data _ _ _ _ h => omega
  | run _ h => exact h
omit X in
theorem Pre1.still (F : Pre1 l1 rd1 B1 s0 q k v a A m) (u : a.up q → b.up q) (h : b.held q = a.held q) : Pre1 l1 rd1 B1 s0 q k v b A m := by
  cases F with
  | data C R w u0 l => exact .data C R w (u u0) (by omega)
  | run F => exact .run (F.still u)
omit X in
theorem Pre2.still (F : Pre2 l2 rd2 B2 s0 k T a A x n) (u : a.up k → b.up k) (nt : a.note k → b.note k) (h : b.held k = a.held k) : Pre2 l2 rd2 B2 s0 k T b A x n := by
  cases F with
  | mail z u0 R w l => exact .mail z (u u0) R w (by omega)
  | data z u0 R w l => exact .data z (u u0) R w (by omega)
  | run F l => exact .run (F.still u nt) (by omega)
theorem Pipe.p1_calls {P : Nat} {F : (Word → BitVec 8) → Prop} {i : Nat} (C : Code v base l1) (h : AskP i P F (v.st, v.ip)) (e0 : sk headA tailA (i + 15) = some 0xcd) (e1 : sk headA tailA (i + 16) = some 0x80) : v.calls := X.a.calls C h.1 e0 e1
omit X in
/-- where the two pages and the code are, as numbers -/
theorem wheres : (W M).toNat = 4325376 ∧ (W dat).toNat = 4259840 ∧ (W base).toNat = 4194304 ∧ (W 4198400).toNat = 4198400 := by decide
omit X in
theorem p1_rd {s : View} {y : Word} : (P1 s).rd y = if y.toNat / 4096 = 1056 then true else s.rd y := rfl
omit X in
/-- a page that is asked for isn't refused -/
theorem granted {r : Word} {N : Net} {v : View} {p n w_ : Nat} (g : ∃ T', b.net q = some T' ∧ T'.v.st.g 0 = 0) (r0 : r ≠ 0) (e : b.net = N.put q (some ⟨v.back r, p, n, w_⟩)) : False := by
  obtain ⟨T', t, h⟩ := g
  rw [e, put_same] at t
  cases t
  exact r0 ((back0 r).symm.trans h)
/-- **What a step does before there are two processes** -/
theorem One.step (S : Starts l1 l2 s0) (Ro : Room s0) {y : Nat} (h : One l1 l2 s0 q R0 W0 v a m) (c : Change y a b d) : (d ≠ .call → ∃ v', One l1 l2 s0 q R0 W0 v' b m) ∧
    (d = .call → y = q ∧ ((m = 6 ∧ ∃ v', One l1 l2 s0 q R0 W0 v' b 5) ∨ m = 5 ∧ ∃ k v' T, k ≠ q ∧ k < 16 ∧ Two l1 l2 rd1 rd2 B1 B2 s0 q k [] R0 W0 v' T [] [] [] 1 3 b)) := by
  have hM : M = 4325376 := rfl
  have hb : base = 4194304 := rfl
  obtain ⟨wM, wd, wb, w2⟩ := wheres
  have t : a.net = alone q v := by cases h <;> assumption
  have tq : a.net q = some ⟨v, 0, 0, 16⟩ := by rw [t]; exact if_pos rfl
  have only : ∀ {T0}, a.net y = some T0 → y = q := fun {T0} t' => Classical.byContradiction fun n => by rw [t] at t'; unfold alone at t'; rw [if_neg n] at t'; cases t'
  cases c with
  | device _ e h1 h2 wi =>
    refine ⟨fun _ => ⟨v, ?_⟩, nofun⟩
    have hq : a.net q ≠ none := by rw [tq]; nofun
    cases h with
    | mail t u C R w l r1 w1 => exact .mail (e.trans t) (h1 q hq u) C R w (by rw [(h2 q hq).2]; exact l) (by rw [wi]; exact r1) (by rw [wi]; exact w1)
    | child t u C R w l r1 w1 => exact .child (e.trans t) (h1 q hq u) C R w (by rw [(h2 q hq).2]; exact l) (by rw [wi]; exact r1) (by rw [wi]; exact w1)
  | @op T' u0 t' nc g h1 h2 wi =>
    obtain rfl := only t'
    cases tq.symm.trans t'
    refine ⟨fun _ => ?_, nofun⟩
    have hq : a.net y ≠ none := by rw [tq]; nofun
    have go : ∀ {st ip}, b.net = a.net.put y (some { (⟨v, 0, 0, 16⟩ : Task) with v := { v with st := st, ip := ip } }) → b.net = alone y { v with st := st, ip := ip } := fun e => by rw [e, t]; exact alone_put
    cases h with
    | mail t u C R w l r1 w1 =>
      rcases way_op tq C (fun j h => code_ro X.a.len S.ro (.inl R) h) w g with h | ⟨_, st, ip, e, C', w'⟩
      · exact absurd (X.a.calls C h.1 (by decide +kernel) (by decide +kernel)) nc
      · exact ⟨_, .mail (go e) (h1 y hq u) C' R w' (by rw [(h2 y hq).2]; exact l) (by rw [wi]; exact r1) (by rw [wi]; exact w1)⟩
    | child t u C R w l r1 w1 =>
      rcases way_op tq C (fun j h => code_ro X.a.len S.ro (.inr (.inl R)) h) w g with h | ⟨_, st, ip, e, C', w'⟩
      · exact absurd (X.a.calls C h.1 (by decide +kernel) (by decide +kernel)) nc
      · exact ⟨_, .child (go e) (h1 y hq u) C' R w' (by rw [(h2 y hq).2]; exact l) (by rw [wi]; exact r1) (by rw [wi]; exact w1)⟩
  | @call T' e u0 t' cs g wi Mk =>
    obtain rfl := only t'
    cases tq.symm.trans t'
    refine ⟨fun n => absurd rfl n, fun _ => ⟨rfl, ?_⟩⟩
    cases h with
    | mail t u C R w l r1 w1 =>
      have h := On.at_call C cs w
      have g0 : v.st.g 0 = 1 := h.2.1
      have a5 : arg v 5 = M := arg_W h.2.2.1 (by decide)
      have up := (Mk.self (by rw [show (Task.mk v 0 0 16).v.st.g 0 = _ from g0]; decide) (by rw [show (Task.mk v 0 0 16).v.st.g 0 = _ from g0]; decide)).1
      obtain ⟨gr, hl⟩ := Mk.page g0 (by show arg v 5 < _; rw [a5]; decide) (by show v.rd (v.st.g 5) = false; rw [show v.st.g 5 = W M from h.2.2.1, show v.rd = _ from R.1]; exact Ro.mail)
        ⟨W base, by rw [wb]; decide, by show _ = arg v 5 / _; rw [a5, wb]; decide, by show v.rd _ = true; rw [show v.rd = _ from R.1]; exact Ro.code⟩ (.inr ⟨by omega, fun x nx hx => absurd (show a.net x = none by rw [t]; exact if_neg nx) hx⟩)
      obtain ⟨e0, ⟨_, e⟩ | ⟨r, r0, e⟩⟩ := g.call1 tq cs g0
      · rw [t, alone_put, page_is h (by decide)] at e
        exact .inl ⟨rfl, _, .child e up (code_page (v := v.back 0) X.a.len C (by decide)) (rts_page (rts_back R)) (X.a1 h) (by omega) (by rw [wire_same wi e0]; exact r1) (by rw [wire_same wi e0]; exact w1)⟩
      · exact (granted gr r0 e).elim
    | child t u C R w l r1 w1 =>
      have h := On.at_call C cs w
      have g0 : v.st.g 0 = 0 := h.2.1
      have a5 : arg v 5 = base := arg_W h.2.2.1 (by decide)
      have a4 : arg v 4 = 4198400 := arg_W h.2.2.2.1 (by decide)
      have up := (Mk.self (by rw [show (Task.mk v 0 0 16).v.st.g 0 = _ from g0]; decide) (by rw [show (Task.mk v 0 0 16).v.st.g 0 = _ from g0]; decide)).1
      have free : ∃ x, x < 16 ∧ a.net x = none := by
        by_cases c : y = 0
        · exact ⟨1, by decide, by rw [t]; exact if_neg (by omega)⟩
        · exact ⟨0, by decide, by rw [t]; exact if_neg (by omega)⟩
      obtain ⟨T', tb, lt⟩ := Mk.start g0 (by show arg v 5 < _; rw [a5]; decide) (by show arg v 4 < _; rw [a4]; decide) (by show v.rd (v.st.g 4) = true; rw [show v.st.g 4 = W 4198400 from h.2.2.2.1, show v.rd = _ from R.1, p1_rd, w2, if_neg (by decide)]; exact Ro.second) free
      have hs := Mk.held_self (.inl g0)
      obtain ⟨e0, ⟨i, i16, no, _, e⟩ | ⟨r, r1', r2, e⟩⟩ := g.call0 tq cs g0
      · have ne : i ≠ y := fun e => by rw [e, tq] at no; cases no
        rw [t, alone_put, alone_second ne, show arg (Task.mk v 0 0 16).v 5 = base from a5, show arg (Task.mk v 0 0 16).v 4 = 4198400 from a4] at e
        obtain ⟨b1, b2⟩ := X.b0 h
        have hi : b.net i ≠ none := by rw [e, show pair y _ i _ i = _ from pair_c ne]; nofun
        refine .inr ⟨rfl, i, _, _, ne, i16, e, .data C (rts_back R) (X.a2 R h i16) up (by omega), b1, .mail rfl (Mk.born i no hi) ⟨rfl, rfl, rfl⟩ b2 (Mk.held_born i no hi), rfl, ?_, ?_, List.nil_prefix, rfl⟩
        · rw [wire_same wi e0, r1]; exact (List.append_nil _).symm
        · rw [wire_same wi e0, w1]; exact (List.append_nil _).symm
      · rw [e, put_same] at tb
        cases tb
        have : (r.toNat) < 16 := by rw [← show (v.back r).st.g 0 = r from back0 r]; exact lt
        omega
omit X in
/-- who makes a step when there are two processes -/
theorem Two.who (f : Two l1 l2 rd1 rd2 B1 B2 s0 q k r R0 W0 v T A1 A2 x m n a) {y : Nat} (c : Change y a b d) : y = q ∨ y = k ∨ d = .device := by
  have no : ∀ {T0}, a.net y = some T0 → y = q ∨ y = k := fun {T0} h => by
    rw [f.net] at h; unfold pair at h
    by_cases e : y = q
    · exact .inl e
    by_cases e' : y = k
    · exact .inr e'
    rw [if_neg e, if_neg e'] at h; cases h
  cases c with
  | op _ t => exact (no t).imp id .inl
  | device => exact .inr (.inr rfl)
  | call _ t => exact (no t).imp id .inl
omit X in
/-- an interrupt by a device, whoever ran -/
theorem Two.still (ne : k ≠ q) (f : Two l1 l2 rd1 rd2 B1 B2 s0 q k r R0 W0 v T A1 A2 x m n a) {y : Nat} (c : Change y a b .device) : Two l1 l2 rd1 rd2 B1 B2 s0 q k r R0 W0 v T A1 A2 x m n b := by
  cases c with
  | device _ e h1 h2 w =>
    have hq : a.net q ≠ none := by rw [f.net, show pair q v k T q = _ from pair_q]; nofun
    have hk : a.net k ≠ none := by rw [f.net, show pair q v k T k = _ from pair_c ne]; nofun
    exact ⟨e.trans f.net, f.pre1.still (h1 q hq) (h2 q hq).2, f.code, f.pre2.still (h1 k hk) (h2 k hk).1 (h2 k hk).2, f.pass, by rw [w]; exact f.reads, by rw [w]; exact f.writes, f.has, f.all⟩
/-- **What a step of the second program does, when there are two**.  If its window is closed, each of its calls brings it nearer to the end of what it has to do -/
theorem Two.second (Ro : Room s0) (ne : k ≠ q) (f : Two l1 l2 rd1 rd2 B1 B2 s0 q k r R0 W0 v T A1 A2 x m n a) (c : Change k a b d) : ∃ T' A2' x' n', Two l1 l2 rd1 rd2 B1 B2 s0 q k r R0 W0 v T' A1 A2' x' m n' b ∧ (puts A2).length ≤ (puts A2').length ∧
    n' + (puts A2).length + (if T.len = 0 ∧ d = .call then 1 else 0) ≤ n + (puts A2').length ∧ (T.len = 1 → T'.len = 1) ∧ (d ≠ .call → T'.len = T.len) ∧ (puts A2').length ≤ (puts A2).length + 1 ∧ (d ≠ .call ∨ T.len = 1 → (puts A2').length = (puts A2).length) := by
  have t := f.net
  have tk : a.net k = some T := by rw [t]; exact pair_c ne
  have hq : a.net q ≠ none := by rw [t, show pair q v k T q = _ from pair_q]; nofun
  have hk : a.net k ≠ none := by rw [tk]; nofun
  have f1 : Pre1 l1 rd1 B1 s0 q k v b A1 m := by
    cases c with
    | op _ _ _ _ h1 h2 => exact f.pre1.still (h1 q hq) (h2 q hq).2
    | device _ _ h1 h2 => exact f.pre1.still (h1 q hq) (h2 q hq).2
    | call _ _ _ _ _ Mk => exact f.pre1.still (Mk.others q (Ne.symm ne) hq).1 (Mk.held_others q (Ne.symm ne) hq)
  have C2 := f.code
  have rr := f.pass; have r1 := f.reads; have w1 := f.writes; have hs := f.has; have al := f.all
  obtain ⟨wM, wd, wb, w2⟩ := wheres
  have near : ∀ {P : Nat}, P / 2097152 = 2 → ∃ x : Word, x.toNat < 2 ^ 47 ∧ x.toNat / 2097152 = P / 2097152 ∧ (nb s0).rd x = true := fun {P} h => ⟨W base, by rw [wb]; decide, by rw [wb, h], decide_eq_true (by rw [wb]; decide)⟩
  have p2 := f.pre2
  cases p2 with
  | run F l =>
    obtain ⟨T', A', x', n', F', C', e, g, r1', w1', p, u, m', l1', l2', l3, l4, hl, al'⟩ := Back.step X F C2 ne t c
    refine ⟨T', A', x', n', ⟨e, f1, C', .run F' (by omega), rr.trans g.symm, r1'.trans r1, ?_, hs, al'.trans al⟩, p.length_le, m', l1', l2', l3, l4⟩
    rw [w1', w1, List.append_assoc]
    obtain ⟨y, e⟩ := p
    rw [← e, List.drop_left]
  | mail z u R w l =>
    have ro : ∀ j, j < l2.length → T.v.wr (W (base + j)) = false := fun j h => code_ro X.b.len (fun _ => rfl) (.inl R) h
    cases c with
    | device _ e h1 h2 wi => exact ⟨T, [], [], 3, ⟨e.trans t, f1, C2, .mail z (h1 k hk u) R w (by rw [(h2 k hk).2]; exact l), rr, by rw [wi]; exact r1, by rw [wi]; exact w1, hs, al⟩, Nat.le_refl _, by rw [if_neg (by simp)]; exact Nat.le_refl _, id, fun _ => rfl, Nat.le_succ _, fun _ => rfl⟩
    | @op T' _ t' nc g h1 h2 wi =>
      cases tk.symm.trans t'
      rcases way_op tk C2 ro w g with h | ⟨_, st, ip, e, C', w'⟩
      · exact absurd (X.b.calls C2 h.1 (by decide +kernel) (by decide +kernel)) nc
      · exact ⟨{ T with v := { T.v with st := st, ip := ip } }, [], [], 3, ⟨by rw [e, t]; exact pair_second ne, f1, C', .mail z (h1 k hk u) R w' (by rw [(h2 k hk).2]; exact l), rr, by rw [wi]; exact r1, by rw [wi]; exact w1, hs, al⟩, Nat.le_refl _, by rw [if_neg (by simp)]; exact Nat.le_refl _, id, fun _ => rfl, Nat.le_succ _, fun _ => rfl⟩
    | @call T' e _ t' cs g wi Mk =>
      cases tk.symm.trans t'
      have h := On.at_call C2 cs w
      have g0 : T.v.st.g 0 = 1 := h.2.1
      have a5 : arg T.v 5 = M := arg_W h.2.2.1 (by decide)
      have up := (Mk.self (by rw [g0]; decide) (by rw [g0]; decide)).1
      obtain ⟨gr, hl⟩ := Mk.page g0 (by rw [a5]; decide) (by rw [show T.v.st.g 5 = W M from h.2.2.1, show T.v.rd = _ from R.1]; exact decide_eq_false (by rw [wM]; decide)) (by rw [a5, show T.v.rd = _ from R.1]; exact near (by decide)) (.inl (by omega))
      obtain ⟨e0, ⟨_, e⟩ | ⟨r', r0, e⟩⟩ := g.call1 tk cs g0
      · rw [t, pair_second ne, page_is h (by decide)] at e
        exact ⟨⟨(T.v.back 0).page (M / 4096) true, _, _, _⟩, [], [], 2, ⟨e, f1, code_page (v := T.v.back 0) X.b.len C2 (by decide), .data z up (rts_page (rts_back R)) (X.b1 h) (by omega), rr, by rw [wire_same wi e0]; exact r1, by rw [wire_same wi e0]; exact w1, hs, al⟩,
          Nat.le_refl _, by rw [if_pos ⟨z, rfl⟩]; exact Nat.le_refl _, id, fun _ => rfl, Nat.le_succ _, fun _ => rfl⟩
      · exact (granted gr r0 e).elim
  | data z u R w l =>
    have ro : ∀ j, j < l2.length → T.v.wr (W (base + j)) = false := fun j h => code_ro X.b.len (fun _ => rfl) (.inr (.inl R)) h
    cases c with
    | device _ e h1 h2 wi => exact ⟨T, [], [], 2, ⟨e.trans t, f1, C2, .data z (h1 k hk u) R w (by rw [(h2 k hk).2]; exact l), rr, by rw [wi]; exact r1, by rw [wi]; exact w1, hs, al⟩, Nat.le_refl _, by rw [if_neg (by simp)]; exact Nat.le_refl _, id, fun _ => rfl, Nat.le_succ _, fun _ => rfl⟩
    | @op T' _ t' nc g h1 h2 wi =>
      cases tk.symm.trans t'
      rcases way_op tk C2 ro w g with h | ⟨_, st, ip, e, C', w'⟩
      · exact absurd (X.b.calls C2 h.1 (by decide +kernel) (by decide +kernel)) nc
      · exact ⟨{ T with v := { T.v with st := st, ip := ip } }, [], [], 2, ⟨by rw [e, t]; exact pair_second ne, f1, C', .data z (h1 k hk u) R w' (by rw [(h2 k hk).2]; exact l), rr, by rw [wi]; exact r1, by rw [wi]; exact w1, hs, al⟩, Nat.le_refl _, by rw [if_neg (by simp)]; exact Nat.le_refl _, id, fun _ => rfl, Nat.le_succ _, fun _ => rfl⟩
    | @call T' e _ t' cs g wi Mk =>
      cases tk.symm.trans t'
      have h := On.at_call C2 cs w
      have g0 : T.v.st.g 0 = 1 := h.2.1
      have a5 : arg T.v 5 = dat := arg_W h.2.2.1 (by decide)
      have up := (Mk.self (by rw [g0]; decide) (by rw [g0]; decide)).1
      obtain ⟨y0, y1, y2, y3⟩ := near (P := dat) (by decide)
      obtain ⟨gr, hl⟩ := Mk.page g0 (by rw [a5]; decide) (by rw [show T.v.st.g 5 = W dat from h.2.2.1, show T.v.rd = _ from R.1, p1_rd, wd, if_neg (by decide)]; exact decide_eq_false (by rw [wd]; decide))
        ⟨y0, y1, by rw [a5]; exact y2, by rw [show T.v.rd = _ from R.1, p1_rd]; split; rfl; exact y3⟩ (.inl (by omega))
      obtain ⟨e0, ⟨_, e⟩ | ⟨r', r0, e⟩⟩ := g.call1 tk cs g0
      · rw [t, pair_second ne, page_is h (by decide)] at e
        exact ⟨⟨(T.v.back 0).page (dat / 4096) true, _, _, _⟩, [], [], 1, ⟨e, f1, code_page (v := T.v.back 0) X.b.len C2 (by decide), .run (.run z up (rts_page (rts_back R)) (X.b2 R h)) (by omega), rr, by rw [wire_same wi e0]; exact r1, by rw [wire_same wi e0]; exact w1, hs, al⟩,
          Nat.le_refl _, by rw [if_pos ⟨z, rfl⟩]; exact Nat.le_refl _, id, fun _ => rfl, Nat.le_succ _, fun _ => rfl⟩
      · exact (granted gr r0 e).elim
/-- **The window of the second one is open, and a character arrives** -/
theorem Back.gets {j : Nat} {rr : Word} (F : Back l2 rd2 B2 s0 k T a A x n) (le : 1 ≤ T.len) (C : Code T.v base l2) (small : word v.st.mem < 256) (uk : b.up k) (nk : a.up k → b.note k) (ans : rr = 0 ∧ j = 1 ∨ rr ≠ 0 ∧ j < 1 ∧ T.v.wr (W (T.at_ + 8 * j)) = false) :
    n = 0 ∧ x = [] ∧ rr = 0 ∧ T.at_ = M ∧ j = 1 ∧ Code (got T.v v M M 1) base l2 ∧ ∃ n', n' ≤ 2 ∧ Back l2 rd2 B2 s0 k ⟨got T.v v M M 1, q + 1, 0, T.only⟩ b A [word v.st.mem] n' := by
  cases F with
  | run z => omega
  | late z => omega
  | soon z => omega
  | waits o a' wo' H s no =>
    have hd : dat / 4096 = 1040 := rfl
    have hM : M = 4325376 := rfl
    have ww : T.v.wr (W (T.at_ + 8 * 0)) = true := by rw [a']; exact ((p2_rich X.hb H.rts).m (W M) (by decide)).2
    obtain ⟨rfl, rfl⟩ : rr = 0 ∧ j = 1 := by
      rcases ans with h | ⟨_, j1, h⟩
      · exact h
      · obtain rfl : j = 0 := by omega
        exact absurd (ww.symm.trans h) (by decide)
    have H' : Hears rd2 B2 s0 ⟨got T.v v M M 1, q + 1, 0, T.only⟩ A := ⟨H.rts, let ⟨y, a, b, N⟩ := H.z; ⟨y, a, b, N.other fun x e => if_neg (by omega)⟩, H.g5⟩
    have wg : word (got T.v v M M 1).st.mem = word v.st.mem := word_got
    refine ⟨rfl, rfl, rfl, a', rfl, code_got X.b.len C, ?_⟩
    rw [← wg]
    rcases s with s | s
    · have up : a.up k := Classical.byContradiction fun n => by
        have ip := no n
        have ne : ∀ {i j : Nat}, i < 4096 → j < 4096 → i ≠ j → W (base + i) ≠ W (base + j) := fun {i j} hi hj n e => n (by
          have hb : base = 4194304 := rfl
          have := congrArg BitVec.toNat e
          rw [OneCpu.W_nat (by omega), OneCpu.W_nat (by omega)] at this; omega)
        rcases s with ⟨h, _⟩ | ⟨h, _⟩ | h | ⟨h, _⟩ <;> exact ne (by decide) (by decide) (by decide) (h.symm.trans ip)
      exact ⟨2, Nat.le_refl _, .late rfl uk (nk up) H' (by rw [wg]; exact small) s⟩
    · exact ⟨1, by decide, .soon rfl uk H' (by rw [wg]; exact small) s⟩
/-- **What a step of the first program does, when there are two**: it gets on, and its question for a page isn't refused; or its call sends a character, and that is possible only while the window of the other one is open -/
theorem Two.first (S : Starts l1 l2 s0) (Ro : Room s0) (ne : k ≠ q) (lt : k < 16) (f : Two l1 l2 rd1 rd2 B1 B2 s0 q k r R0 W0 v T A1 A2 x m n a) (c : Change q a b d) :
    (∃ v' A1' m', Two l1 l2 rd1 rd2 B1 B2 s0 q k r R0 W0 v' T A1' A2 x m' n b ∧ puts A1' = puts A1 ∧ m' ≤ m ∧ (d ≠ .call → m' = m) ∧ (d = .call → m' = 0 ∧ (m = 0 → T.len = 0 ∨ ∃ z, B1 A1 (z, W getA)))) ∨
    d = .call ∧ ∃ v' T' A1' x' n', Two l1 l2 rd1 rd2 B1 B2 s0 q k r R0 W0 v' T' A1' A2 x' 0 n' b ∧ (puts A1').length = (puts A1).length + 1 ∧ n' ≤ 2 ∧ m = 0 ∧ n = 0 := by
  have t := f.net
  have tq : a.net q = some ⟨v, 0, 0, 16⟩ := by rw [t]; exact pair_q
  have tk : a.net k = some T := by rw [t]; exact pair_c ne
  have hq : a.net q ≠ none := by rw [tq]; nofun
  have hk : a.net k ≠ none := by rw [tk]; nofun
  have hkk : b.held k = a.held k := by
    cases c with
    | op _ _ _ _ _ h2 => exact (h2 k hk).2
    | device _ _ _ h2 => exact (h2 k hk).2
    | call _ _ _ _ _ Mk => exact Mk.held_others k ne hk
  have C2 := f.code
  have f2 := f.pre2
  have rr := f.pass; have r1 := f.reads; have w1 := f.writes; have hs := f.has; have al := f.all
  have p1 := f.pre1
  cases p1 with
  | run F =>
    rcases Front.step X S F ne lt al t c with ⟨v', A', F', e, p, r', g, w', u, nt, h⟩ | ⟨dc, z, j, rw', b1, mz, N, ip, kd, wo, le, ans, e, w', uq, uk, nk⟩
    · refine .inl ⟨v', A', 0, ⟨e, .run F', C2, f2.still u nt hkk, p.trans rr, ?_, w'.trans w1, hs.trans g, al⟩, p, Nat.le_refl _, fun _ => rfl, fun hd => ⟨rfl, fun _ => h hd⟩⟩
      rw [r', r1, List.append_assoc]
      obtain ⟨y, e⟩ := g
      rw [← e, List.drop_left]
    · have small : word v.st.mem < 256 := by rw [wo]; omega
      have hk2 := f2.few
      cases f2 with
      | mail z => omega
      | data z => omega
      | run F2 =>
        obtain ⟨rfl, rfl, rfl, a', rfl, C', n', ln, F2'⟩ := Back.gets X (b := b) (v := v) F2 le C2 small uk nk ans
        have pt : puts (A1 ++ [.put ((z.g 5).toNat % 2 ^ 32)]) = puts A1 ++ [(z.g 5).toNat % 2 ^ 32 % 256] := puts_app _ _
        have gt : gots (A1 ++ [.put ((z.g 5).toNat % 2 ^ 32)]) = gots A1 := by rw [gots_app]; exact List.append_nil _
        refine .inr ⟨dc, v.back 0, ⟨got T.v v M M 1, q + 1, 0, T.only⟩, A1 ++ [.put ((z.g 5).toNat % 2 ^ 32)], [word v.st.mem], n', ⟨by rw [e, a'], .run ⟨F.code, rts_back F.rts, (X.a6 F.rts kd b1 mz N ip).weak, fun h => absurd uq h⟩, C', .run F2' (by omega), ?_, ?_, ?_, ?_, al⟩, ?_, ln, rfl, rfl⟩
        · rw [pt, rr, List.append_nil, wo, show (z.g 5).toNat % 2 ^ 32 % 256 = (z.g 5).toNat % 256 by omega]
        · rw [w', gt]; exact r1
        · rw [w']; exact w1
        · rw [gt]; exact hs
        · rw [pt, List.length_append]; rfl
  | data C R w u l =>
    left
    obtain ⟨wM, wd, wb, w2⟩ := wheres
    cases c with
    | device _ e h1 h2 wi => exact ⟨v, [], 1, ⟨e.trans t, .data C R w (h1 q hq u) (by rw [(h2 q hq).2]; exact l), C2, f2.still (h1 k hk) (h2 k hk).1 hkk, rr, by rw [wi]; exact r1, by rw [wi]; exact w1, hs, al⟩, rfl, Nat.le_refl _, fun _ => rfl, nofun⟩
    | @op T' _ t' nc g h1 h2 wi =>
      cases tq.symm.trans t'
      rcases way_op tq C (fun j h => code_ro X.a.len S.ro (.inr (.inl R)) h) w g with h | ⟨_, st, ip, e, C', w'⟩
      · exact absurd (X.a.calls C h.1 (by decide +kernel) (by decide +kernel)) nc
      · exact ⟨{ v with st := st, ip := ip }, [], 1, ⟨by rw [e, t]; exact pair_first, .data C' R w' (h1 q hq u) (by rw [(h2 q hq).2]; exact l), C2, f2.still (h1 k hk) (h2 k hk).1 hkk, rr, by rw [wi]; exact r1, by rw [wi]; exact w1, hs, al⟩, rfl, Nat.le_refl _, fun _ => rfl, nofun⟩
    | @call T' e _ t' cs g wi Mk =>
      cases tq.symm.trans t'
      have h := On.at_call C cs w
      have g0 : v.st.g 0 = 1 := h.2.1
      have a5 : arg v 5 = dat := arg_W h.2.2.1 (by decide)
      have up := (Mk.self (by rw [show (Task.mk v 0 0 16).v.st.g 0 = _ from g0]; decide) (by rw [show (Task.mk v 0 0 16).v.st.g 0 = _ from g0]; decide)).1
      have ok := Mk.others k ne hk
      have few := f2.few
      obtain ⟨gr, hl⟩ := Mk.page g0 (by show arg v 5 < _; rw [a5]; decide) (by show v.rd (v.st.g 5) = false; rw [show v.st.g 5 = W dat from h.2.2.1, show v.rd = _ from R.1, p1_rd, wd, if_neg (by decide)]; exact Ro.data)
        ⟨W M, by rw [wM]; decide, by show _ = arg v 5 / _; rw [a5, wM]; decide, by show v.rd _ = true; rw [show v.rd = _ from R.1, p1_rd, wM]; rfl⟩ (.inr ⟨by omega, fun y ny hy => by
          obtain rfl : y = k := Classical.byContradiction fun n => hy (by rw [t]; unfold pair; rw [if_neg ny, if_neg n])
          exact few⟩)
      obtain ⟨e0, ⟨_, e⟩ | ⟨r', r0, e⟩⟩ := g.call1 tq cs g0
      · rw [t, pair_first, page_is h (by decide)] at e
        exact ⟨_, [], 0, ⟨e, .run ⟨code_page (v := v.back 0) X.a.len C (by decide), rts_page (rts_back R), (X.a3 R h).weak, fun n => absurd up n⟩, C2, f2.still ok.1 ok.2 hkk, rr, by rw [wire_same wi e0]; exact r1, by rw [wire_same wi e0]; exact w1, hs, al⟩, rfl, Nat.zero_le _, fun n => absurd rfl n, fun _ => ⟨rfl, nofun⟩⟩
      · exact (granted gr r0 e).elim

/-! ## Part 3. How many calls are missing -/
/-- **What is always true**, from the beginning on: one process that hasn't started the other one yet, or both -/
inductive Tells (l1 l2 : List Nat) (rd1 rd2 : Word → Bool) (B1 B2 : List Ask → St × Word → Prop) (s0 : View) (q : Nat) (R0 W0 : List Nat) (a : Moment) : Prop
  | one {v : View} {m : Nat} : One l1 l2 s0 q R0 W0 v a m → Tells l1 l2 rd1 rd2 B1 B2 s0 q R0 W0 a
  | two {k : Nat} {v : View} {T : Task} {A1 A2 : List Ask} {x : List Nat} {m n : Nat} : k ≠ q → k < 16 → Two l1 l2 rd1 rd2 B1 B2 s0 q k [] R0 W0 v T A1 A2 x m n a → Tells l1 l2 rd1 rd2 B1 B2 s0 q R0 W0 a
/-- **Every step keeps it**, whoever makes it -/
theorem Tells.step (S : Starts l1 l2 s0) (Ro : Room s0) {y : Nat} (h : Tells l1 l2 rd1 rd2 B1 B2 s0 q R0 W0 a) (c : Change y a b d) : Tells l1 l2 rd1 rd2 B1 B2 s0 q R0 W0 b := by
  cases h with
  | one h =>
    obtain ⟨h1, h2⟩ := One.step X (rd1 := rd1) (rd2 := rd2) (B1 := B1) (B2 := B2) S Ro h c
    by_cases e : d = .call
    · rcases (h2 e).2 with ⟨_, _, h⟩ | ⟨_, _, _, _, ne, lt, h⟩
      · exact .one h
      · exact .two ne lt h
    · obtain ⟨_, h⟩ := h1 e; exact .one h
  | two ne lt f =>
    rcases f.who c with rfl | rfl | rfl
    · rcases Two.first X S Ro ne lt f c with ⟨_, _, _, h, _⟩ | ⟨_, _, _, _, _, _, h, _⟩ <;> exact .two ne lt h
    · obtain ⟨_, _, _, _, h, _⟩ := Two.second X Ro ne f c; exact .two ne lt h
    · exact .two ne lt (f.still ne c)
/-- it is true when the first program begins -/
theorem Pipe.tells (S : Starts l1 l2 s0) (t : a.net = alone q s0) (u : a.up q) (l : a.held q ≤ 65) : Tells l1 l2 rd1 rd2 B1 B2 s0 q (read a.wire) (written a.wire) a :=
  .one (.mail t u S.code ⟨rfl, rfl, rfl⟩ (by unfold On; rw [S.ip]; exact .one (ca X.a 0 rfl) fun _ => ⟨_, rfl, (dressed_a X.a).1.into (by decide) S.img⟩) l rfl rfl)
variable {F1 F2 : List Nat → List Nat} {c : Nat}
omit X in
/-- two beginnings of the same list: the shorter one is the beginning of the longer one -/
theorem shorter {u v w : List Nat} (a : u <+: w) (b : v <+: w) (l : u.length ≤ v.length) : u <+: v := List.prefix_of_prefix_length_le a b l
/-- **All that the two functions say about `r` has been written** -/
def Out (F1 F2 : List Nat → List Nat) (r W0 : List Nat) (a : Moment) : Prop := ∃ w, written a.wire = W0 ++ w ∧ F2 (F1 r) <+: w
omit X in
theorem Pre1.has (Y1 : Says F1 B1) (F : Pre1 l1 rd1 B1 s0 q k v a A m) : puts A <+: F1 (gots A) := by
  cases F with
  | data => exact List.nil_prefix
  | run F => obtain ⟨z, b⟩ := has_a F.on; exact Y1.part b
omit X in
theorem Pre2.has (Y2 : Says F2 B2) (F : Pre2 l2 rd2 B2 s0 k T a A x n) : puts A <+: F2 (gots A) := by
  cases F with
  | mail => exact List.nil_prefix
  | data => exact List.nil_prefix
  | run F => obtain ⟨z, b⟩ := F.has; exact Y2.part b
omit X in
/-- what has been written is enough if it is long enough -/
theorem Two.out (Y1 : Says F1 B1) (Y2 : Says F2 B2) (f : Two l1 l2 rd1 rd2 B1 B2 s0 q k r R0 W0 v T A1 A2 x m n a) (l : (F2 (F1 r)).length ≤ (puts A2).length) : Out F1 F2 r W0 a :=
  ⟨_, f.writes, shorter (w := F2 (F1 (gots A1))) (Y2.mono (Y1.mono f.has)) ((f.pre2.has Y2).trans (Y2.mono ((show gots A2 <+: puts A1 by rw [f.pass]; exact List.prefix_append _ _).trans (f.pre1.has Y1)))) l⟩
omit X in
/-- ... also if the second one has its window open and the first one has put enough -/
theorem Two.out_open (Y1 : Says F1 B1) (Y2 : Says F2 B2) (f : Two l1 l2 rd1 rd2 B1 B2 s0 q k r R0 W0 v T A1 A2 x m n a) (o : T.len = 1) (l : (F1 r).length ≤ (puts A1).length) : Out F1 F2 r W0 a := by
  rcases f.pre2.len with ⟨z, _⟩ | ⟨_, _, rfl, z, b2⟩
  · omega
  refine ⟨_, f.writes, ?_⟩
  rw [Y2.whole b2, ← List.append_nil (gots A2), ← f.pass]
  exact Y2.mono (shorter (Y1.mono f.has) (f.pre1.has Y1) l)
/-- **How far it is**: at most `c` calls until all is out.  For each character that the first one still has to put there are three: it is sent, perhaps the second one asks to sleep once more, and it opens its window again; and one for each that the second one has to write -/
inductive Far (l1 l2 : List Nat) (rd1 rd2 : Word → Bool) (B1 B2 : List Ask → St × Word → Prop) (s0 : View) (q : Nat) (F1 F2 : List Nat → List Nat) (r R0 W0 : List Nat) (c : Nat) (a : Moment) : Prop
  | one {v : View} {m : Nat} : r = [] → One l1 l2 s0 q R0 W0 v a m → 3 * (F1 r).length + m + (F2 (F1 r)).length ≤ c → Far l1 l2 rd1 rd2 B1 B2 s0 q F1 F2 r R0 W0 c a
  | two {k : Nat} {v : View} {T : Task} {A1 A2 : List Ask} {x : List Nat} {m n : Nat} : k ≠ q → k < 16 → Two l1 l2 rd1 rd2 B1 B2 s0 q k r R0 W0 v T A1 A2 x m n a → 3 * ((F1 r).length - (puts A1).length) + m + n + ((F2 (F1 r)).length - (puts A2).length) ≤ c → Far l1 l2 rd1 rd2 B1 B2 s0 q F1 F2 r R0 W0 c a
omit X in
theorem Far.more {c' : Nat} (f : Far l1 l2 rd1 rd2 B1 B2 s0 q F1 F2 r R0 W0 c a) (l : c ≤ c') : Far l1 l2 rd1 rd2 B1 B2 s0 q F1 F2 r R0 W0 c' a := by
  cases f with
  | one e h m => exact .one e h (Nat.le_trans m l)
  | two a b h m => exact .two a b h (Nat.le_trans m l)
theorem One.toward (S : Starts l1 l2 s0) (h : One l1 l2 s0 q R0 W0 v a m) : a.net = alone q v ∧ a.up q ∧ Toward ⟨v, 0, 0, 16⟩ := by
  cases h with
  | mail t u C R w => exact ⟨t, u, On.toward w rfl rfl rfl C (fun j h => code_ro X.a.len S.ro (.inl R) h) fun C h => X.a.calls C h.1 (by decide +kernel) (by decide +kernel)⟩
  | child t u C R w => exact ⟨t, u, On.toward w rfl rfl rfl C (fun j h => code_ro X.a.len S.ro (.inr (.inl R)) h) fun C h => X.a.calls C h.1 (by decide +kernel) (by decide +kernel)⟩
theorem Pre1.toward (S : Starts l1 l2 s0) (h : Pre1 l1 rd1 B1 s0 q k v a A m) : Toward ⟨v, 0, 0, 16⟩ := by
  cases h with
  | data C R w => exact On.toward w rfl rfl rfl C (fun j h => code_ro X.a.len S.ro (.inr (.inl R)) h) fun C h => X.a.calls C h.1 (by decide +kernel) (by decide +kernel)
  | run F => exact On.toward F.on rfl rfl rfl F.code (fun j h => code_ro X.a.len S.ro (.inr (.inr F.rts)) h) fun C h => X.calls_a C h
theorem Pre2.toward (h : Pre2 l2 rd2 B2 s0 k T a A x n) (C : Code T.v base l2) : Toward T := by
  cases h with
  | mail _ _ R w => exact On.toward w rfl rfl rfl C (fun j h => code_ro X.b.len (fun _ => rfl) (.inl R) h) fun C h => X.b.calls C h.1 (by decide +kernel) (by decide +kernel)
  | data _ _ R w => exact On.toward w rfl rfl rfl C (fun j h => code_ro X.b.len (fun _ => rfl) (.inr (.inl R)) h) fun C h => X.b.calls C h.1 (by decide +kernel) (by decide +kernel)
  | run F => exact Back.toward X F C
/-- what the second one asks for, if its window is closed: nothing after which it would be gone or asleep -/
theorem Pre2.asks (h : Pre2 l2 rd2 B2 s0 k T a A x n) (C : Code T.v base l2) (cs : T.v.calls) (z : T.len = 0) : T.v.st.g 0 ≠ 6 ∧ (T.v.st.g 0 = 10 → a.note k) := by
  cases h with
  | mail _ _ R w => rw [show T.v.st.g 0 = 1 from (On.at_call C cs w).2.1]; exact ⟨by decide, fun h => absurd h (by decide)⟩
  | data _ _ R w => rw [show T.v.st.g 0 = 1 from (On.at_call C cs w).2.1]; exact ⟨by decide, fun h => absurd h (by decide)⟩
  | run F =>
    cases F with
    | run _ _ R w => rcases On.at_call C cs w with ⟨_, _, _, _, _, g0, _⟩ | ⟨_, _, _, _, _, g0, _⟩ <;> (dsimp only at g0; rw [g0]; exact ⟨by decide, fun h => absurd h (by decide)⟩)
    | late _ _ nt _ _ p => rw [(X.stale_call C p cs).2]; exact ⟨by decide, fun _ => nt⟩
    | soon _ _ _ _ p => exact absurd cs (X.fresh_no_call C p)
    | waits o => omega
/-- **There is always one whose next call brings all nearer to the end** -/
theorem Far.step (S : Starts l1 l2 s0) (Ro : Room s0) (Y1 : Says F1 B1) (Y2 : Says F2 B2) (f : Far l1 l2 rd1 rd2 B1 B2 s0 q F1 F2 r R0 W0 (c + 1) a) :
    Out F1 F2 r W0 a ∨ ∃ y J, J a ∧ Turn y J fun b => Out F1 F2 r W0 b ∨ Far l1 l2 rd1 rd2 B1 B2 s0 q F1 F2 r R0 W0 c b := by
  -- when the first one asks for a character, it has put enough
  have whole : ∀ {k v T A1 A2 x m n a}, Two l1 l2 rd1 rd2 B1 B2 s0 q k r R0 W0 v T A1 A2 x m n a → (∃ z, B1 A1 (z, W getA)) → (F1 r).length ≤ (puts A1).length := fun f ⟨z, b⟩ => by rw [Y1.whole b]; exact (Y1.mono f.has).length_le
  cases f with
  | @one v m er h le =>
    subst er
    -- there is only one process: it is that one
    refine .inr ⟨q, fun a => ∃ v, One l1 l2 s0 q R0 W0 v a m, ⟨v, h⟩, ?_, ?_, ?_, ?_⟩
    · rintro a ⟨v, h⟩
      obtain ⟨t, u, w⟩ := One.toward X S h
      exact ⟨u, _, by rw [t]; exact if_pos rfl, rfl, w⟩
    · rintro a b y d ⟨v, h⟩ ch nc
      obtain ⟨h1, h2⟩ := One.step X (rd1 := rd1) (rd2 := rd2) (B1 := B1) (B2 := B2) S Ro h ch
      exact h1 fun e => nc (h2 e).1 e
    · rintro a T0 ⟨v, h⟩ t0 cs
      have t := (One.toward X S h).1
      have tq : a.net q = some ⟨v, 0, 0, 16⟩ := by rw [t]; exact if_pos rfl
      cases tq.symm.trans t0
      refine .inr (.inr ⟨_, tq, ?_⟩)
      cases h with
      | mail _ _ C _ w => rw [show (Task.mk v 0 0 16).v.st.g 0 = 1 from (On.at_call C cs w).2.1]; exact ⟨by decide, fun h => absurd h (by decide)⟩
      | child _ _ C _ w => rw [show (Task.mk v 0 0 16).v.st.g 0 = 0 from (On.at_call C cs w).2.1]; exact ⟨by decide, fun h => absurd h (by decide)⟩
    · rintro a b ⟨v, h⟩ ch
      rcases ((One.step X (rd1 := rd1) (rd2 := rd2) (B1 := B1) (B2 := B2) S Ro h ch).2 rfl).2 with ⟨rfl, _, h⟩ | ⟨rfl, _, _, _, ne, lt, h⟩
      · exact .inr (.one rfl h (by omega))
      · exact .inr (.two ne lt h (by show 3 * ((F1 []).length - 0) + 1 + 3 + ((F2 (F1 [])).length - 0) ≤ c; omega))
  | @two k v T A1 A2 x m n ne lt f le =>
    rcases f.pre2.len with ⟨z, _⟩ | ⟨o, _⟩
    · -- the window is closed: it is the second one
      refine .inr ⟨k, fun a => ∃ v T A1 A2 x m n, Two l1 l2 rd1 rd2 B1 B2 s0 q k r R0 W0 v T A1 A2 x m n a ∧ 3 * ((F1 r).length - (puts A1).length) + m + n + ((F2 (F1 r)).length - (puts A2).length) ≤ c + 1 ∧ T.len = 0, ⟨v, T, A1, A2, x, m, n, f, le, z⟩, ?_, ?_, ?_, ?_⟩
      · rintro a ⟨v, T, A1, A2, x, m, n, f, le, z⟩
        exact ⟨f.pre2.up z, T, by rw [f.net]; exact pair_c ne, z, Pre2.toward X f.pre2 f.code⟩
      · rintro a b y d ⟨v, T, A1, A2, x, m, n, f, le, z⟩ ch nc
        rcases f.who ch with rfl | rfl | rfl
        · rcases Two.first X S Ro ne lt f ch with ⟨v', A1', m', f', p, l, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, n0⟩
          · exact ⟨v', T, A1', A2, x, m', n, f', by rw [p]; omega, z⟩
          · rcases f.pre2.len with h | h <;> omega
        · obtain ⟨T', A2', x', n', f', _, m', _, l2, _, l4⟩ := Two.second X Ro ne f ch
          have l4 := l4 (.inl (nc rfl))
          rw [if_neg (fun h => nc rfl h.2)] at m'
          exact ⟨v, T', A1, A2', x', m, n', f', by omega, (l2 (nc rfl)).trans z⟩
        · exact ⟨v, T, A1, A2, x, m, n, f.still ne ch, le, z⟩
      · rintro a T0 ⟨v, T, A1, A2, x, m, n, f, le, z⟩ t0 cs
        have tk : a.net k = some T := by rw [f.net]; exact pair_c ne
        cases tk.symm.trans t0
        exact .inr (.inr ⟨_, tk, Pre2.asks X f.pre2 f.code cs z⟩)
      · rintro a b ⟨v, T, A1, A2, x, m, n, f, le, z⟩ ch
        obtain ⟨T', A2', x', n', f', lp, m', _, _, l3, _⟩ := Two.second X Ro ne f ch
        rw [if_pos ⟨z, rfl⟩] at m'
        by_cases h : (F2 (F1 r)).length ≤ (puts A2).length
        · exact .inl (f'.out Y1 Y2 (by omega))
        · exact .inr (.two ne lt f' (by omega))
    · by_cases h : (F1 r).length ≤ (puts A1).length
      · exact .inl (f.out_open Y1 Y2 o h)
      -- the window is open: it is the first one
      refine .inr ⟨q, fun a => ∃ v T A1 A2 x m n, Two l1 l2 rd1 rd2 B1 B2 s0 q k r R0 W0 v T A1 A2 x m n a ∧ 3 * ((F1 r).length - (puts A1).length) + m + n + ((F2 (F1 r)).length - (puts A2).length) ≤ c + 1 ∧ T.len = 1 ∧ (puts A1).length < (F1 r).length, ⟨v, T, A1, A2, x, m, n, f, le, o, by omega⟩, ?_, ?_, ?_, ?_⟩
      · rintro a ⟨v, T, A1, A2, x, m, n, f, le, o, l⟩
        refine ⟨?_, ⟨v, 0, 0, 16⟩, by rw [f.net]; exact pair_q, rfl, Pre1.toward X S f.pre1⟩
        have p1 := f.pre1
        cases p1 with
        | data _ _ _ u => exact u
        | run F => exact Classical.byContradiction fun u => absurd (whole f (F.asks u)) (by omega)
      · rintro a b y d ⟨v, T, A1, A2, x, m, n, f, le, o, l⟩ ch nc
        rcases f.who ch with rfl | rfl | rfl
        · rcases Two.first X S Ro ne lt f ch with ⟨v', A1', m', f', p, lm, _⟩ | ⟨dc, _⟩
          · exact ⟨v', T, A1', A2, x, m', n, f', by rw [p]; omega, o, by rw [p]; exact l⟩
          · exact absurd dc (nc rfl)
        · obtain ⟨T', A2', x', n', f', _, m', l1, _, _, l4⟩ := Two.second X Ro ne f ch
          have l4 := l4 (.inr o)
          exact ⟨v, T', A1, A2', x', m, n', f', by omega, l1 o, l⟩
        · exact ⟨v, T, A1, A2, x, m, n, f.still ne ch, le, o, l⟩
      · rintro a T0 ⟨v, T, A1, A2, x, m, n, f, le, o, l⟩ t0 cs
        have tq : a.net q = some ⟨v, 0, 0, 16⟩ := by rw [f.net]; exact pair_q
        cases tq.symm.trans t0
        refine .inr (.inr ⟨_, tq, ?_⟩)
        have p1 := f.pre1
        cases p1 with
        | data C _ w => rw [show (Task.mk v 0 0 16).v.st.g 0 = 1 from (On.at_call C cs w).2.1]; exact ⟨by decide, fun h => absurd h (by decide)⟩
        | run F =>
          rcases (F.on.at_call F.code cs).2 with ⟨z, b, _⟩ | ⟨_, _, _, _, _, g0, _⟩
          · exact absurd (whole f ⟨z, b⟩) (by omega)
          · dsimp only at g0 ⊢; rw [g0]; exact ⟨by decide, fun h => absurd h (by decide)⟩
      · rintro a b ⟨v, T, A1, A2, x, m, n, f, le, o, l⟩ ch
        rcases Two.first X S Ro ne lt f ch with ⟨v', A1', m', f', p, _, _, h⟩ | ⟨_, v', T', A1', x', n', f', p, ln, m0, n0⟩
        · obtain ⟨rfl, h2⟩ := h rfl
          by_cases m0 : m = 0
          · rcases h2 m0 with h | h
            · omega
            · exact absurd (whole f h) (by omega)
          · exact .inr (.two ne lt f' (by rw [p]; omega))
        · exact .inr (.two ne lt f' (by omega))

/-! ## Part 4. The theorem -/
/-- **What the first program has read comes out of the second one, on every fair run**: if it is `c` calls away in the state `s i`, then after at most `16 c (K + 1)` turns all that the two functions say about `r`, which has been read until then, has been written -/
theorem Pipe.flows (S : Starts l1 l2 s0) (Ro : Room s0) (Y1 : Says F1 B1) (Y2 : Says F2 B2) {K L : Nat} {s : Nat → Moment} {run : Nat → Nat → Prop} {w : Nat → Nat → Deed} {t : Nat → Nat} (F : Fair K L s run w t) {i : Nat}
    (f : Far l1 l2 rd1 rd2 B1 B2 s0 q F1 F2 r R0 W0 c (s i)) (rx : ∃ x, run i x) (big : t i + c * (16 * (K + 1)) < L) : ∃ j, i ≤ j ∧ (∃ x, run j x) ∧ t j ≤ t i + c * (16 * (K + 1)) ∧ Out F1 F2 r W0 (s j) :=
  F.ranks (Rank := Far l1 l2 rd1 rd2 B1 B2 s0 q F1 F2 r R0 W0) (fun f => by
    cases f with
    | one _ h le => exfalso; cases h <;> omega
    | two _ _ f le => exact f.out Y1 Y2 (by omega)) (fun f => Far.step X S Ro Y1 Y2 f) c f rx big
omit X in
/-- **It is always known how far it is**: three calls for each character that the first one still has to put, one for each that the second one has to write, and six until both are ready; `i`: what has been read, `o`: what has been written -/
theorem Tells.far (Y1 : Says F1 B1) (Y2 : Says F2 B2) (h : Tells l1 l2 rd1 rd2 B1 B2 s0 q R0 W0 a) :
    ∃ i o p, read a.wire = R0 ++ i ∧ written a.wire = W0 ++ o ∧ p <+: F1 i ∧ o <+: F2 p ∧ Far l1 l2 rd1 rd2 B1 B2 s0 q F1 F2 i R0 W0 (3 * ((F1 i).length - p.length) + 6 + ((F2 (F1 i)).length - o.length)) a := by
  cases h with
  | @one v m h =>
    have : m ≤ 6 ∧ read a.wire = R0 ∧ written a.wire = W0 := by cases h <;> exact ⟨by decide, by assumption, by assumption⟩
    exact ⟨[], [], [], by rw [this.2.1]; exact (List.append_nil _).symm, by rw [this.2.2]; exact (List.append_nil _).symm, List.nil_prefix, List.nil_prefix, .one rfl h (by show _ ≤ 3 * ((F1 []).length - 0) + 6 + ((F2 (F1 [])).length - 0); omega)⟩
  | @two k v T A1 A2 x m n ne lt f =>
    have pr : gots A2 <+: puts A1 := by rw [f.pass]; exact List.prefix_append _ _
    have m1 : m ≤ 1 := by cases f.pre1 <;> decide
    have n3 : n ≤ 3 := by
      cases f.pre2 with
      | mail => decide
      | data => decide
      | run F => cases F <;> decide
    exact ⟨gots A1, puts A2, puts A1, f.reads, f.writes, f.pre1.has Y1, (f.pre2.has Y2).trans (Y2.mono pr), .two ne lt ⟨f.net, f.pre1, f.code, f.pre2, f.pass, f.reads, f.writes, List.prefix_rfl, f.all⟩ (by omega)⟩
/-- **Each program always gets to its next call of the kernel by its own instructions**, whoever's turn it is, and the first one never ends -/
theorem Pipe.toward (S : Starts l1 l2 s0) {es : List Io} {N : Net} (g : Steps (alone q s0) es N) : N q ≠ none ∧ ∀ y T, N y = some T → Toward T := by
  have a1 : ∀ {v : View} {Q : St × Word → Prop} {R : Rts v s0 ∨ Rts v (P1 s0) ∨ Rts v (P2 s0)}, Code v base l1 → On l1 Q v → (∀ {v' : View}, Code v' base l1 → Q (v'.st, v'.ip) → v'.calls) → Toward ⟨v, 0, 0, 16⟩ := fun {v Q R} C w c => On.toward w rfl rfl rfl C (fun j h => code_ro X.a.len S.ro R h) c
  have first : ∀ {v : View} {o : Option Nat} {A : List Ask}, Code v base l1 → First l1 l2 rd1 B1 s0 v o A → Toward ⟨v, 0, 0, 16⟩ := fun C h => by
    cases h with
    | mail R w => exact a1 (R := .inl R) C w fun C h => X.a.calls C h.1 (by decide +kernel) (by decide +kernel)
    | child R w => exact a1 (R := .inr (.inl R)) C w fun C h => X.a.calls C h.1 (by decide +kernel) (by decide +kernel)
    | data R w => exact a1 (R := .inr (.inl R)) C w fun C h => X.a.calls C h.1 (by decide +kernel) (by decide +kernel)
    | run R w => exact a1 (R := .inr (.inr R)) C w fun C h => X.calls_a C h
  cases X.inv S g with
  | one C h =>
    refine ⟨by rw [show alone q _ q = _ from if_pos rfl]; nofun, fun y T t => ?_⟩
    unfold alone at t; split at t
    · cases t; exact first C h
    · cases t
  | @two v c T A1 A2 x ne _ C h C2 h2 =>
    refine ⟨by rw [show pair q _ _ _ q = _ from pair_q]; nofun, fun y T' t => ?_⟩
    unfold pair at t; split at t
    · cases t; exact first C h
    split at t
    · cases t
      have a2 : ∀ {Q : St × Word → Prop}, (Rts T.v (nb s0) ∨ Rts T.v (P1 (nb s0)) ∨ Rts T.v (P2 (nb s0))) → On l2 Q T.v → (∀ {v' : View}, Code v' base l2 → Q (v'.st, v'.ip) → v'.calls) → Toward T := fun {Q} R w c => On.toward w rfl rfl rfl C2 (fun j h => code_ro X.b.len (fun _ => rfl) R h) c
      cases h2 with
      | mail _ R w => exact a2 (.inl R) w fun C h => X.b.calls C h.1 (by decide +kernel) (by decide +kernel)
      | data _ R w => exact a2 (.inr (.inl R)) w fun C h => X.b.calls C h.1 (by decide +kernel) (by decide +kernel)
      | run _ R w => exact a2 (.inr (.inr R)) w fun C h => X.calls_b C h
      | hears R b m N g5 p w =>
        refine X.hears_toward C2 ⟨R, ⟨_, b, m, N⟩, g5⟩ (w.imp (fun h => h.2.2.1) fun h => h.2.1) ?_
        rcases p with ip | h | h | h | h | ip
        · exact .inr (.inr ip)
        · exact .inl (.inl h)
        · exact .inl (.inr (.inl h))
        · exact .inl (.inr (.inr (.inl h)))
        · exact .inl (.inr (.inr (.inr h)))
        · exact .inr (.inl ip)
    · cases t
end
end Many.Piped
#print axioms Many.Piped.Pipe.flows
#print axioms Many.Piped.Tells.step
#print axioms Many.Piped.Tells.far
#print axioms Many.Piped.Pipe.toward
