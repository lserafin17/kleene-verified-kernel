-- SPDX-License-Identifier: Apache-2.0
/-
  **A server that takes its questions as knocks doesn't sleep through one**, on the machine of calls with strangers of `Mixed.lean`, whoever the others are.

  `Mixed.lean` says what a compiled program does among strangers, call by call, and leaves open who sleeps.  The function `knocks` of the library asks the kernel who has knocked, and if nobody has, it asks for sleep and then asks again.  Between the two questions somebody may knock.  So "nobody is forgotten" isn't enough for an answer: the program could sleep, with a bit in its notes.
  Here is what is always true of a program that calls only functions of the library that come to an end by themselves, and `knocks` (`Clerk`), from its first moment on, whatever anybody does (`Vigil`):
    * **it sleeps only if there is no bit in its notes**, and only inside of `knocks`;
    * when it has been told that nobody has knocked, and is on its way to the question for sleep, then either that is still so, or the kernel has noted that something has happened, and the question is over at once;
    * while it waits for a message with `msg_wait`, it is awake, and each of its looks is one call of the kernel less until it gives up.  Meanwhile a message may come into its window, and nothing else can happen to it (`Heard`).
  The number in `Vigil` is its **lag**, as in `LibFlow.lean`: how many calls of the kernel it still makes before the next one is a call of its compiled code: for its two pages, or for sleep.  The looks of `msg_wait` are counted in `Guest.left`.

    Part 1  ways to the next system call, and whether that is sleep (`Asks`, `Naps`); the loop of `msg_wait` (`Look.next`, `Look.ways`)
    Part 2  what is always true (`Vigil`, `Ward`), at the beginning (`Ward.first`)
    Part 3  steps of others (`Ward.still`, `Ward.mailed`, `NBy.noted`), and its own (`Ward.op`, `Ward.calls` with `Went`)
    Part 4  on the runs of `Ward.lean` (`Ward.toward`, `Tended`, `Tended.other`, `Tended.own`, `Tended.call`)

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
open Many.Piped (M sk Dressed Loop AskP word Rich Rts P1 P2 nb On ip2 arg_W page_is back0 rts_back rts_page granted at_reg mail_off ext_wd)
open Many.Library (Fn Call Able Prog Box Due AtCall low low_lt cl loops has_state none_ head tail returns ret_ways rich page_off low_put)

/-! ## Part 1. Ways to the next system call -/
/-- **functions that come to an end by themselves**, whatever the others do, and `knocks`, which sleeps until somebody has knocked -/
def calm : Fn → Bool | .put | .knock | .hear | .whom | .only | .wait | .send => true | _ => false
/-- **It calls only such functions**: it writes, it knocks, asks who has knocked, or who has sent the last message, sends one, says who may send it messages, and waits for one with `msg_wait`, which gives up -/
def Clerk (P : Prog) : Prop := ∀ {A z} {f : Fn}, P.B A (z, W (Fn.adr f)) → calm f = true
section
variable {rd wr rd' wr' : Word → Bool} {l : List Nat} {B : List Call → St × Word → Prop}
/-- at its next system call, which isn't the question for sleep -/
def Asks (rd : Word → Bool) (B : List Call → St × Word → Prop) (A : List Call) (y : St × Word) : Prop := AtCall rd B A y ∧ y.1.g 0 ≠ 10
/-- at the question for sleep -/
def Naps (rd : Word → Bool) (B : List Call → St × Word → Prop) (A : List Call) (y : St × Word) : Prop := AtCall rd B A y ∧ y.1.g 0 = 10
theorem g_ne {st : St} {v : Word} (h : st.g 0 = v) (n : v ≠ 10) : st.g 0 ≠ 10 := fun e => n (h.symm.trans e)
/-- **From every state of the compiled code** to the next system call, and that isn't the question for sleep -/
theorem to_ask (only : ∀ {A z} {f : Fn}, B A (z, W (Fn.adr f)) → calm f = true) (D : Dressed head tail l) (H : Able l rd wr B) (R : Rich rd wr rd' wr') {A : List Call} {z : St × Word} (b : B A z) : Ways rd' wr' (codeL l) (Asks rd B A) z := by
  refine ((H.go b).more R.r R.w).imp fun ⟨s, a⟩ ⟨b, ⟨f, h⟩, m⟩ => ?_
  dsimp only at h; subst h
  have no : ∀ {P : Prop}, calm f = false → P := fun h => by rw [only b] at h; cases h
  cases f with
  | put => exact .one (cl D 20 rfl) fun _ => ⟨_, rfl, .here ⟨⟨s, .put, b, m, (Near.refl s).set 0 _ (by decide), rfl, rfl, rfl⟩, g_ne (v := 7) rfl (by decide)⟩⟩
  | knock => exact .one (cl D 62 rfl) fun _ => ⟨_, rfl, .one (cl D 63 rfl) fun _ => ⟨_, rfl, .here ⟨⟨s, .knock, b, m, ((Near.refl s).set 5 _ (by decide)).set 0 _ (by decide), rfl, rfl, low_put (d := 5)⟩, g_ne (v := 12) rfl (by decide)⟩⟩⟩
  | hear => exact .one (cl D 65 rfl) fun _ => ⟨_, rfl, .here ⟨⟨s, .hear, b, m, (Near.refl s).set 0 _ (by decide), .inl ⟨rfl, rfl⟩⟩, g_ne (v := 13) rfl (by decide)⟩⟩
  | whom => exact .one (cl D 60 rfl) fun _ => ⟨_, rfl, .here ⟨⟨s, .whom, b, m, (Near.refl s).set 0 _ (by decide), rfl, rfl⟩, g_ne (v := 11) rfl (by decide)⟩⟩
  | only => exact .one (cl D 71 rfl) fun _ => ⟨_, rfl, .one (cl D 72 rfl) fun _ => ⟨_, rfl, .here ⟨⟨s, .only, b, m, ((Near.refl s).set 5 _ (by decide)).set 0 _ (by decide), rfl, rfl, low_put (d := 5)⟩, g_ne (v := 14) rfl (by decide)⟩⟩⟩
  | send =>
    refine .one (cl D 33 rfl) fun _ => ⟨_, rfl, .one (cl D 34 rfl) fun _ => ⟨_, rfl, ?_⟩⟩
    refine Piped.Ways.store (a := M) (cl D 35 rfl) rfl (R.may_ (by decide)).2 ?_
    refine .one (cl D 36 rfl) fun _ => ⟨_, rfl, .one (cl D 37 rfl) fun _ => ⟨_, rfl, .one (cl D 38 rfl) fun _ => ⟨_, rfl, .here ⟨⟨s, .send, b, m, ?_, rfl, rfl, ?_, rfl, rfl, ?_⟩, g_ne (v := 3) rfl (by decide)⟩⟩⟩⟩
    · exact (((((Near.refl s).set 0 _ (by decide)).set 4 _ (by decide) |>.other (mail_off (.inl rfl))).set 5 _ (by decide)).set 3 _ (by decide)).set 0 _ (by decide)
    · exact low_put (d := 5)
    · refine (OneCpu.wd_same (by decide) (BitVec.isLt _)).trans ?_
      have e := congrArg BitVec.toNat (low_put (s := s) (d := 0) (r := 4))
      exact e.trans (OneCpu.W_nat (by have := low_lt (s.g 4); omega))
  | wait =>
    refine .one (cl D 74 rfl) fun _ => ⟨_, rfl, .one (cl D 75 rfl) fun _ => ⟨_, rfl, .one (cl D 76 rfl) fun _ => ⟨_, rfl, ?_⟩⟩⟩
    refine Piped.Ways.store (a := M) (cl D 77 rfl) rfl (R.may_ (by decide)).2 ?_
    refine .one (cl D 78 rfl) fun _ => ⟨_, rfl, .one (cl D 79 rfl) fun _ => ⟨_, rfl, .here ⟨⟨s, .wait, b, m, ?_, rfl, rfl, rfl, rfl, low_put (d := 3), ?_⟩, g_ne (v := 2) rfl (by decide)⟩⟩⟩
    · exact (((((Near.refl s).set 3 _ (by decide)).set 5 _ (by decide)).set 0 _ (by decide) |>.other (mail_off (.inl rfl))).set 4 _ (by decide)).set 0 _ (by decide)
    · exact (OneCpu.wd_same (by decide) (BitVec.isLt _)).trans rfl
  | _ => exact no rfl
variable (only : ∀ {A z} {f : Fn}, B A (z, W (Fn.adr f)) → calm f = true)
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
theorem whom_ask (b : B A (y, W Fn.whom.adr)) (ip : v.ip = W (base + 3841)) {n : Nat} (l' : n < 17) : On l (Asks rd B (A ++ [⟨.whom, 0, 0, n⟩])) (v.back (W n)) := by
  show Ways _ _ _ _ (_, v.ip + 2)
  rw [ip2 ip]
  exact back_ask only D H ri .whom (cl D 61 rfl) b (back0 _) (N.set 0 (W n) (by decide)) m l'
theorem only_ask (b : B A (y, W Fn.only.adr)) (ip : v.ip = W (base + 3883)) {n : Nat} (l' : n = 0 ∨ n = 4) : On l (Asks rd B (A ++ [⟨.only, low (y.g 5), 0, n⟩])) (v.back (W n)) := by
  show Ways _ _ _ _ (_, v.ip + 2)
  rw [ip2 ip]
  exact back_ask only D H ri .only (cl D 73 rfl) b (back0 _) (N.set 0 (W n) (by decide)) m l'
theorem send_ask (b : B A (y, W Fn.send.adr)) (ip : v.ip = W (base + 3743)) {a : Word} (l' : a.toNat < 100) : On l (Asks rd B (A ++ [⟨.send, low (y.g 5), low (y.g 4), a.toNat⟩])) (v.back a) := by
  show Ways _ _ _ _ (_, v.ip + 2)
  rw [ip2 ip]
  exact back_ask only D H ri .send (cl D 39 rfl) b ((back0 a).trans (OneCpu.W_to a).symm) (N.set 0 a (by decide)) m l'
/-- `msg_wait` has closed its window, and looks once more: `after_wait` -/
theorem wait_ask (b : B A (y, W Fn.wait.adr)) (ip : v.ip = W (base + 3950)) (g5 : v.st.g 5 = W M) {n : Nat} (wo : word v.st.mem = n) : On l (Asks rd B (A ++ [⟨.wait, low (y.g 5), 0, n % 2 ^ 32⟩])) (v.back 0) := by
  have lt : n < 2 ^ 64 := wo ▸ word_lt _
  have N' : Near (v.back 0).st y := N.set 0 (0 : Word) (by decide)
  show Ways _ _ _ _ (_, v.ip + 2)
  rw [ip2 ip]
  refine .one (cl D 89 rfl) fun any => ⟨_, look_at (v := v.back 0) g5 (ri.may_ (a := M) (by decide)).1, ?_⟩
  have k0 : ((v.back 0).st.put 0 (Machine.extend false (BitVec.ofNat (8 * 8) (rdN (v.back 0).st.mem 8 (W M))))).g 0 = W n := ext_wd (show word (v.back 0).st.mem = n from wo)
  have e : low (W n) = n % 2 ^ 32 := by unfold low; rw [OneCpu.W_nat lt]
  refine ret_ways H ri (cl D 90 rfl) k0 (N'.set 0 _ (by decide)) m fun _ h => to_ask only D H ri ?_
  have := H.ans .wait b (v := W n) (low_lt _) h
  rwa [e] at this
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

/-! ### The loop of `msg_wait` -/
/-- the order of its places: how many instructions there are at most until the next system call -/
def steps_ (k : Nat) : Nat := if k = 3931 then 9 else if k = 3934 then 8 else if k = 3938 then 7 else if k = 3915 then 6 else if k = 3918 then 5 else if k = 3920 then 4 else if k = 3924 then 3 else if k = 3940 then 2 else if k = 3945 then 1 else 0
/-- what its word says: nothing has come, or this has -/
def Says (v : View) (b : Box) : Prop := b = .open_ ∧ word v.st.mem = none_ ∨ b = .full (word v.st.mem)
theorem says_of_mail {T : Task} {b : Box} (h : Mail T b) : Says T.v b := by
  cases b with
  | shut => exact h.elim
  | open_ => exact .inl ⟨rfl, h.2.2⟩
  | full w => exact .inr (by rw [h.2])
section
variable {rd wr : Word → Bool} {l : List Nat} {v : View} {y : St} {n : Nat} {b : Box}
/-- **Where `msg_wait` is**: at the system call that ends its turn, and a look is left; or at the one that closes its window; or at an instruction after which it is at another place, nearer to one of these two, with the same number of looks left -/
theorem Look.next (D : Dressed head tail l) (ri : Rich rd wr v.rd v.wr) (N : Near v.st y) (g5 : v.st.g 5 = W M) (lt : n < 2 ^ 32) (w : Says v b) (lk : Look v n b) :
    (v.ip = W (base + 3929) ∧ v.st.g 0 = 11 ∧ v.st.g 3 = W (n - 1) ∧ n ≠ 0) ∨ (v.ip = W (base + 3950) ∧ v.st.g 0 = 2 ∧ v.st.g 4 = 0 ∧ (n = 0 ∨ Come b)) ∨
      ∃ k j o, v.ip = W (base + k) ∧ codeL l (W (base + k)) = some (o, W (base + j)) ∧ ∀ any, ∃ st k', exec ⟨v.rd, v.wr, any⟩ (W (base + j)) o v.st = some (st, W (base + k')) ∧ k < 4094 ∧ k' < 4094 ∧ steps_ k' < steps_ k ∧
        st.mem = v.st.mem ∧ Near st y ∧ st.g 5 = W M ∧ Look { v with st := st, ip := W (base + k') } n b := by
  rcases lk with ⟨ip, g3⟩ | ⟨ip, g3, f⟩ | ⟨ip, g3, l0⟩ | ⟨ip, g3, l0⟩ | ⟨ip, g3, l0, g0⟩ | ⟨ip, g3⟩ | ⟨ip, g3, h⟩ | ⟨ip, g3, h⟩ | ⟨ip | ⟨ip, g4⟩ | ⟨ip, g4, g0⟩, h⟩
  · -- is a look left?
    exact .inr (.inr ⟨_, _, _, ip, cl D 80 rfl, fun any => ⟨_, 3918, rfl, by decide, by decide, by decide, rfl, ⟨N.sp, N.g, N.mem⟩, g5, .asked rfl g3 (Iff.trans (by simpa [St.get] using (Many.Relay.test0 (v.st.g 3)).1) (by rw [g3]; exact W_zero lt))⟩⟩)
  · refine .inr (.inr ⟨_, _, _, ip, cl D 81 rfl, fun any => ?_⟩)
    by_cases l0 : n = 0
    · exact ⟨_, 3940, congrArg (fun x => some (v.st, x)) (if_pos (f.2 l0)), by decide, by decide, by decide, rfl, N, g5, .stop (.inl rfl) (.inl l0)⟩
    · exact ⟨_, 3920, congrArg (fun x => some (v.st, x)) (if_neg fun h => l0 (f.1 h)), by decide, by decide, by decide, rfl, N, g5, .more rfl g3 l0⟩
  · exact .inr (.inr ⟨_, _, _, ip, cl D 82 rfl, fun any => ⟨_, 3924, exec_subi, by decide, by decide, by decide, rfl, (Solo.Hosted.Near.set N 3 (v.st.g 3 - 1) (by decide)).fl _, g5, .less rfl ((BitVec.setWidth_eq _).trans (by rw [g3]; exact W_less l0 lt)) l0⟩⟩)
  · exact .inr (.inr ⟨_, _, _, ip, cl D 83 rfl, fun any => ⟨_, 3929, rfl, by decide, by decide, by decide, rfl, Solo.Hosted.Near.set N 0 _ (by decide), g5, .turn rfl g3 l0 rfl⟩⟩)
  · exact .inl ⟨ip, g0, g3, l0⟩
  · -- it looks at its word
    refine .inr (.inr ⟨_, _, _, ip, cl D 84 rfl, fun any => ⟨_, 3934, look_at g5 (ri.may_ (a := M) (by decide)).1, by decide, by decide, by decide, rfl, Solo.Hosted.Near.set N 0 _ (by decide), g5, .seen rfl g3 ?_⟩⟩)
    rcases w with ⟨_, w⟩ | w
    · exact .inl (ext_wd w)
    · generalize ew : word v.st.mem = x at w
      by_cases n0 : x = none_
      · exact .inl (ext_wd (ew.trans n0))
      · refine .inr ⟨fun h => n0 ?_, x, w, n0⟩
        have := congrArg BitVec.toNat ((ext_wd ew).symm.trans h)
        rwa [OneCpu.W_nat (ew ▸ word_lt _), OneCpu.W_nat (by decide)] at this
  · refine .inr (.inr ⟨_, _, _, ip, cl D 85 rfl, fun any => ⟨_, 3938, rfl, by decide, by decide, by decide, rfl, ⟨N.sp, N.g, N.mem⟩, g5, .sure rfl g3 (h.imp (fun g0 => ?_) fun h => ⟨?_, h.2⟩)⟩⟩)
    · show ((v.st.g 0).setWidth 64 == (W none_).setWidth 64) = true
      rw [g0]; exact beq_self_eq_true _
    · show ((v.st.g 0).setWidth 64 == (W none_).setWidth 64) = false
      rw [BitVec.setWidth_eq, BitVec.setWidth_eq]; exact beq_eq_false_iff_ne.2 h.1
  · refine .inr (.inr ⟨_, _, _, ip, cl D 86 rfl, fun any => ?_⟩)
    rcases h with f | ⟨f, h⟩
    · exact ⟨_, 3915, congrArg (fun x => some (v.st, x)) (if_pos f), by decide, by decide, by decide, rfl, N, g5, .ask rfl g3⟩
    · exact ⟨_, 3940, congrArg (fun x => some (v.st, x)) (if_neg (by rw [f]; decide)), by decide, by decide, by decide, rfl, N, g5, .stop (.inl rfl) (.inr h)⟩
  · exact .inr (.inr ⟨_, _, _, ip, cl D 87 rfl, fun any => ⟨_, 3945, rfl, by decide, by decide, by decide, rfl, Solo.Hosted.Near.set N 4 _ (by decide), g5, .stop (.inr (.inl ⟨rfl, rfl⟩)) h⟩⟩)
  · exact .inr (.inr ⟨_, _, _, ip, cl D 88 rfl, fun any => ⟨_, 3950, rfl, by decide, by decide, by decide, rfl, Solo.Hosted.Near.set N 0 _ (by decide), g5, .stop (.inr (.inr ⟨rfl, g4, rfl⟩)) h⟩⟩)
  · exact .inr (.inl ⟨ip, g0, g4, h⟩)
/-- at one of its two system calls: the one that ends its turn, or the one that closes its window -/
def AtLook (y : St × Word) : Prop := y.2 = W (base + 3929) ∧ y.1.g 0 = 11 ∨ y.2 = W (base + 3950) ∧ y.1.g 0 = 2
/-- **It gets there by its own instructions** -/
theorem Look.ways (D : Dressed head tail l) (ri : Rich rd wr v.rd v.wr) (N : Near v.st y) (g5 : v.st.g 5 = W M) (lt : n < 2 ^ 32) (w : Says v b) (lk : Look v n b) : On l AtLook v := by
  have hb : base = 4194304 := rfl
  have key : ∀ (m : Nat) {v : View}, Rich rd wr v.rd v.wr → Near v.st y → v.st.g 5 = W M → Says v b → Look v n b → (∀ k, k < 4094 → v.ip = W (base + k) → steps_ k ≤ m) → On l AtLook v := fun m => by
    induction m with
    | zero | succ m ih =>
      intro v ri N g5 w lk le
      rcases lk.next D ri N g5 lt w with ⟨ip, g0, _⟩ | ⟨ip, g0, _⟩ | ⟨k, j, o, ip, c, h⟩
      · exact .here (.inl ⟨ip, g0⟩)
      · exact .here (.inr ⟨ip, g0⟩)
      · show Ways _ _ _ _ (v.st, v.ip)
        rw [ip]
        refine .one c fun any => ?_
        obtain ⟨st, k', x, k4, k'4, sm, me, N', g5', lk'⟩ := h any
        have := le k k4 ip
        first
          | omega
          | (refine ⟨_, x, ih (v := { v with st := st, ip := W (base + k') }) ri N' g5' (by unfold Says at w ⊢; rw [show ({ v with st := st, ip := W (base + k') } : View).st.mem = v.st.mem from me]; exact w) lk' fun k2 k24 e => ?_⟩
             have e := congrArg BitVec.toNat e
             have e : (W (base + k')).toNat = (W (base + k2)).toNat := e
             rw [OneCpu.W_nat (by omega), OneCpu.W_nat (by omega)] at e
             obtain rfl : k' = k2 := by omega
             omega)
  exact key 9 ri N g5 w lk fun k _ _ => by unfold steps_; (repeat' split) <;> omega
end

/-! ## Part 2. What is always true -/
section
variable {kn : Nat → Bool} {p : Nat → Prog} {S0 : View}
/-- **What is always true of such a program**, which a stranger or somebody else has started.  `up`: it is awake; `note`: the kernel has noted that something has happened since it slept the last time; `held`: its frames; `b`: its notes, who has knocked at it.  The last number is its lag.
    * `mail`, `data`: it still has to ask for two pages, or for one;
    * `run`: it is on its way to its next call, or to the question who has knocked.  **If it sleeps, nobody has knocked**, and it is inside of `knocks`;
    * `doze`: it has been told that nobody has knocked, and is about to ask for sleep.  If somebody has knocked since, that is noted, and it won't sleep;
    * `looks`: it waits for a message with `msg_wait`, and is awake.  It doesn't matter for this who has knocked -/
inductive Vigil (p : Nat → Prog) (S0 : View) (T : Task) (X : Guest) (up note : Prop) (held b : Nat) : Nat → Prop
  | mail : T.len = 0 → X.box = .shut → X.A = [] → Rts T.v (org S0 X) → On (p X.k).l (AskP 3584 M fun _ => True) T.v → up → held ≤ 5 → Vigil p S0 T X up note held b 2
  | data : T.len = 0 → X.box = .shut → X.A = [] → Rts T.v (P1 (org S0 X)) → On (p X.k).l (AskP 3606 dat fun _ => True) T.v → up → held ≤ 6 → Vigil p S0 T X up note held b 1
  | run : T.len = 0 → X.box = .shut → Rts T.v (P2 (org S0 X)) → On (p X.k).l (Asks (p X.k).rd (p X.k).B X.A) T.v → (up ∨ b = 0 ∧ ∃ z, (p X.k).B X.A (z, W Fn.hear.adr)) → Vigil p S0 T X up note held b 0
  | doze : T.len = 0 → X.box = .shut → Rts T.v (P2 (org S0 X)) → On (p X.k).l (Naps (p X.k).rd (p X.k).B X.A) T.v → (∃ z, (p X.k).B X.A (z, W Fn.hear.adr)) → up → (b ≠ 0 → note) → Vigil p S0 T X up note held b 1
  | looks {z} : X.fn = .wait → Rts T.v (P2 (org S0 X)) → (p X.k).B X.A (z, W Fn.wait.adr) → may (p X.k).rd 8 (z.g Machine.rsp) = true → Near T.v.st z → T.v.st.g 5 = W M → X.n = low (z.g 5) → X.left ≤ X.n → Mail T X.box → Look T.v X.left X.box → up → Vigil p S0 T X up note held b 0
/-- **A process that is such a program**, with its bytes -/
structure Ward (kn : Nat → Bool) (p : Nat → Prog) (S0 : View) (T : Task) (X : Guest) (up note : Prop) (held b n : Nat) : Prop where
  k : kn X.k = true
  /-- who may use its window -/
  only : T.only = X.only
  who : T.sender = X.by_
  few : X.by_ ≤ 16
  part : X.whole = false
  codes : Codes kn p X T.v
  vigil : Vigil p S0 T X up note held b n
variable {T T' : Task} {X : Guest} {u nt u' nt' : Prop} {h h' b b' n : Nat}
theorem Ward.good (V : Ward kn p S0 T X u nt h b n) : Good kn p S0 T X := by
  refine ⟨V.k, V.only, V.who, V.few, by unfold page; rw [V.part]; rfl, V.codes, ?_⟩
  cases V.vigil with
  | mail z o a R w => exact .mail z a o R w
  | data z o a R w => exact .data z a o R w
  | run z o R w => exact .run z o R (w.imp fun _ h => .here h.1)
  | doze z o R w => exact .run z o R (w.imp fun _ h => .here h.1)
  | looks f R b m N g5 nn l w lk => exact .looks f R b m N g5 nn (Nat.lt_of_le_of_lt l (nn ▸ low_lt _)) w lk
/-- **What others do**: they can't put it to sleep or take its frames, and a new bit wakes it, or is noted -/
theorem Ward.still (V : Ward kn p S0 T X u nt h b n) (hu : u → u') (hn : nt → nt') (hh : h' ≤ h) (bell : b' ≠ b → u' ∧ (u → nt')) : Ward kn p S0 T X u' nt' h' b' n := by
  refine ⟨V.k, V.only, V.who, V.few, V.part, V.codes, ?_⟩
  cases V.vigil with
  | mail z o a R w up l => exact .mail z o a R w (hu up) (by omega)
  | data z o a R w up l => exact .data z o a R w (hu up) (by omega)
  | run z o R w up =>
    refine .run z o R w ?_
    by_cases e : b' = b
    · subst e; exact up.imp hu id
    · exact .inl (bell e).1
  | doze z o R w y up nn =>
    refine .doze z o R w y (hu up) fun b0 => ?_
    by_cases e : b' = b
    · subst e; exact hn (nn b0)
    · exact (bell e).2 up
  | looks f R b m N g5 nn l w lk up => exact .looks f R b m N g5 nn l w lk (hu up)
/-- **... and a message may come into its window**, if that is open: then it is where it was, with as many looks left -/
theorem Ward.mailed (Y : Stock kn p) (V : Ward kn p S0 T X u nt h b n) (o : X.box = .open_) {q j : Nat} {m : Nat → BitVec 8} (lt : q < 16) (jl : j ≤ T.len) : Ward kn p S0 (T.deliver q j m) (X.gets q (word (T.deliver q j m).v.st.mem)) u nt h b n := by
  have G := V.good.mailed Y o (m := m) lt jl
  refine ⟨G.k, G.only, G.who, G.few, V.part, G.codes, ?_⟩
  have hM : M = 4325376 := rfl
  have hd : dat / 4096 = 1040 := rfl
  cases V.vigil with
  | mail _ e => rw [o] at e; cases e
  | data _ e => rw [o] at e; cases e
  | run _ e => rw [o] at e; cases e
  | doze _ e => rw [o] at e; cases e
  | looks f R b m' N g5 nn l w lk up =>
    rw [o] at lk w
    have off : ∀ a : Word, a.toNat / 4096 ≠ M / 4096 → (T.deliver q j m).v.st.mem a = T.v.st.mem a := fun a h => if_neg (by rw [w.2.1]; have := w.1; omega)
    exact .looks f R b m' (N.other fun x e => off x (by omega)) g5 nn l ⟨rfl, rfl⟩ (lk.gets rfl rfl rfl) up
/-- it is awake, or nobody has knocked, and it is inside of `knocks` -/
theorem Ward.awake (V : Ward kn p S0 T X u nt h b n) : u ∨ b = 0 ∧ ∃ z, (p X.k).B X.A (z, W Fn.hear.adr) := by
  cases V.vigil with
  | mail _ _ _ _ _ up => exact .inl up
  | data _ _ _ _ _ up => exact .inl up
  | run _ _ _ _ up => exact up
  | doze _ _ _ _ _ up => exact .inl up
  | looks _ _ _ _ _ _ _ _ _ _ up => exact .inl up
theorem Ward.lag (V : Ward kn p S0 T X u nt h b n) : n ≤ 2 ∧ (n ≠ 0 → X.box = .shut ∧ (X.A = [] ∨ n = 1 ∧ ∃ z, (p X.k).B X.A (z, W Fn.hear.adr))) := by
  cases V.vigil with
  | mail _ o a => exact ⟨by decide, fun _ => ⟨o, .inl a⟩⟩
  | data _ o a => exact ⟨by decide, fun _ => ⟨o, .inl a⟩⟩
  | run => exact ⟨by decide, fun h => absurd rfl h⟩
  | doze _ o _ _ z => exact ⟨by decide, fun _ => ⟨o, .inr ⟨rfl, z⟩⟩⟩
  | looks => exact ⟨by decide, fun h => absurd rfl h⟩
/-- **if its window isn't closed for good, it waits for a message with `msg_wait`**, and has as many looks left as it has asked for, or fewer; `w` may be any answer -/
theorem Ward.waiting (Y : Stock kn p) (V : Ward kn p S0 T X u nt h b n) : X.box = .shut ∨ X.fn = .wait ∧ X.left ≤ X.n ∧ ∀ w, w < 2 ^ 32 → Poss p X.k (X.A ++ [⟨.wait, X.n, 0, w⟩]) := by
  cases V.vigil with
  | mail _ o => exact .inl o
  | data _ o => exact .inl o
  | run _ o => exact .inl o
  | doze _ o => exact .inl o
  | @looks z f R b m N g5 nn l w lk up =>
    refine .inr ⟨f, l, fun w lw => ?_⟩
    obtain ⟨_, r'⟩ := returns z (W w)
    have := (Y.able V.k).call .wait b lw r'
    rw [nn]; exact ⟨_, this⟩
/-- there is a state of its compiled code with its calls, unless it hasn't begun -/
theorem Ward.poss (V : Ward kn p S0 T X u nt h b n) : X.A = [] ∨ Poss p X.k X.A := by
  cases V.vigil with
  | mail _ _ a => exact .inl a
  | data _ _ a => exact .inl a
  | run _ _ _ w => exact .inr (has_state (w.imp fun _ h => .here h.1))
  | doze _ _ _ w => exact .inr (has_state (w.imp fun _ h => .here h.1))
  | looks _ _ b => exact .inr ⟨_, b⟩
/-- **At its first moment**: a process that begins with its page, awake, with at most 5 frames -/
theorem Ward.first (Y : Stock kn p) {j : Nat} (k : kn j = true) {m : Nat → BitVec 8} (e : ∀ i x, (p j).l[i]? = some x → (m i).toNat = x) (up : u) (l : h ≤ 5) : Ward kn p S0 (child base m) (fresh j false) u nt h b 2 := by
  have G := Good.born (S0 := S0) Y k e
  refine ⟨G.k, G.only, G.who, G.few, rfl, G.codes, ?_⟩
  exact .mail rfl rfl rfl ⟨rfl, rfl, rfl⟩ (.one (cl (Y.dressed k) 0 rfl) fun _ => ⟨_, rfl, (loops (Y.dressed k)).1.into (by decide) trivial⟩) up l
end

/-! ## Part 3. Steps -/
section
variable {kn : Nat → Bool} {p : Nat → Prog} {Pos : Nat → List Call → Prop} {S0 : View} {N N' : Net} {B B' : Notes} {C C' : Town} {q x : Nat} {e : List Io}
theorem NSteps.trans {C1 C2 : Town} {B1 B2 : Notes} {I O I' O' : List Nat} (h : NSteps kn Pos C B I O C1 B1) (g : NSteps kn Pos C1 B1 I' O' C2 B2) : NSteps kn Pos C B (I ++ I') (O ++ O') C2 B2 := by
  induction g with
  | nil => rw [List.append_nil, List.append_nil]; exact h
  | snoc _ s ih => rw [← List.append_assoc, ← List.append_assoc]; exact .snoc ih s
/-- **What a process can notice of steps of others**: nothing, or that a message has come into its open window, from somebody who may use it -/
def Heard (X X' : Guest) : Prop := X' = X ∨ X.box = .open_ ∧ ∃ q w, ¬ X.bars q ∧ X' = X.gets q w
theorem Heard.trans {X X1 X2 : Guest} (h : Heard X X1) (g : Heard X1 X2) : Heard X X2 := by
  rcases h with rfl | ⟨o, q, w, nb, rfl⟩
  · exact g
  · rcases g with rfl | ⟨o', _⟩
    · exact .inr ⟨o, q, w, nb, rfl⟩
    · cases o'
/-- it has made no call meanwhile, and has as many looks left -/
theorem Heard.same {X X' : Guest} (h : Heard X X') : X'.k = X.k ∧ X'.A = X.A ∧ X'.only = X.only ∧ X'.n = X.n ∧ X'.left = X.left ∧ X'.fn = X.fn ∧ (X'.box = .shut ↔ X.box = .shut) := by
  rcases h with rfl | ⟨o, q, w, nb, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, Iff.rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, ⟨fun h => (by cases h), fun h => by rw [o] at h; cases h⟩⟩
/-- what has come is its word -/
theorem Good.full {T : Task} {X : Guest} {w : Nat} (G : Good kn p S0 T X) (o : X.box = .full w) : word T.v.st.mem = w := by
  have m : ∀ {T : Task}, Mail T X.box → word T.v.st.mem = w := fun h => by rw [o] at h; exact h.2
  cases G.life with
  | mail _ _ b => rw [o] at b; cases b
  | data _ _ b => rw [o] at b; cases b
  | run _ b => rw [o] at b; cases b
  | waits _ _ _ _ _ _ _ w => exact m w
  | takes _ _ _ _ _ _ w => exact m w.mail
  | looks _ _ _ _ _ _ _ _ w => exact m w
/-- **Steps of somebody else**, known or not, are steps of the machine of calls, and change nothing for `q`, or a message has come into its window -/
theorem _root_.Many.NBy.noted (Y : Stock kn p) (ro : ∀ a, S0.wr a = false) {T : Task} {X : Guest} {u nt : Prop} {h b n : Nat} (F : N.Few 16) (Ft : B.Fit N) (m : Matches kn p S0 N C) (g : NBy x N B e N' B') (ne : x ≠ q) (t : N q = some T) (c : C q = some (.known X)) (V : Ward kn p S0 T X u nt h b n) :
    ∃ C' T' X', NSteps kn (Poss p) C B (read e) (written e) C' B' ∧ Matches kn p S0 N' C' ∧ N' q = some T' ∧ C' q = some (.known X') ∧ Heard X X' ∧ Ward kn p S0 T' X' u nt h b n := by
  induction g with
  | nil => exact ⟨_, T, X, .nil, m, t, c, .inl rfl, V⟩
  | snoc g1 g ih =>
    obtain ⟨C1, T1, X1, s, m1, t1, c1, h1, V1⟩ := ih
    obtain ⟨F1, F2⟩ := g1.acts.fit Ft F
    have lt := (Pact.few_act (Nat.le_refl _) F2 g.1).1
    obtain ⟨C2, st, m2, k⟩ := m1.step Y ro lt g.1
    have ss := s.snoc ⟨st, k F2 F1 g.2⟩
    rw [← read_app, ← written_app] at ss
    have is := m2 q
    rcases st.notices ne c1 with e1 | ⟨o, nb, w, e1⟩ <;> rw [e1] at is <;> rcases g.1.others ne t1 with e2 | ⟨_, l0, j, mm, jl, e2⟩ <;> rw [e2] at is
    · exact ⟨C2, T1, X1, ss, m2, e2, e1.trans c1, h1, V1⟩
    · rw [c1] at is
      cases is with
      | known G =>
        rcases V1.good.win Y with ⟨z, _⟩ | ⟨o, _⟩
        · omega
        · rcases G.win Y with ⟨_, n⟩ | ⟨_, z, _⟩
          · exact absurd o n
          · cases z
    · cases is with
      | known G =>
        rcases G.win Y with ⟨z, _⟩ | ⟨z, _⟩
        · rcases V1.good.win Y with ⟨_, n⟩ | ⟨_, z', _⟩
          · exact absurd o n
          · omega
        · cases z
    · cases is with
      | known G =>
        have := G.full rfl
        subst this
        exact ⟨C2, _, _, ss, m2, e2, e1, h1.trans (.inr ⟨o, _, _, nb, rfl⟩), V1.mailed Y o lt jl⟩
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
    fun c v => ⟨V.k, V.only, V.who, V.few, V.part, c, v⟩
  cases V.vigil with
  | mail z o A0 R w _ l =>
    rcases way_opn t C0 w g with h | ⟨_, _, st, ip, e, k, w2⟩
    · exact absurd (D.calls C0 h.1 (by decide +kernel) (by decide +kernel)) nc
    · exact ⟨_, e, mk (go_ (.inl R) k) (.mail z o A0 R w2 (hu up) (by omega))⟩
  | data z o A0 R w _ l =>
    rcases way_opn t C0 w g with h | ⟨_, _, st, ip, e, k, w2⟩
    · exact absurd (D.calls C0 h.1 (by decide +kernel) (by decide +kernel)) nc
    · exact ⟨_, e, mk (go_ (.inr (.inl R)) k) (.data z o A0 R w2 (hu up) (by omega))⟩
  | run z o R w _ =>
    rcases way_opn t C0 w g with h | ⟨_, _, st, ip, e, k, w2⟩
    · exact absurd (Many.Library.AtCall.calls D C0 h.1) nc
    · exact ⟨_, e, mk (go_ (.inr (.inr R)) k) (.run z o R w2 (.inl (hu up)))⟩
  | doze z o R w y _ nn =>
    rcases way_opn t C0 w g with h | ⟨_, _, st, ip, e, k, w2⟩
    · exact absurd (Many.Library.AtCall.calls D C0 h.1) nc
    · exact ⟨_, e, mk (go_ (.inr (.inr R)) k) (.doze z o R w2 y (hu up) fun h => hn (nn (by rwa [hw] at h)))⟩
  | looks f R b m N g5 nn l w lk up =>
    have ri := rich (Y.able V.k) R
    have cs : ∀ {k}, k < 4094 → T.v.ip = W (base + k) → sk head tail k = some 0xcd → sk head tail (k + 1) = some 0x80 → T.v.calls := fun lt ip e0 e1 => D.calls C0 ip e0 e1
    rcases lk.next D ri N g5 (Nat.lt_of_le_of_lt l (nn ▸ low_lt _)) (says_of_mail w) with ⟨ip, _⟩ | ⟨ip, _⟩ | ⟨k, j, o, ip, c, h⟩
    · exact absurd (cs (by decide) ip (by decide +kernel) (by decide +kernel)) nc
    · exact absurd (cs (by decide) ip (by decide +kernel) (by decide +kernel)) nc
    · obtain ⟨_, rfl, any, st, ip', x, e⟩ := g.opn t (codeL_next C0 (by rw [ip]; exact c))
      obtain ⟨st', k', x', _, _, _, me, N', g5', lk'⟩ := h any
      cases x.symm.trans x'
      refine ⟨_, e, mk (go_ (.inr (.inr R)) fun a _ => by rw [me]) (.looks f R b m N' g5' nn l ?_ lk' (hu up))⟩
      generalize X.box = b at w ⊢
      cases b with
      | shut => exact w
      | open_ => exact ⟨w.1, w.2.1, me ▸ w.2.2⟩
      | full _ => exact ⟨w.1, me ▸ w.2⟩
theorem nb_free {S : View} {x : Word} (h : x.toNat / 4096 ≠ base / 4096) : (nb S).rd x = false := decide_eq_false h
/-- **What a call of the kernel means for such a program**: it was `X`, with the lag `n`, and then it is `X'`, with the lag `n'`.  `P` is its program
    * `less`: the call was for a page, which has been given, or for sleep: then the lag is smaller, and nothing else has changed;
    * `nobody`: it has asked who has knocked, and nobody had: then it asks for sleep next;
    * `opens`, `looks`: it waits with `msg_wait`, and has opened its window; or it has had its turn, and then a look less is left;
    * `did`: a call of the compiled code is complete.  If this was `msg_wait`, and nothing had come, then no look was left.  If that was the question who has knocked, the answer was what its notes were; if not, they have lost no bit.  And if it has named somebody who may use its window, the answer is 0, or **nobody has this number** -/
inductive Went (P : Prog) (a b : Sight) (q : Nat) (X : Guest) (n : Nat) (X' : Guest) (n' : Nat) : Prop
  | less : X' = X → X.box = .shut → b.who q = a.who q → n = n' + 1 → Went P a b q X n X' n'
  | nobody : X' = X → X.box = .shut → a.who q = 0 → (∃ z, P.B X.A (z, W Fn.hear.adr)) → Went P a b q X n X' n'
  | opens {m} : n = 0 → n' = 0 → X.box = .shut → X' = X.waits m → b.who q = a.who q → (∀ w, w < 2 ^ 32 → ∃ z, P.B (X.A ++ [⟨.wait, m, 0, w⟩]) z) → Went P a b q X n X' n'
  | looks : n = 0 → n' = 0 → X.box ≠ .shut → X.left ≠ 0 → X' = { X with left := X.left - 1 } → b.who q = a.who q → Went P a b q X n X' n'
  | did {c} : n = 0 → n' = 0 → X'.A = X.A ++ [c] → X'.box = .shut → (X.box = .open_ → X.left = 0) → (c.fn = .hear ∧ c.r = a.who q ∨ c.fn ≠ .hear ∧ ∀ i, (a.who q).testBit i = true → (b.who q).testBit i = true) → (X.box ≠ .shut ↔ c.fn = .wait) → (c.fn = .only → c.r = 0 ∨ a.net c.a = none) → (∃ z, P.B X'.A z) → Went P a b q X n X' n'
set_option maxHeartbeats 1000000 in
/-- **Its own calls of the kernel** -/
theorem Ward.calls (Y : Stock kn p) (only : ∀ {k}, kn k = true → Clerk (p k)) (m : Matches kn p S0 a.net C) (F : a.net.Few 16) (Ft : a.who.Fit a.net) (t : a.net q = some T) (c : C q = some (.known X)) (V : Ward kn p S0 T X (a.up q) (a.note q) (a.held q) (a.who q) n)
    (cs : T.v.calls) (g : Step a.net q e b.net) (Mk : Marks q T a.toMoment b.toMoment) (hd : Heed a.net q b.net a.who b.who) (nm : T.v.st.g 0 = 14 → a.net (arg T.v 5) ≠ none → ∃ T', b.net q = some T' ∧ T'.v.st.g 0 = 0) :
    ∃ i o C' T' X' n', NStep kn (Poss p) C a.who q i o C' b.who ∧ Matches kn p S0 b.net C' ∧ b.net q = some T' ∧ C' q = some (.known X') ∧ X'.k = X.k ∧ Ward kn p S0 T' X' (b.up q) (b.note q) (b.held q) (b.who q) n' ∧ Went (p X.k) a b q X n X' n' := by
  have D := Y.dressed V.k
  have H := Y.able V.k
  have C0 := V.good.code
  have O : Clerk (p X.k) := only V.k
  have kw := V.good.known Y
  have bw : (W base).toNat = 4194304 := by decide
  have pgM : M / 4096 = 1056 := rfl
  have pgd : dat / 4096 = 1040 := rfl
  have wM : (W M).toNat = 4325376 := by decide
  have wd_ : (W dat).toNat = 4259840 := by decide
  have oe : org S0 X = nb S0 := by unfold org; rw [V.part]; rfl
  have here : (org S0 X).rd (W base) = true := by rw [oe]; exact decide_eq_true (by rw [bw]; rfl)
  have lt16 : q < 16 := Classical.byContradiction fun h => by rw [F q (by omega)] at t; cases t
  -- nothing that can be seen
  have quiet : ∀ {T' : Task} {n'}, X.box = .shut → b.net = a.net.put q (some T') → b.who = a.who → Ward kn p S0 T' X (b.up q) (b.note q) (b.held q) (b.who q) n' → (n = n' + 1 ∨ a.who q = 0 ∧ ∃ z, (p X.k).B X.A (z, W Fn.hear.adr)) →
      ∃ i o C' T' X' n', NStep kn (Poss p) C a.who q i o C' b.who ∧ Matches kn p S0 b.net C' ∧ b.net q = some T' ∧ C' q = some (.known X') ∧ X'.k = X.k ∧ Ward kn p S0 T' X' (b.up q) (b.note q) (b.held q) (b.who q) n' ∧ Went (p X.k) a b q X n X' n' :=
    fun {T' n'} bx e w V' k => ⟨[], [], C.set q (some (.known X)), T', X, n', ⟨.own c .stay, by rw [w]; exact .other c set_same (.inl rfl)⟩, by rw [e]; exact m.put (.known V'.good), by rw [e]; exact put_same, set_same, rfl, V', k.elim (fun k => .less rfl bx (by rw [w]) k) fun k => .nobody rfl bx k.1 k.2⟩
  have mk : ∀ {v : View} {n'}, Codes kn p X v → Vigil p S0 ⟨v, T.at_, T.len, T.only⟩ X (b.up q) (b.note q) (b.held q) (b.who q) n' → Ward kn p S0 ⟨v, T.at_, T.len, T.only⟩ X (b.up q) (b.note q) (b.held q) (b.who q) n' :=
    fun c v => ⟨V.k, V.only, V.who, V.few, V.part, c, v⟩
  cases V.vigil with
  | mail z o A0 R w up l =>
    have h := Piped.On.at_call C0 cs w
    have g0 : T.v.st.g 0 = 1 := h.2.1
    have a5 : arg T.v 5 = M := arg_W h.2.2.1 (by decide)
    have up := (Mk.self (by rw [g0]; decide) (by rw [g0]; decide)).1
    obtain ⟨gr, hl⟩ := Mk.page g0 (by rw [a5]; decide) (by rw [show T.v.st.g 5 = W M from h.2.2.1, show T.v.rd = _ from R.1, oe]; exact nb_free (by rw [wM]; decide))
      ⟨W base, by rw [bw]; decide, by rw [bw, a5]; decide, by rw [show T.v.rd = _ from R.1]; exact here⟩ (.inl (by show a.held q + 1 ≤ 12; omega))
    have hl : b.held q ≤ a.held q + 1 := hl
    obtain ⟨_, ⟨_, e⟩ | ⟨r, r0, e⟩⟩ := g.call1 t cs g0
    · rw [page_is h (by decide)] at e
      refine quiet o e (heed_plain t kw (plain_ g0 (by decide)) hd) (mk (Codes.keep Y V.k V.codes (page_off (v := T.v.back 0) (by decide))) (.data z o A0 (rts_page (rts_back R)) ?_ up (by omega))) (.inl rfl)
      show Ways _ _ _ _ (_, T.v.ip + 2)
      rw [ip2 h.1]
      exact (loops D).1.out rfl fun fl => (loops D).2.into (by decide) trivial
    · exact (granted gr r0 e).elim
  | data z o A0 R w up l =>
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
      refine quiet o e (heed_plain t kw (plain_ g0 (by decide)) hd) (mk (Codes.keep Y V.k V.codes (page_off (v := T.v.back 0) (by decide))) (.run z o R2 ?_ (.inl up))) (.inl rfl)
      show Ways _ _ _ _ (_, T.v.ip + 2)
      rw [ip2 h.1, A0]
      exact (loops D).2.out rfl fun fl => begins_ask O D H (rich H R2) fun a e => if_pos e
    · exact (granted gr r0 e).elim
  | doze z0 o R w z up nn =>
    obtain ⟨⟨y, f, B1, r8, Nr, h⟩, g0⟩ := Piped.On.at_call C0 cs w
    dsimp only at g0 Nr
    have no : ∀ {v : Word}, T.v.st.g 0 = v → v ≠ 10 → False := fun h n => n (h.symm.trans g0)
    obtain ⟨_, r, _, e⟩ := g.call10 t cs g0
    have hw := heed_plain t kw (plain_ g0 (by decide)) hd
    have cf := O B1
    cases f with
    | hear =>
      rcases h with ⟨_, h⟩ | ⟨ip, _⟩
      · exact (no h (by decide)).elim
      refine quiet o e hw (mk V.codes (.run z0 o (rts_back R) (nap_ask D r8 Nr B1 ip r) ?_)) (.inl rfl)
      by_cases b0 : b.who q = 0
      · exact .inr ⟨b0, z⟩
      · exact .inl (Mk.nap g0 (nn (by rwa [hw] at b0)))
    | put => exact (no h.2.1 (by decide)).elim
    | knock => exact (no h.2.1 (by decide)).elim
    | whom => exact (no h.2 (by decide)).elim
    | only => exact (no h.2.1 (by decide)).elim
    | wait => exact (no h.2.1 (by decide)).elim
    | send => exact (no h.2.1 (by decide)).elim
    | _ => cases cf
  | @looks y fn R B r8 Nr g5 nn l w lk up =>
    have ri := rich H R
    have bx : X.box ≠ .shut := fun h => by rw [h] at w; exact w
    rcases Piped.On.at_call C0 cs (lk.ways D ri Nr g5 (Nat.lt_of_le_of_lt l (nn ▸ low_lt _)) (says_of_mail w)) with ⟨ip, g0⟩ | ⟨ip, g0⟩ <;> dsimp only at ip g0
    · -- it has had its turn
      have hw := heed_plain t kw (plain_ g0 (by decide)) hd
      have up := (Mk.self (by rw [g0]; decide) (by rw [g0]; decide)).1
      obtain ⟨_, e⟩ := g.call11 t cs g0
      have lk : X.left ≠ 0 ∧ T.v.st.g 3 = W (X.left - 1) := by
        have ne : ∀ {k}, k < 4094 → k ≠ 3929 → T.v.ip ≠ W (base + k) := fun {k} lt n e => by
          have hb : base = 4194304 := rfl
          have e := congrArg BitVec.toNat (ip.symm.trans e)
          rw [OneCpu.W_nat (by omega), OneCpu.W_nat (by omega)] at e; omega
        rcases lk.next D ri Nr g5 (Nat.lt_of_le_of_lt l (nn ▸ low_lt _)) (says_of_mail w) with ⟨_, _, g3, l0⟩ | ⟨ip, _⟩ | ⟨k, j, o, ip', c', _⟩
        · exact ⟨l0, g3⟩
        · exact absurd ip (ne (by decide) (by decide))
        · exact absurd (Solo.View.calls_next cs) (by rw [codeL_next C0 (by rw [ip']; exact c')]; nofun)
      have V' : Ward kn p S0 ⟨T.v.back (W T.sender), T.at_, T.len, T.only⟩ { X with left := X.left - 1 } (b.up q) (b.note q) (b.held q) (b.who q) 0 :=
        ⟨V.k, V.only, V.who, V.few, V.part, V.codes, .looks (z := y) fn R B r8 (Solo.Hosted.Near.set Nr 0 (W T.sender) (by decide)) g5 nn (Nat.le_trans (Nat.sub_le _ _) l) (by
          show Mail _ X.box
          generalize X.box = b at w ⊢
          cases b with
          | shut => exact w
          | open_ => exact w
          | full _ => exact w) (.look (ip2 ip) lk.2) up⟩
      exact ⟨_, _, _, _, _, 0, ⟨.own c (.looks fn bx lk.1), by rw [hw]; exact .other c set_same (.inl rfl)⟩, by rw [e]; exact m.put (.known V'.good), by rw [e]; exact put_same, set_same, rfl, V', .looks rfl rfl bx lk.1 rfl (by rw [hw])⟩
    · -- it closes its window
      have hw := heed_plain t kw (plain_ g0 (by decide)) hd
      have up := (Mk.self (by rw [g0]; decide) (by rw [g0]; decide)).1
      have lk : T.v.st.g 4 = 0 ∧ (X.left = 0 ∨ Come X.box) := by
        have ne : ∀ {k}, k < 4094 → k ≠ 3950 → T.v.ip ≠ W (base + k) := fun {k} lt n e => by
          have hb : base = 4194304 := rfl
          have e := congrArg BitVec.toNat (ip.symm.trans e)
          rw [OneCpu.W_nat (by omega), OneCpu.W_nat (by omega)] at e; omega
        rcases lk.next D ri Nr g5 (Nat.lt_of_le_of_lt l (nn ▸ low_lt _)) (says_of_mail w) with ⟨ip, _⟩ | ⟨_, _, g4, h⟩ | ⟨k, j, o, ip', c', _⟩
        · exact absurd ip (ne (by decide) (by decide))
        · exact ⟨g4, h⟩
        · exact absurd (Solo.View.calls_next cs) (by rw [codeL_next C0 (by rw [ip']; exact c')]; nofun)
      obtain ⟨g4, h⟩ := lk
      have a5 : arg T.v 5 = M := arg_W g5 (by decide)
      have a4 : arg T.v 4 = 0 := by unfold arg; rw [g4]; rfl
      obtain ⟨_, e⟩ := g.call2 t cs g0 (by rw [a5]; decide) (by rw [a5]; decide) (by rw [a4]; decide)
      rw [a5, a4] at e
      obtain ⟨x, wo, bn⟩ : ∃ x, word T.v.st.mem = x ∧ (X.box = .full x ∨ X.box = .open_ ∧ x = none_) := by
        rcases says_of_mail w with ⟨o, w⟩ | o
        · exact ⟨_, w, .inr ⟨o, rfl⟩⟩
        · exact ⟨_, rfl, .inl o⟩
      have w' := wait_ask O D H ri r8 Nr B ip g5 wo
      rw [← nn] at w'
      have V' : Ward kn p S0 (T.opened (T.v.back 0) M 0) { X.did ⟨.wait, X.n, 0, x % 2 ^ 32⟩ with by_ := 16 } (b.up q) (b.note q) (b.held q) (b.who q) 0 :=
        ⟨V.k, V.only, sender_opened _ _ _ _, Nat.le_refl _, V.part, V.codes, .run rfl rfl R w' (.inl up)⟩
      have ps : Poss p X.k (X.A ++ [⟨.wait, X.n, 0, x % 2 ^ 32⟩]) := has_state (w'.imp fun _ h => .here h.1)
      refine ⟨_, _, _, _, _, 0, ⟨.own c (.waited fn bn (wo ▸ word_lt _) (fun e => h.resolve_right fun ⟨w1, e1, n1⟩ => ?_) ps), by rw [hw]; exact .other c set_same (.inr ⟨_, rfl, by nofun, by nofun⟩)⟩, by rw [e]; exact m.put (.known V'.good), by rw [e]; exact put_same, set_same, rfl, V', .did rfl rfl rfl rfl (fun o => h.resolve_right fun ⟨_, e1, _⟩ => by rw [o] at e1; cases e1) (.inr ⟨by nofun, fun i h => by rw [hw]; exact h⟩) ⟨fun _ => rfl, fun _ => bx⟩ nofun ps⟩
      rcases bn with b | ⟨b, _⟩ <;> rw [b] at e1 <;> cases e1
      exact n1 e
  | run z o R w up =>
    obtain ⟨⟨y, f, B1, r8, Nr, h⟩, n10⟩ := Piped.On.at_call C0 cs w
    dsimp only at n10 Nr
    have ri := rich H R
    have did : ∀ {v : View} {c : Call}, Rts v (P2 (org S0 X)) → Codes kn p X v → On (p X.k).l (Asks (p X.k).rd (p X.k).B (X.A ++ [c])) v → b.up q → Ward kn p S0 ⟨v, T.at_, T.len, T.only⟩ (X.did c) (b.up q) (b.note q) (b.held q) (b.who q) 0 :=
      fun R C w u => ⟨V.k, V.only, V.who, V.few, V.part, C, .run z rfl R w (.inl u)⟩
    have st : ∀ {v : View} {c : Call}, On (p X.k).l (Asks (p X.k).rd (p X.k).B (X.A ++ [c])) v → Poss p X.k (X.A ++ [c]) := fun w => has_state (w.imp fun _ h => .here h.1)
    have cf := O B1
    cases f with
    | put =>
      obtain ⟨ip, g0, g5⟩ := h
      dsimp only at ip g0 g5
      have hw := heed_plain t kw (plain_ g0 (by decide)) hd
      obtain ⟨_, e⟩ := g.call7 t cs g0
      have up := (Mk.self (by rw [g0]; decide) (by rw [g0]; decide)).1
      have w' := put_ask O D H ri r8 Nr B1 ip
      have V' := did (rts_back R) V.codes w' up
      exact ⟨_, _, _, _, _, 0, ⟨.own c (.put o (low_lt (y.g 5)) (st w')), by rw [hw]; exact .other c set_same (.inr ⟨_, rfl, by nofun, by nofun⟩)⟩, by rw [e]; exact m.put (.known V'.good), by rw [e]; exact put_same, set_same, rfl, V', .did rfl rfl rfl rfl (fun e => by rw [o] at e; cases e) (.inr ⟨by nofun, fun i h => by rw [hw]; exact h⟩) ⟨fun h => absurd o h, nofun⟩ nofun (st w')⟩
    | knock =>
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
        refine ⟨_, _, _, _, _, 0, ⟨.own c (.knocks o (low_lt (y.g 5)) (.inl rfl) (st (w' 0 (.inl rfl)))), ?_⟩, by rw [e]; exact m.put (.known (V' 0 (.inl rfl)).good), by rw [e]; exact put_same, set_same, rfl, V' 0 (.inl rfl), .did rfl rfl rfl rfl (fun e => by rw [o] at e; cases e) (.inr ⟨by nofun, fun i h => ?_⟩) ⟨fun h => absurd o h, nofun⟩ nofun (st (w' 0 (.inl rfl)))⟩
        · rw [hb, a5]; rw [a5] at to
          exact .knocks c (fun h => by rw [h, to] at it; cases it) rfl
        · rw [hb]; show (Notes.put _ _ _ q).testBit i = true
          unfold Notes.put; split
          · rename_i h'; rw [← h', bit_or, h]; rfl
          · exact h
      | @knocks_not T1 t' _ _ to e =>
        cases t.symm.trans t'
        have e : b.net = a.net.put q (some ⟨T.v.back (W 4), T.at_, T.len, T.only⟩) := e
        refine ⟨_, _, _, _, _, 0, ⟨.own c (.knocks o (low_lt (y.g 5)) (.inr rfl) (st (w' 4 (.inr rfl)))), ?_⟩, by rw [e]; exact m.put (.known (V' 4 (.inr rfl)).good), by rw [e]; exact put_same, set_same, rfl, V' 4 (.inr rfl), .did rfl rfl rfl rfl (fun e => by rw [o] at e; cases e) (.inr ⟨by nofun, fun i h => by rw [hb]; exact h⟩) ⟨fun h => absurd o h, nofun⟩ nofun (st (w' 4 (.inr rfl)))⟩
        rw [a5] at to; rw [hb]
        refine .knocks_not c ?_ rfl
        rw [to] at it; generalize C (low (y.g 5)) = z at it; cases it; rfl
      | asks t' _ r => cases t.symm.trans t'; exact absurd (g0.symm.trans r) (by decide)
      | quits t' _ r => cases t.symm.trans t'; exact absurd (g0.symm.trans r) (by decide)
      | other t' _ h => cases t.symm.trans t'; exact absurd g0 (h cs).2.1
      | strange t' nk => cases t.symm.trans t'; exact absurd kw nk
    | hear =>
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
          exact quiet o e (funext fun x => by rw [hb]; show Notes.put _ _ _ x = _; unfold Notes.put; split; (rename_i h; rw [h, n0]); rfl) (mk V.codes (.doze z o (rts_back R) (doze_naps D r8 Nr B1 ip) ⟨y, B1⟩ up fun h => absurd bq h)) (.inr ⟨n0, y, B1⟩)
        · have w' := hear_ask O D H ri r8 Nr B1 ip n0 (Ft q).1
          have V' := did (rts_back R) V.codes w' up
          exact ⟨_, _, _, _, _, 0, ⟨.own c (.called o n0 (Ft q).1 (st w')), by rw [hb]; exact .called c n0 rfl⟩, by rw [e]; exact m.put (.known V'.good), by rw [e]; exact put_same, set_same, rfl, V', .did rfl rfl rfl rfl (fun e => by rw [o] at e; cases e) (.inl ⟨rfl, rfl⟩) ⟨fun h => absurd o h, nofun⟩ nofun (st w')⟩
      | knocks t' _ r => cases t.symm.trans t'; exact absurd (g0.symm.trans r) (by decide)
      | knocks_not t' _ r => cases t.symm.trans t'; exact absurd (g0.symm.trans r) (by decide)
      | quits t' _ r => cases t.symm.trans t'; exact absurd (g0.symm.trans r) (by decide)
      | other t' _ h => cases t.symm.trans t'; exact absurd g0 (h cs).2.2
      | strange t' nk => cases t.symm.trans t'; exact absurd kw nk
    | whom =>
      obtain ⟨ip, g0⟩ := h
      dsimp only at ip g0
      have hw := heed_plain t kw (plain_ g0 (by decide)) hd
      obtain ⟨_, e⟩ := g.call11 t cs g0
      rw [V.who] at e
      have up := (Mk.self (by rw [g0]; decide) (by rw [g0]; decide)).1
      have w' := whom_ask O D H ri r8 Nr B1 ip (n := X.by_) (by have := V.few; omega)
      have V' := did (rts_back R) V.codes w' up
      exact ⟨_, _, _, _, _, 0, ⟨.own c (.asks o (st w')), by rw [hw]; exact .other c set_same (.inr ⟨_, rfl, by nofun, by nofun⟩)⟩, by rw [e]; exact m.put (.known V'.good), by rw [e]; exact put_same, set_same, rfl, V', .did rfl rfl rfl rfl (fun e => by rw [o] at e; cases e) (.inr ⟨by nofun, fun i h => by rw [hw]; exact h⟩) ⟨fun h => absurd o h, nofun⟩ nofun (st w')⟩
    | only =>
      obtain ⟨ip, g0, g5⟩ := h
      dsimp only at ip g0 g5
      have hw := heed_plain t kw (plain_ g0 (by decide)) hd
      have lc := low_lt (y.g 5)
      have a5 : arg T.v 5 = low (y.g 5) := arg_W g5 (by omega)
      have up := (Mk.self (by rw [g0]; decide) (by rw [g0]; decide)).1
      have w' : ∀ n, n = 0 ∨ n = 4 → On (p X.k).l (Asks (p X.k).rd (p X.k).B (X.A ++ [⟨.only, low (y.g 5), 0, n⟩])) (T.v.back (W n)) := fun n l => only_ask O D H ri r8 Nr B1 ip l
      obtain ⟨_, e | ⟨l16, e⟩⟩ := g.call14 t cs g0
      · rw [a5] at e
        have V' : Ward kn p S0 ⟨T.v.back (W 0), T.at_, T.len, min (low (y.g 5)) 16⟩ { X.did ⟨.only, low (y.g 5), 0, 0⟩ with only := min (low (y.g 5)) 16 } (b.up q) (b.note q) (b.held q) (b.who q) 0 :=
          ⟨V.k, rfl, V.who, V.few, V.part, V.codes, .run z rfl R (w' 0 (.inl rfl)) (.inl up)⟩
        exact ⟨_, _, _, _, _, 0, ⟨.own c (.admits o lc (st (w' 0 (.inl rfl)))), by rw [hw]; exact .other c set_same (.inr ⟨_, rfl, by nofun, by nofun⟩)⟩, by rw [e]; exact m.put (.known V'.good), by rw [e]; exact put_same, set_same, rfl, V', .did rfl rfl rfl rfl (fun e => by rw [o] at e; cases e) (.inr ⟨by nofun, fun i h => by rw [hw]; exact h⟩) ⟨fun h => absurd o h, nofun⟩ (fun _ => .inl rfl) (st (w' 0 (.inl rfl)))⟩
      · -- nobody is there
        have gone : a.net (low (y.g 5)) = none := Classical.byContradiction fun h => by
          obtain ⟨T', t', r0⟩ := nm g0 (by rw [a5]; exact h)
          rw [e, put_same] at t'; cases t'
          have r0 : (T.v.back 4).st.g 0 = 0 := r0
          rw [show (T.v.back 4).st.g 0 = 4 from BitVec.setWidth_eq _] at r0; exact absurd r0 (by decide)
        have V' := did (rts_back R) V.codes (w' 4 (.inr rfl)) up
        rw [a5] at l16
        exact ⟨_, _, _, _, _, 0, ⟨.own c (.admits_not o l16 (st (w' 4 (.inr rfl)))), by rw [hw]; exact .other c set_same (.inr ⟨_, rfl, by nofun, by nofun⟩)⟩, by rw [e]; exact m.put (.known V'.good), by rw [e]; exact put_same, set_same, rfl, V', .did rfl rfl rfl rfl (fun e => by rw [o] at e; cases e) (.inr ⟨by nofun, fun i h => by rw [hw]; exact h⟩) ⟨fun h => absurd o h, nofun⟩ (fun _ => .inr gone) (st (w' 4 (.inr rfl)))⟩
    | wait =>
      obtain ⟨ip, g0, g5, g4, g3, wo⟩ := h
      dsimp only at ip g0 g5 g4 g3 wo
      have hw := heed_plain t kw (plain_ g0 (by decide)) hd
      have up := (Mk.self (by rw [g0]; decide) (by rw [g0]; decide)).1
      have a5 : arg T.v 5 = M := arg_W g5 (by decide)
      have a4 : arg T.v 4 = 1 := by unfold arg; rw [g4]; rfl
      obtain ⟨_, e⟩ := g.call2 t cs g0 (by rw [a5]; decide) (by rw [a5]; decide) (by rw [a4]; decide)
      rw [a5, a4] at e
      have ps : ∀ w, w < 2 ^ 32 → Poss p X.k (X.A ++ [⟨.wait, low (y.g 5), 0, w⟩]) := fun w l => (let ⟨_, r'⟩ := returns y (W w); ⟨_, H.call .wait B1 l r'⟩)
      have V' : Ward kn p S0 (T.opened (T.v.back 0) M 1) (X.waits (low (y.g 5))) (b.up q) (b.note q) (b.held q) (b.who q) 0 :=
        ⟨V.k, V.only, sender_opened _ _ _ _, Nat.le_refl _, V.part, V.codes, .looks (z := y) rfl R B1 r8 (Solo.Hosted.Near.set Nr 0 (0 : Word) (by decide)) g5 rfl (Nat.le_refl _) ⟨rfl, rfl, wo⟩ (.ask (ip2 ip) g3) up⟩
      exact ⟨_, _, _, _, _, 0, ⟨.own c (.waits o (low_lt _) ps), by rw [hw]; exact .other c set_same (.inl rfl)⟩, by rw [e]; exact m.put (.known V'.good), by rw [e]; exact put_same, set_same, rfl, V', .opens rfl rfl o rfl (by rw [hw]) ps⟩
    | send =>
      obtain ⟨ip, g0, g5, g4, g3, wo⟩ := h
      dsimp only at ip g0 g5 g4 g3 wo
      have hw := heed_plain t kw (plain_ g0 (by decide)) hd
      have up := (Mk.self (by rw [g0]; decide) (by rw [g0]; decide)).1
      have l5 := low_lt (y.g 5)
      have l4 := low_lt (y.g 4)
      have a5 : arg T.v 5 = low (y.g 5) := arg_W g5 (by omega)
      have a4 : arg T.v 4 = M := arg_W g4 (by decide)
      have a3 : arg T.v 3 = 1 := by unfold arg; rw [g3]; rfl
      have hM : M = 4325376 := rfl
      have w' : ∀ v : Word, v.toNat < 100 → On (p X.k).l (Asks (p X.k).rd (p X.k).B (X.A ++ [⟨.send, low (y.g 5), low (y.g 4), v.toNat⟩])) (T.v.back v) := fun v l => send_ask O D H ri r8 Nr B1 ip l
      have me := fun (v : Word) l => did (rts_back (a := v) R) V.codes (w' v l) up
      have can : ∀ i, i < 8 → T.v.rd (W (M + i)) = true := fun i l => (ri.m _ (by rw [OneCpu.W_nat (by omega)]; omega)).1
      have tl : ∀ {C' : Town} {v : Word}, C' q = some (.known (X.did ⟨.send, low (y.g 5), low (y.g 4), v.toNat⟩)) → Tell C q C' a.who b.who := fun h => by rw [hw]; exact .other c h (.inr ⟨_, rfl, by nofun, by nofun⟩)
      have wn : ∀ (v : Word), v.toNat < 100 → Went (p X.k) a b q X 0 (X.did ⟨.send, low (y.g 5), low (y.g 4), v.toNat⟩) 0 := fun v l => .did rfl rfl rfl rfl (fun e => by rw [o] at e; cases e) (.inr ⟨by nofun, fun i h => by rw [hw]; exact h⟩) ⟨fun h => absurd o h, nofun⟩ nofun (st (w' v l))
      obtain ⟨_, v, al, h⟩ := g.post t cs g0 z a3
      rw [a5, a4] at h
      have a0 : v ≠ 0 → v.toNat ≠ 0 := fun n h => n (BitVec.eq_of_toNat_eq h)
      have it := m (low (y.g 5))
      rcases h with ⟨Rr, j, ne, to, nb, l0, h, e⟩ | ⟨n0, no, e⟩
      · have bq : b.net q = some ⟨T.v.back v, T.at_, T.len, T.only⟩ := by rw [e, put_ne (Ne.symm ne)]; exact put_same
        rw [to] at it
        generalize ex : C (low (y.g 5)) = cx at it
        cases it with
        | wild => exact ⟨_, _, _, _, _, 0, ⟨.own c (.sends_not o (.inr fun Z e => by rw [ex] at e; cases e) l4 (fun _ => ⟨ne, ex⟩) al (st (w' v al))), tl set_same⟩, by rw [e]; exact (m.put (.known (me v al).good)).keep (by rw [set_ne ne, ex]; exact .wild), bq, set_same, rfl, me v al, wn v al⟩
        | @known _ Z G2 =>
          rcases G2.win Y with ⟨z, _⟩ | ⟨bo, _, at_, wr⟩
          · omega
          obtain ⟨rfl, rfl⟩ : v = 0 ∧ j = 1 := by
            rcases h with h | ⟨_, _, h | h⟩
            · exact h
            · exact absurd ((can 0 (by decide)).symm.trans h) (by decide)
            · rw [at_] at h; exact absurd ((wr 0 (by decide)).symm.trans h) (by decide)
          have G3 := G2.mailed Y bo (q := q) (j := 1) (m := bytes T.v M) lt16 (by omega)
          have e3 : word (Rr.deliver q 1 (bytes T.v M)).v.st.mem = low (y.g 4) := by
            rw [← got_deliver, at_]; exact Piped.word_got.trans wo
          rw [e3] at G3
          have cq : ((C.set q (some (.known (X.did ⟨.send, low (y.g 5), low (y.g 4), 0⟩)))).set (low (y.g 5)) (some (.known (Z.gets q (low (y.g 4)))))) q = some (.known (X.did ⟨.send, low (y.g 5), low (y.g 4), 0⟩)) := (set_ne (Ne.symm ne)).trans set_same
          exact ⟨_, _, _, _, _, 0, ⟨.mail c ne ex bo (.known o l4 (st (w' 0 (by decide)))) (fun h => nb (G2.bars.2 h)), tl (v := 0) cq⟩, by rw [e]; exact (m.put (.known (me 0 (by decide)).good)).put (.known G3), bq, cq, rfl, me 0 (by decide), wn 0 (by decide)⟩
      · refine ⟨_, _, _, _, _, 0, ⟨.own c (.sends_not o (.inr fun Z e => Decidable.or_iff_not_imp_left.2 fun o => ?_) l4 (fun h => absurd h (a0 n0)) al (st (w' v al))), tl set_same⟩, by rw [e]; exact m.put (.known (me v al).good), by rw [e]; exact put_same, set_same, rfl, me v al, wn v al⟩
        generalize en : a.net (low (y.g 5)) = n at it
        rw [e] at it
        cases it with
        | known G2 =>
          have o : Z.box = .open_ := Decidable.byContradiction fun h => o h
          have := no _ en
          rcases G2.win Y with ⟨_, h⟩ | ⟨_, h, _⟩
          · exact absurd o h
          · refine G2.bars.1 ?_
            rcases this with h | h | h | h
            · exact absurd h (by decide)
            · exact absurd h (by decide)
            · omega
            · exact h
    | _ => cases cf
/-- **It gets to its next call by its own instructions**, and that one is for sleep only if something has happened, or nobody has knocked; and never for its end -/
theorem Ward.toward (Y : Stock kn p) (only : ∀ {k}, kn k = true → Clerk (p k)) (ro : ∀ a, S0.wr a = false) {u nt : Prop} {h b : Nat} (V : Ward kn p S0 T X u nt h b n) : Toward T ∧ (T.v.calls → T.v.st.g 0 ≠ 6 ∧ (T.v.st.g 0 = 10 → n = 1 ∧ (b ≠ 0 → nt))) := by
  have D := Y.dressed V.k
  have C0 := V.good.code
  have hb : base = 4194304 := rfl
  have O : Clerk (p X.k) := only V.k
  have ro' : (Rts T.v (org S0 X) ∨ Rts T.v (P1 (org S0 X)) ∨ Rts T.v (P2 (org S0 X))) → ∀ j, j < (p X.k).l.length → T.v.wr (W (base + j)) = false := fun R j l => page_ro ro R (by
    have := D.len
    rw [OneCpu.W_nat (by omega)]; omega)
  have to : ∀ {Q : St × Word → Prop}, (Rts T.v (org S0 X) ∨ Rts T.v (P1 (org S0 X)) ∨ Rts T.v (P2 (org S0 X))) → On (p X.k).l Q T.v → (∀ {v' : View}, Code v' base (p X.k).l → Q (v'.st, v'.ip) → v'.calls) → Toward T := fun R w c => Piped.On.toward w rfl rfl rfl C0 (ro' R) c
  have no : ∀ {v w : Word}, T.v.st.g 0 = v → v ≠ w → T.v.st.g 0 ≠ w := fun h n e => n (h.symm.trans e)
  cases V.vigil with
  | mail _ _ _ R w =>
    refine ⟨to (.inl R) w fun C h => D.calls C h.1 (by decide +kernel) (by decide +kernel), fun cs => ?_⟩
    have h := Piped.On.at_call C0 cs w
    exact ⟨no h.2.1 (by decide), fun e => absurd e (no h.2.1 (by decide))⟩
  | data _ _ _ R w =>
    refine ⟨to (.inr (.inl R)) w fun C h => D.calls C h.1 (by decide +kernel) (by decide +kernel), fun cs => ?_⟩
    have h := Piped.On.at_call C0 cs w
    exact ⟨no h.2.1 (by decide), fun e => absurd e (no h.2.1 (by decide))⟩
  | run _ _ R w =>
    refine ⟨to (.inr (.inr R)) w fun C h => Many.Library.AtCall.calls D C h.1, fun cs => ?_⟩
    obtain ⟨⟨y, f, B1, _, _, h⟩, n10⟩ := Piped.On.at_call C0 cs w
    refine ⟨?_, fun e => absurd e n10⟩
    have cf := O B1
    cases f with
    | hear => rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> exact no h (by decide)
    | whom => exact no h.2 (by decide)
    | put => exact no h.2.1 (by decide)
    | knock => exact no h.2.1 (by decide)
    | only => exact no h.2.1 (by decide)
    | wait => exact no h.2.1 (by decide)
    | send => exact no h.2.1 (by decide)
    | _ => cases cf
  | doze _ _ R w _ _ nn =>
    refine ⟨to (.inr (.inr R)) w fun C h => Many.Library.AtCall.calls D C h.1, fun cs => ?_⟩
    obtain ⟨_, g0⟩ := Piped.On.at_call C0 cs w
    exact ⟨no g0 (by decide), fun _ => ⟨rfl, nn⟩⟩
  | looks f R b m N g5 nn l w lk up =>
    have ws := lk.ways D (rich (Y.able V.k) R) N g5 (Nat.lt_of_le_of_lt l (nn ▸ low_lt _)) (says_of_mail w)
    refine ⟨to (.inr (.inr R)) ws fun C h => h.elim (fun h => D.calls C h.1 (by decide +kernel) (by decide +kernel)) fun h => D.calls C h.1 (by decide +kernel) (by decide +kernel), fun cs => ?_⟩
    rcases Piped.On.at_call C0 cs ws with ⟨_, g0⟩ | ⟨_, g0⟩ <;> exact ⟨no g0 (by decide), fun e => absurd e (no g0 (by decide))⟩
end

/-! ## Part 4. On the runs of Ward.lean -/
section
variable {kn : Nat → Bool} {p : Nat → Prog} {S0 : View} {a b : Sight} {C : Town} {q x n : Nat} {X : Guest} {d : Deed}
/-- **The moment `a`, seen as the calls `C`**, in which the process `q` is such a program, with the calls, the page and the window of `X`, and is never asleep when somebody has knocked; `n` is its lag -/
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
/-- **Whatever somebody else does**: a message may have come into its window -/
theorem Tended.other (H : Tended kn p S0 q a C X n) (g : Shift x a b d) (ne : x ≠ q) : ∃ I O C' X', NSteps kn (Poss p) C a.who I O C' b.who ∧ Tended kn p S0 q b C' X' n ∧ Heard X X' := by
  obtain ⟨T, t, V⟩ := H.ward
  obtain ⟨e, s, _⟩ := g.acts
  obtain ⟨C', T', X', r, m, t', h, hx, V'⟩ := s.noted Y ro H.few H.fit H.fits ne t H.here V
  obtain ⟨ft, fw⟩ := s.acts.fit H.fit H.few
  have hq : a.net q ≠ none := by rw [t]; nofun
  obtain ⟨o1, o2, o3⟩ := g.stirs.others q (Ne.symm ne) hq
  exact ⟨_, _, C', X', r, ⟨fw, ft, m, h, T', t', V'.still o1 o2 (Nat.le_of_eq o3) (g.stirs.bell q (Ne.symm ne) hq)⟩, hx⟩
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
theorem Tended.call (only : ∀ {k}, kn k = true → Clerk (p k)) (H : Tended kn p S0 q a C X n) (g : Shift q a b .call) : ∃ i o C' X' n', NStep kn (Poss p) C a.who q i o C' b.who ∧ Tended kn p S0 q b C' X' n' ∧ X'.k = X.k ∧
    Went (p X.k) a b q X n X' n' := by
  obtain ⟨T, t, V⟩ := H.ward
  have kw := V.good.known Y
  obtain ⟨c, h⟩ := g.known T t kw
  obtain ⟨_, e, n1, _⟩ := h.resolve_left fun h => by cases h.1
  cases c with
  | @call T1 e1 up t1 cs st w Mk =>
    cases t.symm.trans t1
    obtain ⟨i, o, C', T', X', n', s, m, t', c', k, V', r⟩ := V.calls Y only H.fits H.few H.fit t H.here cs st Mk n1.2 (g.names rfl T t kw)
    obtain ⟨ft, fw⟩ := (NActs.nil.snoc n1).fit H.fit H.few
    exact ⟨i, o, C', X', n', s, ⟨fw, ft, m, c', T', t', V'⟩, k, r⟩
/-- **Whatever anybody does, it stays so** -/
theorem Tended.shift (only : ∀ {k}, kn k = true → Clerk (p k)) (H : Tended kn p S0 q a C X n) (g : Shift x a b d) : ∃ I O C' X' n', NSteps kn (Poss p) C a.who I O C' b.who ∧ Tended kn p S0 q b C' X' n' ∧ X'.k = X.k := by
  by_cases ne : x = q
  rotate_left
  · obtain ⟨I, O, C', X', s, h, e⟩ := H.other Y ro g ne; exact ⟨I, O, C', X', n, s, h, e.same.1⟩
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
