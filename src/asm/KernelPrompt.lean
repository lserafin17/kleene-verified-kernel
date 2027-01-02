-- SPDX-License-Identifier: LicenseRef-INRIA-CompCert
/-
  **A server in Rust that answers everybody who knocks**, in time, on the verified kernel in the finished file, whatever the other programs are and do.

  `KernelPorter.lean` says that nobody can silence the porter: whoever has knocked stays on its list until it has answered him.  It says nothing about when.  Here is when (`Prompt`):
    * from the first moment of a porter `q` on, whoever has started it, at every later moment `t1` at which a program runs, on every run: if the process `c` is on its list, then on **every** endless run from there on which the devices do their part for `q`, the porter has answered `c` before `user` has been entered `1040 (K + 1)` more times;
    * the devices do their part (`Cared` in `Wards.lean`): the serial port sends what it is given, the timer ends the turn of every other program some time, and devices interrupt `q` at most `K` times between two of its calls;
    * there are such runs, from every such moment on, with K = 0 and any text typed meanwhile.
  Nothing is asked of the other programs: they may compute for ever, fall into errors, send messages, knock as often as they like, start others and end.  1040 is 65 calls of the porter, and 16 turns for each of them at most.
  `kernel_prompt`, `Opt.kernel_prompt`: from the first instruction that the loader starts, on a processor that remembers translations, for the kernel compiled without and with CompCert's optimizations.  Such images and such a start are there by `porter_start` in KernelPorter.lean.

  What stays outside: see KernelOpen.lean; and that the devices do their part.
  This file depends on code under INRIA's non-commercial license (see ../README.md).
-/
import KernelPorter
import Wards
import PorterFlow
open Evaluate MIR.Cl MIR.Cl.KernelMain MIR.Calls.Paging MIR.Calls.Paging.Process
open CompCert4Lean CompCert4Lean.Common
open Machine PlainCalls
open StartUp (Full)
open TlbBytes (TFull TLeads now)
open Trap.Entry (Event)
open Trap.Entry.UserCode (ULay)
open Trap.Entry.Port (onWire PLay)
open Many (child Sight Shift)
open Many.Mixed (Town Stock Matches NSteps Poss Bellboy Tended)
open Many.Mixed.Porter (Listed Answered)
open GuestPorter (PorterIn prog_ kn)
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option autoImplicit false
set_option linter.deprecated false
namespace KernelRuns
/-- **The process `q` is a new porter**: it has one page, with the bytes of the porter, and all its registers are as at the beginning; it is awake, and has at most 5 frames -/
structure Opens (o : Bool) (u : ULay) (t : TFull) (q : Nat) : Prop where
  new : ∃ m, netAt u t.x.p q = some (child Solo.Parrot.base m) ∧ ∀ i x, (prog_ o 1).l[i]? = some x → (m i).toNat = x
  up : Up u t.x.p q
  few : count u t.x.p q ≤ 5
/-- **In `t1`, after `m` entries of `user`, the porter `q` answers everybody on its list in time.**  `C1`: how the processes can be seen in `t1`; `r` is the run from there on, `k` what its steps are; `user` is entered at most `1040 (K + 1)` times before the moment `j`; and then `c` has been answered, in one of the steps from `C1` to `C2` -/
def InTime_ [End] (o : Bool) (img : Nat → Nat) (u : ULay) (y : PLay) (q m : Nat) (t1 : TFull) (C1 : Town) : Prop :=
  ∀ {c K : Nat} {r : Nat → TFull} {k : Nat → What}, Listed 1 C1 (notesAt u t1.x.p) q c → r 0 = t1 → Everybody u m r k → Cared u y q K m r k → m + 1040 * (K + 1) + 1 < 2 ^ 64 →
    ∃ j I O C2, ent u (procs r) j ≤ 1040 * (K + 1) ∧ (r j).x.p.prog.isSome ∧ NSteps kn (Poss (prog_ o)) C1 (notesAt u t1.x.p) I O C2 (notesAt u (r j).x.p) ∧ GuestPorter.Seen o (Solo.first img) (netAt u (r j).x.p) C2 q ∧
      Answered kn (Poss (prog_ o)) 1 C1 (notesAt u t1.x.p) q c C2 (notesAt u (r j).x.p)
/-- **The porter answers in time.**
    * `born`: if a program is interrupted in `t`, or calls the kernel, and when the next program runs, in `t'`, there is a new process with one page, which has the bytes of the porter, then this is a new porter (`Opens`);
    * `later`: if `q` is a new porter in `t`, the processes can be seen so that it is one (`Seen`), and at every later moment `t1` at which a program runs, on every run, whoever has knocked, in the kernel's notes, is on its list, and it answers everybody on its list in time (`InTime_`);
    * and from there on there are runs on which the devices do their part -/
structure Prompt [End] (o : Bool) (img : Nat → Nat) (u : ULay) (y : PLay) (t0 : TFull) : Prop where
  born : ∀ {n t e t1 n' k' t' q m}, RunsT u t0 n t → Interrupted u t e t1 → Passes u Quiet t1 n' k' t' → n + n' < 2 ^ 64 → t'.x.p.prog.isSome → netAt u t.x.p q = none → netAt u t'.x.p q = some (child Solo.Parrot.base m) → (∀ i x, (prog_ o 1).l[i]? = some x → (m i).toNat = x) → Opens o u t' q
  later : ∀ {n t q}, RunsT u t0 n t → n < 2 ^ 64 → t.x.p.prog.isSome → Opens o u t q → ∃ C, GuestPorter.Seen o (Solo.first img) (netAt u t.x.p) C q ∧ ∀ {n1 t1}, Obey u t n1 t1 → n + n1 < 2 ^ 64 → t1.x.p.prog.isSome →
    ∃ I O C1, NSteps kn (Poss (prog_ o)) C (notesAt u t.x.p) I O C1 (notesAt u t1.x.p) ∧ GuestPorter.Seen o (Solo.first img) (netAt u t1.x.p) C1 q ∧ (∀ c, (notesAt u t1.x.p q).testBit c = true → Listed 1 C1 (notesAt u t1.x.p) q c) ∧ InTime_ o img u y q (n + n1) t1 C1 ∧
      ∀ x : List (Fin 256), ∃ r k, r 0 = t1 ∧ Everybody u (n + n1) r k ∧ Cared u y q 0 (n + n1) r k ∧ Types (x.map Fin.val) (procs r)
/-- the porter calls only the three functions, as its protocol says -/
theorem porter_only {o : Bool} {k : Nat} : Bellboy (prog_ o k) := Many.Mixed.Porter.only_three GuestPorter.p1.able fun h => GuestPorter.p1.ok h.choose_spec
section
variable {cf : Config.CompilerConfig} {N : Nat} {img : Nat → Nat} {p : X86.Asm.program} {X : X86.PMem} {u : ULay} {y : PLay} {t0 : TFull}
theorem Begun.prompt [End] (Bg : Begun cf N img p X u y t0) {o : Bool} (P : PorterIn o img) : Prompt o img u y t0 where
  born := fun {n t e t1 n' k' t' q m} R I Q big h' no new b => by
    obtain ⟨x, wx, _⟩ := Bg.runner R (by omega) I.prog
    obtain ⟨up, l⟩ := (Bg.stirs R I wx Q big h').born q no (by show netAt u t'.x.p q ≠ none; rw [new]; nofun)
    exact ⟨⟨m, new, b⟩, up, l⟩
  later := fun {n t q} R b0 pr Op => by
    have Y := GuestPorter.stock (o := o)
    have ro := (Many.Mixed.first_starts Y P).ro
    have only : ∀ {k}, kn k = true → Bellboy (prog_ o k) := fun _ => porter_only
    have ok : ∀ {A}, Poss (prog_ o) 1 A → MIR.Porter.porterP.Ok (Many.Library.evs A) := fun ⟨_, h⟩ => GuestPorter.p1.ok h
    have A := Bg.noted R pr b0
    obtain ⟨⟨m, new, b⟩, up, few⟩ := Op
    -- the porter at the beginning
    have H0 := Tended.first (S0 := Solo.first img) (a := sightAt u t.x.p) Y A.few A.fit (Many.Mixed.strangers_match _) new (show kn 1 = true by rfl) b up few
    generalize (Many.Mixed.strangers _).set q (some (.known (Many.Mixed.fresh 1 false))) = C at H0
    have sn : ∀ {z : TFull} {C : Town} {X : Many.Mixed.Guest} {n : Nat}, Tended kn (prog_ o) (Solo.first img) q (sightAt u z.x.p) C X n → X.k = 1 → GuestPorter.Seen o (Solo.first img) (netAt u z.x.p) C q := fun H k => ⟨H.fits, Many.Mixed.Porter.at_tended ok H k⟩
    refine ⟨C, sn H0 rfl, fun {n1 t1} O big h1 => ?_⟩
    -- whatever anybody does
    have keep : ∀ {C0 : Town} {B0 : Many.Notes} {a b : Sight} {x d}, (∃ I O C X n, NSteps kn (Poss (prog_ o)) C0 B0 I O C a.who ∧ Tended kn (prog_ o) (Solo.first img) q a C X n ∧ X.k = 1) → Shift x a b d →
        ∃ I O C X n, NSteps kn (Poss (prog_ o)) C0 B0 I O C b.who ∧ Tended kn (prog_ o) (Solo.first img) q b C X n ∧ X.k = 1 := fun {C0 B0 a b x d} ⟨I, O, C, X, n, g, H, k⟩ S => by
      obtain ⟨I', O', C', X', n', g', H', k'⟩ := H.shift Y ro only S
      exact ⟨_, _, C', X', n', g.trans g', H', k'.trans k⟩
    obtain ⟨I, O', C1, X1, ln, g, H1, k1⟩ := Bg.holds_any R pr (I := fun a => ∃ I O C' X n, NSteps kn (Poss (prog_ o)) C (notesAt u t.x.p) I O C' a.who ∧ Tended kn (prog_ o) (Solo.first img) q a C' X n ∧ X.k = 1) ⟨[], [], C, _, 2, .nil, H0, rfl⟩ keep O big .nil big h1
    have R1 := O.runs Bg R big
    refine ⟨I, O', C1, g, sn H1 k1, fun c h => (let ⟨s, a⟩ := (sn H1 k1).porter; ⟨s, a, .inl h⟩), fun {c K r k} L e0 E D b2 => ?_, fun x => ?_⟩
    · -- it answers
      subst e0
      have W := Bg.watched R1 E D
      have L0 : Listed 1 C1 (sightAt u (r 0).x.p).who q c := L
      obtain ⟨x, wx, _⟩ := Bg.runner R1 big h1
      obtain ⟨j, _, ⟨_, hj⟩, lj, I2, O2, C2, X2, n2, g2, H2, k2, an⟩ := Many.Mixed.Porter.answers_soon Y ro only ok W (i := 0) H1 k1 L0 ⟨x, h1, wx⟩ (by show 0 + _ < _; omega)
      exact ⟨j, I2, O2, C2, by have : ent u (procs r) j ≤ 0 + 65 * (16 * (K + 1)) := lj; omega, hj.1, g2, sn H2 k2, an⟩
    · -- there are such runs
      have A1 := Bg.noted R1 h1 big
      have S1 := sn H1 k1
      obtain ⟨r, k, a, b, c, _, d⟩ := Bg.lives_ward (y := y) (q := q) R1 (fun {n' t'} O' b' E => by
        obtain ⟨es, s, _⟩ := A1.ends O' b' E
        obtain ⟨C', s', m'⟩ := S1.fits.noted Y ro A1.few A1.fit s
        obtain ⟨_, a⟩ := S1.porter
        obtain ⟨_, X, x, _⟩ := Many.Mixed.Porter.At.steps ok (S1.few A1.few) (fun x => (A1.fit x).1) a s'
        have := m' q
        rw [x] at this; cases this) (fun {n' t'} O' b' h => by
        obtain ⟨_, _, _, _, _, _, H, _⟩ := Bg.holds_any R1 h1 (I := fun a => ∃ I O C' X n, NSteps kn (Poss (prog_ o)) C1 (notesAt u t1.x.p) I O C' a.who ∧ Tended kn (prog_ o) (Solo.first img) q a C' X n ∧ X.k = 1) ⟨[], [], C1, _, _, .nil, H1, k1⟩ keep O' b' .nil b' h.1
        obtain ⟨T, t, V⟩ := H.ward
        have t : netAt u t'.x.p q = some T := t
        rw [(Bg.runs_as (O'.runs Bg R1 b') b' h.1 h.2).2] at t
        cases t
        exact V.good.known Y) x
      exact ⟨r, k, a, b, c, d⟩
variable {s : Early.State}
/-- **A server that answers everybody who knocks, in time, whatever the other programs do**, on the verified kernel in the finished file, from the first instruction that the loader starts, on a processor that remembers translations: the porter is a verified Rust program, in page 1 of the image, and nothing is asked of the other 15 pages -/
theorem kernel_prompt {o : Bool} (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (P : PorterIn o img) (H : AtEntry spots front book frontBytes bootBytes text img s) : ∃ s', Early.run 15 s = some s' ∧ s'.long ∧
    TLeads (fun t0 => @Prompt spots.stop o img (spots.u spots_fine) (spots.y spots_fine) t0) ⟨s'.x, since s 15⟩ := by
  obtain ⟨s', r, l, _, I, p, m⟩ := H.front_ front_fine book_fine front_is
  exact ⟨s', r, l, (begun hi I ⟨15, s', Nat.le_refl _, r, rfl⟩ (since_tab H.tab)).imp fun _ q => @Begun.prompt _ _ _ _ _ _ _ _ spots.stop q.1 _ P⟩
/-- ... with a kernel that was compiled with CompCert's optimizations -/
theorem Opt.kernel_prompt {o : Bool} (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (P : PorterIn o img) (H : AtEntry Opt.spots Opt.front Opt.book Opt.frontBytes Opt.bootBytes Opt.text img s) : ∃ s', Early.run 15 s = some s' ∧ s'.long ∧
    TLeads (fun t0 => @Prompt Opt.spots.stop o img (Opt.spots.u Opt.spots_fine) (Opt.spots.y Opt.spots_fine) t0) ⟨s'.x, since s 15⟩ := by
  obtain ⟨s', r, l, _, I, p, m⟩ := H.front_ Opt.front_fine Opt.book_fine Opt.front_is
  exact ⟨s', r, l, (Opt.begun hi I ⟨15, s', Nat.le_refl _, r, rfl⟩ (since_tab H.tab)).imp fun _ q => @Begun.prompt _ _ _ _ _ _ _ _ Opt.spots.stop q.1 _ P⟩
end
end KernelRuns
#print axioms KernelRuns.kernel_prompt
#print axioms KernelRuns.Opt.kernel_prompt
