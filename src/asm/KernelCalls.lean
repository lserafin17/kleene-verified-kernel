-- SPDX-License-Identifier: LicenseRef-INRIA-CompCert
/-
  **A server in Rust that hears everybody who knocks, one at a time**, on the verified kernel in the finished file, whatever the other programs are and do.

  `KernelDesk.lean` says that what the desk writes behind a letter was said by the process with that letter, and that nobody can disturb it while it waits.  It says nothing about when somebody is called in.  Here is when (`Summons`):
    * from the first moment of a desk `q` on, whoever has started it, at every later moment `t1` at which a program runs, on every run: whoever has knocked, in the kernel's notes, is on its list (`Listed`);
    * if the process `c` is on its list, then on **every** endless run from there on which the devices do their part for `q`, before `user` has been entered `34800 (K + 1)` more times there is a moment at which the desk has called in `c` and its window has just been opened, and only `c` may use it; or there is a moment before, at which a program runs and no process has the number `c`;
    * **and `c` has time then**: if it doesn't end or sleep, then at every later moment the window is still open for it, or its message has come, or it has had 64 turns since (`HasTime`);
    * the devices do their part (`Cared` in `Wards.lean`), as for the porter in `KernelPrompt.lean`;
    * there are such runs, from every such moment on, with K = 0 and any text typed meanwhile.
  Nothing is asked of the other programs: they may compute for ever, fall into errors, send messages to the desk all the time, called in or not, knock and say nothing, start others and end.  34800 is 2175 calls of the desk, and 16 turns for each of them at most; most of these calls are the looks with which the desk waits for the others that have knocked.
  `kernel_calls`, `Opt.kernel_calls`: from the first instruction that the loader starts, on a processor that remembers translations, for the kernel compiled without and with CompCert's optimizations.  Such images and such a start are there by `desk_start` in KernelDesk.lean.

  What stays outside: see KernelOpen.lean; and that the devices do their part.  How much a program gets done in a turn is up to the timer.
  This file depends on code under INRIA's non-commercial license (see ../README.md).
-/
import KernelDesk
import Wards
import DeskFlow
open Evaluate MIR.Cl MIR.Cl.KernelMain MIR.Calls.Paging MIR.Calls.Paging.Process
open CompCert4Lean CompCert4Lean.Common
open Machine PlainCalls
open StartUp (Full)
open TlbBytes (TFull TLeads now)
open Trap.Entry (Event)
open Trap.Entry.UserCode (ULay)
open Trap.Entry.Port (onWire PLay)
open Many (child Sight Shift Had)
open Many.Mixed (Town Stock Matches NSteps Poss Clerk Tended)
open Many.Library (evs)
open Many.Mixed.Desk (Listed)
open MIR.Desk (deskP)
open GuestDesk (DeskIn prog_ kn)
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option autoImplicit false
set_option linter.deprecated false
namespace KernelRuns
/-- **The process `q` is a new desk**: it has one page, with the bytes of the desk, and all its registers are as at the beginning; it is awake, and has at most 5 frames -/
structure NewDesk (o : Bool) (u : ULay) (t : TFull) (q : Nat) : Prop where
  new : ∃ m, netAt u t.x.p q = some (child Solo.Parrot.base m) ∧ ∀ i x, (prog_ o 1).l[i]? = some x → (m i).toNat = x
  up : Up u t.x.p q
  few : count u t.x.p q ≤ 5
/-- **The desk `q` has called in the process `c`, and its window is open for `c`, and for nobody else**, in the bytes of the memory; the desk hasn't looked yet, and will look 64 times.  `C`: how the processes can be seen -/
def OpenFor (u : ULay) (t : TFull) (C : Town) (q c : Nat) : Prop := (∃ T, netAt u t.x.p q = some T ∧ T.len = 1 ∧ T.only = c) ∧ ∃ X w, C q = some (.known X) ∧ deskP.run (evs X.A) = some (.wait w c) ∧ X.box = .open_ ∧ X.only = c ∧ X.left = 64
/-- **The process `c`, for which the window of `q` is open at the moment `j`, has time**: at every later moment `b` at which a program runs, if `c` hasn't ended or slept in between, the window is still open for it, and for nobody else; or at some moment in between it is closed, and `c` is who has used it, as the kernel has noted in the bytes of the memory; or `c` has had 64 turns since `j`, each of them before another one of `q` -/
def HasTime (u : ULay) (r : Nat → TFull) (q c n j : Nat) : Prop := ∀ {b}, c ≠ q → j ≤ b → n + ent u (procs r) b + 2 < 2 ^ 64 → (r b).x.p.prog.isSome → (∀ i, j ≤ i → i ≤ b → (r i).x.p.prog.isSome → netAt u (r i).x.p c ≠ none ∧ Up u (r i).x.p c) →
  (∃ T, netAt u (r b).x.p q = some T ∧ T.len = 1 ∧ T.only = c) ∨ (∃ i T, j ≤ i ∧ i ≤ b ∧ (r i).x.p.prog.isSome ∧ netAt u (r i).x.p q = some T ∧ T.len = 0 ∧ T.sender = c) ∨ Had (fun i x => Here u x (r i)) c q j 64 b
/-- **In `t1`, after `m` entries of `user`, the desk `q` calls in everybody on its list in time.**  `C0`: how the processes could be seen when the desk began, `C1`: in `t1`; `r` is the run from there on, `k` what its steps are; `user` is entered at most `34800 (K + 1)` times before the moment `j`; and then the window is open for `c`, which has time then, or at some moment `i` before, at which a program runs, there is no process with this number, in the bytes of the memory -/
def CallsIn [End] (o : Bool) (img : Nat → Nat) (u : ULay) (y : PLay) (q m : Nat) (t1 : TFull) (C0 C1 : Town) : Prop :=
  ∀ {c K : Nat} {r : Nat → TFull} {k : Nat → What}, Listed 1 C1 (notesAt u t1.x.p) q c → r 0 = t1 → Everybody u m r k → Cared u y q K m r k → m + 34800 * (K + 1) + 1 < 2 ^ 64 →
    ∃ j I O C2, ent u (procs r) j ≤ 34800 * (K + 1) ∧ (r j).x.p.prog.isSome ∧ NSteps kn (Poss (prog_ o)) C1 (notesAt u t1.x.p) I O C2 (notesAt u (r j).x.p) ∧ GuestDesk.Seen o (Solo.first img) (netAt u (r j).x.p) C0 C2 q ∧
      (OpenFor u (r j) C2 q c ∧ HasTime u r q c m j ∨ ∃ i, i ≤ j ∧ (r i).x.p.prog.isSome ∧ netAt u (r i).x.p c = none)
/-- **The desk calls in everybody in time.**
    * `born`: if a program is interrupted in `t`, or calls the kernel, and when the next program runs, in `t'`, there is a new process with one page, which has the bytes of the desk, then this is a new desk (`NewDesk`);
    * `later`: if `q` is a new desk in `t`, the processes can be seen so that it is one (`Seen` in `GuestDesk.lean`), and at every later moment `t1` at which a program runs, on every run, whoever has knocked, in the kernel's notes, is on its list, and it calls in everybody on its list in time (`CallsIn`);
    * and from there on there are runs on which the devices do their part -/
structure Summons [End] (o : Bool) (img : Nat → Nat) (u : ULay) (y : PLay) (t0 : TFull) : Prop where
  born : ∀ {n t e t1 n' k' t' q m}, RunsT u t0 n t → Interrupted u t e t1 → Passes u Quiet t1 n' k' t' → n + n' < 2 ^ 64 → t'.x.p.prog.isSome → netAt u t.x.p q = none → netAt u t'.x.p q = some (child Solo.Parrot.base m) → (∀ i x, (prog_ o 1).l[i]? = some x → (m i).toNat = x) → NewDesk o u t' q
  later : ∀ {n t q}, RunsT u t0 n t → n < 2 ^ 64 → t.x.p.prog.isSome → NewDesk o u t q → ∃ C, GuestDesk.Seen o (Solo.first img) (netAt u t.x.p) C C q ∧ ∀ {n1 t1}, Obey u t n1 t1 → n + n1 < 2 ^ 64 → t1.x.p.prog.isSome →
    ∃ I O C1, NSteps kn (Poss (prog_ o)) C (notesAt u t.x.p) I O C1 (notesAt u t1.x.p) ∧ GuestDesk.Seen o (Solo.first img) (netAt u t1.x.p) C C1 q ∧ (∀ c, (notesAt u t1.x.p q).testBit c = true → Listed 1 C1 (notesAt u t1.x.p) q c) ∧ CallsIn o img u y q (n + n1) t1 C C1 ∧
      ∀ x : List (Fin 256), ∃ r k, r 0 = t1 ∧ Everybody u (n + n1) r k ∧ Cared u y q 0 (n + n1) r k ∧ Types (x.map Fin.val) (procs r)
/-- the desk calls only functions that come to an end by themselves, and `knocks`, as its protocol says -/
theorem desk_only {o : Bool} {k : Nat} : Clerk (prog_ o k) := Many.Mixed.Desk.only_clerk GuestDesk.p1.able fun h => GuestDesk.p1.ok h.choose_spec
section
variable {cf : Config.CompilerConfig} {N : Nat} {img : Nat → Nat} {p : X86.Asm.program} {X : X86.PMem} {u : ULay} {y : PLay} {t0 : TFull}
theorem Begun.summons [End] (Bg : Begun cf N img p X u y t0) {o : Bool} (P : DeskIn o img) : Summons o img u y t0 where
  born := fun {n t e t1 n' k' t' q m} R I Q big h' no new b => by
    obtain ⟨x, wx, _⟩ := Bg.runner R (by omega) I.prog
    obtain ⟨up, l⟩ := (Bg.stirs R I wx Q big h').born q no (by show netAt u t'.x.p q ≠ none; rw [new]; nofun)
    exact ⟨⟨m, new, b⟩, up, l⟩
  later := fun {n t q} R b0 pr Op => by
    have Y := GuestDesk.stock (o := o)
    have ro := (Many.Mixed.first_starts Y P).ro
    have only : ∀ {k}, kn k = true → Clerk (prog_ o k) := fun _ => desk_only
    have ok : ∀ {A}, Poss (prog_ o) 1 A → deskP.Ok (evs A) := GuestDesk.pg
    have A := Bg.noted R pr b0
    obtain ⟨⟨m, new, b⟩, up, few⟩ := Op
    -- the desk at the beginning
    have H0 := Tended.first (S0 := Solo.first img) (a := sightAt u t.x.p) Y A.few A.fit (Many.Mixed.strangers_match _) new (show kn 1 = true by rfl) b up few
    generalize (Many.Mixed.strangers _).set q (some (.known (Many.Mixed.fresh 1 false))) = C at H0
    have be : C q = some (.known (Many.Mixed.fresh 1 false)) := H0.here
    have sn : ∀ {z : TFull} {C' : Town} {B B' : Many.Notes} {I O : List Nat} {X : Many.Mixed.Guest} {n : Nat}, NSteps kn (Poss (prog_ o)) C B I O C' B' → Tended kn (prog_ o) (Solo.first img) q (sightAt u z.x.p) C' X n → GuestDesk.Seen o (Solo.first img) (netAt u z.x.p) C C' q := fun s H => ⟨H.fits, be, _, _, s.steps⟩
    refine ⟨C, sn (B := notesAt u t.x.p) .nil H0, fun {n1 t1} O big h1 => ?_⟩
    -- whatever anybody does
    have keep : ∀ {C0 : Town} {B0 : Many.Notes} {a b : Sight} {x d}, (∃ I O C X n, NSteps kn (Poss (prog_ o)) C0 B0 I O C a.who ∧ Tended kn (prog_ o) (Solo.first img) q a C X n ∧ X.k = 1) → Shift x a b d →
        ∃ I O C X n, NSteps kn (Poss (prog_ o)) C0 B0 I O C b.who ∧ Tended kn (prog_ o) (Solo.first img) q b C X n ∧ X.k = 1 := fun {C0 B0 a b x d} ⟨I, O, C, X, n, g, H, k⟩ S => by
      obtain ⟨I', O', C', X', n', g', H', k'⟩ := H.shift Y ro only S
      exact ⟨_, _, C', X', n', g.trans g', H', k'.trans k⟩
    obtain ⟨I, O', C1, X1, ln, g, H1, k1⟩ := Bg.holds_any R pr (I := fun a => ∃ I O C' X n, NSteps kn (Poss (prog_ o)) C (notesAt u t.x.p) I O C' a.who ∧ Tended kn (prog_ o) (Solo.first img) q a C' X n ∧ X.k = 1) ⟨[], [], C, _, 2, .nil, H0, rfl⟩ keep O big .nil big h1
    have R1 := O.runs Bg R big
    refine ⟨I, O', C1, g, sn g H1, fun c h => ?_, fun {c K r k} L e0 E D b2 => ?_, fun x => ?_⟩
    · obtain ⟨s, r, _⟩ := Many.Mixed.Desk.at_tended Y ok H1 k1
      exact ⟨X1, s, H1.here, k1, r, .inl h⟩
    · -- it calls him in
      subst e0
      have W := Bg.watched R1 E D
      have L0 : Listed 1 C1 (sightAt u (r 0).x.p).who q c := L
      obtain ⟨x, wx, _⟩ := Bg.runner R1 big h1
      obtain ⟨j, _, ⟨_, hj⟩, lj, I2, O2, C2, X2, n2, g2, H2, k2, an⟩ := Many.Mixed.Desk.called_soon Y ro only ok W (i := 0) H1 k1 L0 ⟨x, h1, wx⟩ (by show 0 + _ < _; omega)
      have S2 := sn (g.trans g2) H2
      refine ⟨j, I2, O2, C2, by have : ent u (procs r) j ≤ 0 + 2175 * (16 * (K + 1)) := lj; omega, hj.1, g2, S2, an.imp (fun ⟨X, w, h, _, r', op, l⟩ => ?_) fun ⟨i, _, l, ⟨_, hi⟩, e⟩ => ⟨i, l, hi.1, e⟩⟩
      have oc := (S2.alone h r' op).1
      obtain ⟨T, t', G, _⟩ := S2.fits.there Y h
      have c16 : c < 16 := (Many.Mixed.Desk.named_told r' rfl).2
      refine ⟨⟨⟨T, t', ?_, G.only.trans oc⟩, X, w, h, r', op, oc, l⟩, fun {b} cq jb big2 hb aw => ?_⟩
      · rcases G.win Y with ⟨_, n⟩ | ⟨_, l1, _⟩
        · exact absurd op n
        · exact l1
      · -- it has time
        obtain rfl : X = X2 := by have := h.symm.trans H2.here; cases this; rfl
        have who : ∀ {m}, (∃ x, Here u x (r m)) → (r m).x.p.prog.isSome := fun ⟨_, h⟩ => h.1
        have some_ : ∀ {m}, n + n1 + ent u (procs r) m < 2 ^ 64 → (r m).x.p.prog.isSome → ∃ x, Here u x (r m) := fun {m} big h => by
          have Rm := (Everybody.obey (n := n + n1) (n1 := 0) .nil E m big).runs Bg R1 (by omega)
          obtain ⟨x, wx, _⟩ := Bg.runner Rm (by omega) h
          exact ⟨x, h, wx⟩
        exact (Many.Mixed.Desk.has_time Y ro only ok W (Bg.sharing R1 E) H2 k2 oc c16 cq op l (some_ (by have := ent_mono (u := u) (b := procs r) jb; omega) hj.1) jb (some_ (by omega) hb) (by show _ + 1 < _; omega) fun m l1 l2 hx => aw m l1 l2 (who hx)).imp id (Or.imp (fun ⟨m, T, a1, a2, hx, a3⟩ => ⟨m, T, a1, a2, who hx, a3⟩) id)
    · -- there are such runs
      have A1 := Bg.noted R1 h1 big
      obtain ⟨r, k, a, b, c, _, d⟩ := Bg.lives_ward (y := y) (q := q) R1 (fun {n' t'} O' b' E => by
        obtain ⟨es, s, _⟩ := A1.ends O' b' E
        obtain ⟨C', s', m'⟩ := H1.fits.noted Y ro A1.few A1.fit s
        obtain ⟨s1, r1, _⟩ := Many.Mixed.Desk.at_tended Y ok H1 k1
        obtain ⟨X', x, _⟩ := Many.Mixed.Desk.desk_stays ok H1.here k1 ⟨s1, r1⟩ s'.steps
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
/-- **A server that hears everybody who knocks, one at a time, in time, whatever the other programs do**, on the verified kernel in the finished file, from the first instruction that the loader starts, on a processor that remembers translations: the desk is a verified Rust program, in page 1 of the image, and nothing is asked of the other 15 pages -/
theorem kernel_calls {o : Bool} (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (P : DeskIn o img) (H : AtEntry spots front book frontBytes bootBytes text img s) : ∃ s', Early.run 15 s = some s' ∧ s'.long ∧
    TLeads (fun t0 => @Summons spots.stop o img (spots.u spots_fine) (spots.y spots_fine) t0) ⟨s'.x, since s 15⟩ := by
  obtain ⟨s', r, l, _, I, p, m⟩ := H.front_ front_fine book_fine front_is
  exact ⟨s', r, l, (begun hi I ⟨15, s', Nat.le_refl _, r, rfl⟩ (since_tab H.tab)).imp fun _ q => @Begun.summons _ _ _ _ _ _ _ _ spots.stop q.1 _ P⟩
/-- ... with a kernel that was compiled with CompCert's optimizations -/
theorem Opt.kernel_calls {o : Bool} (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (P : DeskIn o img) (H : AtEntry Opt.spots Opt.front Opt.book Opt.frontBytes Opt.bootBytes Opt.text img s) : ∃ s', Early.run 15 s = some s' ∧ s'.long ∧
    TLeads (fun t0 => @Summons Opt.spots.stop o img (Opt.spots.u Opt.spots_fine) (Opt.spots.y Opt.spots_fine) t0) ⟨s'.x, since s 15⟩ := by
  obtain ⟨s', r, l, _, I, p, m⟩ := H.front_ Opt.front_fine Opt.book_fine Opt.front_is
  exact ⟨s', r, l, (Opt.begun hi I ⟨15, s', Nat.le_refl _, r, rfl⟩ (since_tab H.tab)).imp fun _ q => @Begun.summons _ _ _ _ _ _ _ _ Opt.spots.stop q.1 _ P⟩
end
end KernelRuns
#print axioms KernelRuns.kernel_calls
#print axioms KernelRuns.Opt.kernel_calls
