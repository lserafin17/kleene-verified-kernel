-- SPDX-License-Identifier: LicenseRef-INRIA-CompCert
/-
  A server in Rust that listens to one process at a time, on the verified kernel in the finished file, **among any other programs**.

    * `Noticed` (`KernelPorter.lean`): the processes and the kernel's notes, in the bytes of the memory, are those of the machine of calls with strangers and notes;
    * `Attended`: for the desk of `GuestDesk.lean` in page 1, from its first moment on, whoever has started it: what it writes behind a letter was said by the process with that number, when the desk had called it in; and while it waits for that one, nothing that anybody else does changes anything of it.
  `kernel_desk`, `Opt.kernel_desk`: both from the first instruction that the loader starts, on a processor that remembers translations, for the kernel compiled without and with CompCert's optimizations.  `desk_start`: there are such images and such a start.

  Nothing is said about when somebody is called in, nor that he has enough time then.  What stays outside: see KernelOpen.lean.
  This file depends on code under INRIA's non-commercial license (see ../README.md).
-/
import KernelPorter
import GuestDesk
open Evaluate MIR.Cl MIR.Cl.KernelMain MIR.Calls.Paging MIR.Calls.Paging.Process
open CompCert4Lean CompCert4Lean.Common
open Machine PlainCalls
open StartUp (Full)
open TlbBytes (TFull TLeads now)
open Trap.Entry.UserCode (ULay)
open Trap.Entry.Port (onWire)
open Solo (first)
open Solo.Parrot (read written)
open Many (child)
open Many.Library (Prog)
open Many.Library (evs)
open Many.Mixed (MStep MSteps Poss Sent)
open MIR.Desk (deskP)
open GuestDesk (DeskIn prog_ kn)
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option autoImplicit false
set_option linter.deprecated false
namespace KernelRuns
/-- **The desk listens to one at a time.**  `t` is any moment at which a program runs.
    * `first_`: if the process `q` begins in `t`, with the page of the desk, then the processes can be seen so that it is one (`Seen`);
    * `later`: if they can be seen so in `t`, then also at every later moment at which a program runs, on every run, whatever the other programs are and do; and what has gone over the wire meanwhile was read and written in these steps;
    * `true_`: then the desk is there, and wherever in its history it has to write the letter of a process `c` and then `a`, that process has sent it `a` (a word whose lower half is `a`), when the desk had called it in;
    * `alone`: if it waits for `c` in `t`, and its window is open, then nobody else can do anything to it -/
structure Attended [End] (o : Bool) (img : Nat → Nat) (u : ULay) (t0 : TFull) : Prop where
  first_ : ∀ {n t}, RunsT u t0 n t → t.x.p.prog.isSome → ∀ {q m}, netAt u t.x.p q = some (child Solo.Parrot.base m) → (∀ i x, (prog_ o 1).l[i]? = some x → (m i).toNat = x) → ∃ C, GuestDesk.Seen o (first img) (netAt u t.x.p) C C q
  later : ∀ {n t}, RunsT u t0 n t → t.x.p.prog.isSome → ∀ {C0 C q}, GuestDesk.Seen o (first img) (netAt u t.x.p) C0 C q → ∀ {n' t'}, Obey u t n' t' → n + n' < 2 ^ 64 → t'.x.p.prog.isSome →
    ∃ es C', MSteps kn (Poss (prog_ o)) C (read es) (written es) C' ∧ GuestDesk.Seen o (first img) (netAt u t'.x.p) C0 C' q ∧ t'.x.p.port.wire = t.x.p.port.wire ++ es.filterMap onWire
  true_ : ∀ {n t}, RunsT u t0 n t → t.x.p.prog.isSome → ∀ {C0 C q}, GuestDesk.Seen o (first img) (netAt u t.x.p) C0 C q → ∃ X, C q = some (.known X) ∧ X.k = 1 ∧ deskP.Ok (evs X.A) ∧
    ∀ A w c a, A <+: X.A → deskP.run (evs A) = some (.say w c a) → c < 16 ∧ c ≠ q ∧ ∃ B v, B <+: A ∧ deskP.run (evs B) = some (.wait w c) ∧ v % 2 ^ 32 = a ∧ Sent kn (Poss (prog_ o)) C0 c q B v C
  alone : ∀ {n t}, RunsT u t0 n t → t.x.p.prog.isSome → ∀ {C0 C q}, GuestDesk.Seen o (first img) (netAt u t.x.p) C0 C q → ∀ {X w c}, C q = some (.known X) → deskP.run (evs X.A) = some (.wait w c) → X.box = .open_ →
    ∀ {p i e C'}, p ≠ q → p ≠ c → MStep kn (Poss (prog_ o)) C p i e C' → C' q = C q
section
variable {img : Nat → Nat} {u : ULay} {t0 : TFull}
theorem Noting.attended [End] (A : Noting u t0) {o : Bool} (h : DeskIn o img) : Attended o img u t0 where
  first_ := fun {n t} _ _ {q m} e b => GuestDesk.Seen.first e b
  later := fun {n t} R pr {C0 C q} s {n' t'} O big pr' => by
    have N := A R pr (by omega)
    obtain ⟨es, a, w⟩ := N.runs O big pr'
    obtain ⟨C', x, y⟩ := s.later (Many.Mixed.first_starts GuestDesk.stock h).ro N.few a.acts
    exact ⟨es, C', x, y, w⟩
  true_ := fun {n t} _ _ {C0 C q} s => by
    obtain ⟨X, e, k, ok⟩ := s.there
    exact ⟨X, e, k, ok, fun A w c a p r => s.true_ e p r⟩
  alone := fun {n t} _ _ {C0 C q} s {X w c} e r op => (s.alone e r op).2
variable {s : Early.State}
/-- **A server that listens to one at a time**, on the verified kernel in the finished file, from the first instruction that the loader starts, on a processor that remembers translations: the desk is a verified Rust program, and nothing is asked of the other programs in the image -/
theorem kernel_desk {o : Bool} (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (P : DeskIn o img) (H : AtEntry spots front book frontBytes bootBytes text img s) : ∃ s', Early.run 15 s = some s' ∧ s'.long ∧
    TLeads (fun t0 => @Noticed spots.stop kn (prog_ o) img (spots.u spots_fine) t0 ∧ @Attended spots.stop o img (spots.u spots_fine) t0 ∧ t0.x.p.port.wire = s.x.p.port.wire) ⟨s'.x, since s 15⟩ := by
  obtain ⟨s', r, l, h⟩ := kernel_noted hi H
  exact ⟨s', r, l, h.imp fun _ q => ⟨@Noting.noticed _ _ _ spots.stop q.2.1 _ _ GuestDesk.stock P, @Noting.attended _ _ _ spots.stop q.2.1 _ P, q.2.2.2.2⟩⟩
/-- ... with a kernel that was compiled with CompCert's optimizations -/
theorem Opt.kernel_desk {o : Bool} (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (P : DeskIn o img) (H : AtEntry Opt.spots Opt.front Opt.book Opt.frontBytes Opt.bootBytes Opt.text img s) : ∃ s', Early.run 15 s = some s' ∧ s'.long ∧
    TLeads (fun t0 => @Noticed Opt.spots.stop kn (prog_ o) img (Opt.spots.u Opt.spots_fine) t0 ∧ @Attended Opt.spots.stop o img (Opt.spots.u Opt.spots_fine) t0 ∧ t0.x.p.port.wire = s.x.p.port.wire) ⟨s'.x, since s 15⟩ := by
  obtain ⟨s', r, l, h⟩ := Opt.kernel_noted hi H
  exact ⟨s', r, l, h.imp fun _ q => ⟨@Noting.noticed _ _ _ Opt.spots.stop q.2.1 _ _ GuestDesk.stock P, @Noting.attended _ _ _ Opt.spots.stop q.2.1 _ P, q.2.2.2.2⟩⟩
end
/-- all that is asked can be had: there are an image with the desk in it and a state in which the loader has put the kernel's file with this image into memory -/
theorem desk_start (o : Bool) : (∃ img s, DeskIn o img ∧ (∀ i, i < 8192 → img i < 2 ^ 64) ∧ AtEntry spots front book frontBytes bootBytes text img s) ∧ ∃ img s, DeskIn o img ∧ (∀ i, i < 8192 → img i < 2 ^ 64) ∧ AtEntry Opt.spots Opt.front Opt.book Opt.frontBytes Opt.bootBytes Opt.text img s := by
  obtain ⟨a, a1, a2⟩ := GuestDesk.desk_there o
  obtain ⟨s, h, _⟩ := loaded_there fun i _ => a2 i
  obtain ⟨s', h', _⟩ := Opt.loaded_there fun i _ => a2 i
  exact ⟨⟨a, s, a1, fun i _ => a2 i, h⟩, a, s', a1, fun i _ => a2 i, h'⟩
end KernelRuns
#print axioms KernelRuns.kernel_desk
#print axioms KernelRuns.Opt.kernel_desk
#print axioms KernelRuns.desk_start
