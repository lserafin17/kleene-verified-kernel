-- SPDX-License-Identifier: LicenseRef-INRIA-CompCert
/-
  A lock server in Rust whose lock no program can break, on the verified kernel in the finished file, **among any other programs**.

    * `Among`: for compiled programs with the library of `Library.lean`, in some pages of the image, whatever is in the others: from every moment on at which a program runs, on every run, the processes in the bytes of the memory are those of the machine of calls with strangers (`Mixed.lean`);
    * `Guarded`: for the two programs of `GuestAmong.lean` in the pages 1 and 2: from the first moment of the lock server `k` on, and for every client from its first moment on, whoever has started them: at most one client has the lock of `k` at any moment.
  `kernel_guard`, `Opt.kernel_guard`: both from the first instruction that the loader starts, on a processor that remembers translations, for the kernel compiled without and with CompCert's optimizations.  `guard_start`: there are such images and such a start.

  What stays outside: see KernelOpen.lean.
  This file depends on code under INRIA's non-commercial license (see ../README.md).
-/
import KernelOpen
import GuestAmong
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
open Many.Mixed (Town Stock Matches MSteps Poss start fresh)
open GuestGuard (GuardIn)
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option autoImplicit false
set_option linter.deprecated false
namespace KernelRuns
/-- **Compiled programs among strangers.**  The image has the program `p k` in page `k`, if `kn k`.  When the first program begins, it is the only process, known or not (`start`).  And if at some moment `t` the processes can be seen as `C`, each as a stranger or as a known program with its calls, then at every later moment at which a program runs, on every run, they can be seen as what `C` has become by steps of the machine of calls, in which exactly that is read and written which has gone over the wire -/
structure Among [End] (kn : Nat → Bool) (p : Nat → Prog) (img : Nat → Nat) (u : ULay) (t0 : TFull) : Prop where
  first_ : ∀ {n k t}, Passes u Quiet t0 n k t → n < 2 ^ 64 → t.x.p.prog.isSome → ∃ q, Matches kn p (first img) (netAt u t.x.p) (start kn q)
  later : ∀ {n t}, RunsT u t0 n t → t.x.p.prog.isSome → ∀ {C}, Matches kn p (first img) (netAt u t.x.p) C → ∀ {n' t'}, Obey u t n' t' → n + n' < 2 ^ 64 → t'.x.p.prog.isSome →
    ∃ es C', MSteps kn (Poss p) C (read es) (written es) C' ∧ Matches kn p (first img) (netAt u t'.x.p) C' ∧ t'.x.p.port.wire = t.x.p.port.wire ++ es.filterMap onWire
/-- **The lock holds.**  `t` is any moment at which a program runs.
    * `first_`: if the process `k` begins in `t`, with the page of the lock server, then the processes can be seen so that it knows who has its lock (`Seen`): nobody has;
    * `client`: if the process `c` begins in `t`, with the page of the client, then it can be seen as a client;
    * `later`: if they can be seen so in `t`, then also at every later moment at which a program runs, on every run, whatever the other programs are and do;
    * `one`: and then at most one client has the lock of `k` -/
structure Guarded [End] (o1 o2 : Bool) (img : Nat → Nat) (u : ULay) (t0 : TFull) : Prop where
  first_ : ∀ {n t}, RunsT u t0 n t → t.x.p.prog.isSome → ∀ {k m}, netAt u t.x.p k = some (child Solo.Parrot.base m) → (∀ i x, (GuestGuard.prog o1 o2 1).l[i]? = some x → (m i).toNat = x) → ∃ C, GuestGuard.Seen o1 o2 (first img) (netAt u t.x.p) C k
  client : ∀ {n t}, RunsT u t0 n t → t.x.p.prog.isSome → ∀ {C k c m}, GuestGuard.Seen o1 o2 (first img) (netAt u t.x.p) C k → c ≠ k → netAt u t.x.p c = some (child Solo.Parrot.base m) → (∀ i x, (GuestGuard.prog o1 o2 2).l[i]? = some x → (m i).toNat = x) →
    GuestGuard.Seen o1 o2 (first img) (netAt u t.x.p) (C.set c (some (.known (fresh 2 false)))) k
  later : ∀ {n t}, RunsT u t0 n t → t.x.p.prog.isSome → ∀ {C k}, GuestGuard.Seen o1 o2 (first img) (netAt u t.x.p) C k → ∀ {n' t'}, Obey u t n' t' → n + n' < 2 ^ 64 → t'.x.p.prog.isSome →
    ∃ es C', MSteps GuestGuard.kn (Poss (GuestGuard.prog o1 o2)) C (read es) (written es) C' ∧ GuestGuard.Seen o1 o2 (first img) (netAt u t'.x.p) C' k
  one : ∀ {n t}, RunsT u t0 n t → t.x.p.prog.isSome → ∀ {C k}, GuestGuard.Seen o1 o2 (first img) (netAt u t.x.p) C k → ∀ {c d}, Many.Mixed.Guard.Has 2 C c k → Many.Mixed.Guard.Has 2 C d k → c = d
section
variable {img : Nat → Nat} {u : ULay} {t0 : TFull}
theorem Anybody.among [End] (A : Anybody img u t0) {kn : Nat → Bool} {p : Nat → Prog} (Y : Stock kn p) (h : Many.Mixed.Has kn (fun k => (p k).l) img) : Among kn p img u t0 where
  first_ := fun {n k t} Q big pr => by
    obtain ⟨q, _, e, _⟩ := A.first_ Q big pr
    exact ⟨q, e ▸ Y.begun (Many.Mixed.first_starts Y h) q⟩
  later := fun {n t} R pr {C} m {n' t'} O big pr' => by
    obtain ⟨es, a, w⟩ := (A.later R pr).runs O big pr'
    obtain ⟨_, C', s, m'⟩ := m.acts Y (Many.Mixed.first_starts Y h).ro (A.later R pr).few a
    exact ⟨es, C', s, m', w⟩
theorem Anybody.guarded [End] (A : Anybody img u t0) {o1 o2 : Bool} (h : GuardIn o1 o2 img) : Guarded o1 o2 img u t0 where
  first_ := fun {n t} _ _ {k m} e b => GuestGuard.Seen.first e b
  client := fun {n t} _ _ {C k c m} s ne e b => s.client ne e b
  later := fun {n t} R pr {C k} s {n' t'} O big pr' => by
    obtain ⟨es, a, _⟩ := (A.later R pr).runs O big pr'
    obtain ⟨_, C', x, y⟩ := GuestGuard.guard_lock (Many.Mixed.first_starts GuestGuard.stock h).ro (A.later R pr).few s a
    exact ⟨es, C', x, y⟩
  one := fun {n t} R pr {C k} s {c d} a b => s.one (A.later R pr).few a b
variable {s : Early.State}
/-- **A lock that no program can break**, on the verified kernel in the finished file, from the first instruction that the loader starts, on a processor that remembers translations: the lock server and its clients are verified Rust programs, and nothing is asked of the other programs in the image -/
theorem kernel_guard {o1 o2 : Bool} (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (P : GuardIn o1 o2 img) (H : AtEntry spots front book frontBytes bootBytes text img s) : ∃ s', Early.run 15 s = some s' ∧ s'.long ∧
    TLeads (fun t0 => @Among spots.stop GuestGuard.kn (GuestGuard.prog o1 o2) img (spots.u spots_fine) t0 ∧ @Guarded spots.stop o1 o2 img (spots.u spots_fine) t0 ∧ t0.x.p.port.wire = s.x.p.port.wire) ⟨s'.x, since s 15⟩ := by
  obtain ⟨s', r, l, h⟩ := kernel_open hi H
  exact ⟨s', r, l, h.imp fun _ q => ⟨@Anybody.among _ _ _ spots.stop q.2.1 _ _ GuestGuard.stock P, @Anybody.guarded _ _ _ spots.stop q.2.1 _ _ P, q.2.2.2⟩⟩
/-- ... with a kernel that was compiled with CompCert's optimizations -/
theorem Opt.kernel_guard {o1 o2 : Bool} (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (P : GuardIn o1 o2 img) (H : AtEntry Opt.spots Opt.front Opt.book Opt.frontBytes Opt.bootBytes Opt.text img s) : ∃ s', Early.run 15 s = some s' ∧ s'.long ∧
    TLeads (fun t0 => @Among Opt.spots.stop GuestGuard.kn (GuestGuard.prog o1 o2) img (Opt.spots.u Opt.spots_fine) t0 ∧ @Guarded Opt.spots.stop o1 o2 img (Opt.spots.u Opt.spots_fine) t0 ∧ t0.x.p.port.wire = s.x.p.port.wire) ⟨s'.x, since s 15⟩ := by
  obtain ⟨s', r, l, h⟩ := Opt.kernel_open hi H
  exact ⟨s', r, l, h.imp fun _ q => ⟨@Anybody.among _ _ _ Opt.spots.stop q.2.1 _ _ GuestGuard.stock P, @Anybody.guarded _ _ _ Opt.spots.stop q.2.1 _ _ P, q.2.2.2⟩⟩
end
/-- all that is asked can be had: there are an image with the two programs in it and a state in which the loader has put the kernel's file with this image into memory -/
theorem guard_start (o1 o2 : Bool) : (∃ img s, GuardIn o1 o2 img ∧ (∀ i, i < 8192 → img i < 2 ^ 64) ∧ AtEntry spots front book frontBytes bootBytes text img s) ∧ ∃ img s, GuardIn o1 o2 img ∧ (∀ i, i < 8192 → img i < 2 ^ 64) ∧ AtEntry Opt.spots Opt.front Opt.book Opt.frontBytes Opt.bootBytes Opt.text img s := by
  obtain ⟨a, a1, a2⟩ := GuestGuard.guard_there o1 o2
  obtain ⟨s, h, _⟩ := loaded_there fun i _ => a2 i
  obtain ⟨s', h', _⟩ := Opt.loaded_there fun i _ => a2 i
  exact ⟨⟨a, s, a1, fun i _ => a2 i, h⟩, a, s', a1, fun i _ => a2 i, h'⟩
end KernelRuns
#print axioms KernelRuns.kernel_guard
#print axioms KernelRuns.Opt.kernel_guard
#print axioms KernelRuns.guard_start
