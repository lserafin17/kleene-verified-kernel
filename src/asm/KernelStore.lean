-- SPDX-License-Identifier: LicenseRef-INRIA-CompCert
/-
  A store in Rust that keeps what it is given, on the verified kernel in the finished file, **among any other programs**.

    * `Stored`: for the two programs of `GuestStoreAmong.lean` in the pages 1 and 2 of the image, whatever is in the others: from the first moment of the store `k` on, and for every client from its first moment on, whoever has started them: every answer that a client gets about its own words is what it has put there last, and so what it writes is the beginning of its text.
  `kernel_store`, `Opt.kernel_store`: this, and `Among` of `KernelGuard.lean` for these programs, from the first instruction that the loader starts, on a processor that remembers translations, for the kernel compiled without and with CompCert's optimizations.  `store_start`: there are such images and such a start.

  What stays outside: see KernelOpen.lean.
  This file depends on code under INRIA's non-commercial license (see ../README.md).
-/
import KernelGuard
import GuestStoreAmong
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
open Many.Mixed.Store (Right notes wrote Uses busy soon St)
open GuestStore (StoreIn)
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option autoImplicit false
set_option linter.deprecated false
namespace KernelRuns
/-- **The store keeps what it is given.**  `t` is any moment at which a program runs.
    * `first_`: if the process `k` begins in `t`, with the page of the store, then the processes can be seen so that all its clients find there what they have put there (`Seen`): there is none yet;
    * `client`: if the process `c` begins in `t`, with the page of the client, then it can be seen as a client;
    * `later`: if they can be seen so in `t`, then also at every later moment at which a program runs, on every run, whatever the other programs are and do;
    * `right`, `kept`, `writes`: and then each answer that a client has got from the store about its own words is what it had put there last, what it has put there is in the memory of the store, as its protocol has it, when the store has looked at the message that it has then, and what the client has written is the beginning of its text -/
structure Stored [End] (o1 o2 : Bool) (img : Nat → Nat) (u : ULay) (t0 : TFull) : Prop where
  first_ : ∀ {n t}, RunsT u t0 n t → t.x.p.prog.isSome → ∀ {k m}, netAt u t.x.p k = some (child Solo.Parrot.base m) → (∀ i x, (GuestStore.prog o1 o2 1).l[i]? = some x → (m i).toNat = x) → ∃ C, GuestStore.Seen o1 o2 (first img) (netAt u t.x.p) C k
  client : ∀ {n t}, RunsT u t0 n t → t.x.p.prog.isSome → ∀ {C k c m}, GuestStore.Seen o1 o2 (first img) (netAt u t.x.p) C k → c ≠ k → netAt u t.x.p c = some (child Solo.Parrot.base m) → (∀ i x, (GuestStore.prog o1 o2 2).l[i]? = some x → (m i).toNat = x) →
    GuestStore.Seen o1 o2 (first img) (netAt u t.x.p) (C.set c (some (.known (fresh 2 false)))) k
  later : ∀ {n t}, RunsT u t0 n t → t.x.p.prog.isSome → ∀ {C k}, GuestStore.Seen o1 o2 (first img) (netAt u t.x.p) C k → ∀ {n' t'}, Obey u t n' t' → n + n' < 2 ^ 64 → t'.x.p.prog.isSome →
    ∃ es C', MSteps GuestStore.kn (Poss (GuestStore.prog o1 o2)) C (read es) (written es) C' ∧ GuestStore.Seen o1 o2 (first img) (netAt u t'.x.p) C' k
  right : ∀ {n t}, RunsT u t0 n t → t.x.p.prog.isSome → ∀ {C k}, GuestStore.Seen o1 o2 (first img) (netAt u t.x.p) C k → ∀ {c X}, C c = some (.known X) → c ≠ k → X.k = 2 → Right MIR.Store.scribeP busy k X.A
  kept : ∀ {n t}, RunsT u t0 n t → t.x.p.prog.isSome → ∀ {C k}, GuestStore.Seen o1 o2 (first img) (netAt u t.x.p) C k → ∀ {c X G}, C c = some (.known X) → c ≠ k → X.k = 2 → C k = some (.known G) → ∀ {s}, St G s → ∀ {j v}, j < 16 → notes k X.A j = some v → soon G s (16 * c + j) = v
  writes : ∀ {n t}, RunsT u t0 n t → t.x.p.prog.isSome → ∀ {C k}, GuestStore.Seen o1 o2 (first img) (netAt u t.x.p) C k → ∀ {c X}, C c = some (.known X) → c ≠ k → X.k = 2 → ∀ {s}, MIR.Store.scribeP.run (Many.Library.evs X.A) = some s → ∀ {me}, Uses me k s → wrote X.A <+: Many.Mixed.Store.text me
section
variable {img : Nat → Nat} {u : ULay} {t0 : TFull}
theorem Anybody.stored [End] (A : Anybody img u t0) {o1 o2 : Bool} (h : StoreIn o1 o2 img) : Stored o1 o2 img u t0 where
  first_ := fun {n t} _ _ {k m} e b => GuestStore.Seen.first e b
  client := fun {n t} _ _ {C k c m} s ne e b => s.client ne e b
  later := fun {n t} R pr {C k} s {n' t'} O big pr' => by
    obtain ⟨es, a, _⟩ := (A.later R pr).runs O big pr'
    obtain ⟨_, C', x, y⟩ := GuestStore.store_keeps (Many.Mixed.first_starts GuestStore.stock h).ro (A.later R pr).few s a
    exact ⟨es, C', x, y⟩
  right := fun {n t} R pr {C k} s {c X} e ck l => s.right (A.later R pr).few e ck l
  kept := fun {n t} R pr {C k} s {c X G} e ck l g {_} i {j v} j16 n => s.kept (A.later R pr).few e ck l g i j16 n
  writes := fun {n t} R pr {C k} s {c X} e ck l {_} r {_} u => s.writes (A.later R pr).few e ck l r u
variable {s : Early.State}
/-- **A store that keeps what it is given, whatever the other programs do**, on the verified kernel in the finished file, from the first instruction that the loader starts, on a processor that remembers translations: the store and its clients are verified Rust programs, and nothing is asked of the other programs in the image -/
theorem kernel_store {o1 o2 : Bool} (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (P : StoreIn o1 o2 img) (H : AtEntry spots front book frontBytes bootBytes text img s) : ∃ s', Early.run 15 s = some s' ∧ s'.long ∧
    TLeads (fun t0 => @Among spots.stop GuestStore.kn (GuestStore.prog o1 o2) img (spots.u spots_fine) t0 ∧ @Stored spots.stop o1 o2 img (spots.u spots_fine) t0 ∧ t0.x.p.port.wire = s.x.p.port.wire) ⟨s'.x, since s 15⟩ := by
  obtain ⟨s', r, l, h⟩ := kernel_open hi H
  exact ⟨s', r, l, h.imp fun _ q => ⟨@Anybody.among _ _ _ spots.stop q.2.1 _ _ GuestStore.stock P, @Anybody.stored _ _ _ spots.stop q.2.1 _ _ P, q.2.2.2⟩⟩
/-- ... with a kernel that was compiled with CompCert's optimizations -/
theorem Opt.kernel_store {o1 o2 : Bool} (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (P : StoreIn o1 o2 img) (H : AtEntry Opt.spots Opt.front Opt.book Opt.frontBytes Opt.bootBytes Opt.text img s) : ∃ s', Early.run 15 s = some s' ∧ s'.long ∧
    TLeads (fun t0 => @Among Opt.spots.stop GuestStore.kn (GuestStore.prog o1 o2) img (Opt.spots.u Opt.spots_fine) t0 ∧ @Stored Opt.spots.stop o1 o2 img (Opt.spots.u Opt.spots_fine) t0 ∧ t0.x.p.port.wire = s.x.p.port.wire) ⟨s'.x, since s 15⟩ := by
  obtain ⟨s', r, l, h⟩ := Opt.kernel_open hi H
  exact ⟨s', r, l, h.imp fun _ q => ⟨@Anybody.among _ _ _ Opt.spots.stop q.2.1 _ _ GuestStore.stock P, @Anybody.stored _ _ _ Opt.spots.stop q.2.1 _ _ P, q.2.2.2⟩⟩
end
/-- all that is asked can be had: there are an image with the two programs in it and a state in which the loader has put the kernel's file with this image into memory -/
theorem store_start (o1 o2 : Bool) : (∃ img s, StoreIn o1 o2 img ∧ (∀ i, i < 8192 → img i < 2 ^ 64) ∧ AtEntry spots front book frontBytes bootBytes text img s) ∧ ∃ img s, StoreIn o1 o2 img ∧ (∀ i, i < 8192 → img i < 2 ^ 64) ∧ AtEntry Opt.spots Opt.front Opt.book Opt.frontBytes Opt.bootBytes Opt.text img s := by
  obtain ⟨a, a1, a2⟩ := GuestStore.store_there o1 o2
  obtain ⟨s, h, _⟩ := loaded_there fun i _ => a2 i
  obtain ⟨s', h', _⟩ := Opt.loaded_there fun i _ => a2 i
  exact ⟨⟨a, s, a1, fun i _ => a2 i, h⟩, a, s', a1, fun i _ => a2 i, h'⟩
end KernelRuns
#print axioms KernelRuns.kernel_store
#print axioms KernelRuns.Opt.kernel_store
#print axioms KernelRuns.store_start
