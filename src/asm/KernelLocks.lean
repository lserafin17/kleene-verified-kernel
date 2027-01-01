-- SPDX-License-Identifier: LicenseRef-INRIA-CompCert
/-
  A lock server and any number of clients, verified Rust programs, on the verified kernel in the finished file, down to the characters on the wire of the serial port.

  `kernel_locks`: from the first instruction on that the loader starts, on every path, with a processor that remembers translations: if the image has the three programs of `GuestLocks.lean` in its first three pages, then at every moment what has gone out over the serial line since the kernel began are whole lines, one after the other, each written by one process, though up to 14 clients want to write at the same time, and though every letter is a system call of its own.
  `Opt.kernel_locks`: the same with a kernel that was compiled with CompCert's optimizations.  In both, each of the programs may be compiled with or without them.
  `locks_start`: there are such images and such a start.

  What stays outside: see KernelSolo.lean and ManyRuns.lean.
  This file depends on code under INRIA's non-commercial license (see ../README.md).
-/
import KernelMany
import GuestLocks
open Evaluate MIR.Cl MIR.Cl.KernelMain MIR.Calls.Paging MIR.Calls.Paging.Process
open CompCert4Lean CompCert4Lean.Common
open Machine PlainCalls
open StartUp (Full)
open TlbBytes (TFull TLeads now)
open Trap.Entry.UserCode (ULay)
open Trap.Entry.Port (onWire)
open Solo (first)
open Solo.Parrot (read written)
open GuestLocks (LocksIn)
open Many.Mutex (Whole line)
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option autoImplicit false
set_option linter.deprecated false
namespace KernelRuns
/-- **Only whole lines**: `t` is the first moment at which a program runs, on any path from `t0` on.  Then there is one process, with the number `q`, and it is what the image says (`first`); and on every run on which all programs do what their instructions say, to any later moment `t'`, whoever is at work then, what has been written over the wire since `t0` are whole lines (`line` in `Mutex.lean`), each by one process; of the last one perhaps only the beginning -/
def WholeLines [End] (img : Nat → Nat) (u : ULay) (t0 : TFull) : Prop := ∀ {n k t}, Passes u Quiet t0 n k t → n < 2 ^ 64 → t.x.p.prog.isSome → ∃ q, netAt u t.x.p = Many.alone q (first img) ∧
  ∀ {n' t'}, Obey u t n' t' → n + n' + 1 < 2 ^ 64 → ∃ v, t'.x.p.port.wire = t0.x.p.port.wire ++ v ∧ Whole (written v)
/-- what is in a line goes over the wire as it is -/
theorem whole_bytes {O : List Nat} (h : Whole O) : O.map (· % 256) = O := by
  obtain ⟨ids, l, p⟩ := h
  refine (List.map_congr_left fun c m => ?_).trans (List.map_id _)
  obtain ⟨i, mi, h⟩ := List.mem_flatMap.1 (p.subset m)
  have := l i mi
  unfold line at h
  rcases List.mem_append.1 h with h | h
  · obtain ⟨_, rfl⟩ := List.mem_replicate.1 h; exact Nat.mod_eq_of_lt (by omega)
  · cases List.mem_singleton.1 h; rfl
section
variable {img : Nat → Nat} {u : ULay} {t0 : TFull}
theorem Together.lines [End] (A : Together img u t0) (h : LocksIn img) : WholeLines img u t0 := fun {n k t} Q big pr => by
  obtain ⟨q, E⟩ := A Q big pr
  refine ⟨q, E.start, fun {n' t'} O big' => ?_⟩
  obtain ⟨es, M, St, e⟩ := E.wire (GuestLocks.locks_safe h) O big'
  have w := GuestLocks.locks_lines h St
  exact ⟨_, e, by rw [Solo.Hosted.written_wire, whole_bytes w]; exact w⟩
variable {s : Early.State}
/-- **Mutual exclusion by a verified lock server in Rust, for its verified clients, on the verified kernel** in the finished file, from the first instruction that the loader starts, on a processor that remembers translations, down to the characters on the wire of the serial port -/
theorem kernel_locks (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (P : LocksIn img) (H : AtEntry spots front book frontBytes bootBytes text img s) : ∃ s', Early.run 15 s = some s' ∧ s'.long ∧
    TLeads (fun t0 => @WholeLines spots.stop img (spots.u spots_fine) t0 ∧ t0.x.p.port.wire = s.x.p.port.wire) ⟨s'.x, since s 15⟩ := by
  obtain ⟨s', r, l, h⟩ := kernel_many hi H
  exact ⟨s', r, l, h.imp fun _ q => ⟨@Together.lines _ _ _ spots.stop q.2.2.1 P, q.2.2.2⟩⟩
/-- ... with a kernel that was compiled with CompCert's optimizations -/
theorem Opt.kernel_locks (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (P : LocksIn img) (H : AtEntry Opt.spots Opt.front Opt.book Opt.frontBytes Opt.bootBytes Opt.text img s) : ∃ s', Early.run 15 s = some s' ∧ s'.long ∧
    TLeads (fun t0 => @WholeLines Opt.spots.stop img (Opt.spots.u Opt.spots_fine) t0 ∧ t0.x.p.port.wire = s.x.p.port.wire) ⟨s'.x, since s 15⟩ := by
  obtain ⟨s', r, l, h⟩ := Opt.kernel_many hi H
  exact ⟨s', r, l, h.imp fun _ q => ⟨@Together.lines _ _ _ Opt.spots.stop q.2.2.1 P, q.2.2.2⟩⟩
end
/-- all that is asked can be had: there are an image with the three programs in it and a state in which the loader has put the kernel's file with this image into memory -/
theorem locks_start : (∃ img s, LocksIn img ∧ (∀ i, i < 8192 → img i < 2 ^ 64) ∧ AtEntry spots front book frontBytes bootBytes text img s) ∧ ∃ img s, LocksIn img ∧ (∀ i, i < 8192 → img i < 2 ^ 64) ∧ AtEntry Opt.spots Opt.front Opt.book Opt.frontBytes Opt.bootBytes Opt.text img s := by
  obtain ⟨a, a1, a2⟩ := GuestLocks.locks_there false false false
  obtain ⟨b, b1, b2⟩ := GuestLocks.locks_there true true true
  obtain ⟨s, h, _⟩ := loaded_there fun i _ => a2 i
  obtain ⟨s', h', _⟩ := Opt.loaded_there fun i _ => b2 i
  exact ⟨⟨a, s, ⟨_, _, _, a1⟩, fun i _ => a2 i, h⟩, b, s', ⟨_, _, _, b1⟩, fun i _ => b2 i, h'⟩
end KernelRuns
#print axioms KernelRuns.kernel_locks
#print axioms KernelRuns.Opt.kernel_locks
#print axioms KernelRuns.locks_start
