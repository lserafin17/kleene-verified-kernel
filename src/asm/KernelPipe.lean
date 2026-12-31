-- SPDX-License-Identifier: LicenseRef-INRIA-CompCert
/-
  Two verified Rust programs, connected by a pipe, on the verified kernel in the finished file, down to the characters on the wire of the serial port.

  `kernel_pipe`: from the first instruction on that the loader starts, on every path, with a processor that remembers translations: if the image has the line editor of `Tty.lean` in its first page and the filter of `Echo.lean` in its second one, as `GuestPipe.lean` puts them there, then at every moment what has gone out over the serial line is the beginning of what the line editor makes of what has come in, in capitals (`shout`); and all of it has gone out whenever a program runs while the first one is about to ask for a character and the second one has its window open.
  `Opt.kernel_pipe`: the same with a kernel that was compiled with CompCert's optimizations.  In both, each of the two programs may be compiled with or without them.
  `pipe_starts`: there are such images and such a start.

  What stays outside: see KernelSolo.lean and ManyRuns.lean.
  This file depends on code under INRIA's non-commercial license (see ../README.md).
-/
import KernelMany
import GuestPipe
open Evaluate MIR.Cl MIR.Cl.KernelMain MIR.Calls.Paging MIR.Calls.Paging.Process
open CompCert4Lean CompCert4Lean.Common
open Machine PlainCalls
open StartUp (Full)
open TlbBytes (TFull TLeads now)
open Trap.Entry.UserCode (ULay)
open Trap.Entry.Port (onWire)
open Solo (first)
open Solo.Parrot (read written)
open Guest.Tty (ints)
open Guest.Pipe (PipeIn shout)
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option autoImplicit false
set_option linter.deprecated false
namespace KernelRuns
/-- **The two programs in their pipe**: `t` is the first moment at which a program runs, on any path from `t0` on.  Then there is one process, with the number `q`, and it is what the image says (`first`); and on every run on which all programs do what their instructions say, to any later moment `t'`, `v` is what has gone over the wire since `t0`:
    * what has been written is the beginning of what the specification says about the characters that have been read so far;
    * and if a program runs in `t'` while both wait, in the memory of the machine as it is then (`netAt`), everything has been written. -/
def Shouts [End] (img : Nat → Nat) (u : ULay) (t0 : TFull) : Prop := ∀ {n k t}, Passes u Quiet t0 n k t → n < 2 ^ 64 → t.x.p.prog.isSome → ∃ q, netAt u t.x.p = Many.alone q (first img) ∧
  ∀ {n' t'}, Obey u t n' t' → n + n' + 1 < 2 ^ 64 → ∃ v, t'.x.p.port.wire = t0.x.p.port.wire ++ v ∧ ints (written v) <+: shout (ints (read v)) ∧
    (t'.x.p.prog.isSome → Many.Piped.Wait (netAt u t'.x.p) q → ints (written v) = shout (ints (read v)))
section
variable {img : Nat → Nat} {u : ULay} {t0 : TFull}
/-- what is written is what goes over the wire -/
theorem shouts_wire (h : PipeIn img) {q : Nat} {es N} (g : Many.Steps (Many.alone q (first img)) es N) : written (es.filterMap onWire) = written es := by
  rw [Solo.Hosted.written_wire]
  have p := (Guest.Pipe.pipe_shouts h g).1
  refine (List.map_congr_left fun c m => ?_).trans (List.map_id _)
  have : (0 : Int) ≤ (c : Int) ∧ (c : Int) < 256 := Guest.Pipe.shout_bytes _ _ (p.subset (List.mem_map_of_mem (f := fun c : Nat => (c : Int)) m))
  exact Nat.mod_eq_of_lt (by omega)
theorem Together.shouts [End] (A : Together img u t0) (h : PipeIn img) : Shouts img u t0 := fun {n k t} Q big pr => by
  obtain ⟨q, E⟩ := A Q big pr
  have S := Guest.Pipe.pipe_safe h (q := q)
  refine ⟨q, E.start, fun {n' t'} O big' => ?_⟩
  by_cases r : t'.x.p.prog.isSome
  · obtain ⟨⟨es, St, e⟩, _⟩ := E.runs S O big' r
    obtain ⟨a, b⟩ := Guest.Pipe.pipe_shouts h St
    exact ⟨_, e, by rw [shouts_wire h St, Solo.Hosted.read_wire]; exact a, fun _ w => by rw [shouts_wire h St, Solo.Hosted.read_wire]; exact b w⟩
  · obtain ⟨es, M, St, e⟩ := E.wire S O big'
    exact ⟨_, e, by rw [shouts_wire h St, Solo.Hosted.read_wire]; exact (Guest.Pipe.pipe_shouts h St).1, fun a => absurd a r⟩
variable {s : Early.State}
/-- **Two programs in Rust, each verified with the logic and compiled by the verified compiler, connected by a pipe, on the verified kernel** in the finished file, from the first instruction that the loader starts, on a processor that remembers translations, down to the characters on the wire of the serial port -/
theorem kernel_pipe (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (P : PipeIn img) (H : AtEntry spots front book frontBytes bootBytes text img s) : ∃ s', Early.run 15 s = some s' ∧ s'.long ∧
    TLeads (fun t0 => @Shouts spots.stop img (spots.u spots_fine) t0 ∧ t0.x.p.port.wire = s.x.p.port.wire) ⟨s'.x, since s 15⟩ := by
  obtain ⟨s', r, l, h⟩ := kernel_many hi H
  exact ⟨s', r, l, h.imp fun _ q => ⟨@Together.shouts _ _ _ spots.stop q.2.2.1 P, q.2.2.2⟩⟩
/-- ... with a kernel that was compiled with CompCert's optimizations -/
theorem Opt.kernel_pipe (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (P : PipeIn img) (H : AtEntry Opt.spots Opt.front Opt.book Opt.frontBytes Opt.bootBytes Opt.text img s) : ∃ s', Early.run 15 s = some s' ∧ s'.long ∧
    TLeads (fun t0 => @Shouts Opt.spots.stop img (Opt.spots.u Opt.spots_fine) t0 ∧ t0.x.p.port.wire = s.x.p.port.wire) ⟨s'.x, since s 15⟩ := by
  obtain ⟨s', r, l, h⟩ := Opt.kernel_many hi H
  exact ⟨s', r, l, h.imp fun _ q => ⟨@Together.shouts _ _ _ Opt.spots.stop q.2.2.1 P, q.2.2.2⟩⟩
end
/-- all that is asked can be had: there are an image with the two programs in it and a state in which the loader has put the kernel's file with this image into memory -/
theorem pipe_starts : (∃ img s, PipeIn img ∧ (∀ i, i < 8192 → img i < 2 ^ 64) ∧ AtEntry spots front book frontBytes bootBytes text img s) ∧ ∃ img s, PipeIn img ∧ (∀ i, i < 8192 → img i < 2 ^ 64) ∧ AtEntry Opt.spots Opt.front Opt.book Opt.frontBytes Opt.bootBytes Opt.text img s := by
  obtain ⟨a, a1, a2⟩ := Guest.Pipe.pipe_there false false
  obtain ⟨b, b1, b2⟩ := Guest.Pipe.pipe_there true true
  obtain ⟨s, h, _⟩ := loaded_there fun i _ => a2 i
  obtain ⟨s', h', _⟩ := Opt.loaded_there fun i _ => b2 i
  exact ⟨⟨a, s, ⟨_, _, a1⟩, fun i _ => a2 i, h⟩, b, s', ⟨_, _, b1⟩, fun i _ => b2 i, h'⟩
end KernelRuns
#print axioms KernelRuns.kernel_pipe
#print axioms KernelRuns.Opt.kernel_pipe
#print axioms KernelRuns.pipe_starts
