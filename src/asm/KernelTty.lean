-- SPDX-License-Identifier: LicenseRef-INRIA-CompCert
/-
  A verified Rust program on the verified kernel: the line editor of `Tty.lean`, with the kernel in the finished file, down to the characters on the wire of the serial port.

  `kernel_tty`: from the first instruction on that the loader starts, on every path, with a processor that remembers translations: if the image begins with the bytes of `GuestTty.lean`, then at every moment what has gone out over the serial line is the beginning of what the specification (`cook` in `Tty.lean`, a function on lists of ten lines) says about what has come in; and whenever the program asks for a character, all of it has gone out.
  `Opt.kernel_tty`: the same with a kernel that was compiled with CompCert's optimizations.  In both, the program may be compiled with or without them.

  `tty_starts`: there are such images and such a start.

  What stays outside: see KernelSolo.lean.
  This file depends on code under INRIA's non-commercial license (see ../README.md).
-/
import KernelSolo
import GuestTty
open Evaluate MIR.Cl MIR.Cl.KernelMain MIR.Calls.Paging MIR.Calls.Paging.Process
open CompCert4Lean CompCert4Lean.Common
open Machine PlainCalls
open StartUp (Full)
open TlbBytes (TFull TLeads now)
open Trap.Entry.UserCode (ULay)
open Trap.Entry.Port (onWire)
open Solo (Safe Steps look tables first)
open Solo.Parrot (read written)
open MIR.Tty (cook)
open Guest.Tty (ints TtyIn)
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option autoImplicit false
set_option linter.deprecated false
namespace KernelRuns
/-- **The first program edits lines**: `t` is the first moment at which it runs, on any path from `t0` on; then on every run on which it does what its instructions say, to any later moment `t'`, `v` is what has gone over the wire since `t0`:
    * what has been written is the beginning of what the specification says about the characters that have been read so far;
    * and if the program runs in `t'` and is about to ask for a character, everything has been written. -/
def EditsLines [End] (u : ULay) (t0 : TFull) : Prop := ∀ {n k t}, Passes u Quiet t0 n k t → n < 2 ^ 64 → t.x.p.prog.isSome → ∃ q, Who u t.x.p q ∧
  ∀ {n' t'}, Obeys u q t n' t' → n + n' + 1 < 2 ^ 64 → ∃ v, t'.x.p.port.wire = t0.x.p.port.wire ++ v ∧ ints (written v) <+: (cook (ints (read v))).2 ∧
    (t'.x.p.prog.isSome → Who u t'.x.p q → (look (tables t'.x.p) t'.x.p).calls → (look (tables t'.x.p) t'.x.p).st.g 0 = 8 → ints (written v) = (cook (ints (read v))).2)
/-- what is written is what goes over the wire -/
theorem same_wire {img : Nat → Nat} (h : TtyIn img) {es s} (g : Steps (first img) es s) : written (es.filterMap onWire) = written es := by
  rw [Solo.Hosted.written_wire]
  have p := (Guest.Tty.text_edits h g).1
  refine (List.map_congr_left fun c m => ?_).trans (List.map_id _)
  have := (Guest.Tty.cook_bytes _).2 _ (p.subset (List.mem_map_of_mem (f := fun c : Nat => (c : Int)) m))
  exact Nat.mod_eq_of_lt (by omega)
section
variable {img : Nat → Nat} {u : ULay} {t0 : TFull}
theorem Alone.edits [End] (A : Alone img u t0) (h : TtyIn img) : EditsLines u t0 := fun {n k t} Q big pr => by
  obtain ⟨q, w, _, g⟩ := A Q big pr
  refine ⟨q, w, fun {n' t'} O big' => ?_⟩
  obtain ⟨g1, g2⟩ := g (Guest.Tty.text_safe h) O big'
  by_cases r : t'.x.p.prog.isSome ∧ Who u t'.x.p q
  · obtain ⟨⟨es, St, e⟩, _⟩ := g2 r.1 r.2
    obtain ⟨a, b⟩ := Guest.Tty.text_edits h St
    exact ⟨_, e, by rw [same_wire h St, Solo.Hosted.read_wire]; exact a, fun _ _ c g8 => by rw [same_wire h St, Solo.Hosted.read_wire]; exact b c g8⟩
  · obtain ⟨es, s, St, e⟩ := g1
    exact ⟨_, e, by rw [same_wire h St, Solo.Hosted.read_wire]; exact (Guest.Tty.text_edits h St).1, fun a b => absurd ⟨a, b⟩ r⟩
variable {s : Early.State}
/-- **A line editor in Rust, verified with the logic, compiled by the verified compiler, on the verified kernel** in the finished file, from the first instruction that the loader starts, on a processor that remembers translations, down to the characters on the wire of the serial port -/
theorem kernel_tty (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (P : TtyIn img) (H : AtEntry spots front book frontBytes bootBytes text img s) : ∃ s', Early.run 15 s = some s' ∧ s'.long ∧
    TLeads (fun t0 => @EditsLines spots.stop (spots.u spots_fine) t0 ∧ t0.x.p.port.wire = s.x.p.port.wire) ⟨s'.x, since s 15⟩ := by
  obtain ⟨s', r, l, h⟩ := kernel_solo hi H
  exact ⟨s', r, l, h.imp fun _ q => ⟨@Alone.edits _ _ _ spots.stop q.2.2.1 P, q.2.2.2⟩⟩
/-- ... with a kernel that was compiled with CompCert's optimizations -/
theorem Opt.kernel_tty (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (P : TtyIn img) (H : AtEntry Opt.spots Opt.front Opt.book Opt.frontBytes Opt.bootBytes Opt.text img s) : ∃ s', Early.run 15 s = some s' ∧ s'.long ∧
    TLeads (fun t0 => @EditsLines Opt.spots.stop (Opt.spots.u Opt.spots_fine) t0 ∧ t0.x.p.port.wire = s.x.p.port.wire) ⟨s'.x, since s 15⟩ := by
  obtain ⟨s', r, l, h⟩ := Opt.kernel_solo hi H
  exact ⟨s', r, l, h.imp fun _ q => ⟨@Alone.edits _ _ _ Opt.spots.stop q.2.2.1 P, q.2.2.2⟩⟩
end
/-- all that is asked can be had: there are an image with the line editor in it and a state in which the loader has put the kernel's file with this image into memory -/
theorem tty_starts : (∃ img s, TtyIn img ∧ (∀ i, i < 8192 → img i < 2 ^ 64) ∧ AtEntry spots front book frontBytes bootBytes text img s) ∧ ∃ img s, TtyIn img ∧ (∀ i, i < 8192 → img i < 2 ^ 64) ∧ AtEntry Opt.spots Opt.front Opt.book Opt.frontBytes Opt.bootBytes Opt.text img s := by
  obtain ⟨⟨a, a1, a2⟩, b, b1, b2⟩ := Guest.Tty.tty_there
  obtain ⟨s, h, _⟩ := loaded_there fun i _ => a2 i
  obtain ⟨s', h', _⟩ := Opt.loaded_there fun i _ => b2 i
  exact ⟨⟨a, s, .inl a1, fun i _ => a2 i, h⟩, b, s', .inr b1, fun i _ => b2 i, h'⟩
end KernelRuns
#print axioms KernelRuns.kernel_tty
#print axioms KernelRuns.Opt.kernel_tty
#print axioms KernelRuns.tty_starts
