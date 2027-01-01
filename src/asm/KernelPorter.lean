-- SPDX-License-Identifier: LicenseRef-INRIA-CompCert
/-
  A server in Rust that nobody can silence, on the verified kernel in the finished file, **among any other programs**.

    * `Noticed`: for compiled programs with the library of `Library.lean`, in some pages of the image, whatever is in the others: from every moment on at which a program runs, on every run, the processes **and the kernel's notes about who has knocked**, in the bytes of the memory, are those of the machine of calls with strangers and notes (`NSteps` in `Mixed.lean`);
    * `Unsilenced`: for the porter of `GuestPorter.lean` in page 1: from its first moment on, whoever has started it: whoever has knocked at it is on its list, in every later moment, until it has answered him; and whoever is on its list has knocked himself.
  `kernel_porter`, `Opt.kernel_porter`: both from the first instruction that the loader starts, on a processor that remembers translations, for the kernel compiled without and with CompCert's optimizations.  `porter_start`: there are such images and such a start.

  Nothing is said about when somebody is answered.  What stays outside: see KernelOpen.lean.
  This file depends on code under INRIA's non-commercial license (see ../README.md).
-/
import KernelNoted
import GuestPorter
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
open Many.Mixed (Stock Matches NSteps Poss)
open Many.Mixed.Porter (Listed Answered Knocked)
open GuestPorter (PorterIn prog_ kn)
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option autoImplicit false
set_option linter.deprecated false
namespace KernelRuns
/-- **Compiled programs among strangers, with the kernel's notes.**  The image has the program `p k` in page `k`, if `kn k`.  If at some moment `t` the processes can be seen as `C`, each as a stranger or as a known program with its calls, then at every later moment at which a program runs, on every run, they can be seen as what `C` has become by steps of the machine of calls, in which the notes go from those in the bytes then to those in the bytes now; and exactly that is read and written which has gone over the wire -/
def Noticed [End] (kn : Nat → Bool) (p : Nat → Prog) (img : Nat → Nat) (u : ULay) (t0 : TFull) : Prop := ∀ {n t}, RunsT u t0 n t → t.x.p.prog.isSome → ∀ {C}, Matches kn p (first img) (netAt u t.x.p) C → ∀ {n' t'}, Obey u t n' t' → n + n' < 2 ^ 64 → t'.x.p.prog.isSome →
  ∃ es C', NSteps kn (Poss p) C (notesAt u t.x.p) (read es) (written es) C' (notesAt u t'.x.p) ∧ Matches kn p (first img) (netAt u t'.x.p) C' ∧ t'.x.p.port.wire = t.x.p.port.wire ++ es.filterMap onWire
/-- **Nobody can silence the porter.**  `t` is any moment at which a program runs.
    * `first_`: if the process `q` begins in `t`, with the page of the porter, then the processes can be seen so that it is one (`Seen`);
    * `later`: if they can be seen so in `t`, then also at every later moment at which a program runs, on every run, whatever the other programs are and do.  Then every process `c` that was on the list of `q` still is, or has been answered since; and every one that is on it now was on it in `t`, or has knocked itself since.  (`Listed`: its bit is in the kernel's notes, or `q` has been told of it and hasn't come to it yet) -/
structure Unsilenced [End] (o : Bool) (img : Nat → Nat) (u : ULay) (t0 : TFull) : Prop where
  first_ : ∀ {n t}, RunsT u t0 n t → t.x.p.prog.isSome → ∀ {q m}, netAt u t.x.p q = some (child Solo.Parrot.base m) → (∀ i x, (prog_ o 1).l[i]? = some x → (m i).toNat = x) → ∃ C, GuestPorter.Seen o (first img) (netAt u t.x.p) C q
  later : ∀ {n t}, RunsT u t0 n t → t.x.p.prog.isSome → ∀ {C q}, GuestPorter.Seen o (first img) (netAt u t.x.p) C q → ∀ {n' t'}, Obey u t n' t' → n + n' < 2 ^ 64 → t'.x.p.prog.isSome →
    ∃ es C', NSteps kn (Poss (prog_ o)) C (notesAt u t.x.p) (read es) (written es) C' (notesAt u t'.x.p) ∧ GuestPorter.Seen o (first img) (netAt u t'.x.p) C' q ∧
      (∀ c, Listed 1 C (notesAt u t.x.p) q c → Listed 1 C' (notesAt u t'.x.p) q c ∨ Answered kn (Poss (prog_ o)) 1 C (notesAt u t.x.p) q c C' (notesAt u t'.x.p)) ∧
      ∀ c, Listed 1 C' (notesAt u t'.x.p) q c → Listed 1 C (notesAt u t.x.p) q c ∨ Knocked kn (Poss (prog_ o)) C (notesAt u t.x.p) c q C' (notesAt u t'.x.p)
section
variable {img : Nat → Nat} {u : ULay} {t0 : TFull}
theorem Noting.noticed [End] (A : Noting u t0) {kn : Nat → Bool} {p : Nat → Prog} (Y : Stock kn p) (h : Many.Mixed.Has kn (fun k => (p k).l) img) : Noticed kn p img u t0 := fun {n t} R pr {C} m {n' t'} O big pr' => by
  have N := A R pr (by omega)
  obtain ⟨es, a, w⟩ := N.runs O big pr'
  obtain ⟨C', s, m'⟩ := m.noted Y (Many.Mixed.first_starts Y h).ro N.few N.fit a
  exact ⟨es, C', s, m', w⟩
theorem Noting.unsilenced [End] (A : Noting u t0) {o : Bool} (h : PorterIn o img) : Unsilenced o img u t0 where
  first_ := fun {n t} _ _ {q m} e b => GuestPorter.Seen.first e b
  later := fun {n t} R pr {C q} s {n' t'} O big pr' => by
    have N := A R pr (by omega)
    obtain ⟨es, a, _⟩ := N.runs O big pr'
    obtain ⟨C', x⟩ := GuestPorter.porter_on (Many.Mixed.first_starts GuestPorter.stock h).ro N.few N.fit s a
    exact ⟨es, C', x⟩
variable {s : Early.State}
/-- **A server that no program can silence**, on the verified kernel in the finished file, from the first instruction that the loader starts, on a processor that remembers translations: the porter is a verified Rust program, and nothing is asked of the other programs in the image -/
theorem kernel_porter {o : Bool} (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (P : PorterIn o img) (H : AtEntry spots front book frontBytes bootBytes text img s) : ∃ s', Early.run 15 s = some s' ∧ s'.long ∧
    TLeads (fun t0 => @Noticed spots.stop kn (prog_ o) img (spots.u spots_fine) t0 ∧ @Unsilenced spots.stop o img (spots.u spots_fine) t0 ∧ t0.x.p.port.wire = s.x.p.port.wire) ⟨s'.x, since s 15⟩ := by
  obtain ⟨s', r, l, h⟩ := kernel_noted hi H
  exact ⟨s', r, l, h.imp fun _ q => ⟨@Noting.noticed _ _ _ spots.stop q.2.1 _ _ GuestPorter.stock P, @Noting.unsilenced _ _ _ spots.stop q.2.1 _ P, q.2.2.2.2⟩⟩
/-- ... with a kernel that was compiled with CompCert's optimizations -/
theorem Opt.kernel_porter {o : Bool} (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (P : PorterIn o img) (H : AtEntry Opt.spots Opt.front Opt.book Opt.frontBytes Opt.bootBytes Opt.text img s) : ∃ s', Early.run 15 s = some s' ∧ s'.long ∧
    TLeads (fun t0 => @Noticed Opt.spots.stop kn (prog_ o) img (Opt.spots.u Opt.spots_fine) t0 ∧ @Unsilenced Opt.spots.stop o img (Opt.spots.u Opt.spots_fine) t0 ∧ t0.x.p.port.wire = s.x.p.port.wire) ⟨s'.x, since s 15⟩ := by
  obtain ⟨s', r, l, h⟩ := Opt.kernel_noted hi H
  exact ⟨s', r, l, h.imp fun _ q => ⟨@Noting.noticed _ _ _ Opt.spots.stop q.2.1 _ _ GuestPorter.stock P, @Noting.unsilenced _ _ _ Opt.spots.stop q.2.1 _ P, q.2.2.2.2⟩⟩
end
/-- all that is asked can be had: there are an image with the porter in it and a state in which the loader has put the kernel's file with this image into memory -/
theorem porter_start (o : Bool) : (∃ img s, PorterIn o img ∧ (∀ i, i < 8192 → img i < 2 ^ 64) ∧ AtEntry spots front book frontBytes bootBytes text img s) ∧ ∃ img s, PorterIn o img ∧ (∀ i, i < 8192 → img i < 2 ^ 64) ∧ AtEntry Opt.spots Opt.front Opt.book Opt.frontBytes Opt.bootBytes Opt.text img s := by
  obtain ⟨a, a1, a2⟩ := GuestPorter.porter_there o
  obtain ⟨s, h, _⟩ := loaded_there fun i _ => a2 i
  obtain ⟨s', h', _⟩ := Opt.loaded_there fun i _ => a2 i
  exact ⟨⟨a, s, a1, fun i _ => a2 i, h⟩, a, s', a1, fun i _ => a2 i, h'⟩
end KernelRuns
#print axioms KernelRuns.kernel_porter
#print axioms KernelRuns.Opt.kernel_porter
#print axioms KernelRuns.porter_start
