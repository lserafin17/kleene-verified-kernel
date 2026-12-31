-- SPDX-License-Identifier: LicenseRef-INRIA-CompCert
/-
  Whatever is typed, the kernel in the finished file can get the program to answer it.

  `kernel_tty` says that what the line editor writes is always the beginning of the right answer.  A kernel that never gives the program a character would do that too.  Here is the other half: at every moment on every run of the same machine at which the program runs, whatever has been typed so far, and for every text, there is a run on from there on which exactly this text comes in over the wire and exactly what the specification says goes out.
  So it never gets into a state from which it can no longer do its work.

  `kernel_gets`: the same for every image whose first program is safe on the machine of `Solo.lean`, and for all that it can get to there when it is known what is typed (`Solo.Gets`).
  `kernel_answers`: for the line editor of `Tty.lean`, together with `kernel_tty`.  `kernel_echoes`: for the 34 bytes of `Parrot.lean`, together with `kernel_parrot`.  All three also for the kernel that was compiled with CompCert's optimizations, with `Opt.` in front.

  What stays outside: see KernelSolo.lean.  That there is a run doesn't say that it is likely, nor that every run gets there.
  This file depends on code under INRIA's non-commercial license (see ../README.md).
-/
import KernelTty
import Chosen
open Evaluate MIR.Cl MIR.Cl.KernelMain MIR.Calls.Paging MIR.Calls.Paging.Process
open CompCert4Lean CompCert4Lean.Common CompCert4Lean.Common.AST CompCert4Lean.Common.Events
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

/-! ## The line editor on the small machine -/
namespace Guest.Tty
open Solo.Hosted (Hosts In Placed)
open CompCert4Lean.Common.Behaviors (program_behaves)
open MIR.Cl.Tty
/-- the specification never writes more characters than have come in -/
theorem cook_length (l : List Int) : (cook l).2.length + (cook l).1.length ≤ l.length := by
  refine Solo.Hosted.snoc_ind (P := fun l => (cook l).2.length + (cook l).1.length ≤ l.length) (Nat.le_refl _) (fun l n ih => ?_) l
  rw [MIR.Tty.cook_snoc, List.length_append, List.length_singleton]
  unfold MIR.Tty.key
  dsimp only
  split
  · simp only [List.length_append, List.length_singleton, List.length_nil]; omega
  · split
    · simp only [List.length_dropLast]; omega
    · split
      · simp only [List.length_append, List.length_singleton]; omega
      · omega
section
variable {cf : Config.CompilerConfig} {T : List Linked.Place} {l : List Nat} {hi N : Nat} {p : X86.Asm.program} (F : Fits cf T l hi N p) (E : ∀ {sh}, AnyReturn.Fine sh → ∀ {beh}, program_behaves (AnyReturn.Any.semantics cf io need sh N p) beh → Edits beh)
include F E
/-- **From every state that the program gets to, and whatever is typed then, it can get to a question for a character** at which exactly this has been read -/
theorem gets_of {s0 : Solo.View} (P : Placed l s0) (free : ∀ a : Word, a.toNat / 4096 = Solo.Hosted.dat / 4096 → s0.rd a = false) {es0 : List Trap.Io} {s : Solo.View} (g : Steps s0 es0 s) (x : List Nat) (h : ∀ c ∈ x, c < 256) :
    Solo.Gets (fun es s => read es = read es0 ++ x ∧ s.calls ∧ s.st.g 0 = 8) 0 (3 * x.length + (read es0).length + 2) x es0 s ∨ s.rd = s0.rd ∧ Solo.Gets (fun es s => read es = read es0 ++ x ∧ s.calls ∧ s.st.g 0 = 8) 1 (3 * x.length + (read es0).length + 2) x es0 s := by
  refine ((F.hosts (no_end F E)).gets P free (most := fun r => (cook (ints r)).2.length) (fun {A z} b => by
    obtain ⟨t, w, to, ev, S⟩ := been F E b
    have := (spec to ev S).1.length_le
    rwa [ints, List.length_map] at this) g (M := (read es0).length + x.length) h (fun u p => by
      have a := cook_length (ints u)
      have b : (ints u).length = u.length := List.length_map _
      have c := p.length_le
      rw [List.length_append] at c
      omega) (Q := fun es s => read es = read es0 ++ x ∧ s.calls ∧ s.st.g 0 = 8) fun es s _ a b c => ⟨a, b, c⟩).imp (·.more (Nat.le_refl _) (by omega)) (And.imp id (·.more (Nat.le_refl _) (by omega)))
end
theorem text_gets {img : Nat → Nat} (h : TtyIn img) {es0 : List Trap.Io} {s : Solo.View} (g : Steps (first img) es0 s) (x : List Nat) (lt : ∀ c ∈ x, c < 256) :
    Solo.Gets (fun es s => read es = read es0 ++ x ∧ s.calls ∧ s.st.g 0 = 8) 0 (3 * x.length + (read es0).length + 2) x es0 s ∨ s.rd = (first img).rd ∧ Solo.Gets (fun es s => read es = read es0 ++ x ∧ s.calls ∧ s.st.g 0 = 8) 1 (3 * x.length + (read es0).length + 2) x es0 s := by
  have free : ∀ a : Word, a.toNat / 4096 = Solo.Hosted.dat / 4096 → (first img).rd a = false := fun a e => by
    show (Solo.imageAt img a.toNat .read).isSome = false
    unfold Solo.imageAt; rw [if_neg (by rw [e]; exact fun h => absurd h.2.1 (by decide))]; rfl
  rcases h with h | h
  · exact gets_of ttyFits (edits_any checked) (Solo.Hosted.first_placed ttyHosts.len h) free g x lt
  · exact gets_of Opt.ttyFits (edits_any Opt.checked) (Solo.Hosted.first_placed Opt.ttyHosts.len h) free g x lt
end Guest.Tty

namespace KernelRuns
/-- **What the first program can get to on the machine of `Solo.lean`, it can get to on the kernel, at any time**, from the state `t0` on.  There is a path to a state in which it begins; and `t` is any such state.  If the image is safe on that machine, then on every run on which the program does what its instructions say, to any later moment `t'`:
    * there is a run on from there to a moment at which it runs;
    * and if it runs in `t'`, then `es0` is what it has read and written until then, all of which, and nothing else, has gone over the wire since `t0`; and whatever it can get to from its view when `x` is typed from now on, with at most `k` system calls (`Solo.Gets`), it can get to here: there is a run from `t'` on, on which exactly `x` comes in, to a state in which it runs and has such a view.
    It may ask for `g` pages on the way, two at most, if it can read nothing but its image, and for none otherwise -/
def Reaches [End] (img : Nat → Nat) (u : ULay) (t0 : TFull) : Prop := (∃ n k t, Passes u Quiet t0 n k t ∧ n ≤ 1 ∧ t.x.p.prog.isSome) ∧ ∀ {n k t}, Passes u Quiet t0 n k t → n < 2 ^ 64 → t.x.p.prog.isSome → ∃ q, Who u t.x.p q ∧ (Safe (first img) → ∀ {n' t'}, Obeys u q t n' t' → n + n' + 1 < 2 ^ 64 →
  (∃ n2 t2, Obeys u q t' n2 t2 ∧ n2 ≤ 1 ∧ t2.x.p.prog.isSome ∧ Who u t2.x.p q) ∧
  (t'.x.p.prog.isSome → Who u t'.x.p q → ∃ es0, Steps (first img) es0 (look (tables t'.x.p) t'.x.p) ∧ t'.x.p.port.wire = t0.x.p.port.wire ++ es0.filterMap onWire ∧
    ∀ {Q : List Trap.Io → Solo.View → Prop} {g k : Nat} {x : List Nat}, Solo.Gets Q g k x es0 (look (tables t'.x.p) t'.x.p) → (g = 0 ∨ g ≤ 2 ∧ (look (tables t'.x.p) t'.x.p).rd = (first img).rd) → n + n' + 2 * k + 1 < 2 ^ 64 →
      ∃ n2 t2 es, Obeys u q t' n2 t2 ∧ n2 ≤ 2 * k ∧ t2.x.p.prog.isSome ∧ Who u t2.x.p q ∧ Steps (look (tables t'.x.p) t'.x.p) es (look (tables t2.x.p) t2.x.p) ∧ Q (es0 ++ es) (look (tables t2.x.p) t2.x.p) ∧ read es = x ∧ t2.x.p.port.wire = t'.x.p.port.wire ++ es.filterMap onWire))
/-- **The first program can answer everything, at any time.**  There is a path from `t0` to a state in which it begins; and `t` is any such state.  Then on every run on which it does what its instructions say, to any later moment `t'`:
    * there is a run on from there to a moment at which it runs;
    * and if it runs in `t'`, `v` being what has gone over the wire since `t0`, then for every list of bytes `x` there is a run on from `t'` on which exactly `x` comes in, and at the end exactly what the specification says about all that has come in, before and after `t'`, has gone out.
    (The bound says that `user` is entered fewer than 2^64 times, as in all theorems) -/
def AnswersLines [End] (u : ULay) (t0 : TFull) : Prop := (∃ n k t, Passes u Quiet t0 n k t ∧ n ≤ 1 ∧ t.x.p.prog.isSome) ∧ ∀ {n k t}, Passes u Quiet t0 n k t → n < 2 ^ 64 → t.x.p.prog.isSome → ∃ q, Who u t.x.p q ∧ ∀ {n' t'}, Obeys u q t n' t' → n + n' + 1 < 2 ^ 64 →
  (∃ n2 t2, Obeys u q t' n2 t2 ∧ n2 ≤ 1 ∧ t2.x.p.prog.isSome ∧ Who u t2.x.p q) ∧
  (t'.x.p.prog.isSome → Who u t'.x.p q → ∃ v, t'.x.p.port.wire = t0.x.p.port.wire ++ v ∧ ∀ x : List Nat, (∀ c ∈ x, c < 256) → n + n' + 8 * ((read v).length + x.length + 1) < 2 ^ 64 →
    ∃ n2 t2 w, Obeys u q t' n2 t2 ∧ t2.x.p.prog.isSome ∧ Who u t2.x.p q ∧ t2.x.p.port.wire = t0.x.p.port.wire ++ (v ++ w) ∧ read w = x ∧ ints (written (v ++ w)) = (cook (ints (read v ++ x))).2)
/-- the same for a program that writes back what is typed: from every moment at which it runs, and for every `x`, there is a run on which `x` comes in and everything has gone out again at the end -/
def EchoesAll [End] (u : ULay) (t0 : TFull) : Prop := (∃ n k t, Passes u Quiet t0 n k t ∧ n ≤ 1 ∧ t.x.p.prog.isSome) ∧ ∀ {n k t}, Passes u Quiet t0 n k t → n < 2 ^ 64 → t.x.p.prog.isSome → ∃ q, Who u t.x.p q ∧ ∀ {n' t'}, Obeys u q t n' t' → n + n' + 1 < 2 ^ 64 →
  (∃ n2 t2, Obeys u q t' n2 t2 ∧ n2 ≤ 1 ∧ t2.x.p.prog.isSome ∧ Who u t2.x.p q) ∧
  (t'.x.p.prog.isSome → Who u t'.x.p q → ∃ v, t'.x.p.port.wire = t0.x.p.port.wire ++ v ∧ ∀ x : List Nat, (∀ c ∈ x, c < 256) → n + n' + 8 * ((read v).length + x.length + 1) < 2 ^ 64 →
    ∃ n2 t2 w, Obeys u q t' n2 t2 ∧ t2.x.p.prog.isSome ∧ Who u t2.x.p q ∧ t2.x.p.port.wire = t0.x.p.port.wire ++ (v ++ w) ∧ read w = x ∧ written (v ++ w) = read v ++ x)
section
variable {cf : Config.CompilerConfig} {N : Nat} {img : Nat → Nat} {p : X86.Asm.program} {X : X86.PMem} {u : ULay} {y : Trap.Entry.Port.PLay} {t0 : TFull}
theorem Begun.reaches [End] (Bg : Begun cf N img p X u y t0) : Reaches img u t0 := ⟨Bg.starts_, fun P big h => Bg.anytime P big h⟩
theorem Reaches.answers [End] (Rc : Reaches img u t0) (h : TtyIn img) : AnswersLines u t0 := by
  refine ⟨Rc.1, fun {n k t} P big pr => ?_⟩
  obtain ⟨q, w, R⟩ := Rc.2 P big pr
  refine ⟨q, w, fun {n' t'} O big' => ?_⟩
  obtain ⟨a, b⟩ := R (Guest.Tty.text_safe h) O big'
  refine ⟨a, fun h' w' => ?_⟩
  obtain ⟨es0, St, wi, G⟩ := b h' w'
  refine ⟨_, wi, fun x lt big2 => ?_⟩
  rw [Solo.Hosted.read_wire] at big2 ⊢
  obtain ⟨g, Ge, hg⟩ : ∃ g, Solo.Gets (fun es s => read es = read es0 ++ x ∧ s.calls ∧ s.st.g 0 = 8) g (3 * x.length + (read es0).length + 2) x es0 (look (tables t'.x.p) t'.x.p) ∧ (g = 0 ∨ g ≤ 2 ∧ (look (tables t'.x.p) t'.x.p).rd = (first img).rd) := by
    rcases Guest.Tty.text_gets h St x lt with Ge | ⟨rd, Ge⟩
    · exact ⟨_, Ge, .inl rfl⟩
    · exact ⟨_, Ge, .inr ⟨by decide, rd⟩⟩
  obtain ⟨n2, t2, es, O2, _, h2, w2, St2, ⟨rx, cs, g8⟩, re, wi2⟩ := G Ge hg (by omega)
  have St3 := St.trans St2
  exact ⟨n2, t2, es.filterMap onWire, O2, h2, w2, by rw [wi2, wi, List.append_assoc], by rw [Solo.Hosted.read_wire]; exact re, by rw [← List.filterMap_append, same_wire h St3, (Guest.Tty.text_edits h St3).2 cs g8, rx]⟩
theorem Reaches.echoes [End] (Rc : Reaches img u t0) (h : Solo.Parrot.In img) : EchoesAll u t0 := by
  obtain ⟨C, ip⟩ := Solo.Parrot.first_code h
  refine ⟨Rc.1, fun {n k t} P big pr => ?_⟩
  obtain ⟨q, w, R⟩ := Rc.2 P big pr
  refine ⟨q, w, fun {n' t'} O big' => ?_⟩
  obtain ⟨a, b⟩ := R (Solo.Parrot.safe C ip) O big'
  refine ⟨a, fun h' w' => ?_⟩
  obtain ⟨es0, St, wi, G⟩ := b h' w'
  refine ⟨_, wi, fun x lt big2 => ?_⟩
  rw [Solo.Hosted.read_wire] at big2 ⊢
  obtain ⟨n2, t2, es, O2, _, h2, w2, St2, wx, re, wi2⟩ := G (Solo.Parrot.gets (Solo.Parrot.inv C ip St) (Q := fun es _ => written es = read es0 ++ x) lt fun _ _ _ b => b) (.inl rfl) (by omega)
  refine ⟨n2, t2, es.filterMap onWire, O2, h2, w2, by rw [wi2, wi, List.append_assoc], by rw [Solo.Hosted.read_wire]; exact re, ?_⟩
  rw [← List.filterMap_append, Solo.Hosted.written_wire, wx]
  refine (List.map_congr_left fun c m => Nat.mod_eq_of_lt ?_).trans (List.map_id _)
  rcases List.mem_append.1 m with m | m
  · exact Solo.Parrot.read_lt c m
  · exact lt c m
variable {s : Early.State}
/-- **What the first program can answer, on the kernel in the finished file**, from the first instruction that the loader starts, on a processor that remembers translations: whatever it can get to on the machine of `Solo.lean`, for every image -/
theorem kernel_gets (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (H : AtEntry spots front book frontBytes bootBytes text img s) : ∃ s', Early.run 15 s = some s' ∧ s'.long ∧
    TLeads (fun t0 => @Reaches spots.stop img (spots.u spots_fine) t0 ∧ @Alone spots.stop img (spots.u spots_fine) t0 ∧ t0.x.p.port.wire = s.x.p.port.wire) ⟨s'.x, since s 15⟩ := by
  obtain ⟨s', r, l, _, I, p, m⟩ := H.front_ front_fine book_fine front_is
  refine ⟨s', r, l, ?_⟩
  rw [← p]
  exact (begun hi I ⟨15, s', Nat.le_refl _, r, rfl⟩ (since_tab H.tab)).imp fun _ q => ⟨@Begun.reaches _ _ _ _ _ _ _ _ spots.stop q.1, @Begun.alone _ _ _ _ _ _ _ _ spots.stop q.1, q.2⟩
/-- ... and compiled with CompCert's optimizations -/
theorem Opt.kernel_gets (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (H : AtEntry Opt.spots Opt.front Opt.book Opt.frontBytes Opt.bootBytes Opt.text img s) : ∃ s', Early.run 15 s = some s' ∧ s'.long ∧
    TLeads (fun t0 => @Reaches Opt.spots.stop img (Opt.spots.u Opt.spots_fine) t0 ∧ @Alone Opt.spots.stop img (Opt.spots.u Opt.spots_fine) t0 ∧ t0.x.p.port.wire = s.x.p.port.wire) ⟨s'.x, since s 15⟩ := by
  obtain ⟨s', r, l, _, I, p, m⟩ := H.front_ Opt.front_fine Opt.book_fine Opt.front_is
  refine ⟨s', r, l, ?_⟩
  rw [← p]
  exact (Opt.begun hi I ⟨15, s', Nat.le_refl _, r, rfl⟩ (since_tab H.tab)).imp fun _ q => ⟨@Begun.reaches _ _ _ _ _ _ _ _ Opt.spots.stop q.1, @Begun.alone _ _ _ _ _ _ _ _ Opt.spots.stop q.1, q.2⟩
/-- **The line editor on the kernel, both halves**: on every run what goes out over the wire is the beginning of the right answer (`EditsLines`), and from every moment at which the program runs, and for every text, there is a run on which exactly this text comes in and the whole answer goes out (`AnswersLines`) -/
theorem kernel_answers (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (P : TtyIn img) (H : AtEntry spots front book frontBytes bootBytes text img s) : ∃ s', Early.run 15 s = some s' ∧ s'.long ∧
    TLeads (fun t0 => @EditsLines spots.stop (spots.u spots_fine) t0 ∧ @AnswersLines spots.stop (spots.u spots_fine) t0 ∧ t0.x.p.port.wire = s.x.p.port.wire) ⟨s'.x, since s 15⟩ := by
  obtain ⟨s', r, l, h⟩ := kernel_gets hi H
  exact ⟨s', r, l, h.imp fun _ q => ⟨@Alone.edits _ _ _ spots.stop q.2.1 P, @Reaches.answers _ _ _ spots.stop q.1 P, q.2.2⟩⟩
/-- ... with a kernel that was compiled with CompCert's optimizations -/
theorem Opt.kernel_answers (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (P : TtyIn img) (H : AtEntry Opt.spots Opt.front Opt.book Opt.frontBytes Opt.bootBytes Opt.text img s) : ∃ s', Early.run 15 s = some s' ∧ s'.long ∧
    TLeads (fun t0 => @EditsLines Opt.spots.stop (Opt.spots.u Opt.spots_fine) t0 ∧ @AnswersLines Opt.spots.stop (Opt.spots.u Opt.spots_fine) t0 ∧ t0.x.p.port.wire = s.x.p.port.wire) ⟨s'.x, since s 15⟩ := by
  obtain ⟨s', r, l, h⟩ := Opt.kernel_gets hi H
  exact ⟨s', r, l, h.imp fun _ q => ⟨@Alone.edits _ _ _ Opt.spots.stop q.2.1 P, @Reaches.answers _ _ _ Opt.spots.stop q.1 P, q.2.2⟩⟩
/-- **The 34 bytes of `Parrot.lean` on the kernel, both halves**: nothing goes out that hasn't come in, in the same order (`Echoes`), and at any time every text can come back completely (`EchoesAll`) -/
theorem kernel_echoes (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (P : Solo.Parrot.In img) (H : AtEntry spots front book frontBytes bootBytes text img s) : ∃ s', Early.run 15 s = some s' ∧ s'.long ∧
    TLeads (fun t0 => @Echoes spots.stop (spots.u spots_fine) t0 ∧ @EchoesAll spots.stop (spots.u spots_fine) t0 ∧ t0.x.p.port.wire = s.x.p.port.wire) ⟨s'.x, since s 15⟩ := by
  obtain ⟨s', r, l, h⟩ := kernel_gets hi H
  exact ⟨s', r, l, h.imp fun _ q => ⟨@Alone.echoes _ _ _ spots.stop q.2.1 P, @Reaches.echoes _ _ _ spots.stop q.1 P, q.2.2⟩⟩
/-- ... with a kernel that was compiled with CompCert's optimizations -/
theorem Opt.kernel_echoes (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (P : Solo.Parrot.In img) (H : AtEntry Opt.spots Opt.front Opt.book Opt.frontBytes Opt.bootBytes Opt.text img s) : ∃ s', Early.run 15 s = some s' ∧ s'.long ∧
    TLeads (fun t0 => @Echoes Opt.spots.stop (Opt.spots.u Opt.spots_fine) t0 ∧ @EchoesAll Opt.spots.stop (Opt.spots.u Opt.spots_fine) t0 ∧ t0.x.p.port.wire = s.x.p.port.wire) ⟨s'.x, since s 15⟩ := by
  obtain ⟨s', r, l, h⟩ := Opt.kernel_gets hi H
  exact ⟨s', r, l, h.imp fun _ q => ⟨@Alone.echoes _ _ _ Opt.spots.stop q.2.1 P, @Reaches.echoes _ _ _ Opt.spots.stop q.1 P, q.2.2⟩⟩
end
/-- **An example**: `abc`, a backspace, `d` and the end of the line are typed; what `kernel_answers` promises then is `abd` and the end of the line -/
example : (cook (ints [97, 98, 99, 8, 100, 10])).2 = ints [97, 98, 100, 10] := by decide
end KernelRuns
#print axioms KernelRuns.kernel_gets
#print axioms KernelRuns.Opt.kernel_gets
#print axioms KernelRuns.kernel_answers
#print axioms KernelRuns.Opt.kernel_answers
#print axioms KernelRuns.kernel_echoes
#print axioms KernelRuns.Opt.kernel_echoes
