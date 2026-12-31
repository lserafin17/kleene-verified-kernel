-- SPDX-License-Identifier: LicenseRef-INRIA-CompCert
/-
  The line editor of `Tty.lean` as a program for the kernel: written in Rust, verified with the logic of this project, compiled by the verified compiler, and put behind the start-up code of `Hosted.lean`.

  `text` is the whole program as a list of bytes, and `Opt.text` the same compiled with CompCert's optimizations.  Lean's kernel runs the compiler and decodes the bytes (`checked`), so neither the compiler, nor an assembler, nor a linker has to be trusted.

  `text_safe`: on the machine of `Solo.lean`, whatever is in the image behind these bytes, the program never makes a forbidden access and never does anything unknown.
  `text_edits`: at every moment, what it has written is the beginning of what the specification (`cook` in `Tty.lean`) says about the characters that it has read so far; and all of it whenever it asks for a character.
  `text_can`: whatever is typed, there is a run on which this is read and answered as the specification says.
  `KernelTty.lean` has the same about the kernel in the finished file.

  This file depends on code under INRIA's non-commercial license (see ../README.md).
-/
import Guest
import StackTable
open Evaluate MIR.Cl MIR.Cl.Tty
open CompCert4Lean CompCert4Lean.Common CompCert4Lean.Common.AST CompCert4Lean.Common.Events
open CompCert4Lean.Common.Behaviors (program_behaves behavior_prefix program_behavior not_wrong)
open Prototype (cfg selectionFor inlineCfg)
open Machine PlainCalls
open MIR (Ev)
open MIR.Tty (cook inp out key)
open Solo (View Safe Steps first)
open Solo.Hosted (Ask gots puts Hosts In)
open Solo.Parrot (read written)
open StackBound (cost)
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace Guest.Tty
/-- the line editor with its static buffer, and a start function -/
abbrev mk (fs : List Cfrontend.Clight.function) : Cfrontend.Clight.program := progSX fs exts 1 entry Buf

/-! ## The compiled program -/
compiler_hints H := cfg, clightByX progT exts mk
/-- **the line editor in assembly** -/
def ttyAsm : X86.Asm.program := asmByX cfg H progT exts mk
stack_table Tb, stackI := need, run cfg H (clightByX progT exts mk)
numbers stack : Nat := stackI.toNat
numbers T : List (Nat × List Nat) := layout ttyAsm
numbers hi : Nat := dataEnd ttyAsm T
numbers text : List Nat := Guest.text ttyAsm T
theorem checked : KernelRuns.okR (fun p => fits T text hi stack p && StackBound.check (cost Tb) need (stack : Nat) p) (asmK cfg H progT exts mk) = true := by kernel_true
namespace Opt
/-- CompCert's optimizations, but for calls at the end of a function: `PlainCalls.lean` doesn't cover a first function that ends with a jump -/
def cfg : Config.CompilerConfig := Config.pinnedLinuxX86_64 false 2 false true true true false
compiler_hints H := cfg, clightByX progT exts mk
def ttyAsm : X86.Asm.program := asmByX cfg H progT exts mk
stack_table Tb, stackI := need, run cfg H (clightByX progT exts mk)
numbers stack : Nat := stackI.toNat
numbers T : List (Nat × List Nat) := layout ttyAsm
numbers hi : Nat := dataEnd ttyAsm T
numbers text : List Nat := Guest.text ttyAsm T
theorem checked : KernelRuns.okR (fun p => fits T text hi stack p && StackBound.check (cost Tb) need (stack : Nat) p) (asmK cfg H progT exts mk) = true := by kernel_true
theorem sysv : KernelRuns.Sysv cfg := ⟨fun rs r h => by cases r <;> first | rfl | exact absurd h (by decide), fun rs r h n => by cases r <;> first | rfl | exact absurd h (by decide) | exact absurd rfl n, fun _ => rfl, fun rs c => by cases c <;> rfl, rfl, rfl, rfl, rfl⟩
theorem conv : Conv cfg := ⟨rfl, rfl⟩
end Opt
#eval (stack, hi, text.length, Opt.stack, Opt.text.length)

/-! ## It fits -/
theorem edits_ok {beh : program_behavior} (h : Edits beh) : not_wrong beh ∧ ((∃ t r, beh = .Terminates t r) ∨ ∃ T, beh = .Reacts T) := by
  rcases h with ⟨t, w, rfl, _⟩ | ⟨T, rfl, _⟩
  · exact ⟨trivial, .inl ⟨_, _, rfl⟩⟩
  · exact ⟨trivial, .inr ⟨_, rfl⟩⟩
section
variable {cf : Config.CompilerConfig} {H : Hints} {T : List Linked.Place} {l : List Nat} {hi N : Nat} {Tb : StackBound.Table}
/-- a behaviour of the compiled program, whatever its return addresses show, is one of the line editor -/
theorem edits_any (c : KernelRuns.okR (fun p => fits T l hi N p && StackBound.check (cost Tb) need (N : Nat) p) (asmK cf H progT exts mk) = true) {sh} (F : AnyReturn.Fine sh) {beh}
    (h : program_behaves (AnyReturn.Any.semantics cf io need sh N (asmByX cf H progT exts mk)) beh) : Edits beh := by
  obtain ⟨ok, fs, c1, c2⟩ := asmByX_ok c
  rw [Bool.and_eq_true] at ok
  have st : AnyReturn.stills (asmByX cf H progT exts mk) = true := by
    have := ok.1; unfold fits at this; rw [Bool.and_eq_true] at this; exact this.2
  have := (AnyReturn.any_iff F c2 ok.2 st fun beh h => (edits_ok (tty_clight (io_isIO _) c1 h)).1).1 h
  exact tty_asm (io_isIO _) ⟨fs, c1, c2⟩ this
theorem fits_of (V : KernelRuns.Sysv cf) (Vc : Conv cf) (c : KernelRuns.okR (fun p => fits T l hi N p && StackBound.check (cost Tb) need (N : Nat) p) (asmK cf H progT exts mk) = true) : Fits cf T l hi N (asmByX cf H progT exts mk) :=
  ⟨(Bool.and_eq_true _ _ ▸ (asmByX_ok c).1).1, V, Vc, fun _ F _ h => (edits_ok (edits_any c F h)).2⟩

/-! ## Its calls, and what the specification says about them -/
theorem split {X : List Ext} : ∀ {t t' : List event} {w}, EvT X w (t ++ t') → ∃ w1 w2, w = w1 ++ w2 ∧ EvT X w1 t ∧ EvT X w2 t'
  | [], _, w, h => ⟨[], w, rfl, .nil, h⟩
  | e :: t, t', w, h => by
    cases h with
    | cons a h => obtain ⟨w1, w2, rfl, b, c⟩ := split h; exact ⟨_ :: w1, w2, rfl, .cons a b, c⟩
/-- what the program shows, seen from the logic: the same events in a history for which the specification holds -/
theorem seen {t : trace} {beh} (E : Edits beh) (q : behavior_prefix t beh) : ∃ w, EvT exts w t ∧ MIR.Tty.Safe w := by
  have q := KernelRuns.seen_of q
  rcases E with ⟨t1, w, rfl, ev, S, _⟩ | ⟨T, rfl, k⟩
  · obtain ⟨t2, e⟩ := q
    rw [show t1 = (show List event from t) ++ t2 from e] at ev
    obtain ⟨w1, w2, rfl, a, _⟩ := split ev
    exact ⟨w1, a, fun u h => S u (h.trans (List.prefix_append _ _))⟩
  · obtain ⟨n, rfl⟩ := q
    exact k n
/-- characters as numbers of the specification -/
def ints (l : List Nat) : List Int := l.map Int.ofNat
theorem ints_app (a b : List Nat) : ints (a ++ b) = ints a ++ ints b := by unfold ints; exact List.map_append
theorem get_ev {c : Nat} (lt : c < 256) {w} (h : EvT exts w [getE c]) : w = [("con_get", [], (c : Int))] := by
  cases h with
  | cons a h =>
    cases h
    obtain ⟨g, m, n, l, r, e, ty, an⟩ := a
    rename_i ev
    obtain ⟨n1, xs, k⟩ := ev
    dsimp only at *
    injection e with e1 e2 e3
    simp only [exts, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl
    · subst n
      cases xs with
      | cons _ _ => cases l
      | nil =>
        subst e3
        have : k = ansN MIR.i32 (.EVint (I c)) := an
        rw [this]
        have u : ansN MIR.i32 (.EVint (I c)) = (c : Int) := by
          unfold ansN; dsimp only
          rw [uI, w_i32]; split <;> omega
        rw [u]
    · subst n; exact absurd e1 (by decide +kernel)
theorem put_ev {x : Word} {w} (h : EvT exts w [putE (low32 x)]) : ∃ m, w = [("con_put", [m], 0)] ∧ m % 256 = ((x.toNat % 2 ^ 32 % 256 : Nat) : Int) := by
  cases h with
  | cons a h =>
    cases h
    obtain ⟨g, m, n, l, r, e, ty, an⟩ := a
    rename_i ev
    obtain ⟨n1, xs, k⟩ := ev
    dsimp only at *
    injection e with e1 e2 e3
    simp only [exts, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl
    · subst n; exact absurd e1 (by decide +kernel)
    · subst n
      have an : k = 0 := an
      subst an
      cases xs with
      | nil => cases l
      | cons m xs =>
        cases xs with
        | cons _ _ => cases l
        | nil =>
          refine ⟨m, rfl, ?_⟩
          have e2 : [eventval.EVint (low32 x)] = [.EVint (I m)] := e2
          injection e2 with e2; injection e2 with e2
          have := congrArg (fun k => CompCert4Lean.Foundation.Numbers.Rocq.Coq.intOfZ (Lib.Integers.Int.unsigned k)) e2
          unfold low32 at this
          rw [uI, uI] at this
          omega
/-- **The calls of the compiled program are the events of the logic's history** -/
theorem told {A : List Ask} {t : trace} (h : Told A t) : ∀ {w}, EvT exts w t → inp w = ints (gots A) ∧ (out w).map (· % 256) = ints (puts A) := by
  induction h with
  | nil => intro w h; cases h; exact ⟨rfl, rfl⟩
  | got h lt ih =>
    intro w e
    obtain ⟨w1, w2, rfl, a, b⟩ := split e
    obtain rfl := get_ev lt b
    obtain ⟨i1, i2⟩ := ih a
    rw [MIR.Tty.inp_app, MIR.Tty.out_app, Solo.Hosted.gots_app, Solo.Hosted.puts_app, ints_app, ints_app, i1, MIR.Tty.inp_get (by omega), MIR.Tty.out_get, List.append_nil, i2]
    exact ⟨rfl, (List.append_nil _).symm⟩
  | put x h ih =>
    intro w e
    obtain ⟨w1, w2, rfl, a, b⟩ := split e
    obtain ⟨m, rfl, hm⟩ := put_ev b
    obtain ⟨i1, i2⟩ := ih a
    rw [MIR.Tty.inp_app, MIR.Tty.out_app, Solo.Hosted.gots_app, Solo.Hosted.puts_app, ints_app, ints_app, i1, MIR.Tty.inp_put, MIR.Tty.out_put, List.append_nil, List.map_append, i2]
    exact ⟨(List.append_nil _).symm, congrArg (ints (puts _) ++ ·) (congrArg (fun x => [x]) hm)⟩
/-- no answer was negative -/
theorem told_pos {A : List Ask} {t : trace} (h : Told A t) : ∀ {w}, EvT exts w t → ∀ k, ("con_get", [], k) ∈ w → 0 ≤ k := by
  induction h with
  | nil => intro w h; cases h; exact nofun
  | got h lt ih =>
    intro w e k m
    obtain ⟨w1, w2, rfl, a, b⟩ := split e
    obtain rfl := get_ev lt b
    rcases List.mem_append.1 m with m | m
    · exact ih a k m
    · simp only [List.mem_singleton, Prod.mk.injEq, true_and] at m; omega
  | put x h ih =>
    intro w e k m
    obtain ⟨w1, w2, rfl, a, b⟩ := split e
    obtain ⟨m', rfl, _⟩ := put_ev b
    rcases List.mem_append.1 m with m | m
    · exact ih a k m
    · simp at m
/-- the specification only writes bytes -/
theorem cook_bytes (l : List Int) : (∀ c ∈ (cook l).1, 0 ≤ c ∧ c < 256) ∧ ∀ c ∈ (cook l).2, 0 ≤ c ∧ c < 256 := by
  refine Solo.Hosted.snoc_ind (P := fun l => (∀ c ∈ (cook l).1, 0 ≤ c ∧ c < 256) ∧ ∀ c ∈ (cook l).2, 0 ≤ c ∧ c < 256) ⟨nofun, nofun⟩ (fun l n ih => ?_) l
  · rw [MIR.Tty.cook_snoc]
    obtain ⟨a, b⟩ := ih
    unfold key
    dsimp only
    split
    · refine ⟨nofun, fun c m => ?_⟩
      simp only [List.mem_append, List.mem_singleton] at m
      rcases m with (m | m) | rfl
      · exact b c m
      · exact a c m
      · omega
    · split
      · exact ⟨fun c m => a c (List.dropLast_subset _ m), b⟩
      · split
        · refine ⟨fun c m => ?_, b⟩
          simp only [List.mem_append, List.mem_singleton] at m
          rcases m with m | rfl
          · exact a c m
          · omega
        · exact ⟨a, b⟩
theorem mod_same : ∀ {l : List Int}, (∀ c ∈ l, 0 ≤ c ∧ c < 256) → l.map (· % 256) = l
  | [], _ => rfl
  | c :: l, h => by rw [List.map_cons, mod_same fun x m => h x (List.mem_cons_of_mem _ m)]; have := h c List.mem_cons_self; rw [Int.emod_eq_of_lt this.1 this.2]
/-- **What the specification says about the calls** -/
theorem spec {A : List Ask} {t : trace} {w} (h : Told A t) (e : EvT exts w t) (S : MIR.Tty.Safe w) : ints (puts A) <+: (cook (ints (gots A))).2 ∧ ints (puts A) = out w := by
  obtain ⟨a, b⟩ := told h e
  have p := (S w List.prefix_rfl).1
  have o : (out w).map (· % 256) = out w := mod_same fun c m => (cook_bytes _).2 c (p.subset m)
  rw [← b, o, ← a]
  exact ⟨p, rfl⟩
section
variable {p : X86.Asm.program} (F : Fits cf T l hi N p) (E : ∀ {sh}, AnyReturn.Fine sh → ∀ {beh}, program_behaves (AnyReturn.Any.semantics cf io need sh N p) beh → Edits beh)
include F E
theorem been {A z} (b : Been T hi N p A z) : ∃ t w, Told A t ∧ EvT exts w t ∧ MIR.Tty.Safe w := by
  obtain ⟨s0, t, B, g, to⟩ := b
  obtain ⟨⟨beh, h, q⟩, _⟩ := F.runs B g
  obtain ⟨w, ev, S⟩ := seen (E (shows_fine _) h) q
  exact ⟨t, w, to, ev, S⟩
/-- it never ends: it would need a negative answer for that, and `con_get` has none -/
theorem no_end {A s} (b : Been T hi N p A (s, 0)) : False := by
  obtain ⟨s0, t, B, g, to⟩ := b
  obtain ⟨_, _, e⟩ := F.runs B g
  obtain ⟨r, h⟩ := e rfl
  rcases E (shows_fine _) h with ⟨t', w, e, ev, _, w', k, neg, rfl, _⟩ | ⟨_, e, _⟩
  · cases e
    exact absurd (told_pos to ev k (by simp)) (by omega)
  · cases e
/-- the bytes `l` in the image: at every moment, what has been written is the beginning of what it should be; and all of it when the program asks for a character -/
theorem edits_of {s0 : View} (P : Solo.Hosted.Placed l s0) {es s} (g : Steps s0 es s) :
    ints (written es) <+: (cook (ints (read es))).2 ∧ (s.calls → s.st.g 0 = 8 → ints (written es) = (cook (ints (read es))).2) := by
  refine ⟨?_, fun c g8 => ?_⟩
  · obtain ⟨A, r, w, h⟩ := (F.hosts (no_end F E)).calls P g
    rw [r, w]
    rcases h with rfl | ⟨z, b⟩
    · exact List.nil_prefix (l := (cook (ints [])).2)
    · obtain ⟨t, w, to, ev, S⟩ := been F E b
      exact (spec to ev S).1
  · obtain ⟨A, z, r, w, b⟩ := (F.hosts (no_end F E)).asks P g c g8
    rw [r, w]
    -- it might get a character now
    obtain ⟨z', K⟩ := returns z (OneCpu.W 0)
    obtain ⟨t, w, to, ev, S⟩ := been F E ((F.hosts (no_end F E)).got b (c := 0) (by decide) K)
    generalize eA : A ++ [Ask.got 0] = A' at to
    cases to with
    | nil => simp at eA
    | put x to => exact absurd (List.append_inj' eA rfl).2 (by simp)
    | got to lt =>
      obtain ⟨rfl, e⟩ := List.append_inj' eA rfl
      obtain ⟨w1, w2, rfl, a, b⟩ := split ev
      obtain rfl := get_ev lt b
      have S1 : MIR.Tty.Safe w1 := fun u h => S u (h.trans (List.prefix_append _ _))
      rw [(spec to a S1).2, ← (told to a).1]
      exact (S _ List.prefix_rfl).2 w1 _ rfl
/-- **Whatever is typed, there is a run on which exactly this is read**, and then exactly what the specification says has been written -/
theorem can_of {s0 : View} (P : Solo.Hosted.Placed l s0) (free : ∀ a : Word, a.toNat / 4096 = Solo.Hosted.dat / 4096 → s0.rd a = false) (x : List Nat) (h : ∀ c ∈ x, c < 256) :
    ∃ es s, Steps s0 es s ∧ read es = x ∧ ints (written es) = (cook (ints x)).2 := by
  obtain ⟨es, s, S, e, c, g8⟩ := (F.hosts (no_end F E)).can P free (most := fun r => (cook (ints r)).2.length) (fun {A z} b => by
    obtain ⟨t, w, to, ev, S⟩ := been F E b
    have := (spec to ev S).1.length_le
    rwa [ints, List.length_map] at this) x h
  exact ⟨es, s, S, e, e ▸ (edits_of F E P S).2 c g8⟩
end
end
theorem ttyFits : Fits cfg T text hi stack ttyAsm := fits_of KernelRuns.sysv conv checked
theorem Opt.ttyFits : Fits Opt.cfg Opt.T Opt.text Opt.hi Opt.stack Opt.ttyAsm := fits_of Opt.sysv Opt.conv Opt.checked
theorem ttyHosts : Hosts text (Rt hi stack) (Rt hi stack) (Been T hi stack ttyAsm) := ttyFits.hosts (no_end ttyFits (edits_any checked))
theorem Opt.ttyHosts : Hosts Opt.text (Rt Opt.hi Opt.stack) (Rt Opt.hi Opt.stack) (Been Opt.T Opt.hi Opt.stack Opt.ttyAsm) := Opt.ttyFits.hosts (no_end Opt.ttyFits (edits_any Opt.checked))
/-- **the image begins with the line editor**, compiled without or with CompCert's optimizations -/
def TtyIn (img : Nat → Nat) : Prop := In text img ∨ In Opt.text img
/-- there are such images -/
theorem tty_there : (∃ img, In text img ∧ ∀ i, img i < 2 ^ 64) ∧ ∃ img, In Opt.text img ∧ ∀ i, img i < 2 ^ 64 :=
  ⟨⟨_, Solo.Hosted.imageOf_in (l := text) (by decide +kernel)⟩, _, Solo.Hosted.imageOf_in (l := Opt.text) (by decide +kernel)⟩
/-- **The line editor is safe** on the machine of `Solo.lean`, whatever is in the rest of the image -/
theorem text_safe {img : Nat → Nat} (h : TtyIn img) : Safe (first img) := by
  rcases h with h | h
  · exact ttyHosts.safe (Solo.Hosted.first_placed ttyHosts.len h)
  · exact Opt.ttyHosts.safe (Solo.Hosted.first_placed Opt.ttyHosts.len h)
/-- **What it does there**: at every moment, whatever has been typed, it has written the beginning of what the specification says about the characters that it has read so far, and all of it whenever it asks for a character -/
theorem text_edits {img : Nat → Nat} (h : TtyIn img) {es s} (g : Steps (first img) es s) :
    ints (written es) <+: (cook (ints (read es))).2 ∧ (s.calls → s.st.g 0 = 8 → ints (written es) = (cook (ints (read es))).2) := by
  rcases h with h | h
  · exact edits_of ttyFits (edits_any checked) (Solo.Hosted.first_placed ttyHosts.len h) g
  · exact edits_of Opt.ttyFits (edits_any Opt.checked) (Solo.Hosted.first_placed Opt.ttyHosts.len h) g
/-- **It does answer**: whatever is typed, there is a run on which exactly this is read, and then exactly what the specification says has been written.  So `text_edits` isn't about a program that never does anything -/
theorem text_can {img : Nat → Nat} (h : TtyIn img) (x : List Nat) (lt : ∀ c ∈ x, c < 256) : ∃ es s, Steps (first img) es s ∧ read es = x ∧ ints (written es) = (cook (ints x)).2 := by
  have free : ∀ a : Word, a.toNat / 4096 = Solo.Hosted.dat / 4096 → (first img).rd a = false := fun a e => by
    show (Solo.imageAt img a.toNat .read).isSome = false
    unfold Solo.imageAt; rw [if_neg (by rw [e]; exact fun h => absurd h.2.1 (by decide))]; rfl
  rcases h with h | h
  · exact can_of ttyFits (edits_any checked) (Solo.Hosted.first_placed ttyHosts.len h) free x lt
  · exact can_of Opt.ttyFits (edits_any Opt.checked) (Solo.Hosted.first_placed Opt.ttyHosts.len h) free x lt
end Guest.Tty
#print axioms Guest.Tty.text_safe
#print axioms Guest.Tty.text_edits
#print axioms Guest.Tty.text_can
