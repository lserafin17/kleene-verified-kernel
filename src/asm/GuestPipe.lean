-- SPDX-License-Identifier: LicenseRef-INRIA-CompCert
/-
  Two programs in Rust, connected by a pipe: the line editor of `Tty.lean`, and the filter of `Echo.lean`, which writes small letters as capitals.  Each of them is verified with the logic of this project and compiled by the verified compiler, by itself; `dress` in `Piped.lean` puts the bytes around them that make a pipe of the two.

  `Meant f l`: the compiled program in the bytes `l` does what the function `f` on lists says: at every moment it has written the beginning of what `f` says about what it has read, and all of it whenever it asks for a character.  `ttyMeant` and `filterMeant` are the two programs; Lean's kernel has run the compiler and decoded the bytes for each (`checked`).
  `Meant.calls`, `Meant.can`: **for any two such programs**, the pipe does what the composition of the two functions says, and it can do it for every text.
  `pipe_safe`: on the machine of `Many.lean`, whatever else is in the image, neither program ever does anything forbidden or unknown.
  `pipe_shouts`: at every moment, what has been written is the beginning of what the specification of the line editor says about what has been read, in capitals; and all of it whenever both programs wait.
  `pipe_can`: whatever is typed, there are steps in which exactly this is read, and exactly this is written.
  `KernelPipe.lean` has the same about the kernel in the finished file.

  This file depends on code under INRIA's non-commercial license (see ../README.md).
-/
import GuestTty
import FilterClight
import Piped
open Evaluate MIR.Cl
open CompCert4Lean CompCert4Lean.Common CompCert4Lean.Common.AST CompCert4Lean.Common.Events
open CompCert4Lean.Common.Behaviors (program_behaves behavior_prefix program_behavior not_wrong)
open Prototype (selectionFor inlineCfg)
open Machine PlainCalls
open MIR (Ev)
open MIR.Tty (cook inp out)
open MIR.Echo (FiltH conv cap)
open Solo (View first)
open Solo.Hosted (Ask gots puts Body getA)
open Solo.Parrot (read written)
open StackBound (cost)
open Guest.Tty (ints_app told told_pos split get_ev put_ev cook_bytes mod_same)
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.deprecated false

/-! ## The filter, compiled -/
namespace Guest.Filter
open MIR.Cl.Filter
open Prototype (cfg)
/-- the filter begins with its own function: it has no static memory -/
abbrev mk (fs : List Cfrontend.Clight.function) : Cfrontend.Clight.program := progX fs exts 0
compiler_hints H := cfg, clightByX progT exts mk
/-- **the filter in assembly** -/
def filterAsm : X86.Asm.program := asmByX cfg H progT exts mk
stack_table Tb, stackI := need, run cfg H (clightByX progT exts mk)
numbers stack : Nat := stackI.toNat
numbers T : List (Nat × List Nat) := layout filterAsm
numbers hi : Nat := dataEnd filterAsm T
numbers text : List Nat := Guest.text filterAsm T
theorem checked : KernelRuns.okR (fun p => fits T text hi stack p && StackBound.check (cost Tb) need (stack : Nat) p) (asmK cfg H progT exts mk) = true := by kernel_true
namespace Opt
/-- as for the line editor -/
abbrev cfg : Config.CompilerConfig := Guest.Tty.Opt.cfg
compiler_hints H := cfg, clightByX progT exts mk
def filterAsm : X86.Asm.program := asmByX cfg H progT exts mk
stack_table Tb, stackI := need, run cfg H (clightByX progT exts mk)
numbers stack : Nat := stackI.toNat
numbers T : List (Nat × List Nat) := layout filterAsm
numbers hi : Nat := dataEnd filterAsm T
numbers text : List Nat := Guest.text filterAsm T
theorem checked : KernelRuns.okR (fun p => fits T text hi stack p && StackBound.check (cost Tb) need (stack : Nat) p) (asmK cfg H progT exts mk) = true := by kernel_true
end Opt
#eval (stack, hi, text.length, Opt.stack, Opt.text.length)
theorem filts_ok {beh : program_behavior} (h : Filts beh) : not_wrong beh ∧ ((∃ t r, beh = .Terminates t r) ∨ ∃ T, beh = .Reacts T) := by
  rcases h with ⟨t, w, k, rfl, _⟩ | ⟨T, rfl, _⟩
  · exact ⟨trivial, .inl ⟨_, _, rfl⟩⟩
  · exact ⟨trivial, .inr ⟨_, rfl⟩⟩
section
variable {cf : Config.CompilerConfig} {H : Hints} {T : List Linked.Place} {l : List Nat} {hi N : Nat} {Tb : StackBound.Table}
/-- a behaviour of the compiled program, whatever its return addresses show, is one of the filter -/
theorem filts_any (c : KernelRuns.okR (fun p => fits T l hi N p && StackBound.check (cost Tb) need (N : Nat) p) (asmK cf H progT exts mk) = true) {sh} (F : AnyReturn.Fine sh) {beh}
    (h : program_behaves (AnyReturn.Any.semantics cf io need sh N (asmByX cf H progT exts mk)) beh) : Filts beh := by
  obtain ⟨ok, fs, c1, c2⟩ := asmByX_ok c
  rw [Bool.and_eq_true] at ok
  have st : AnyReturn.stills (asmByX cf H progT exts mk) = true := by
    have := ok.1; unfold fits at this; rw [Bool.and_eq_true] at this; exact this.2
  have := (AnyReturn.any_iff F c2 ok.2 st fun beh h => (filts_ok (filter_clight (io_isIO _) c1 h)).1).1 h
  exact filter_clight (io_isIO _) c1 (asm_from c2 (fun hb t e => by subst e; rcases filter_clight (io_isIO _) c1 hb with ⟨_, _, _, e, _⟩ | ⟨_, e, _⟩ <;> cases e) this)
theorem fits_of (V : KernelRuns.Sysv cf) (Vc : Conv cf) (c : KernelRuns.okR (fun p => fits T l hi N p && StackBound.check (cost Tb) need (N : Nat) p) (asmK cf H progT exts mk) = true) : Fits cf T l hi N (asmByX cf H progT exts mk) :=
  ⟨(Bool.and_eq_true _ _ ▸ (asmByX_ok c).1).1, V, Vc, fun _ F _ h => (filts_ok (filts_any c F h)).2⟩
end
end Guest.Filter

/-! ## What a program means that reads and writes characters -/
namespace Guest.Pipe
-- characters as numbers of the specification
local notation "ints" => Guest.Tty.ints
open MIR.Cl.Tty (exts Edits)
open MIR.Cl.Filter (Filts)
/-- **a history follows the function `f`**: at every moment in the past, and now, the output is the beginning of what `f` says about the input, and all of it whenever the program asked for more.  (For the line editor it is `Tty.Safe`) -/
def Follows (f : List Int → List Int) (w : List Ev) : Prop := ∀ u, u <+: w → out u <+: f (inp u) ∧ ∀ v k, u = v ++ [("con_get", [], k)] → out v = f (inp v)
/-- what a program does: it ends after a negative answer, or goes on for ever, and its history follows `f` -/
def Does (f : List Int → List Int) (beh : program_behavior) : Prop :=
  (∃ t w k r, beh = .Terminates t r ∧ k < 0 ∧ EvT exts (w ++ [("con_get", [], k)]) t ∧ Follows f (w ++ [("con_get", [], k)])) ∨ ∃ T, beh = .Reacts T ∧ ∀ n, ∃ w, EvT exts w (first T n) ∧ Follows f w
theorem edits_does {beh} (h : Edits beh) : Does (fun l => (cook l).2) beh := by
  rcases h with ⟨t, w, e, ev, S, w', k, neg, rfl, _⟩ | h
  · exact .inl ⟨t, w', k, _, e, neg, ev, S⟩
  · exact .inr h
theorem filt_follows {o w} (h : FiltH o w) : Follows (List.map MIR.Echo.conv) w := fun u p => by
  have pos : ∀ {o w}, FiltH o w → inp w = MIR.Calls.answers "con_get" w := fun h => List.filter_eq_self.2 fun a m => decide_eq_true (h.pos a m)
  obtain ⟨o', h'⟩ := h.take u.length
  rw [← List.prefix_iff_eq_take.1 p] at h'
  refine ⟨?_, fun v k e => ?_⟩
  · rw [pos h', h'.io]; exact List.prefix_append _ _
  · generalize ew : u = u' at h'
    cases h' with
    | nil => rw [e] at ew; simp at ew
    | read _ g =>
      rw [e] at ew
      obtain ⟨rfl, _⟩ := List.append_inj' ew rfl
      rw [pos g, g.io]; exact (List.append_nil _).symm
    | write g =>
      rw [e] at ew
      have := (List.append_inj' ew rfl).2
      simp at this
theorem filts_does {beh} (h : Filts beh) : Does (List.map MIR.Echo.conv) beh := by
  rcases h with ⟨t, w, k, e, neg, ev, h⟩ | ⟨T, e, h⟩
  · refine .inl ⟨t, w, k, _, e, neg, ev, fun u p => ?_⟩
    have F := filt_follows h
    have all : out w = List.map MIR.Echo.conv (inp w) := by
      have := h.io
      rw [show inp w = MIR.Calls.answers "con_get" w from List.filter_eq_self.2 fun a m => decide_eq_true (h.pos a m), this]; exact (List.append_nil _).symm
    rcases List.prefix_concat_iff.1 p with rfl | p
    · refine ⟨?_, fun v k' e => ?_⟩
      · rw [MIR.Tty.inp_app, MIR.Tty.out_app, MIR.Tty.out_get, List.append_nil, all, show inp [("con_get", [], k)] = [] by
          unfold inp MIR.Calls.answers; simp; omega, List.append_nil]
        exact List.prefix_rfl
      · obtain ⟨rfl, _⟩ := List.append_inj' e rfl; exact all
    · exact F u p
  · exact .inr ⟨T, e, fun n => let ⟨w, _, ev, h⟩ := h n; ⟨w, ev, filt_follows h⟩⟩

/-- **The compiled program in `l` does what `f` says**, wherever it is put: `B A z` means that it can be in the state `z` after the calls `A`, and `Body` says that it goes on from there -/
structure Meant (f : List Int → List Int) (l : List Nat) (rd wr : Word → Bool) (B : List Ask → St × Word → Prop) : Prop where
  body : ∀ {l'}, (∀ j x, 72 ≤ j → l[j]? = some x → l'[j]? = some x) → Body l' rd wr B
  part : ∀ {A z}, B A z → ints (puts A) <+: f (ints (gots A))
  whole : ∀ {A z}, B A (z, OneCpu.W getA) → ints (puts A) = f (ints (gots A))
  long : 72 ≤ l.length ∧ l.length ≤ 3584
section
variable {cf : Config.CompilerConfig} {T : List Linked.Place} {l : List Nat} {hi N : Nat} {p : X86.Asm.program} {f : List Int → List Int}
theorem seen {t : trace} {beh} (E : Does f beh) (q : behavior_prefix t beh) : ∃ w, EvT exts w t ∧ Follows f w := by
  have q := KernelRuns.seen_of q
  rcases E with ⟨t1, w, k, r, rfl, _, ev, S⟩ | ⟨T, rfl, k⟩
  · obtain ⟨t2, e⟩ := q
    rw [show t1 = (show List event from t) ++ t2 from e] at ev
    obtain ⟨w1, w2, e, a, _⟩ := split ev
    exact ⟨w1, a, fun u h => S u (h.trans (e ▸ List.prefix_append _ _))⟩
  · obtain ⟨n, rfl⟩ := q
    exact k n
/-- **From the behaviours of the compiled program to its calls** -/
theorem meant_of (F : Fits cf T l hi N p) (h : high T = true) (long : 72 ≤ l.length ∧ l.length ≤ 3584) (E : ∀ {sh}, AnyReturn.Fine sh → ∀ {beh}, program_behaves (AnyReturn.Any.semantics cf io need sh N p) beh → Does f beh) (bytes : ∀ l, ∀ c ∈ f l, 0 ≤ c ∧ c < 256) :
    Meant f l (Rt hi N) (Rt hi N) (Been T hi N p) := by
  have been : ∀ {A z}, Been T hi N p A z → ∃ t w, Told A t ∧ EvT exts w t ∧ Follows f w := fun {A z} ⟨s0, t, B, g, to⟩ => by
    obtain ⟨⟨beh, h, q⟩, _⟩ := F.runs B g
    obtain ⟨w, ev, S⟩ := seen (E (shows_fine _) h) q
    exact ⟨t, w, to, ev, S⟩
  -- it never ends: it would need a negative answer for that
  have on : ∀ {A s}, ¬ Been T hi N p A (s, 0) := fun {A s} ⟨s0, t, B, g, to⟩ => by
    obtain ⟨_, _, e⟩ := F.runs B g
    obtain ⟨r, h⟩ := e rfl
    rcases E (shows_fine _) h with ⟨t', w', k, r', e, neg, ev, _⟩ | ⟨_, e, _⟩
    · cases e; exact absurd (told_pos to ev k (by simp)) (by omega)
    · cases e
  have spec : ∀ {A t w}, Told A t → EvT exts w t → Follows f w → ints (puts A) <+: f (ints (gots A)) ∧ ints (puts A) = out w := fun {A t w} h e S => by
    obtain ⟨a, b⟩ := told h e
    have p := (S w List.prefix_rfl).1
    have o : (out w).map (· % 256) = out w := mod_same fun c m => bytes _ c (p.subset m)
    rw [← b, o, ← a]
    exact ⟨p, rfl⟩
  refine ⟨fun e => F.body on fun c => F.far h e c, fun b => ?_, fun {A z} b => ?_, long⟩
  · obtain ⟨t, w, to, ev, S⟩ := been b
    exact (spec to ev S).1
  · -- it might get a character now
    obtain ⟨z', K⟩ := returns z (OneCpu.W 0)
    obtain ⟨t, w, to, ev, S⟩ := been ((F.hosts on).got b (c := 0) (by decide) K)
    generalize eA : A ++ [Ask.got 0] = A' at to
    cases to with
    | nil => simp at eA
    | put x to => exact absurd (List.append_inj' eA rfl).2 (by simp)
    | got to lt =>
      obtain ⟨rfl, e⟩ := List.append_inj' eA rfl
      obtain ⟨w1, w2, rfl, a, b⟩ := split ev
      obtain rfl := get_ev lt b
      have S1 : Follows f w1 := fun u h => S u (h.trans (List.prefix_append _ _))
      rw [(spec to a S1).2, ← (told to a).1]
      exact (S _ List.prefix_rfl).2 w1 _ rfl
end
section
open Many (Net alone Steps)
open Many.Piped (Dressed Pipe In Wait dress dress_ok headA tailA headB tailB first_starts)
variable {f1 f2 : List Int → List Int} {l1 l2 : List Nat} {rd1 wr1 rd2 wr2 : Word → Bool} {B1 B2 : List Ask → St × Word → Prop} (M1 : Meant f1 l1 rd1 wr1 B1) (M2 : Meant f2 l2 rd2 wr2 B2)
include M1 M2
/-- two such programs, dressed for a pipe -/
theorem Meant.pipe : Pipe (dress headA tailA l1) (dress headB tailB l2) rd1 wr1 rd2 wr2 B1 B2 := by
  obtain ⟨a, b⟩ := dress_ok (h := headA) (t := tailA) rfl (by decide) M1.long.1 M1.long.2
  obtain ⟨c, d⟩ := dress_ok (h := headB) (t := tailB) rfl (by decide) M2.long.1 M2.long.2
  exact ⟨a, c, M1.body b, M2.body d⟩
variable {img : Nat → Nat} (h : In (dress headA tailA l1) (dress headB tailB l2) img) {q : Nat}
include h
theorem Meant.safe : Many.Safe (alone q (first img)) := have X := M1.pipe M2; X.safe (first_starts X.a.len X.b.len h)
/-- **What two programs in a pipe do**: at every moment, what has been written is the beginning of what the second function says about what the first one says about what has been read; and all of it when both wait -/
theorem Meant.calls (mono : ∀ {a b}, a <+: b → f2 a <+: f2 b) {es : List MIR.Calls.Paging.Process.Trap.Io} {N : Net} (g : Steps (alone q (first img)) es N) : ints (written es) <+: f2 (f1 (ints (read es))) ∧ (Wait N q → ints (written es) = f2 (f1 (ints (read es)))) := by
  have X := M1.pipe M2
  have S := first_starts X.a.len X.b.len h
  refine ⟨?_, fun w => ?_⟩
  · obtain ⟨A1, A2, x, b1, b2, r, m, _, w⟩ := X.calls S g
    have p1 : ints (puts A1) <+: f1 (ints (gots A1)) := by
      rcases b1 with rfl | ⟨z, b⟩
      · exact List.nil_prefix
      · exact M1.part b
    have p2 : ints (puts A2) <+: f2 (ints (gots A2)) := by
      rcases b2 with rfl | ⟨z, b⟩
      · exact List.nil_prefix
      · exact M2.part b
    rw [w, r]
    rw [m, ints_app] at p1
    exact p2.trans (mono ((List.prefix_append _ _).trans p1))
  · obtain ⟨A1, A2, z1, z2, b1, b2, r, m, w⟩ := X.waits S g w
    rw [w, r, M2.whole b2, ← m, M1.whole b1]
/-- **Whatever is typed, there are steps in which exactly this is read**, and exactly what the two functions say is written -/
theorem Meant.can (mono : ∀ {a b}, a <+: b → f2 a <+: f2 b) (hq : q < 16) (x : List Nat) (lt : ∀ c ∈ x, c < 256) : ∃ es N, Steps (alone q (first img)) es N ∧ read es = x ∧ ints (written es) = f2 (f1 (ints x)) := by
  have X := M1.pipe M2
  have len : ∀ l, (ints l).length = l.length := fun l => List.length_map _
  obtain ⟨c, ne, l16⟩ : ∃ c, c ≠ q ∧ c < 16 := by by_cases e : q = 0; exact ⟨1, by omega, by decide⟩; exact ⟨0, by omega, by decide⟩
  obtain ⟨es, N, g, r, w⟩ := X.can_first h ne l16 (most1 := fun r => (f1 (ints r)).length) (most2 := fun r => (f2 (ints r)).length) (fun b => by have := (M1.part b).length_le; rwa [len] at this) (fun b => by have := (M2.part b).length_le; rwa [len] at this) x lt
  exact ⟨es, N, g, r, r ▸ (M1.calls M2 h mono g).2 w⟩
end

/-! ## The two programs -/
theorem conv_bytes (l : List Int) : ∀ c ∈ l.map MIR.Echo.conv, 0 ≤ c ∧ c < 256 := fun c m => by
  obtain ⟨n, _, rfl⟩ := List.mem_map.1 m
  unfold MIR.Echo.conv cap; split <;> omega
theorem ttyMeant : Meant (fun l => (cook l).2) Guest.Tty.text (Rt Guest.Tty.hi Guest.Tty.stack) (Rt Guest.Tty.hi Guest.Tty.stack) (Been Guest.Tty.T Guest.Tty.hi Guest.Tty.stack Guest.Tty.ttyAsm) := meant_of Guest.Tty.ttyFits (by decide +kernel) (by decide +kernel) (fun F _ h => edits_does (Guest.Tty.edits_any Guest.Tty.checked F h)) fun l => (cook_bytes l).2
theorem Opt.ttyMeant : Meant (fun l => (cook l).2) Guest.Tty.Opt.text (Rt Guest.Tty.Opt.hi Guest.Tty.Opt.stack) (Rt Guest.Tty.Opt.hi Guest.Tty.Opt.stack) (Been Guest.Tty.Opt.T Guest.Tty.Opt.hi Guest.Tty.Opt.stack Guest.Tty.Opt.ttyAsm) := meant_of Guest.Tty.Opt.ttyFits (by decide +kernel) (by decide +kernel) (fun F _ h => edits_does (Guest.Tty.edits_any Guest.Tty.Opt.checked F h)) fun l => (cook_bytes l).2
theorem filterMeant : Meant (List.map MIR.Echo.conv) Guest.Filter.text (Rt Guest.Filter.hi Guest.Filter.stack) (Rt Guest.Filter.hi Guest.Filter.stack) (Been Guest.Filter.T Guest.Filter.hi Guest.Filter.stack Guest.Filter.filterAsm) := meant_of (Guest.Filter.fits_of KernelRuns.sysv Guest.conv Guest.Filter.checked) (by decide +kernel) (by decide +kernel) (fun F _ h => filts_does (Guest.Filter.filts_any Guest.Filter.checked F h)) conv_bytes
theorem Opt.filterMeant : Meant (List.map MIR.Echo.conv) Guest.Filter.Opt.text (Rt Guest.Filter.Opt.hi Guest.Filter.Opt.stack) (Rt Guest.Filter.Opt.hi Guest.Filter.Opt.stack) (Been Guest.Filter.Opt.T Guest.Filter.Opt.hi Guest.Filter.Opt.stack Guest.Filter.Opt.filterAsm) := meant_of (Guest.Filter.fits_of Guest.Tty.Opt.sysv Guest.Tty.Opt.conv Guest.Filter.Opt.checked) (by decide +kernel) (by decide +kernel) (fun F _ h => filts_does (Guest.Filter.filts_any Guest.Filter.Opt.checked F h)) conv_bytes
/-- the bytes of the two compiled programs, without and with CompCert's optimizations -/
def lines (o : Bool) : List Nat := if o then Guest.Tty.Opt.text else Guest.Tty.text
def filt (o : Bool) : List Nat := if o then Guest.Filter.Opt.text else Guest.Filter.text
/-- **the image has the pipe**: the line editor in its first page and the filter in its second one, each compiled without or with optimizations, between the bytes of `Piped.lean`; whatever is in the rest -/
def PipeIn (img : Nat → Nat) : Prop := ∃ o1 o2, Many.Piped.In (Many.Piped.dress Many.Piped.headA Many.Piped.tailA (lines o1)) (Many.Piped.dress Many.Piped.headB Many.Piped.tailB (filt o2)) img
/-- there are such images, for each choice -/
theorem pipe_there : ∀ o1 o2, ∃ img, Many.Piped.In (Many.Piped.dress Many.Piped.headA Many.Piped.tailA (lines o1)) (Many.Piped.dress Many.Piped.headB Many.Piped.tailB (filt o2)) img ∧ ∀ i, img i < 2 ^ 64
  | false, false => Many.Piped.there_is (by decide +kernel) (by decide +kernel) (by decide +kernel)
  | false, true => Many.Piped.there_is (by decide +kernel) (by decide +kernel) (by decide +kernel)
  | true, false => Many.Piped.there_is (by decide +kernel) (by decide +kernel) (by decide +kernel)
  | true, true => Many.Piped.there_is (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem lines_meant (o : Bool) : ∃ rd wr B, Meant (fun l => (cook l).2) (lines o) rd wr B := by cases o; exact ⟨_, _, _, ttyMeant⟩; exact ⟨_, _, _, Opt.ttyMeant⟩
theorem filt_meant (o : Bool) : ∃ rd wr B, Meant (List.map MIR.Echo.conv) (filt o) rd wr B := by cases o; exact ⟨_, _, _, filterMeant⟩; exact ⟨_, _, _, Opt.filterMeant⟩
theorem map_mono {a b : List Int} (h : a <+: b) : a.map MIR.Echo.conv <+: b.map MIR.Echo.conv := h.map _
/-- **The specification of the pipe**: what the line editor writes (`cook` in `Tty.lean`), in capitals (`cap` in `Echo.lean`) -/
def shout (l : List Int) : List Int := (cook l).2.map cap
theorem shout_is (l : List Int) : (cook l).2.map MIR.Echo.conv = shout l := List.map_congr_left fun c m => by have := (cook_bytes l).2 c m; unfold MIR.Echo.conv; rw [Int.emod_eq_of_lt this.1 this.2]
theorem shout_bytes (l : List Int) : ∀ c ∈ shout l, 0 ≤ c ∧ c < 256 := by rw [← shout_is]; exact conv_bytes _
section
open Many (Net alone Steps)
variable {img : Nat → Nat} (h : PipeIn img) {q : Nat}
include h
/-- **Neither program ever does anything that is forbidden or unknown**, whatever is in the rest of the image -/
theorem pipe_safe : Many.Safe (alone q (first img)) := by
  obtain ⟨o1, o2, h⟩ := h
  obtain ⟨_, _, _, M1⟩ := lines_meant o1
  obtain ⟨_, _, _, M2⟩ := filt_meant o2
  exact M1.safe M2 h
/-- **What the pipe does**: at every moment, whatever has been typed and whoever's turn it was, what has been written is the beginning of what the line editor makes of what has been read, in capitals; and all of it whenever the first program asks for a character while the second one waits for a message -/
theorem pipe_shouts {es : List MIR.Calls.Paging.Process.Trap.Io} {N : Net} (g : Steps (alone q (first img)) es N) : ints (written es) <+: shout (ints (read es)) ∧ (Many.Piped.Wait N q → ints (written es) = shout (ints (read es))) := by
  obtain ⟨o1, o2, h⟩ := h
  obtain ⟨_, _, _, M1⟩ := lines_meant o1
  obtain ⟨_, _, _, M2⟩ := filt_meant o2
  have := M1.calls M2 h map_mono g
  rwa [shout_is] at this
/-- **It does answer**: whatever is typed, there are steps in which exactly this is read and exactly what the specification says is written -/
theorem pipe_can (hq : q < 16) (x : List Nat) (lt : ∀ c ∈ x, c < 256) : ∃ es N, Steps (alone q (first img)) es N ∧ read es = x ∧ ints (written es) = shout (ints x) := by
  obtain ⟨o1, o2, h⟩ := h
  obtain ⟨_, _, _, M1⟩ := lines_meant o1
  obtain ⟨_, _, _, M2⟩ := filt_meant o2
  have := M1.can M2 h map_mono hq x lt
  rwa [shout_is] at this
end
end Guest.Pipe
#print axioms Guest.Pipe.Meant.calls
#print axioms Guest.Pipe.Meant.can
#print axioms Guest.Pipe.pipe_there
#print axioms Guest.Pipe.pipe_safe
#print axioms Guest.Pipe.pipe_shouts
#print axioms Guest.Pipe.pipe_can
