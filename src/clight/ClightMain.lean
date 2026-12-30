-- SPDX-License-Identifier: Apache-2.0
/-
  Whole programs: a verified module whose `main` takes no arguments and returns an `i32`.
  States what such a program does in terms of CompCert's program behaviours, so that CompCert's
  compiler theorem can take over from here.

  Main theorems: `main_behaves`, `main_terminates`.
-/
import CSound
import CompCert4Lean.Common.Behaviors
open FailKAT
namespace MIR.Cl
open MIR MIR.Calls
open CompCert4Lean.Lib CompCert4Lean.Common CompCert4Lean.Common.Values
open CompCert4Lean.Common.Memory (mem)
open CompCert4Lean.Common.Events (E0 trace)
open CompCert4Lean.Common.Behaviors (program_behaves program_behavior state_behaves)
open CompCert4Lean.Cfrontend CompCert4Lean.Cfrontend.Clight
open CompCert4Lean.Cfrontend.Ctypes hiding fundef program
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

theorem star_reach {xi : ExternalCalls.ExternalCalls} {ge : genv} {a t b} (h : Smallstep.star (step2 xi) ge a t b) :
    ∃ n, Reach xi ge n a b := by
  induction h with
  | star_refl s => exact ⟨0, .refl _⟩
  | star_step _ _ _ _ _ _ q _ _ ih => obtain ⟨n, r⟩ := ih; exact ⟨n + 1, .step q r⟩
/-- an execution all of whose steps are silent has no events -/
theorem star_E0 {xi : ExternalCalls.ExternalCalls} {ge : genv} {a t b} (h : Smallstep.star (step2 xi) ge a t b)
    (q : ∀ n s t s', Reach xi ge n a s → step2 xi ge s t s' → t = E0) : t = E0 := by
  induction h with
  | star_refl s => rfl
  | star_step s1 t1 s2 t2 s3 t h1 _ e ih =>
    have e1 := q 0 _ _ _ (.refl _) h1
    have e2 := ih fun n s t s' r st => q (n + 1) _ _ _ (.step h1 r) st
    rw [e, e1, e2]; rfl

theorem reacts {xi : ExternalCalls.ExternalCalls} {ge : genv} {a T} (h : Smallstep.forever_reactive (step2 xi) ge a T) :
    ∃ t b, Smallstep.star (step2 xi) ge a t b ∧ t ≠ E0 :=
  Smallstep.forever_reactive_casesOn (motive := fun a _ => ∃ t b, Smallstep.star (step2 xi) ge a t b ∧ t ≠ E0)
    (fun _ b t _ st ne _ => ⟨t, b, st, ne⟩) h
theorem silent {xi : ExternalCalls.ExternalCalls} {ge : genv} {a} (h : Smallstep.forever_silent (step2 xi) ge a) :
    ∃ b, step2 xi ge a E0 b ∧ Smallstep.forever_silent (step2 xi) ge b :=
  Smallstep.forever_silent_casesOn (motive := fun a => ∃ b, step2 xi ge a E0 b ∧ Smallstep.forever_silent (step2 xi) ge b)
    (fun _ b st f => ⟨b, st, f⟩) h

section main
variable {xi : ExternalCalls.ExternalCalls} {M : TModule} {S : ASpec} {N : Nat} {fs : List function} {mn : Nat} {g : String} {F : TFn} {γ : S.G g}
/-- function number `mn` can be `main` -/
structure IsMain (M : TModule) (mn : Nat) (g : String) (F : TFn) : Prop where
  at_ : M[mn]? = some (g, F)
  look : M.erase.lookup g = some F.fn
  args : F.params = []
  ret : F.ret = .int i32
theorem main_start (c : compile halt M = some fs) (I : IsMain M mn g F) (pre : S.pre ⟨g, γ⟩ [] hempty []) :
    ∃ cf, (∃ m0, initial_state (progE fs mn) (.Callstate (.Internal cf) [] .Kstop m0)) ∧
      ∀ s, initial_state (progE fs mn) s → ∃ m0, s = .Callstate (.Internal cf) [] .Kstop m0 ∧
        CallPre halt M S ⟨g, γ⟩ F cf (fun _ => none) (fun _ => False) [] [] hempty hempty hempty m0 := by
  obtain ⟨cf, k1, k2⟩ := fnsE_get c I.at_
  have mem := defs_mem (i := 0) k1
  rw [Nat.zero_add] at mem
  have := AST.prog_defmap_norepet _ _ (program_of_program (progE fs mn)) _ _ defs_norep mem
  obtain ⟨b, q1, q2⟩ := (Globalenvs.Genv.find_def_symbol _ _ (program_of_program (progE fs mn)) _ _).1 this
  have q2 := (Globalenvs.Genv.find_funct_ptr_iff _ _ _ _ _).2 q2
  refine ⟨cf, ?_, ?_⟩
  · obtain ⟨m0, h0⟩ := Globalenvs.Genv.init_mem_exists _ _ (program_of_program (progE fs mn)) (by
      intro id v h
      have : ∀ {fs : List function} {i : Nat}, (id, AST.globdef.Gvar v) ∉ defsE i fs := by
        intro fs; induction fs with
        | nil =>
          have : ∀ {hs : List (String × List type × type)} {i : Nat}, (id, AST.globdef.Gvar v) ∉ helpersE i hs := by
            intro hs; induction hs with
            | nil => intro i h; cases h
            | cons f fs ih => intro i h; cases h with | tail _ h => exact ih h
          intro i h; exact this h
        | cons f fs ih => intro i h; cases h with | tail _ h => exact ih h
      exact absurd h this)
    refine ⟨m0, .intro b _ m0 h0 q1 q2 ?_⟩
    have Y := facts k2
    show type_of_function cf = _
    unfold type_of_function; rw [Y.params, hid_types, Y.ret, Y.cc, I.args, I.ret]; rfl
  · rintro s ⟨b', f, m0, h0, h1, h2, _⟩
    cases q1.symm.trans h1
    cases q2.symm.trans h2
    refine ⟨m0, rfl, ⟨I.look, k2⟩, by rw [I.args]; trivial, pre, fun _ => .inl ⟨rfl, rfl⟩,
      fun _ _ h => (by cases h), fun _ h => absurd rfl h, fun _ _ _ _ _ _ _ _ _ h => (by cases h), .inr (by rw [I.ret]; rfl)⟩

/-- **A verified program, at the level of Clight.** Whatever it does, it is one of two things: it
    ends without any event, with an exit code that satisfies `main`'s postcondition, or it runs
    forever, silently.  It is never undefined. -/
theorem main_behaves_of (c : compile halt M = some fs) (I : IsMain M mn g F) (a : Does M.erase S ⟨g, γ⟩ [] hempty hempty)
    (pre : S.pre ⟨g, γ⟩ [] hempty []) {beh} (h : program_behaves (semantics2 xi (progE fs mn)) beh) :
    (∃ r h1', beh = .Terminates E0 (Cl.I r) ∧ i32.In r ∧ S.post ⟨g, γ⟩ (.int r) h1' []) ∨ beh = .Diverges E0 := by
  obtain ⟨cf, ⟨m0, i0⟩, hi⟩ := main_start (γ := γ) c I pre
  have Lk := linked c mn
  cases h with
  | program_goes_initially_wrong no => exact absurd i0 (no _)
  | program_runs s _ hs hb =>
    obtain ⟨m0, rfl, C⟩ := hi s hs
    have safe := fun {n s} (r : Reach xi (globalenv (progE fs mn)) n _ s) => clight_safe_of Lk a C r
    have quiet : ∀ n s t s', Reach xi (globalenv (progE fs mn)) n (.Callstate (.Internal cf) [] .Kstop m0) s →
        step2 xi (globalenv (progE fs mn)) s t s' → t = E0 := by
      intro n s t s' r st
      rcases safe r with ⟨_, st'⟩ | ⟨_, _, rfl, _⟩
      · exact (E0_det st' st).1
      · cases st
    have post : ∀ {cv m'}, Post S ⟨g, γ⟩ (fun _ => none) (fun _ => False) F.ret hempty m0 cv m' →
        ∃ r h1', cv = .Vint (Cl.I r) ∧ i32.In r ∧ S.post ⟨g, γ⟩ (.int r) h1' [] := by
      rintro cv m' ⟨v, h1', _, p, V, _⟩
      have V := V (by rw [I.ret]; nofun)
      rw [I.ret] at V
      cases v <;> try exact V.elim
      exact ⟨_, h1', V.2, V.1, p⟩
    cases hb with
    | state_terminates t s' r st fin =>
      obtain ⟨n, re⟩ := star_reach st
      cases star_E0 st quiet
      cases fin
      rcases safe re with ⟨_, st'⟩ | ⟨cv, m', e, p⟩
      · cases st'
      · cases e
        obtain ⟨r, h1', e, i, p'⟩ := post p
        cases e; exact .inl ⟨r, h1', rfl, i, p'⟩
    | state_diverges t s' st _ => cases star_E0 st quiet; exact .inr rfl
    | state_reacts T hr =>
      obtain ⟨_, _, st, ne⟩ := reacts hr
      exact absurd (star_E0 st quiet) ne
    | state_goes_wrong t s' st no nf =>
      obtain ⟨n, re⟩ := star_reach st
      rcases safe re with ⟨_, st'⟩ | ⟨cv, m', rfl, p⟩
      · exact absurd st' (no _ _)
      · obtain ⟨r, _, rfl, _⟩ := post p
        exact absurd (.intro _ _) (nf (Cl.I r))

theorem main_does (c : compile halt M = some fs) (I : IsMain M mn g F) (a : AVC M.erase S N) (pre : S.pre ⟨g, γ⟩ [] hempty []) :
    Does M.erase S ⟨g, γ⟩ [] hempty hempty := by
  obtain ⟨cf, ⟨m0, i0⟩, hi⟩ := main_start (γ := γ) c I pre
  obtain ⟨m, _, C⟩ := hi _ i0; exact pre_does C a
/-- the same from verification conditions -/
theorem main_behaves (c : compile halt M = some fs) (I : IsMain M mn g F) (a : AVC M.erase S N)
    (pre : S.pre ⟨g, γ⟩ [] hempty []) {beh} (h : program_behaves (semantics2 xi (progE fs mn)) beh) :
    (∃ r h1', beh = .Terminates E0 (Cl.I r) ∧ i32.In r ∧ S.post ⟨g, γ⟩ (.int r) h1' []) ∨ beh = .Diverges E0 :=
  main_behaves_of (γ := γ) c I (main_does c I a pre) pre h

theorem Steps.star {n a b} {ge : genv} (h : Steps xi ge n a b) : Reach xi ge n a b := by
  induction h with
  | refl => exact .refl _
  | step q _ ih => exact .step q ih
/-- **A program whose run is known**: if Core MIR reaches the end of `main` with result `r`, then
    ending with exit code `r`, without events, is all that the Clight program can do. -/
theorem main_terminates (c : compile halt M = some fs) (I : IsMain M mn g F) {h s} {r : Int}
    (run : Calls.Runs M.erase (Calls.enter M.erase g (some 0) hempty (argL []) []) [] (.done h s)) (e : s 0 = .int r)
    {beh} (hb : program_behaves (semantics2 xi (progE fs mn)) beh) : beh = .Terminates E0 (Cl.I r) := by
  -- the specification plays no role here; any will do
  let S0 : ASpec := { G := fun _ => Unit, pre := fun _ _ _ _ => True, post := fun _ _ _ _ => True }
  obtain ⟨cf, ⟨m0, i0⟩, hi⟩ := main_start (S := S0) (γ := ()) c I trivial
  have Lk := linked c mn
  have path : ∀ m0, CallPre halt M S0 ⟨g, ()⟩ F cf (fun _ => none) (fun _ => False) [] [] hempty hempty hempty m0 →
      ∃ n m', Steps xi (globalenv (progE fs mn)) n (.Callstate (.Internal cf) [] .Kstop m0) (.Returnstate (.Vint (Cl.I r)) .Kstop m') := by
    intro m0 C
    have ne : Calls.enter M.erase g (some 0) hempty (argL []) [] ≠ .ub := by
      intro q; rw [q] at run
      have : ∀ {w c}, Calls.Runs M.erase .ub w c → c = .ub := by
        intro w c h; induction h with
        | refl => rfl
        | snoc _ d ih => rw [ih] at d; cases d
      cases this run
    obtain ⟨S1, ⟨k1, _, st1⟩, ms1⟩ := call_ok (xi := xi) (ge := globalenv (progE fs mn)) (P := halt) (R0 := F.ret) (K0 := .Kstop) (D := fun _ => False) (m0 := m0) (hv := []) (Bs := []) (rp := none)
      rfl C.fn C.args.toV (by unfold Hid; rw [ret_slots C.ret]; rfl) (.init C.mem C.dom)
      (show StackR halt M (fun _ => none) F.ret .Kstop m0 m0 [] F.ret none [] .Kstop from ⟨rfl, rfl, rfl, C.ret⟩) rfl ne
    obtain ⟨_, k2, S2, st2, cv, m', rfl, _, V⟩ := sim_runs (xi := xi) halt_noLab rfl Lk C.sep run ms1 nofun
    have V := V (by rw [I.ret]; nofun)
    rw [I.ret, e] at V
    exact ⟨_, m', by rw [← show encI i32 r = .Vint (Cl.I r) from rfl, ← V.2]; exact st1.trans st2⟩
  cases hb with
  | program_goes_initially_wrong no => exact absurd i0 (no _)
  | program_runs s _ hs hb =>
    obtain ⟨m0, rfl, C⟩ := hi s hs
    obtain ⟨n, m', st⟩ := path m0 C
    -- every reachable state is on the way to the end
    have way : ∀ {k s}, Reach xi (globalenv (progE fs mn)) k (.Callstate (.Internal cf) [] .Kstop m0) s →
        ∃ j, Steps xi (globalenv (progE fs mn)) j s (.Returnstate (.Vint (Cl.I r)) .Kstop m') := by
      intro k s re
      by_cases l : k ≤ n
      · exact ⟨_, on_path re st l⟩
      · have p := past_path re st (by omega)
        cases q : k - n with
        | zero => omega
        | succ j => rw [q] at p; cases p with | step q _ => cases q
    have quiet : ∀ k s t s', Reach xi (globalenv (progE fs mn)) k (.Callstate (.Internal cf) [] .Kstop m0) s →
        step2 xi (globalenv (progE fs mn)) s t s' → t = E0 := by
      intro k s t s' re q
      obtain ⟨j, w⟩ := way re
      cases w with
      | refl => cases q
      | step q' _ => exact (E0_det q' q).1
    cases hb with
    | state_terminates t s' r' st' fin =>
      obtain ⟨k, re⟩ := star_reach st'
      cases star_E0 st' quiet
      cases fin
      obtain ⟨j, w⟩ := way re
      cases w with
      | refl => rfl
      | step q _ => cases q
    | state_diverges t s' st' fo =>
      obtain ⟨k, re⟩ := star_reach st'
      obtain ⟨j, w⟩ := way re
      exfalso
      clear re st'
      induction j generalizing s' with
      | zero => cases w; obtain ⟨_, q, _⟩ := silent fo; cases q
      | succ j ih =>
        cases w with
        | step q w =>
          obtain ⟨_, q', fo'⟩ := silent fo
          obtain ⟨_, rfl⟩ := E0_det q q'
          exact ih _ fo' w
    | state_reacts T hr =>
      obtain ⟨_, _, st', ne⟩ := reacts hr
      exact absurd (star_E0 st' quiet) ne
    | state_goes_wrong t s' st' no nf =>
      obtain ⟨k, re⟩ := star_reach st'
      obtain ⟨j, w⟩ := way re
      cases w with
      | refl => exact absurd (.intro _ _) (nf (Cl.I r))
      | step q _ => exact absurd q (no _ _)
end main
#print axioms main_behaves
#print axioms main_terminates
end MIR.Cl
