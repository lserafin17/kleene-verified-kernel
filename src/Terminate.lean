-- SPDX-License-Identifier: Apache-2.0
/-
  Showing that an execution gets somewhere: composition of finite, event-free runs, one basic block
  at a time.  With induction on a decreasing quantity this proves termination.
-/
import Calls
open FailKAT
namespace MIR.Calls
open MIR
/-- from `c`, the module `M` gets to `c'` without events -/
def Go (M : Module) (c c' : Calls.Cfg) : Prop := ∀ c0, Calls.Runs M c0 [] c → Calls.Runs M c0 [] c'
theorem Go.refl (M : Module) (c) : Go M c c := fun _ r => r
theorem Go.trans {M : Module} {c c' c''} (h : Go M c c') (g : Go M c' c'') : Go M c c'' := fun c0 r => g c0 (h c0 r)
/-- the statements of a block, run in order -/
def runS : List Stmt → Heap Val → Loc' → Option (Heap Val × Loc')
  | [], h, s => some (h, s)
  | i :: ss, h, s => (stepS i h s).bind fun p => runS ss p.1 p.2
theorem go_stmts {M : Module} {f t k} : ∀ {ss : List Stmt} {h s h' s'}, runS ss h s = some (h', s') →
    Go M (.run f ss t h s k) (.run f [] t h' s' k)
  | [], h, s, h', s', e => by cases e; exact .refl _ _
  | i :: ss, h, s, h', s', e => by
    unfold runS at e
    cases q : stepS i h s with
    | none => rw [q] at e; cases e
    | some p => rw [q] at e; exact .trans (fun c0 r => by have := Runs.snoc r (.stmt q); exact this) (go_stmts e)
/-- one basic block -/
theorem go_block {M : Module} {f l ss t h s h' s' k f' l' k' s''} (b : blk M f l = some (ss, t))
    (r : runS ss h s = some (h', s')) (n : next M f s' k t = .to f' l' k' s'') :
    Go M (enter M f (some l) h s k) (enter M f' l' h' s'' k') := by
  have e : enter M f (some l) h s k = .run f ss t h s k := by simp only [enter, b]
  rw [e]
  exact (go_stmts r).trans fun c0 r => by have := Runs.snoc r (.to n); simpa using this
end MIR.Calls
