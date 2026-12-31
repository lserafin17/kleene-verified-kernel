-- SPDX-License-Identifier: LicenseRef-INRIA-CompCert
/-
  What is typed is answered, on the kernel in the finished file, on every run on which the devices do their part.

  `KernelInTime.lean` says it about the characters that the kernel has fetched.  Here "typed" stands for "fetched": what has been typed is what has gone over the wire, and the character that is in the port.
  The devices do their part if they leave the program the processor now and then (`Steady` or `Slow`), if the port sends what it is given (`Kindly`), and if no character comes in over another one that hasn't been fetched (`Unhurried`).  For every text there is such a run on which it is typed (`Types`).

  `kernel_hears`: for every image whose first program is safe on the machine of `Solo.lean` and asks for one page at most: when it asks and a character is in the port, it gets it; and all that has been typed is fetched in a bounded number of turns, if the program comes back to its question (`Attends`).
  `kernel_parrot_typed`: for the 34 bytes of `Parrot.lean`: what is typed comes back.  `kernel_tty_typed`: for the line editor in Rust: what is typed is edited, and the lines go out, as `cook` says.
  `Opt...`: the same with CompCert's optimizations.

  This file depends on code under INRIA's non-commercial license (see ../README.md).
-/
import KernelInTime
import Typist
open Evaluate MIR.Cl MIR.Cl.KernelMain MIR.Calls.Paging MIR.Calls.Paging.Process
open CompCert4Lean CompCert4Lean.Common
open Machine PlainCalls
open StartUp (Full)
open TlbBytes (TFull TLeads now)
open Trap.Entry.UserCode (ULay)
open Trap.Entry.Port (onWire PLay)
open Solo (Safe Steps look tables first Soon Due Asking Dozing Modest)
open Solo.Parrot (read written read_app)
open MIR.Tty (cook)
open Guest.Tty (ints TtyIn)
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option autoImplicit false
set_option linter.deprecated false

/-! ## Part 1. What the line editor has to write only grows -/
namespace Guest.Tty
/-- how much the specification writes for a text -/
def due (l : List Nat) : Nat := (cook (ints l)).2.length
theorem cook_grows (l m : List Int) : (cook l).2 <+: (cook (l ++ m)).2 := by
  refine Solo.Hosted.snoc_ind (P := fun m => (cook l).2 <+: (cook (l ++ m)).2) ?_ (fun m n ih => ?_) m
  · rw [List.append_nil]; exact List.prefix_rfl
  · rw [← List.append_assoc, MIR.Tty.cook_snoc]
    refine ih.trans ?_
    unfold MIR.Tty.key; dsimp only
    repeat' split
    all_goals first | exact List.prefix_rfl | exact List.prefix_append _ _ | (rw [List.append_assoc]; exact List.prefix_append _ _)
theorem due_mono {l l' : List Nat} (h : l <+: l') : due l ≤ due l' := by
  obtain ⟨m, rfl⟩ := h
  unfold due; rw [ints_app]; exact (cook_grows _ _).length_le
end Guest.Tty

/-! ## Part 2. For every program -/
namespace KernelRuns
/-- the character that has come in and hasn't been fetched, if there is one -/
def pending (t : TFull) : List Nat := (t.x.p.port.got.map Fin.val).toList
/-- **The devices do their part**, from the state `t1` on: `r` is an endless run on which the program `q` does what its instructions say; the port sends what it is given; and nobody types over a character that hasn't been fetched.  `m`: how often `user` had been entered before -/
def Fair [End] (u : ULay) (y : PLay) (q m : Nat) (t1 : TFull) (r : Nat → TFull) (w : Nat → What) : Prop := r 0 = t1 ∧ Run u q m r w ∧ Kindly y (procs r) ∧ Unhurried (procs r)
/-- **What the program waits for comes**, for the first program, from the state `t0` on; `t` is the first moment at which it runs, on any path.  If its image is safe on the machine of `Solo.lean`, and it asks for a page only while it has none, then from every later moment `t1`, `v` being what has gone over the wire since `t0`:
    * `gets`: when it asks for a character and one is in the port, it gets one, after at most `D + 1` entries of `user`.  Nothing is asked of whoever types;
    * `typed_`: if it takes at most `M` steps until it asks, from everywhere, then after at most `(2 M + 1) (D + 1) + 1` entries it waits for input, and all that had been typed until `t1` has been fetched;
    * `text`: a text `x` that is typed from now on is fetched to its end;
    * `runs`: for each text there is such a run on which it is typed, and on which no device interrupts the program -/
structure Attends [End] (img : Nat → Nat) (u : ULay) (y : PLay) (t0 : TFull) (q n : Nat) (t : TFull) : Prop where
  gets : ∀ {n1 t1 D}, Obeys u q t n1 t1 → Here u q t1 → Asking (view t1) → t1.x.p.port.got.isSome = true → n + n1 + D + 1 < 2 ^ 64 → ∀ {r w}, r 0 = t1 → Run u q (n + n1) r w → Steady D w → Kindly y (procs r) →
    ∃ (j : Nat) (c : Fin 256), ent u (procs r) j ≤ D + 1 ∧ Here u q (r j) ∧ (r j).x.p.port.wire = t1.x.p.port.wire ++ [.inp c] ∧ Solo.Step (view t1) [.inp c] (view (r j))
  typed_ : ∀ {n1 t1 v M D}, Obeys u q t n1 t1 → t1.x.p.port.wire = t0.x.p.port.wire ++ v → (∀ {es s}, Steps (first img) es s → Soon Asking M s) → n + n1 + (2 * M + 1) * (D + 1) + 3 < 2 ^ 64 → ∀ {r w}, Fair u y q (n + n1) t1 r w → Steady D w →
    ∃ j v', ent u (procs r) j ≤ (2 * M + 1) * (D + 1) + 1 ∧ Met img u y t0 q Asking (r j) ∧ (r j).x.p.port.wire = t0.x.p.port.wire ++ v' ∧ read v ++ pending t1 <+: read v'
  text : ∀ {n1 t1 v M D x}, Obeys u q t n1 t1 → t1.x.p.port.wire = t0.x.p.port.wire ++ v → (∀ {es s}, Steps (first img) es s → Soon Asking M s) → n + n1 + (x.length + 1) * ((2 * M + 1) * (D + 1) + 1) + 3 < 2 ^ 64 → ∀ {r w}, Fair u y q (n + n1) t1 r w → Steady D w → Types x (procs r) →
    ∃ j v', ent u (procs r) j ≤ (x.length + 1) * ((2 * M + 1) * (D + 1) + 1) ∧ Met img u y t0 q Asking (r j) ∧ (r j).x.p.port.wire = t0.x.p.port.wire ++ v' ∧ read v' = read v ++ pending t1 ++ x
  /-- `typed_` with a slow timer, for a program that asks after as many calls as it has still to write, and two: `F` says how much that is for what it has read -/
  slow : ∀ {n1 t1 v K} {F : List Nat → Nat}, Obeys u q t n1 t1 → Here u q t1 → t1.x.p.port.wire = t0.x.p.port.wire ++ v → (∀ {es s}, Steps (first img) es s → Due Asking (F (read es) - (written es).length + 2) s) →
    (∀ {es s}, Steps (first img) es s → (written es).length ≤ F (read es) ∧ (Asking s → (written es).length = F (read es)) ∧ written (es.filterMap onWire) = written es) → (∀ {l l'}, l <+: l' → F l ≤ F l') →
    n + n1 + 3 * K + (F (read v ++ pending t1) - (written v).length + 5) * (K + 1) + 2 < 2 ^ 64 → ∀ {r w}, Fair u y q (n + n1) t1 r w → Slow K w →
    ∃ j v', ent u (procs r) j ≤ 2 * K + (F (read v ++ pending t1) - (written v).length + 5) * (K + 1) ∧ Met img u y t0 q Asking (r j) ∧ (r j).x.p.port.wire = t0.x.p.port.wire ++ v' ∧ read v ++ pending t1 <+: read v'
  /-- ... and `text` -/
  slow_text : ∀ {n1 t1 v K x} {F : List Nat → Nat}, Obeys u q t n1 t1 → t1.x.p.port.wire = t0.x.p.port.wire ++ v → (∀ {es s}, Steps (first img) es s → Due Asking (F (read es) - (written es).length + 2) s) →
    (∀ {es s}, Steps (first img) es s → (written es).length ≤ F (read es) ∧ (Asking s → (written es).length = F (read es)) ∧ written (es.filterMap onWire) = written es) → (∀ {l l'}, l <+: l' → F l ≤ F l') →
    n + n1 + (x.length + 1) * (3 * K + (F (read v ++ pending t1 ++ x) + 5) * (K + 1) + 1) + 3 < 2 ^ 64 → ∀ {r w}, Fair u y q (n + n1) t1 r w → Slow K w → Types x (procs r) →
    ∃ j v', ent u (procs r) j ≤ (x.length + 1) * (3 * K + (F (read v ++ pending t1 ++ x) + 5) * (K + 1) + 1) ∧ Met img u y t0 q Asking (r j) ∧ (r j).x.p.port.wire = t0.x.p.port.wire ++ v' ∧ read v' = read v ++ pending t1 ++ x
  runs : ∀ {n1 t1}, Obeys u q t n1 t1 → ∀ x : List (Fin 256), ∃ r w, Fair u y q (n + n1) t1 r w ∧ Slow 0 w ∧ Types (x.map Fin.val) (procs r)
/-- ... for the first program, whichever number it has -/
def Hearing [End] (img : Nat → Nat) (u : ULay) (y : PLay) (t0 : TFull) : Prop := ∀ {n k t}, Passes u Quiet t0 n k t → n < 2 ^ 64 → t.x.p.prog.isSome → ∃ q, Who u t.x.p q ∧ (Safe (first img) → Modest (first img) → Attends img u y t0 q n t)
section
variable {cf : Config.CompilerConfig} {N : Nat} {img : Nat → Nat} {p : X86.Asm.program} {X : X86.PMem} {u : ULay} {y : PLay} {t0 : TFull}
theorem Begun.hearing [End] (Bg : Begun cf N img p X u y t0) : Hearing img u y t0 := fun {n k t} P big h => by
  obtain ⟨q, w, z, lk, o, wi⟩ := Bg.first_view P big h
  have R : RunsT u t0 n t := by have := P.runs .nil; rwa [Nat.zero_add] at this
  refine ⟨q, w, fun S Mo => ?_⟩
  have Lo : Lone img u t0 q n t := ⟨R, ⟨h, w⟩, z, o, lk, ⟨by rw [lk]; exact fun _ => id, fun _ => Bg.first_count P big h w⟩, S, Mo⟩
  -- where the program waits, what is known
  have met : ∀ {n1 r w j}, Obeys u q t n1 (r 0) → Run u q (n + n1) r w → n + n1 + ent u (procs r) j < 2 ^ 64 → Waiting_ img u y t.x.p.port.wire q (r j) → Met img u y t0 q Asking (r j) ∧ ∃ v', (r j).x.p.port.wire = t0.x.p.port.wire ++ v' := fun {n1 r w j} O Rn lt h => by
    rcases h with ⟨H, a⟩ | ⟨z, es, s, St, d, e⟩
    · obtain ⟨_, _, _, _, _, es, St, e⟩ := Bg.known Lo (Rn.obeys O lt) (by omega) H
      rw [wi] at e
      exact ⟨⟨es, _, St, e, .inl ⟨H, rfl, a⟩⟩, _, e⟩
    · rw [wi] at e
      exact ⟨⟨es, s, St, e, .inr ⟨z, d⟩⟩, _, e⟩
  -- what has been typed until `t1`, without what had gone over the wire before `t0`
  have ty : ∀ {t1 : TFull} {v}, t1.x.p.port.wire = t0.x.p.port.wire ++ v → OneCpu.typed t1.x.p.port = read t0.x.p.port.wire ++ (read v ++ pending t1) := fun {t1 v} e => by
    unfold OneCpu.typed pending; rw [e, read_app, List.append_assoc]
  refine ⟨fun {n1 t1 D} O H As hg lt {r w} e Rn Sd Ki => ?_, fun {n1 t1 v M D} O ev So lt {r w} ⟨e, Rn, Ki, Un⟩ Sd => ?_, fun {n1 t1 v M D x} O ev So lt {r w} ⟨e, Rn, Ki, Un⟩ Sd Ty => ?_, fun {n1 t1 v K F} O H ev Du Al Mo lt {r w} ⟨e, Rn, Ki, Un⟩ Sl => ?_, fun {n1 t1 v K x F} O ev Du Al Mo lt {r w} ⟨e, Rn, Ki, Un⟩ Sl Ty => ?_, fun {n1 t1} O x => ?_⟩
  all_goals have z0 : ∀ {r}, ent u (procs r) 0 = 0 := rfl
  · subst e
    obtain ⟨j, c, _, h, le, wc, st⟩ := Bg.gets_char Lo O Rn Ki Sd H As hg (by rw [z0]; omega)
    exact ⟨j, c, by rw [z0] at le; omega, h, wc, st⟩
  · subst e
    obtain ⟨j, _, le, h, g⟩ := Bg.round_steady Lo O Rn Ki Un Sd So (a := 0) (by rw [z0]; omega)
    rw [z0] at le
    obtain ⟨m, v', ew⟩ := met O Rn (by omega) h
    refine ⟨j, v', by omega, m, ew, ?_⟩
    rw [ty ev, ew, read_app] at g; exact (List.prefix_append_right_inj _).1 g
  · subst e
    obtain ⟨j, le, h, g⟩ := Bg.text_steady Lo O Rn Ki Un Sd So Ty lt
    obtain ⟨m, v', ew⟩ := met O Rn (by omega) h
    refine ⟨j, v', le, m, ew, ?_⟩
    rw [ty ev, ew, read_app, List.append_assoc] at g; exact List.append_cancel_left g
  · subst e
    obtain ⟨j, _, le, h, g⟩ := Bg.round_slow Lo O Rn Ki Un Sl Du Al Mo (a := 0) H (by rw [wi]; exact ev) (Nat.le_refl _) (by rw [z0]; exact lt)
    rw [z0] at le
    have lt : n + n1 + 3 * K + (F (read v ++ pending (r 0)) - (written v).length + 5) * (K + 1) + 2 < 2 ^ 64 := lt
    have le : ent u (procs r) j ≤ 0 + 2 * K + (F (read v ++ pending (r 0)) - (written v).length + 5) * (K + 1) := le
    obtain ⟨m, v', ew⟩ := met O Rn (by omega) h
    refine ⟨j, v', by omega, m, ew, ?_⟩
    rw [ty ev, ew, read_app] at g; exact (List.prefix_append_right_inj _).1 g
  · subst e
    obtain ⟨j, le, h, g⟩ := Bg.text_slow Lo O Rn Ki Un Sl Du Al Mo Ty (by rw [wi]; exact ev) rfl lt
    have le : ent u (procs r) j ≤ (x.length + 1) * (3 * K + (F (read v ++ pending (r 0) ++ x) + 5) * (K + 1) + 1) := le
    obtain ⟨m, v', ew⟩ := met O Rn (by omega) h
    refine ⟨j, v', le, m, ew, ?_⟩
    rw [ty ev, ew, read_app, List.append_assoc] at g; exact List.append_cancel_left g
  · obtain ⟨r, w, e, Rn, nd, Ki, Un, Ty⟩ := Bg.types_on Lo O x
    refine ⟨r, w, ⟨e, Rn, Ki, Un⟩, fun a x _ => ?_, Ty⟩
    have := devs_add (w := w) (a := a) 0 x fun m _ _ => nd m
    rw [Nat.zero_add] at this
    exact Nat.le_of_eq this
end

/-! ## Part 3. The two programs -/
/-- **What is typed comes back**: from every moment `t1` on every run on which the program does what its instructions say, `v` being what has gone over the wire until then:
    * on every endless run on which the devices do their part (`Fair`), and interrupt the program at most `D` times in a row, there is a moment, before `user` has been entered more than `13 D + 14` times, at which it waits for input, all that had been typed until `t1` has been fetched, and all that has been fetched has gone out;
    * if the text `x` is typed from `t1` on, there is a moment, before `user` has been entered more than `|x| + 1` times as often, at which it waits for input, and exactly what had been typed before, and `x`, has come in and gone out;
    * and for every text there is such a run on which it is typed -/
def EchoesTyped [End] (u : ULay) (y : PLay) (t0 : TFull) : Prop := ∀ {n k t}, Passes u Quiet t0 n k t → n < 2 ^ 64 → t.x.p.prog.isSome → ∃ q, Who u t.x.p q ∧ ∀ {n1 t1 v}, Obeys u q t n1 t1 → t1.x.p.port.wire = t0.x.p.port.wire ++ v →
  (∀ D, n + n1 + 13 * D + 16 < 2 ^ 64 → ∀ r w, Fair u y q (n + n1) t1 r w → Steady D w →
    ∃ j v', ent u (procs r) j ≤ 13 * D + 14 ∧ Awaits u y q (r j) ∧ (r j).x.p.port.wire = t0.x.p.port.wire ++ v' ∧ read v ++ pending t1 <+: read v' ∧ written v' = read v') ∧
  (∀ D x, n + n1 + (x.length + 1) * (13 * D + 14) + 3 < 2 ^ 64 → ∀ r w, Fair u y q (n + n1) t1 r w → Steady D w → Types x (procs r) →
    ∃ j v', ent u (procs r) j ≤ (x.length + 1) * (13 * D + 14) ∧ Awaits u y q (r j) ∧ (r j).x.p.port.wire = t0.x.p.port.wire ++ v' ∧ read v' = read v ++ pending t1 ++ x ∧ written v' = read v ++ pending t1 ++ x) ∧
  ∀ x : List (Fin 256), ∃ r w, Fair u y q (n + n1) t1 r w ∧ Steady 0 w ∧ Types (x.map Fin.val) (procs r)
/-- **What is typed is edited, and the lines go out**: from every moment `t1` on every run on which the program does what its instructions say, `v` being what has gone over the wire until then:
    * if it runs in `t1`: on every endless run on which the devices do their part (`Fair`), and interrupt the program at most `K` times between two calls of the kernel, there is a moment, before `user` has been entered more than `2 K + c (K + 1)` times, at which it waits for input, all that had been typed until `t1` has been fetched, and exactly what the specification says about what has been fetched has gone out.  `c`: how many characters are to go out for what has been typed until `t1`, without those that have, and five;
    * if the text `x` is typed from `t1` on, there is a moment at which it waits for input, exactly what had been typed before, and `x`, has come in, and exactly what the specification says about it has gone out.  The number of entries until then is known, too;
    * and for every text there is such a run on which it is typed -/
def EditsTyped [End] (u : ULay) (y : PLay) (t0 : TFull) : Prop := ∀ {n k t}, Passes u Quiet t0 n k t → n < 2 ^ 64 → t.x.p.prog.isSome → ∃ q, Who u t.x.p q ∧ ∀ {n1 t1 v}, Obeys u q t n1 t1 → t1.x.p.port.wire = t0.x.p.port.wire ++ v →
  (∀ K c, Here u q t1 → c = (cook (ints (read v ++ pending t1))).2.length - (written v).length + 5 → n + n1 + 3 * K + c * (K + 1) + 2 < 2 ^ 64 → ∀ r w, Fair u y q (n + n1) t1 r w → Slow K w →
    ∃ j v', ent u (procs r) j ≤ 2 * K + c * (K + 1) ∧ Awaits u y q (r j) ∧ (r j).x.p.port.wire = t0.x.p.port.wire ++ v' ∧ read v ++ pending t1 <+: read v' ∧ ints (written v') = (cook (ints (read v'))).2) ∧
  (∀ K x B, B = 3 * K + ((cook (ints (read v ++ pending t1 ++ x))).2.length + 5) * (K + 1) + 1 → n + n1 + (x.length + 1) * B + 3 < 2 ^ 64 → ∀ r w, Fair u y q (n + n1) t1 r w → Slow K w → Types x (procs r) →
    ∃ j v', ent u (procs r) j ≤ (x.length + 1) * B ∧ Awaits u y q (r j) ∧ (r j).x.p.port.wire = t0.x.p.port.wire ++ v' ∧ read v' = read v ++ pending t1 ++ x ∧ ints (written v') = (cook (ints (read v ++ pending t1 ++ x))).2) ∧
  ∀ x : List (Fin 256), ∃ r w, Fair u y q (n + n1) t1 r w ∧ Slow 0 w ∧ Types (x.map Fin.val) (procs r)
section
variable {img : Nat → Nat} {u : ULay} {y : PLay} {t0 : TFull}
theorem Hearing.echoes [End] (A : Hearing img u y t0) (h : Solo.Parrot.In img) : EchoesTyped u y t0 := fun {n k t} Q big pr => by
  obtain ⟨C, ip⟩ := Solo.Parrot.first_code h
  obtain ⟨q, w, g⟩ := A Q big pr
  have T := g (Solo.Parrot.safe C ip) (Solo.Parrot.modest C ip)
  have an : ∀ {t' : TFull} {v'}, Met img u y t0 q Asking t' → t'.x.p.port.wire = t0.x.p.port.wire ++ v' → Awaits u y q t' ∧ written v' = read v' := fun {t' v'} ⟨es, s, Sy, e, h⟩ e' => by
    obtain rfl := List.append_cancel_left (e.symm.trans e')
    exact ⟨h.imp (fun ⟨H, ev, a⟩ => ⟨H, ev ▸ a⟩) And.left, (Solo.Parrot.asked C ip Sy (h.imp (fun h => h.2.2) And.right)).symm⟩
  have b13 : ∀ D, (2 * 6 + 1) * (D + 1) + 1 = 13 * D + 14 := fun D => by omega
  refine ⟨q, w, fun {n1 t1 v} O ev => ⟨fun D lt r w F Sd => ?_, fun D x lt r w F Sd Ty => ?_, fun x => ?_⟩⟩
  · obtain ⟨j, v', le, m, ew, g⟩ := T.typed_ O ev (M := 6) (fun g => Solo.Parrot.soon C ip g) (by omega) F Sd
    exact ⟨j, v', by omega, (an m ew).1, ew, g, (an m ew).2⟩
  · obtain ⟨j, v', le, m, ew, g⟩ := T.text O ev (M := 6) (fun g => Solo.Parrot.soon C ip g) (by rw [b13]; exact lt) F Sd Ty
    rw [b13] at le
    exact ⟨j, v', le, (an m ew).1, ew, g, (an m ew).2.trans g⟩
  · obtain ⟨r, w, a, b, c⟩ := T.runs O x; exact ⟨r, w, a, b.steady, c⟩
theorem Hearing.edits [End] (A : Hearing img u y t0) (hT : TtyIn img) : EditsTyped u y t0 := fun {n k t} Q big pr => by
  obtain ⟨q, w, g⟩ := A Q big pr
  have T := g (Guest.Tty.text_safe hT) (Guest.Tty.text_modest hT)
  have an : ∀ {t' : TFull} {v'}, Met img u y t0 q Asking t' → t'.x.p.port.wire = t0.x.p.port.wire ++ v' → Awaits u y q t' ∧ ints (written v') = (cook (ints (read v'))).2 := fun {t' v'} ⟨es, s, Sy, e, h⟩ e' => by
    obtain rfl := List.append_cancel_left (e.symm.trans e')
    refine ⟨h.imp (fun ⟨H, ev, a⟩ => ⟨H, ev ▸ a⟩) And.left, ?_⟩
    rw [same_wire hT Sy, Solo.Hosted.read_wire]
    rcases h with ⟨_, _, a⟩ | ⟨_, d⟩
    · exact (Guest.Tty.text_edits hT Sy).2 a.1 a.2
    · exact Guest.Tty.text_dozes hT Sy d
  have Al : ∀ {es s}, Steps (first img) es s → (written es).length ≤ Guest.Tty.due (read es) ∧ (Asking s → (written es).length = Guest.Tty.due (read es)) ∧ written (es.filterMap onWire) = written es := fun {es s} Sy => by
    have il : ∀ l, (Guest.Tty.ints l).length = l.length := fun _ => List.length_map _
    obtain ⟨a, b⟩ := Guest.Tty.text_edits hT Sy
    exact ⟨by rw [← il]; exact a.length_le, fun h => by rw [← il, b h.1 h.2]; rfl, same_wire hT Sy⟩
  refine ⟨q, w, fun {n1 t1 v} O ev => ⟨fun K c H ec lt r w F Sl => ?_, fun K x B eB lt r w F Sl Ty => ?_, fun x => T.runs O x⟩⟩
  · subst ec
    obtain ⟨j, v', le, m, ew, g⟩ := T.slow (F := Guest.Tty.due) O H ev (Guest.Tty.text_due hT) Al Guest.Tty.due_mono lt F Sl
    exact ⟨j, v', le, (an m ew).1, ew, g, (an m ew).2⟩
  · subst eB
    obtain ⟨j, v', le, m, ew, g⟩ := T.slow_text (F := Guest.Tty.due) O ev (Guest.Tty.text_due hT) Al Guest.Tty.due_mono lt F Sl Ty
    exact ⟨j, v', le, (an m ew).1, ew, g, by rw [(an m ew).2, g]⟩
variable {s : Early.State}
/-- **A program on the kernel in the finished file gets what is typed**, from the first instruction that the loader starts, on a processor that remembers translations -/
theorem kernel_hears (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (H : AtEntry spots front book frontBytes bootBytes text img s) : ∃ s', Early.run 15 s = some s' ∧ s'.long ∧
    TLeads (fun t0 => @Hearing spots.stop img (spots.u spots_fine) (spots.y spots_fine) t0 ∧ t0.x.p.port.wire = s.x.p.port.wire) ⟨s'.x, since s 15⟩ := by
  obtain ⟨s', r, l, _, I, p, m⟩ := H.front_ front_fine book_fine front_is
  refine ⟨s', r, l, ?_⟩
  rw [← p]
  exact (begun hi I ⟨15, s', Nat.le_refl _, r, rfl⟩ (since_tab H.tab)).imp fun _ q => ⟨@Begun.hearing _ _ _ _ _ _ _ _ spots.stop q.1, q.2⟩
/-- ... and compiled with CompCert's optimizations -/
theorem Opt.kernel_hears (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (H : AtEntry Opt.spots Opt.front Opt.book Opt.frontBytes Opt.bootBytes Opt.text img s) : ∃ s', Early.run 15 s = some s' ∧ s'.long ∧
    TLeads (fun t0 => @Hearing Opt.spots.stop img (Opt.spots.u Opt.spots_fine) (Opt.spots.y Opt.spots_fine) t0 ∧ t0.x.p.port.wire = s.x.p.port.wire) ⟨s'.x, since s 15⟩ := by
  obtain ⟨s', r, l, _, I, p, m⟩ := H.front_ Opt.front_fine Opt.book_fine Opt.front_is
  refine ⟨s', r, l, ?_⟩
  rw [← p]
  exact (Opt.begun hi I ⟨15, s', Nat.le_refl _, r, rfl⟩ (since_tab H.tab)).imp fun _ q => ⟨@Begun.hearing _ _ _ _ _ _ _ _ Opt.spots.stop q.1, q.2⟩
/-- **Whatever is typed comes back**, with the 34 bytes of `Parrot.lean` in the image -/
theorem kernel_parrot_typed (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (P : Solo.Parrot.In img) (H : AtEntry spots front book frontBytes bootBytes text img s) : ∃ s', Early.run 15 s = some s' ∧ s'.long ∧
    TLeads (fun t0 => @EchoesTyped spots.stop (spots.u spots_fine) (spots.y spots_fine) t0 ∧ t0.x.p.port.wire = s.x.p.port.wire) ⟨s'.x, since s 15⟩ := by
  obtain ⟨s', r, l, h⟩ := kernel_hears hi H
  exact ⟨s', r, l, h.imp fun _ q => ⟨@Hearing.echoes _ _ _ _ spots.stop q.1 P, q.2⟩⟩
theorem Opt.kernel_parrot_typed (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (P : Solo.Parrot.In img) (H : AtEntry Opt.spots Opt.front Opt.book Opt.frontBytes Opt.bootBytes Opt.text img s) : ∃ s', Early.run 15 s = some s' ∧ s'.long ∧
    TLeads (fun t0 => @EchoesTyped Opt.spots.stop (Opt.spots.u Opt.spots_fine) (Opt.spots.y Opt.spots_fine) t0 ∧ t0.x.p.port.wire = s.x.p.port.wire) ⟨s'.x, since s 15⟩ := by
  obtain ⟨s', r, l, h⟩ := Opt.kernel_hears hi H
  exact ⟨s', r, l, h.imp fun _ q => ⟨@Hearing.echoes _ _ _ _ Opt.spots.stop q.1 P, q.2⟩⟩
/-- **Whatever is typed, the line editor in Rust answers it**, on the kernel in the finished file, from the first instruction that the loader starts, on every run on which the devices do their part: from the fingers to the wire -/
theorem kernel_tty_typed (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (P : TtyIn img) (H : AtEntry spots front book frontBytes bootBytes text img s) : ∃ s', Early.run 15 s = some s' ∧ s'.long ∧
    TLeads (fun t0 => @EditsTyped spots.stop (spots.u spots_fine) (spots.y spots_fine) t0 ∧ t0.x.p.port.wire = s.x.p.port.wire) ⟨s'.x, since s 15⟩ := by
  obtain ⟨s', r, l, h⟩ := kernel_hears hi H
  exact ⟨s', r, l, h.imp fun _ q => ⟨@Hearing.edits _ _ _ _ spots.stop q.1 P, q.2⟩⟩
theorem Opt.kernel_tty_typed (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (P : TtyIn img) (H : AtEntry Opt.spots Opt.front Opt.book Opt.frontBytes Opt.bootBytes Opt.text img s) : ∃ s', Early.run 15 s = some s' ∧ s'.long ∧
    TLeads (fun t0 => @EditsTyped Opt.spots.stop (Opt.spots.u Opt.spots_fine) (Opt.spots.y Opt.spots_fine) t0 ∧ t0.x.p.port.wire = s.x.p.port.wire) ⟨s'.x, since s 15⟩ := by
  obtain ⟨s', r, l, h⟩ := Opt.kernel_hears hi H
  exact ⟨s', r, l, h.imp fun _ q => ⟨@Hearing.edits _ _ _ _ Opt.spots.stop q.1 P, q.2⟩⟩
end
end KernelRuns
#print axioms KernelRuns.kernel_hears
#print axioms KernelRuns.Opt.kernel_hears
#print axioms KernelRuns.kernel_parrot_typed
#print axioms KernelRuns.Opt.kernel_parrot_typed
#print axioms KernelRuns.kernel_tty_typed
#print axioms KernelRuns.Opt.kernel_tty_typed
