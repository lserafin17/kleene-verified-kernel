-- SPDX-License-Identifier: LicenseRef-INRIA-CompCert
/-
  Two verified Rust programs in a pipe, from the fingers to the wire, on every run, on the kernel in the finished file.

  `kernel_flows` says that what the first program has read comes out of the second one.  "Read" means fetched by the kernel: a kernel that fetched nothing would meet it.  `kernel_hears` says for a program that is alone that what is typed is fetched.  Here both are one statement about two programs that work together (`kernel_pours`): **whatever has been typed until some moment has come out, edited and in capitals, after a known number of entries of `user`**; and a text that is typed comes out whole.
  The first program sleeps when there is nothing to read, and the second one goes on.  So this needs the interrupt of the port, which wakes it, and the kernel's note that it came: a lost wake-up would stop everything.
  `Opt...`: the same with CompCert's optimizations.

    Part 1  when the kernel halts, in the words of `Many.lean`
    Part 2  the statement (`PoursOn`), and its proof; and for any programs that are known (`HeardRuns`)
    Part 3  the kernel in the finished file (`kernel_pours`, `kernel_all_heard`)

  This file depends on code under INRIA's non-commercial license (see ../README.md).
-/
import KernelFlow
import KernelHeard
import Ringing
open Evaluate MIR.Cl MIR.Cl.KernelMain MIR.Calls.Paging MIR.Calls.Paging.Process
open CompCert4Lean CompCert4Lean.Common
open Machine PlainCalls
open StartUp (Full)
open TlbBytes (TFull TLeads now)
open Trap.Entry.UserCode (ULay)
open Trap.Entry.Port (onWire PLay)
open Solo (first look tables)
open Solo.Hosted (gots puts Ask)
open Solo.Parrot (read written base)
open MIR.Tty (cook key)
open OneCpu (W typed entries)
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option autoImplicit false
set_option linter.deprecated false
set_option linter.unusedVariables false
namespace KernelRuns
open Guest.Tty (ints)
open Guest.Pipe (PipeIn shout)

/-! ## Part 1. When the kernel halts -/
section
variable {cf : Config.CompilerConfig} {N : Nat} {img : Nat → Nat} {p : X86.Asm.program} {X : X86.PMem} {u : ULay} {y : PLay} {t0 t : TFull} {n n1 j : Nat} {r : Nat → TFull} {k : Nat → What}
/-- the last moment until `j` at which a program runs -/
theorem last_run (h : (r 0).x.p.prog.isSome) : ∀ j, ∃ i, i ≤ j ∧ (r i).x.p.prog.isSome ∧ ∀ m, i < m → m ≤ j → (r m).x.p.prog = none
  | 0 => ⟨0, Nat.le_refl _, h, fun m a b => by omega⟩
  | j + 1 => by
    cases e : (r (j + 1)).x.p.prog with
    | some f => exact ⟨j + 1, Nat.le_refl _, by rw [e]; rfl, fun m a b => by omega⟩
    | none =>
      obtain ⟨i, a, b, c⟩ := last_run h j
      exact ⟨i, by omega, b, fun m a' b' => (Nat.lt_or_ge m (j + 1)).elim (fun l => c m a' (by omega)) fun g => by rw [show m = j + 1 by omega]; exact e⟩
variable [End]
/-- **When the kernel halts, all sleep**: at the last moment before, at which a program ran, that program has asked to sleep, without a note, and nobody else was awake; and nothing has gone over the wire since -/
theorem Begun.halts_when (Bg : Begun cf N img p X u y t0) (R : RunsT u t0 n t) (h : t.x.p.prog.isSome) (S : Many.Safe (netAt u t.x.p)) (O : Obey u t n1 (r 0)) (h0 : (r 0).x.p.prog.isSome) (E : Everybody u (n + n1) r k) (big : n + n1 + ent u (procs r) j < 2 ^ 64) (H : Halted y (r j).x.p) :
    ∃ i q, i ≤ j ∧ Here u q (r i) ∧ (momentAt u (r i).x.p).Dozing q ∧ (r j).x.p.port.wire = (r i).x.p.port.wire := by
  obtain ⟨i, ij, pr, no⟩ := last_run h0 j
  have lt : i < j := Nat.lt_of_le_of_ne ij fun e => by subst e; have := H.1; rw [this] at pr; cases pr
  have em := ent_mono (u := u) (b := procs r) ij
  have b0 : n + n1 + ent u (procs r) i < 2 ^ 64 := by omega
  obtain ⟨R1, Kn⟩ := Bg.known_all R h S (E.obey O i b0) (by omega) pr
  have e1 : ent u (procs r) (i + 1) = ent u (procs r) i := by show _ + entries u (r i).x.p = _; rw [entries_none pr]; rfl
  obtain ⟨d, k', ed, P⟩ := E.quiet (i + 1) (j - i - 1) (by rw [show i + 1 + (j - i - 1) = j by omega]; omega) fun m a b => no m (by omega) (by omega)
  rw [show i + 1 + (j - i - 1) = j by omega, e1] at ed
  rw [show i + 1 + (j - i - 1) = j by omega] at P
  obtain ⟨q', wq, one, nq⟩ := Bg.runner R1 (by omega) pr
  have M := E i b0
  generalize k i = ki at M
  cases M with
  | kernel _ pn => rw [pn] at pr; cases pr
  | @prog q _ wx nx M =>
    obtain rfl := one q wx
    cases M with
    | other => exact absurd rfl nx
    | @device v _ I => exact absurd (Bg.halts_all R1 I wx P (by omega) H).1 (Trap.Entry.irq_ne v)
    | op _ _ _ _ _ W' _ => have := W'.prog; rw [no (i + 1) (by omega) (by omega)] at this; cases this
    | wild _ _ L no' nc => obtain rfl := (Bg.fit R1 (by omega) pr).2.1 _ L; exact (not_wild Kn no' nc).elim
    | @call y1 T d' _ _ L cs g ow ey I =>
      obtain rfl := (Bg.fit R1 (by omega) pr).2.1 _ L
      obtain ⟨_, g10, nt, ot, wi⟩ := Bg.halts_all (runsT_prog R1 pr g) I (by rw [ey]; exact wx) P (by omega) H
      have kw : ∀ i', kword u y1.x.p i' = kword u (r i).x.p i' := fun i' => by rw [ey]
      refine ⟨i, q, ij, ⟨pr, wx⟩, ⟨_, nq, cs, by rw [ey] at g10; exact g10, fun c => nt (by unfold Noted; rw [kw]; exact c), fun x ne hx c => ot x ne ?_ (by unfold Up; rw [kw]; exact c)⟩, by rw [wi, ey]; exact ow.wire⟩
      have pr' := there_of (show netAt u (r i).x.p x ≠ none from hx)
      have : Present u y1.x.p x := by unfold Present at pr' ⊢; rw [kw]; exact pr'
      rw [netAt_some this]; nofun

/-! ## Part 2. From the fingers to the wire -/
omit [End] in
/-- **How many entries of `user` are enough**: `o` characters are still to be written for what has been typed; devices interrupt a program at most `K` times between two of its calls; and the port tells of a character before `user` has been entered more than `A` times -/
def enough (A K o : Nat) : Nat := A + 2 + (8 * o + 17) * (16 * (K + 1))
/-- **What is typed comes out of the pipe**, from the state `t0` on: `t` is the first moment at which a program runs, on any path, and `r` an endless run from any later moment on at which one runs, on which all programs do what their instructions say (`Everybody`), and the devices do their part: as in `FlowsOn` (`Devices`); nobody types over a character that hasn't been fetched (`Unhurried`); and the port tells of each character by an interrupt (`Announces`).
    *(any moment)* Let `v` be what has gone over the wire until the moment `i`, and `l` all that has been typed by then, fetched or still in the port.  Then there is a later moment, before `user` has been entered `enough` times more, at which **all that the specification says about `l` has been written**, and nothing but what it says about all that has been read; a program runs then, or all sleep and the kernel halts.
    *(a text)* If exactly the text `x` is typed on this run, each character as soon as there is room for it, then there is a moment, before a known number of entries, at which exactly what the specification says about all that has been typed has been written.
    (The numbers have to be below 2^64.)
    *(there are such runs)* For every text there is such a run on which it is typed, with `A` = 1, and with at most one interrupt for each character -/
def PoursOn [End] (img : Nat → Nat) (u : ULay) (y : PLay) (t0 : TFull) : Prop := ∀ {n k t}, Passes u Quiet t0 n k t → n < 2 ^ 64 → t.x.p.prog.isSome → ∀ {n1 t1}, Obey u t n1 t1 → n + n1 + 1 < 2 ^ 64 → t1.x.p.prog.isSome →
  (∀ A K r w, r 0 = t1 → Everybody u (n + n1) r w → Devices u y K (n + n1) r w → Unhurried (procs r) → Announces u A (n + n1) r w →
    (∀ i v l, (r i).x.p.port.wire = t0.x.p.port.wire ++ v → l = read v ++ pending (r i) → n + n1 + ent u (procs r) i + enough A K ((shout (ints l)).length - (written v).length) < 2 ^ 64 →
      ∃ j v', i ≤ j ∧ ent u (procs r) j ≤ ent u (procs r) i + enough A K ((shout (ints l)).length - (written v).length) ∧ ((r j).x.p.prog.isSome ∨ Halted y (r j).x.p) ∧ (r j).x.p.port.wire = t0.x.p.port.wire ++ v' ∧
        l <+: read v' ∧ shout (ints l) <+: ints (written v') ∧ ints (written v') <+: shout (ints (read v'))) ∧
    ∀ x v l, Types x (procs r) → t1.x.p.port.wire = t0.x.p.port.wire ++ v → l = read v ++ pending t1 ++ x → n + n1 + (x.length + 2) * enough A K (shout (ints l)).length + 3 < 2 ^ 64 →
      ∃ j v', ent u (procs r) j ≤ (x.length + 2) * enough A K (shout (ints l)).length ∧ ((r j).x.p.prog.isSome ∨ Halted y (r j).x.p) ∧ (r j).x.p.port.wire = t0.x.p.port.wire ++ v' ∧ read v' = l ∧ ints (written v') = shout (ints l)) ∧
  ∀ x : List (Fin 256), ∃ r w, r 0 = t1 ∧ Everybody u (n + n1) r w ∧ Devices u y (x.length + 1) (n + n1) r w ∧ Unhurried (procs r) ∧ Announces u 1 (n + n1) r w ∧ Types (x.map Fin.val) (procs r)
omit [End] in
theorem enough_mono {A K a b : Nat} (h : a ≤ b) : enough A K a ≤ enough A K b := Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
omit [End] in
/-- **The first moment at which as much had been typed as at the moment `i`** -/
theorem came_in {f : Nat → List Nat} : ∀ i, (∀ {a}, a ≤ i → f a <+: f i) → ∃ i0, i0 ≤ i ∧ f i0 = f i ∧ (i0 = 0 ∨ ∃ i', i0 = i' + 1 ∧ (f i').length < (f i0).length)
  | 0, _ => ⟨0, Nat.le_refl _, rfl, .inl rfl⟩
  | i + 1, mo => by
    by_cases e : f i = f (i + 1)
    · obtain ⟨i0, a, b, c⟩ := came_in (f := f) i fun {a} h => by rw [e]; exact mo (by omega)
      exact ⟨i0, by omega, b.trans e, c⟩
    · refine ⟨i + 1, Nat.le_refl _, rfl, .inr ⟨i, rfl, ?_⟩⟩
      have p := mo (Nat.le_succ i)
      exact Nat.lt_of_le_of_ne p.length_le fun h => e (p.eq_of_length h)
omit [End] in
/-- **The runs of the kernel, with what is typed**, for the image `img`, from the state `t0` on: as `FairRuns` in KernelFlow.lean, for every image whose programs are safe on the machine of `Many.lean`; and if nobody types over a character, such a run has also what `Bell.lean` asks of the serial port (`Listens`), where the port interrupts a program whenever the run says so (`PortRings`) -/
def HeardRuns [End] (img : Nat → Nat) (u : ULay) (y : PLay) (t0 : TFull) : Prop := ∀ {n k t}, Passes u Quiet t0 n k t → n < 2 ^ 64 → t.x.p.prog.isSome → ∃ q, netAt u t.x.p = Many.alone q (first img) ∧ (Many.Safe (Many.alone q (first img)) →
  ∀ {n1 K} {r : Nat → TFull} {w : Nat → What}, Obey u t n1 (r 0) → Everybody u (n + n1) r w → Devices u y K (n + n1) r w → Unhurried (procs r) →
    Many.Fair K (2 ^ 64 - 1 - (n + n1)) (fun i => momentAt u (r i).x.p) (fun i q => Here u q (r i)) (fun q i => deed (mine u r w q i)) (ent u (procs r)) ∧
    Many.Listens (2 ^ 64 - 1 - (n + n1)) (fun i => momentAt u (r i).x.p) (fun i q => Here u q (r i)) (fun q i => deed (mine u r w q i)) (ent u (procs r)) (fun i => typed (r i).x.p.port) (PortRings u r w))
theorem Begun.heard_runs (Bg : Begun cf N img p X u y t0) : HeardRuns img u y t0 := fun {n k t} Q big h => by
  obtain ⟨q, E⟩ := Bg.everyone Q big h
  have R : RunsT u t0 n t := by have := Q.runs .nil; rwa [Nat.zero_add] at this
  exact ⟨q, E.start, fun S {n1 K r w} O Ev D Un => ⟨Bg.fair R h (by rw [E.start]; exact S) O Ev D, Bg.listens R h (by rw [E.start]; exact S) O Ev Un⟩⟩
/-- the pipe -/
theorem Begun.pours_on (Bg : Begun cf N img p X u y t0) (h : PipeIn img) : PoursOn img u y t0 := fun {n k t} Q big pr => by
  obtain ⟨q, st, sh⟩ := Together.shouts (img := img) (u := u) (fun Q big h => Bg.everyone Q big h) h Q big pr
  have R : RunsT u t0 n t := by have := Q.runs .nil; rwa [Nat.zero_add] at this
  have S := Guest.Pipe.pipe_safe h (q := q)
  obtain ⟨o1, o2, hi⟩ := h
  obtain ⟨_, _, _, M1⟩ := Guest.Pipe.lines_meant o1
  obtain ⟨_, _, _, M2⟩ := Guest.Pipe.filt_meant o2
  have X := M1.pipe M2
  have St := Many.Piped.first_starts X.a.len X.b.len hi
  have Ro := Guest.Pipe.first_room img
  have Y1 := M1.says Guest.Pipe.cook_mono
  have Y2 := M2.says Guest.Pipe.map_mono
  -- the beginning
  obtain ⟨q', w, _, _, _, e0⟩ := Bg.first_view Q big pr
  obtain rfl : q' = q := Classical.byContradiction fun c => by
    have := netAt_some (show Present u t.x.p q' from ⟨w.1, w.2.1⟩)
    rw [st] at this; unfold Many.alone at this; rw [if_neg c] at this; cases this
  have up : Up u t.x.p q' := by
    obtain ⟨f, ef⟩ := Option.isSome_iff_exists.1 pr
    obtain ⟨⟨m1, l, o, s0, c, _, _, _, Hs, _, M, _, _⟩, _, _⟩ := Bg.later means_quiet R .nil (by omega) ef ef
    obtain ⟨_, m, F, _⟩ := OneCpu.user_known Hs M.user
    exact (M.up F w.1).1.2 (Trap.runs_awake F.reached (((M.shown F ef).runs _).1 w))
  have i0 := Many.Piped.Pipe.tells X (a := momentAt u t.x.p) St st up (Bg.first_count Q big pr w)
  have S' : Many.Safe (netAt u t.x.p) := by rw [st]; exact S
  have rw0 : read (momentAt u t.x.p).wire = read t0.x.p.port.wire := by show read t.x.p.port.wire = _; rw [e0]
  have ww0 : written (momentAt u t.x.p).wire = written t0.x.p.port.wire := by show written t.x.p.port.wire = _; rw [e0]
  have go : ∀ es M, Many.Steps (Many.alone q' (first img)) es M → M q' ≠ none ∧ ∀ y T, M y = some T → Many.Toward T := fun es M g => Many.Piped.Pipe.toward X St g
  have al : ∀ es M, Many.Steps (netAt u t.x.p) es M → M ≠ nobody := fun es M g e => (go es M (by rw [← st]; exact g)).1 (by rw [e]; rfl)
  have to : ∀ es M, Many.Steps (netAt u t.x.p) es M → ∀ q T, M q = some T → Many.Toward T := fun es M g => (go es M (by rw [← st]; exact g)).2
  intro n1 t1 O big1 pr1
  refine ⟨fun A K r w e1 Ev D Un An => ?_, fun x => Bg.lives_told R pr S' al to O x⟩
  subst e1
  have F := Bg.fair R pr S' O Ev D
  have Li := Bg.listens R pr S' O Ev Un
  -- what is true whenever a program runs
  have inv : ∀ {i}, (∃ x, Here u x (r i)) → ent u (procs r) i < 2 ^ 64 - 1 - (n + n1) → Many.Piped.Tells _ _ _ _ _ _ _ q' _ _ (momentAt u (r i).x.p) ∧ Many.Piped.Lit _ q' (momentAt u (r i).x.p) := fun {i} ⟨_, hx⟩ big =>
    Bg.holds R pr S' (I := fun a => Many.Piped.Tells _ _ _ _ _ _ _ q' _ _ a ∧ Many.Piped.Lit _ q' a) ⟨i0, fun _ _ _ _ _ => .inl up⟩ (fun h c => ⟨Many.Piped.Tells.step X St Ro h.1 c, Many.Piped.Tells.lit X h.1 c h.2⟩) (Ev.obey O i (by omega)) (by omega) .nil (by omega) hx.1
  rw [rw0, ww0] at inv
  -- the specification of the pipe is the composition
  have spec : ∀ l, ints (Guest.Pipe.onBytes (List.map MIR.Echo.conv) (Guest.Pipe.onBytes (fun l => (cook l).2) l)) = shout (ints l) := fun l => by
    rw [Guest.Pipe.ints_onBytes Guest.Pipe.conv_bytes, Guest.Pipe.ints_onBytes fun l => (Guest.Tty.cook_bytes l).2, Guest.Pipe.shout_is]
  have len2 : ∀ l, (Guest.Pipe.onBytes (List.map MIR.Echo.conv) l).length = l.length := fun l => by unfold Guest.Pipe.onBytes; rw [List.length_map, List.length_map, Guest.Pipe.ints_len]
  have len1 : ∀ l, (Guest.Pipe.onBytes (fun l => (cook l).2) l).length = (shout (ints l)).length := fun l => by rw [← spec l, Guest.Pipe.ints_len, len2]
  have wire_ : ∀ {i}, n + n1 + ent u (procs r) i + 1 < 2 ^ 64 → ∃ v, (r i).x.p.port.wire = t0.x.p.port.wire ++ v ∧ ints (written v) <+: shout (ints (read v)) := fun {i} b => by
    obtain ⟨v, a, b, _⟩ := sh (Ev.obey O i (by omega)) (by omega); exact ⟨v, a, b⟩
  have ty_ : ∀ {i v}, (r i).x.p.port.wire = t0.x.p.port.wire ++ v → typed (r i).x.p.port = read t0.x.p.port.wire ++ (read v ++ pending (r i)) := fun {i v} e => by
    unfold typed pending; rw [e, Solo.Parrot.read_app, List.append_assoc]
  -- from a state in which all is out
  have done : ∀ {i j : Nat} {l : List Nat}, i ≤ j → n + n1 + ent u (procs r) j + 1 < 2 ^ 64 → read t0.x.p.port.wire ++ l <+: read (r j).x.p.port.wire → Many.Piped.Out (Guest.Pipe.onBytes (fun l => (cook l).2)) (Guest.Pipe.onBytes (List.map MIR.Echo.conv)) l (written t0.x.p.port.wire) (momentAt u (r j).x.p) →
      ∃ v', (r j).x.p.port.wire = t0.x.p.port.wire ++ v' ∧ l <+: read v' ∧ shout (ints l) <+: ints (written v') ∧ ints (written v') <+: shout (ints (read v')) := fun {i j l} _ b rd ⟨w', ew, pre⟩ => by
    obtain ⟨v', ev', pr'⟩ := wire_ (i := j) b
    refine ⟨v', ev', ?_, ?_, pr'⟩
    · rw [ev', Solo.Parrot.read_app] at rd; exact (List.prefix_append_right_inj _).1 rd
    · have ew : written (r j).x.p.port.wire = _ := ew
      rw [ev', Solo.Parrot.written_app] at ew
      obtain rfl := List.append_cancel_left ew
      rw [← spec]; exact Guest.Pipe.ints_mono pre
  -- any moment
  have one : ∀ i v l, (r i).x.p.port.wire = t0.x.p.port.wire ++ v → l = read v ++ pending (r i) → n + n1 + ent u (procs r) i + enough A K ((shout (ints l)).length - (written v).length) < 2 ^ 64 →
      ∃ j v', i ≤ j ∧ ent u (procs r) j ≤ ent u (procs r) i + enough A K ((shout (ints l)).length - (written v).length) ∧ ((r j).x.p.prog.isSome ∨ Halted y (r j).x.p) ∧ (r j).x.p.port.wire = t0.x.p.port.wire ++ v' ∧
        l <+: read v' ∧ shout (ints l) <+: ints (written v') ∧ ints (written v') <+: shout (ints (read v')) := fun i v l ev el b => by
    have tl : typed (r i).x.p.port = read t0.x.p.port.wire ++ l := by rw [el]; exact ty_ ev
    unfold enough at b ⊢
    obtain ⟨o, eo⟩ : ∃ o, (shout (ints l)).length - (written v).length = o := ⟨_, rfl⟩
    obtain ⟨T1, hT⟩ : ∃ x, (4 * o + 6 + 5) * (16 * (K + 1)) = x := ⟨_, rfl⟩
    obtain ⟨T2, hU⟩ : ∃ x, (4 * o + 6) * (16 * (K + 1)) = x := ⟨_, rfl⟩
    have m8 : (8 * o + 17) * (16 * (K + 1)) = T1 + T2 := by rw [← hT, ← hU, ← Nat.add_mul, show 4 * o + 6 + 5 + (4 * o + 6) = 8 * o + 17 by omega]
    rw [eo, m8] at b ⊢
    have pT : 0 < T1 := by rw [← hT]; exact Nat.mul_pos (by omega) (by omega)
    have pU : 0 < T2 := by rw [← hU]; exact Nat.mul_pos (by omega) (by omega)
    clear m8
    -- if the kernel halts, all is out
    have rest : ∀ {j}, i ≤ j → ent u (procs r) j ≤ ent u (procs r) i + (A + 2) → Halted y (r j).x.p → ∃ v', (r j).x.p.port.wire = t0.x.p.port.wire ++ v' ∧ l <+: read v' ∧ shout (ints l) <+: ints (written v') ∧ ints (written v') <+: shout (ints (read v')) := fun {j} ij ej H => by
      obtain ⟨a, qa, aj, ha, dz, wi⟩ := Bg.halts_when R pr S' O pr1 Ev (by omega) H
      have ea := ent_mono (u := u) (b := procs r) aj
      obtain ⟨i', e1, w', e2, pre⟩ := (inv ⟨_, ha⟩ (by omega)).1.rests X Y1 Y2 dz
      have m1 := Bg.typed_all R O Ev Un ij (by omega)
      have e1 : read (r a).x.p.port.wire = _ := e1
      rw [show typed (procs r i).port = _ from tl, show typed (procs r j).port = _ from OneCpu.typed_none H.2.1, wi, e1] at m1
      have li := (List.prefix_append_right_inj _).1 m1
      refine done ij (by omega) (by rw [wi, e1]; exact m1) ⟨w', ?_, (Y2.mono (Y1.mono li)).trans pre⟩
      show written (r j).x.p.port.wire = _
      rw [wi]; exact e2
    -- the kernel gets to a program from everywhere, or it halts
    have spans : Spans u 16 (n + n1) r := Ev.spans Bg fun {i} big => by have := (Ev.obey O i big).runs Bg R (by omega); rwa [← Nat.add_assoc] at this
    have reach : ∀ {a}, n + n1 + ent u (procs r) a + 1 < 2 ^ 64 → ∃ j, a ≤ j ∧ ent u (procs r) j ≤ ent u (procs r) a + 1 ∧ ((∃ x, Here u x (r j)) ∨ Halted y (r j).x.p) := fun {a} b => by
      have R0 := (Ev.obey O a (by omega)).runs Bg R (by omega)
      rw [← Nat.add_assoc] at R0
      obtain ⟨j, d, k', l, hj, ej, ld, P, no⟩ := Bg.reach_ (q := 16) spans D.kindly (i := a) R0 b
      refine ⟨j, l, by omega, ?_⟩
      rcases hj with h' | h' | h'
      · obtain ⟨x, wx, _⟩ := Bg.runner (P.runs R0) (by omega) h'; exact .inl ⟨x, h', wx⟩
      · exfalso
        obtain ⟨es, a, _⟩ := (Bg.where_ R pr S' (Ev.obey O j (by omega)) (by omega)).ends Bg (by omega) h'
        exact al _ _ a rfl
      · exact .inr h'
    -- how many calls are missing
    have cnt : ∀ {a : Nat}, i ≤ a → n + n1 + ent u (procs r) a < 2 ^ 64 → ∀ {i' o' p' : List Nat}, read t0.x.p.port.wire ++ i' <+: read t0.x.p.port.wire ++ l → written (momentAt u (r a).x.p).wire <+: written t0.x.p.port.wire ++ o' → o' <+: Guest.Pipe.onBytes (List.map MIR.Echo.conv) p' →
        3 * ((Guest.Pipe.onBytes (fun l => (cook l).2) i').length - p'.length) + 6 + ((Guest.Pipe.onBytes (List.map MIR.Echo.conv) (Guest.Pipe.onBytes (fun l => (cook l).2) i')).length - o'.length) ≤ 4 * o + 6 := fun {a} ia ba {i' o' p'} h1 h2 h3 => by
      have l1 := (Y1.mono ((List.prefix_append_right_inj _).1 h1)).length_le
      have l3 := h3.length_le
      obtain ⟨z, ez⟩ := Bg.grows_all R O Ev ia ba
      have h2 : written (r a).x.p.port.wire <+: _ := h2
      rw [ez, ev, Solo.Parrot.written_app, Solo.Parrot.written_app, List.append_assoc] at h2
      have l2 := ((List.prefix_append _ _).trans ((List.prefix_append_right_inj _).1 h2)).length_le
      rw [len2] at l3 ⊢
      rw [len1 l] at l1
      omega
    -- once it has been fetched, it comes out
    have out : ∀ {j a}, i ≤ a → a ≤ j → (∃ x, Here u x (r j)) → ent u (procs r) j ≤ ent u (procs r) i + (A + 1) + T1 → read t0.x.p.port.wire ++ l <+: read (r j).x.p.port.wire → ∃ j v', i ≤ j ∧ ent u (procs r) j ≤ ent u (procs r) i + (A + 2 + (T1 + T2)) ∧ ((r j).x.p.prog.isSome ∨ Halted y (r j).x.p) ∧ (r j).x.p.port.wire = t0.x.p.port.wire ++ v' ∧
        l <+: read v' ∧ shout (ints l) <+: ints (written v') ∧ ints (written v') <+: shout (ints (read v')) := fun {j a} ia aj rj ej wj => by
      have ea := ent_mono (u := u) (b := procs r) aj
      obtain ⟨j2, l2, ⟨_, h2⟩, t2, ou⟩ := X.pours St Ro Y1 Y2 F Li inv (a := a) (j := j) (c := 4 * o + 6) (B := ent u (procs r) i + (A + 1) + T1) aj rj wj (cnt ia (by omega) List.prefix_rfl) ej (by rw [hU]; omega)
      rw [hU] at t2
      obtain ⟨v', c1, c2, c3, c4⟩ := done (i := i) (by omega) (by omega) (wj.trans (Li.reads l2 (by omega))) ou
      exact ⟨j2, v', by omega, by omega, .inl h2.1, c1, c2, c3, c4⟩
    obtain ⟨a, ia, ea, ra | ha⟩ := reach (a := i) (by omega)
    rotate_left
    · obtain ⟨v', c⟩ := rest ia (by omega) ha
      exact ⟨a, v', ia, by omega, .inr ha, c⟩
    have ta : read t0.x.p.port.wire ++ l <+: typed (r a).x.p.port := by rw [← tl]; exact Bg.typed_all R O Ev Un ia (by omega)
    -- it has been fetched at the moment `b`
    have got : ∀ {b}, a ≤ b → ent u (procs r) b ≤ ent u (procs r) i + A → read t0.x.p.port.wire ++ l <+: read (r b).x.p.port.wire → ∃ j v', i ≤ j ∧ ent u (procs r) j ≤ ent u (procs r) i + (A + 2 + (T1 + T2)) ∧ ((r j).x.p.prog.isSome ∨ Halted y (r j).x.p) ∧ (r j).x.p.port.wire = t0.x.p.port.wire ++ v' ∧
        l <+: read v' ∧ shout (ints l) <+: ints (written v') ∧ ints (written v') <+: shout (ints (read v')) := fun {b} ab eb wb => by
      obtain ⟨j, bj, ej, rj | hj⟩ := reach (a := b) (by omega)
      · exact out ia (by omega) rj (by omega) (wb.trans (Li.reads bj (by omega)))
      · obtain ⟨v', c⟩ := rest (j := j) (by omega) (by omega) hj
        exact ⟨j, v', by omega, by omega, .inr hj, c⟩
    by_cases fa : read t0.x.p.port.wire ++ l <+: read (r a).x.p.port.wire
    · exact out ia (Nat.le_refl _) ra (by omega) fa
    have less : ∀ {b}, read t0.x.p.port.wire ++ l <+: typed (r b).x.p.port → ¬ read t0.x.p.port.wire ++ l <+: read (r b).x.p.port.wire → (read (r b).x.p.port.wire).length < (read t0.x.p.port.wire ++ l).length := fun {b} h n =>
      Nat.lt_of_not_le fun le => n (List.prefix_of_prefix_length_le h OneCpu.read_typed le)
    -- when its last character came in
    obtain ⟨i2, l2, e2, co⟩ := came_in (f := fun i => typed (r i).x.p.port) i fun {a} h => Bg.typed_all R O Ev Un h (by omega)
    have e2 : typed (r i2).x.p.port = typed (r i).x.p.port := e2
    have E2 := ent_mono (u := u) (b := procs r) l2
    have hg : (r i2).x.p.port.got.isSome = true := by
      cases e : (r i2).x.p.port.got with
      | some c => rfl
      | none => exact absurd (by rw [← tl, ← e2, OneCpu.typed_none e]; exact Li.reads (i := i2) (j := a) (by omega) (by omega)) fa
    obtain ⟨j0, l0, ej0, g⟩ := An i2 (by omega) hg co
    have tj : read t0.x.p.port.wire ++ l <+: typed (r j0).x.p.port := by rw [← tl, ← e2]; exact Bg.typed_all R O Ev Un l0 (by omega)
    by_cases fj : read t0.x.p.port.wire ++ l <+: read (r j0).x.p.port.wire
    · have : a ≤ j0 := Nat.le_of_not_lt fun h => fa (fj.trans (Li.reads (Nat.le_of_lt h) (by omega)))
      exact got this (by omega) fj
    have g := g.resolve_right fun h => fj (by rw [← tl, ← e2]; exact h)
    obtain ⟨j, aj, rj, tj', wj⟩ := X.fetches St Ro Y1 Y2 (fun {a b} _ h => by rw [len2, len2] at h; exact h) F Li inv ra ta g (less tj fj) tj (c := 4 * o + 6) (B := ent u (procs r) i + (A + 1)) (cnt ia (by omega)) (by omega) (by omega) (by rw [hT]; omega)
    rw [hT] at tj'
    exact out ia aj rj (by omega) wj
  refine ⟨one, fun x v l Ty ev el b => ?_⟩
  -- a text
  have T0 : typed (procs r 0).port ++ x = read t0.x.p.port.wire ++ l := by rw [show typed (procs r 0).port = _ from ty_ ev, el, List.append_assoc]
  have bd : ∀ {i v'}, (r i).x.p.port.wire = t0.x.p.port.wire ++ v' → enough A K ((shout (ints (read v' ++ pending (r i)))).length - (written v').length) ≤ enough A K (shout (ints l)).length := fun {i v'} e => enough_mono (by
    have := Ty.1 i
    rw [T0, show typed (procs r i).port = _ from ty_ e] at this
    have := (Y1.mono ((List.prefix_append_right_inj _).1 this)).length_le
    rw [len1, len1] at this; omega)
  obtain ⟨B, eB⟩ : ∃ B, enough A K (shout (ints l)).length = B := ⟨_, rfl⟩
  rw [eB] at b ⊢
  rw [eB] at bd
  rw [Nat.add_mul, Nat.two_mul, ← Nat.add_assoc] at b ⊢
  have sx : (x.length + 1) * B = x.length * B + B := Nat.succ_mul _ _
  obtain ⟨j, _, ej, hj, ej2⟩ := Ty.whole (n := n + n1) (u := u) (B := B) (Q := fun j => (r j).x.p.prog.isSome ∨ Halted y (r j).x.p) (fun j h => Bg.not_entering h) (fun a b => by
    obtain ⟨va, ea, _⟩ := wire_ (i := a) (by omega)
    have := bd ea
    obtain ⟨j, v', c1, c2, c3, c4, c5, _⟩ := one a va _ ea rfl (by omega)
    exact ⟨j, c1, by omega, c3, by rw [ty_ ea, c4, Solo.Parrot.read_app]; exact (List.prefix_append_right_inj _).2 c5⟩) x.length (a := 0) (by rw [List.length_append]; exact Nat.le_refl _) (by show n + n1 + 0 + _ + 3 < _; omega)
  have ej : ent u (procs r) j ≤ 0 + _ := ej
  rw [T0] at ej2
  obtain ⟨vj, evj, _⟩ := wire_ (i := j) (by omega)
  have ty := Ty.1 j
  have pj : pending (r j) = [] := by
    rw [T0, ← ej2] at ty
    have : (read (r j).x.p.port.wire).length + (pending (r j)).length ≤ (read (r j).x.p.port.wire).length := by rw [← List.length_append]; exact ty.length_le
    exact List.eq_nil_of_length_eq_zero (by omega)
  have rv : read vj = l := by rw [evj, Solo.Parrot.read_app] at ej2; exact List.append_cancel_left ej2
  have := bd evj
  obtain ⟨j', v', c1, c2, c3, c4, c5, c6, c7⟩ := one j vj l evj (by rw [pj, List.append_nil]; exact rv.symm) (by rw [pj, List.append_nil, rv] at this; omega)
  rw [pj, List.append_nil, rv] at this
  have rl : read v' = l := by
    have t2 := OneCpu.read_typed.trans (Ty.1 j')
    rw [T0, show (procs r j').port.wire = _ from c4, Solo.Parrot.read_app] at t2
    have t2 := (List.prefix_append_right_inj _).1 t2
    exact t2.eq_of_length_le c5.length_le
  rw [rl] at c7
  exact ⟨j', v', by omega, c3, c4, rl, c7.eq_of_length_le c6.length_le⟩
end

/-! ## Part 3. The kernel in the finished file -/
section
variable {img : Nat → Nat} {s : Early.State}
/-- **The runs of the kernel in the finished file are fair, and the kernel listens**, for every image, from the first instruction that the loader starts, on a processor that remembers translations -/
theorem kernel_all_heard (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (H : AtEntry spots front book frontBytes bootBytes text img s) : ∃ s', Early.run 15 s = some s' ∧ s'.long ∧
    TLeads (fun t0 => @HeardRuns spots.stop img (spots.u spots_fine) (spots.y spots_fine) t0) ⟨s'.x, since s 15⟩ := by
  obtain ⟨s', r, l, _, I, p, m⟩ := H.front_ front_fine book_fine front_is
  exact ⟨s', r, l, (begun hi I ⟨15, s', Nat.le_refl _, r, rfl⟩ (since_tab H.tab)).imp fun _ q => @Begun.heard_runs _ _ _ _ _ _ _ _ spots.stop q.1⟩
/-- ... with a kernel that was compiled with CompCert's optimizations -/
theorem Opt.kernel_all_heard (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (H : AtEntry Opt.spots Opt.front Opt.book Opt.frontBytes Opt.bootBytes Opt.text img s) : ∃ s', Early.run 15 s = some s' ∧ s'.long ∧
    TLeads (fun t0 => @HeardRuns Opt.spots.stop img (Opt.spots.u Opt.spots_fine) (Opt.spots.y Opt.spots_fine) t0) ⟨s'.x, since s 15⟩ := by
  obtain ⟨s', r, l, _, I, p, m⟩ := H.front_ Opt.front_fine Opt.book_fine Opt.front_is
  exact ⟨s', r, l, (Opt.begun hi I ⟨15, s', Nat.le_refl _, r, rfl⟩ (since_tab H.tab)).imp fun _ q => @Begun.heard_runs _ _ _ _ _ _ _ _ Opt.spots.stop q.1⟩
/-- **Two programs in Rust, each verified with the logic and compiled by the verified compiler, connected by a pipe: what is typed comes out of it**, edited and in capitals, on every run, on the kernel in the finished file, from the first instruction that the loader starts, on a processor that remembers translations -/
theorem kernel_pours (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (P : PipeIn img) (H : AtEntry spots front book frontBytes bootBytes text img s) : ∃ s', Early.run 15 s = some s' ∧ s'.long ∧
    TLeads (fun t0 => @PoursOn spots.stop img (spots.u spots_fine) (spots.y spots_fine) t0) ⟨s'.x, since s 15⟩ := by
  obtain ⟨s', r, l, _, I, p, m⟩ := H.front_ front_fine book_fine front_is
  exact ⟨s', r, l, (begun hi I ⟨15, s', Nat.le_refl _, r, rfl⟩ (since_tab H.tab)).imp fun _ q => @Begun.pours_on _ _ _ _ _ _ _ _ spots.stop q.1 P⟩
/-- ... with a kernel that was compiled with CompCert's optimizations -/
theorem Opt.kernel_pours (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (P : PipeIn img) (H : AtEntry Opt.spots Opt.front Opt.book Opt.frontBytes Opt.bootBytes Opt.text img s) : ∃ s', Early.run 15 s = some s' ∧ s'.long ∧
    TLeads (fun t0 => @PoursOn Opt.spots.stop img (Opt.spots.u Opt.spots_fine) (Opt.spots.y Opt.spots_fine) t0) ⟨s'.x, since s 15⟩ := by
  obtain ⟨s', r, l, _, I, p, m⟩ := H.front_ Opt.front_fine Opt.book_fine Opt.front_is
  exact ⟨s', r, l, (Opt.begun hi I ⟨15, s', Nat.le_refl _, r, rfl⟩ (since_tab H.tab)).imp fun _ q => @Begun.pours_on _ _ _ _ _ _ _ _ Opt.spots.stop q.1 P⟩
end
end KernelRuns
#print axioms KernelRuns.kernel_all_heard
#print axioms KernelRuns.Opt.kernel_all_heard
#print axioms KernelRuns.kernel_pours
#print axioms KernelRuns.Opt.kernel_pours
