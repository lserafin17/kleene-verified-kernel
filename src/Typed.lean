-- SPDX-License-Identifier: Apache-2.0
/-
  What is typed is fetched: the part about the serial port and the code of `getc`.

  Until here the theorems about programs speak about characters that the kernel has fetched.  Nothing says that it fetches what is typed: with a `getc` that always answers "there is nothing" they would all be true, and nobody would ever get an answer.
  `get_sure` in `Port.lean` excludes that for the instructions of `getc` alone.  `asm/Heard.lean` carries it to programs on the kernel in the finished file.  What it needs, and what doesn't depend on compiled code, is here.

    Part 1  a character that has come in is in the port until one is fetched, on every path (`Got.go`)
    Part 2  one step of `getc` on bytes, if a character was there when it was called: then the answer is a character (`Doing.sure`)
    Part 3  what has been typed (`typed`): what has been fetched, and what is in the port; a typist who types a given text, each character as soon as there is room for it (`fill`)
    Part 4  whatever the port does on its own before a step of the kernel, there is such a step (`act_port`, `StartUp.step_port`)

  Trusted, for the theorems in `asm/KernelHeard.lean`: `typed`.
-/
import Soon
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option autoImplicit false
set_option linter.deprecated false

namespace OneCpu
open MIR X86 MIR.Calls MIR.Calls.Paging MIR.Calls.Paging.Process
open MIR.Calls.Paging.Process.Trap (Io)
open MIR.Calls.Paging.Process.Trap.Entry (Cpu)
open MIR.Calls.Paging.Process.Trap.Entry.UserCode (ULay)
open MIR.Calls.Paging.Process.Trap.Entry.Port (PLay Call pcode Roomy Uart Own Sure sure_step Says says_some)

/-! ## Part 1. A character that has come in -/
/-- **What a step of the kernel does to the port**: nothing; or it fetches the character that is there; or it writes one -/
def Turns (d d' : Uart) : Prop := d' = d ∨ (∃ c, d.got = some c ∧ d' = { d with got := none, wire := d.wire ++ [.inp c] }) ∨ ∃ c, d' = { d with free := false, wire := d.wire ++ [.out c] }
section
variable {u : ULay} {code : XCode} {s s' : Proc} {d d' : Uart} {w0 : List Io}
/-- ... and it writes one only with the instruction `out` -/
theorem act_turns (g : Act u code s (some s')) : s'.port = s.port ∨ (∃ c, s.port.got = some c ∧ s'.port = { s.port with got := none, wire := s.port.wire ++ [.inp c] }) ∨
    (∃ n, code s.ip = some (.outb, n) ∧ s'.ip = n) ∧ ∃ c, s'.port = { s.port with free := false, wire := s.port.wire ++ [.out c] } := by
  generalize eo : some s' = o at g
  cases g with
  | @plain i k any q co _ =>
    left
    cases i with
    | op i => obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 eo.symm; rfl
    | cld => cases eo; rfl
    | lidt a => cases eo; rfl
    | cr3 r =>
      have e : some s' = (if _ then _ else _) := eo
      split at e <;> cases e; rfl
    | iretq =>
      have e : some s' = (if _ then _ else _) := eo
      split at e <;> cases e; rfl
    | _ => cases eo
  | fetch _ _ _ h => cases eo; exact .inr (.inl ⟨_, h, rfl⟩)
  | send _ c _ _ => cases eo; exact .inr (.inr ⟨⟨_, c, rfl⟩, _, rfl⟩)
  | wait f cs ss q co =>
    have e : some s' = (if _ then _ else _) := eo
    split at e <;> cases e
    exact .inl rfl
  | _ => cases eo <;> exact .inl rfl
/-- **A character is in the port, or one has been fetched** since `w0` had gone over the wire -/
def Got (w0 : List Io) (d : Uart) : Prop := ∃ s, d.wire = w0 ++ s ∧ (d.got.isSome = true ∨ ∃ c, c < 256 ∧ Io.inp c ∈ s)
theorem Got.start (h : d.got.isSome = true) : Got d.wire d := ⟨[], (List.append_nil _).symm, .inl h⟩
theorem Got.own (h : Got w0 d) (o : Own d d') : Got w0 d' := by
  obtain ⟨s, e, h⟩ := h; exact ⟨s, o.wire.trans e, h.imp o.got id⟩
theorem Got.turns (h : Got w0 d) (t : Turns d d') : Got w0 d' := by
  obtain ⟨s, e, h⟩ := h
  rcases t with rfl | ⟨c, _, rfl⟩ | ⟨c, rfl⟩
  · exact ⟨s, e, h⟩
  · exact ⟨s ++ [.inp c], by show d.wire ++ _ = _; rw [e, List.append_assoc], .inr ⟨c, c.isLt, List.mem_append_right _ (List.mem_singleton.2 rfl)⟩⟩
  · exact ⟨s ++ [.out c], by show d.wire ++ _ = _; rw [e, List.append_assoc], h.imp id fun ⟨x, l, m⟩ => ⟨x, l, List.mem_append_left _ m⟩⟩
theorem act_turned (g : Act u code s (some s')) : Turns s.port s'.port := by
  rcases act_turns g with h | h | ⟨_, h⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr h)
/-- **It stays there until one is fetched**, whoever makes the step -/
theorem Got.go (h : Got w0 s.port) (g : Go u code s (some s')) : Got w0 s'.port := by
  obtain ⟨o, a⟩ := g; exact (h.own o).turns (act_turned a)
end

/-! ## Part 2. `getc`, if a character was there -/
section
variable {y : PLay} {u : ULay} {p : Nat} {s0 s : Cpu} {w : List Io} {b : Proc} {mem0 : Machine.Word → BitVec 8} {code : XCode}
/-- **One instruction of `getc` on bytes, if a character was in the port when it was called**: that is still known behind it, or it has returned, with a character -/
theorem Doing.sure (P : PlacedIo u y code) (T : KTab s0.X) (cr : s0.cr3 = Trap.Entry.kcr3) (on_ : Roomy u (s0.g 7)) (I : Doing y u p s0 w .get mem0 b s) {pc} (m : s.mode = .kern pc) (H : Sure s b.port pc) {b'} (g : Go u code b (some b')) :
    (∃ s' pc', Doing y u p s0 w .get mem0 b' s' ∧ s'.mode = .kern pc' ∧ Sure s' b'.port pc') ∨ ∃ s', Did u p s0 w .get mem0 b' s' ∧ s'.g 0 < 256 := by
  have V : Trap.Entry.Sees p s.X s.h s.cr3 := by rw [I.busy.X, I.busy.h, I.busy.cr3, cr]; exact Trap.Entry.own_sees T _
  obtain ⟨d, o, h⟩ := I.go P T cr on_ g
  obtain ⟨k1, k2⟩ := sure_step (y := y) V on_ (I.busy.own o) m (H.own o)
  rcases h with ⟨s', g, D⟩ | ⟨s', g, D⟩
  · obtain ⟨pc', a, b⟩ := k1 _ _ g; exact .inl ⟨s', pc', D, a, b⟩
  · exact .inr ⟨s', D, k2 _ _ g⟩
end

/-! ## Part 3. What has been typed -/
open Solo.Parrot (read written read_app)
/-- **What has been typed**, if no character has come in over another one: all that has been fetched, and the character in the port, if there is one -/
def typed (d : Uart) : List Nat := read d.wire ++ (d.got.map Fin.val).toList
/-- the port, when the text `x` is still to be typed: the last character has gone out; and if there is room for a character, the next one comes in -/
def fill (x : List (Fin 256)) (d : Uart) : Uart := { d with free := true, got := if d.got.isSome then d.got else x.head? }
/-- ... and what is to be typed after that -/
def left (x : List (Fin 256)) (d : Uart) : List (Fin 256) := if d.got.isSome then x else x.tail
section
variable {x : List (Fin 256)} {d d' : Uart} {c : Fin 256}
theorem fill_own : Own d (fill x d) := ⟨rfl, fun _ => rfl, fun h => by show (if _ then _ else _ : Option (Fin 256)).isSome = true; rw [if_pos h]; exact h⟩
theorem fill_got (h : d.got = some c) : (fill x d).got = some c := by show (if _ then _ else _) = _; rw [if_pos (by rw [h]; rfl)]; exact h
theorem typed_fill : typed (fill x d) ++ (left x d).map Fin.val = typed d ++ x.map Fin.val := by
  unfold typed fill left
  cases e : d.got with
  | some c => simp
  | none => cases x <;> simp
theorem read_inp (w : List Io) (c : Fin 256) : read (w ++ [.inp c]) = read w ++ [c.val] := by rw [read_app]; exact congrArg _ (List.filterMap_cons_some (if_pos c.isLt))
theorem read_out (w : List Io) (c : Nat) : read (w ++ [.out c]) = read w := by rw [read_app]; exact List.append_nil _
/-- the kernel doesn't change it -/
theorem Turns.typed (h : Turns d d') : typed d' = typed d := by
  rcases h with rfl | ⟨c, e, rfl⟩ | ⟨c, rfl⟩
  · rfl
  · unfold OneCpu.typed; dsimp only; rw [read_inp, e]; exact List.append_nil _
  · unfold OneCpu.typed; dsimp only; rw [read_out]
theorem typed_none (h : d.got = none) : typed d = read d.wire := by unfold typed; rw [h]; exact List.append_nil _
theorem typed_some (h : d.got = some c) : typed d = read d.wire ++ [c.val] := by unfold typed; rw [h]; rfl
theorem read_typed : read d.wire <+: typed d := List.prefix_append _ _
theorem Turns.wire (h : Turns d d') : ∃ s, d'.wire = d.wire ++ s := by
  rcases h with rfl | ⟨c, _, rfl⟩ | ⟨c, rfl⟩
  · exact ⟨[], (List.append_nil _).symm⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
/-- **What has been typed stays typed**, if no character comes in over another one: `h` says that the character in the port is still there after the step, or has been fetched in it -/
theorem typed_step {d0 : Uart} (o : Own d0 d) (t : Turns d d') (h : ∀ c, d0.got = some c → d'.got = some c ∨ d'.wire = d0.wire ++ [.inp c]) : typed d0 <+: typed d' := by
  cases e : d0.got with
  | none =>
    obtain ⟨s, es⟩ := t.wire
    rw [typed_none e]
    refine List.IsPrefix.trans ?_ read_typed
    rw [es, o.wire, read_app]; exact List.prefix_append _ _
  | some c =>
    rw [typed_some e]
    rcases h c e with g | g
    · rw [typed_some g]
      rcases t with rfl | ⟨c', _, rfl⟩ | ⟨c', rfl⟩
      · rw [o.wire]; exact List.prefix_rfl
      · cases g
      · dsimp only; rw [o.wire, read_out]; exact List.prefix_rfl
    · refine List.IsPrefix.trans ?_ read_typed
      rw [g, read_inp]; exact List.prefix_rfl
end

/-! ## Part 4. The port does what one wants before a step -/
/-- **Whatever the port does on its own, the kernel has a next step**, if it has one after something else that the port could do, and none fails -/
theorem act_port {u : ULay} {code : XCode} {s b : Proc} {d : Uart} (p : s.prog = none) (g : Act u code { s with port := d } (some b)) (nf : ¬ Act u code s none) : ∃ b', Act u code s (some b') := by
  obtain ⟨st, df, cr3, ip, prog, port, idtr⟩ := s
  cases p
  generalize eo : some b = o at g
  cases g with
  | @plain i n any q co io =>
    have g := Act.plain (u := u) (code := code) (s := ⟨st, df, cr3, ip, none, port, idtr⟩) any rfl co io
    cases e : (⟨st, df, cr3, ip, none, port, idtr⟩ : Proc).exec any n i with
    | some b' => rw [e] at g; exact ⟨_, g⟩
    | none => rw [e] at g; exact absurd g nf
  | status _ co a _ => obtain ⟨v, h⟩ := says_some port; exact ⟨_, .status rfl co a h⟩
  | fetch _ co a _ =>
    cases e : port.got with
    | some c => exact ⟨_, .fetch rfl co a e⟩
    | none => exact absurd (.early rfl co a e) nf
  | send _ co a _ =>
    cases e : port.free with
    | true => exact ⟨_, .send rfl co a e⟩
    | false => exact absurd (.busy rfl co a e) nf
  | arm _ co a => exact ⟨_, .arm rfl co a⟩
  | @wait n f cs ss q co =>
    have g := Act.wait (u := u) (code := code) (s := ⟨st, df, cr3, ip, none, port, idtr⟩) f cs ss rfl co
    cases e : (⟨st, df, cr3, ip, none, port, idtr⟩ : Proc).halt u n f cs ss with
    | some b' => rw [e] at g; exact ⟨_, g⟩
    | none => rw [e] at g; exact absurd g nf
  | comp h => cases h
  | write h => cases h
  | event h => cases h
  | _ => cases eo
end OneCpu

/-- a program that asks for a character reads an answer in this step -/
theorem Solo.ask_step {s s' : Solo.View} {es : List MIR.Calls.Paging.Process.Trap.Io} (h : Solo.Step s es s') (a : Solo.Asking s) : ∃ x : Machine.Word, es = [.inp x.toNat] := by
  obtain ⟨c, e⟩ := a
  have no : ∀ {k : Machine.Word} {P : Prop}, s.st.g 0 = k → k ≠ 8 → P := fun h n => absurd (h.symm.trans e) n
  cases h with
  | op n => rw [Solo.View.calls_next c] at n; cases n
  | out _ h => exact no h (by decide)
  | inp x => exact ⟨x, rfl⟩
  | sleep _ h => exact no h (by decide)
  | page _ h => exact no h (by decide)
  | full _ h => exact no h (by decide)

namespace StartUp
open OneCpu (Proc XCode Act W)
open MIR.Calls.Paging.Process.Trap.Entry.UserCode (ULay)
open Decode (fetch)
variable {u : ULay} {x : Full} {code : XCode} {b : Proc}
/-- **... and the whole machine has it, too**, while the port does nothing more on its own.  `step_exact` says which step it is, but not where the processor halts -/
theorem step_port (S : Set u x) (p : x.p.prog = none) (eq : code x.p.ip = fetch x.p x.p.ip) (nf : ¬ Act u code x.p none) (a : Act u code x.p (some b)) : ∃ b', Step x (some (x.with b')) ∧ Act u code x.p (some b') := by
  obtain ⟨r, f⟩ : ∃ r, fetch x.p x.p.ip = some r := by
    cases c : code x.p.ip with
    | some r => exact ⟨r, eq.symm.trans c⟩
    | none => exact absurd (.lost p c) nf
  by_cases w : ∃ n, code x.p.ip = some (.wait, n)
  · obtain ⟨n, c⟩ := w
    have g := Act.wait (u := u) 0 0 0 p c
    have i : x.p.idtr = u.idleT := Classical.byContradiction fun h => by
      rw [show Proc.halt u x.p n 0 0 0 = none from if_neg fun q => h q.1] at g
      exact nf g
    have T : Step x _ := .mk (d := x.p.port) (MIR.Calls.Paging.Process.Trap.Entry.Port.Own.refl _) (.wait (x := x) 0 0 0 p (eq.symm.trans c) S.timer)
    rw [nest_is S i S.timer] at T
    cases e : Proc.halt u x.p n 0 0 0 with
    | none => rw [e] at g; exact absurd g nf
    | some b' => rw [e] at g T; exact ⟨b', T, g⟩
  · exact ⟨b, step_exact S p (next_none f) eq (fun n c => w ⟨n, c⟩) a, a⟩
end StartUp
#print axioms OneCpu.Got.go
#print axioms OneCpu.Doing.sure
#print axioms OneCpu.typed_fill
#print axioms OneCpu.typed_step
#print axioms StartUp.step_port
