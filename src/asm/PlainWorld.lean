-- SPDX-License-Identifier: LicenseRef-INRIA-CompCert
/-
  A compiled program that calls external functions, on a processor with numbers, for ever.

  `PlainCalls.lean` follows compiled code between two calls of external functions, or to the end of a program that has none.  Here is the rest: a machine whose state is only a state of the processor.
  It runs the printed instructions one by one (`Step` of `Machine.lean`), and where the address of an external function is, something else happens in one step, which `Out` describes, on numbers too: what this function may do to registers and memory, and what it shows.
  `on_cpu`: if every external function does on numbers what its semantics says (`Meets`), then whatever this machine shows is something that the compiled program shows in CompCert's semantics; it never gets stuck; and it always gets to the next call, or to the end.

    Part 1  the machine                         Part 3  between two calls
    Part 2  what is asked of external functions Part 4  `on_cpu`

  This file depends on code under INRIA's non-commercial license (see ../README.md).
-/
import PlainCalls
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace PlainWorld
open CompCert4Lean CompCert4Lean.Lib CompCert4Lean.Lib.Integers CompCert4Lean.Common CompCert4Lean.Common.Values CompCert4Lean.Common.Memory CompCert4Lean.Common.Memtype
open CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Common.Behaviors (program_behaves behavior_prefix behavior_app)
open CompCert4Lean.X86.Asm (instruction regset)
open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open Machine Lower PlainCalls
open AnyReturn (Fr VSt VStep noflags Any.semantics)

/-! ## Part 1. The machine -/
/-- what an external function does: from a state in which it has just been called, it shows `t` and returns with the second state -/
abbrev Outside := AST.external_function → St → Events.trace → St → Prop
section
variable (rd wr : Word → Bool) (code : Code) (gate : Word → Option AST.external_function) (Out : Outside)
/-- **A step of the machine**: an instruction; or, at the address of an external function, all that this function does, and then the return to the address that `call` has pushed -/
inductive CStep : St × Word → Events.trace → St × Word → Prop
  | instr {x y} : Step rd wr code x y → CStep x Events.E0 y
  | world {s a ef t s'} : gate a = some ef → Out ef s t s' → CStep (s, a) t (s', rd8 s.mem (s.g rsp))
/-- a run, and what it has shown -/
inductive CRun (x : St × Word) : Events.trace → St × Word → Prop
  | nil : CRun x Events.E0 x
  | snoc {t y t1 z} : CRun x t y → CStep rd wr code gate Out y t1 z → CRun x (Events.Eapp t t1) z
variable [End] in
/-- **Every way leads to the end or to a call of an external function, which has an answer**: the machine isn't stuck, and it can't run for ever without a call -/
def Speaks (z : St × Word) : Prop := Leads rd wr code (fun z => z.2 = stop ∨ ∃ ef, gate z.2 = some ef ∧ ∃ t s', Out ef z.1 t s') z
end
/-- where external functions are; no instruction of the program is there, nor at the address where it ends -/
structure Gates [End] (ge : AGe) (C : Values.block → ptrofs → Word) (code : Code) (gate : Word → Option AST.external_function) : Prop where
  at_ : ∀ b ef, Genv.find_funct_ptr ge b = some (.External ef) → gate (C b Ptrofs.zero) = some ef
  no_code : ∀ a ef, gate a = some ef → code a = none
  stop : code End.stop = none ∧ gate End.stop = none

/-! ## Part 2. What is asked of external functions -/
/-- **They do on numbers what their semantics says**: if one is called in a state in which its semantics allows something, then there is something that it does; and whatever it does is a step of the semantics, after which the processor has again what compiled code has.
    `Good` is what else is known of the states in which it is called; and the blocks that the program has at its start, in the memory `m0`, are where `adr0` says -/
def Meets [End] (cfg : Config.CompilerConfig) (xi : ExternalCalls.ExternalCalls) (ext : AST.external_function → _root_.Int) (sh : Z → val → val) (N : Nat) (ge : AGe) (rd wr : Word → Bool) (C : Values.block → ptrofs → Word) (top : Nat) (m0 : mem) (adr0 : Values.block → Word) (Out : Outside) (Good : VSt → Prop) : Prop :=
  ∀ (adr : Values.block → Word), (∀ b, Mem.valid_block m0 b → adr b = adr0 b) → ∀ (x : VSt) (s : St) b ef t0 y0, x.rs .PC = .Vptr b Ptrofs.zero → Genv.find_funct_ptr ge b = some (.External ef) → VStep cfg xi ext sh N ge x t0 y0 → Good x → Num rd wr C top N adr x s →
    (∃ t s', Out ef s t s') ∧ ∀ t s', Out ef s t s' → ∃ y, VStep cfg xi ext sh N ge x t y ∧ y.m.nextblock = x.m.nextblock ∧ Num rd wr C top N adr y s'

section
variable {p : X86.Asm.program} {sb : Values.block} {cfg : Config.CompilerConfig} {xi : ExternalCalls.ExternalCalls} {ext : AST.external_function → _root_.Int} {sh : Z → val → val} {N : Nat}
variable {rd wr : Word → Bool} {top : Nat} {sym ent : AST.ident → Word} {C : Values.block → ptrofs → Word} {code : Code} {gate : Word → Option AST.external_function} {Out : Outside} {Good : VSt → Prop}

/-! ## Part 3. Between two calls -/
/-- the machine of `AnyReturn.lean` is about to call an external function, and can -/
def Calls (cfg : Config.CompilerConfig) (xi : ExternalCalls.ExternalCalls) (ext : AST.external_function → _root_.Int) (sh : Z → val → val) (N : Nat) (ge : AGe) (x : VSt) : Prop :=
  ∃ b ef t y, x.rs .PC = .Vptr b Ptrofs.zero ∧ Genv.find_funct_ptr ge b = some (.External ef) ∧ VStep cfg xi ext sh N ge x t y
def Ended (x : VSt) (r : int) : Prop := x.t = false ∧ x.L = [] ∧ X86.Asm.final_state (.State x.rs x.m) r
/-- inside the program nothing is shown -/
theorem silent (h : covered p = true) {x t y} (g : VStep cfg xi ext sh N (Ge p) x t y) (I : Inside (Ge p) x) : t = Events.E0 := by
  cases g with
  | go n md nl st sp =>
    obtain ⟨n1, n2, n3⟩ := n
    cases st with
    | exec_step_internal => rfl
    | exec_step_builtin b' ofs f' ef args res _ _ vargs _ vres _ _ h1 h2 h3 => cases n1.symm.trans h1; cases n2.symm.trans h2; cases n3.symm.trans h3; exact absurd (ok_fits h n2 n3) nofun
    | exec_step_external b' ef args res _ _ _ _ _ h1 h2 => cases n1.symm.trans h1; cases n2.symm.trans h2
  | push => rfl
  | pop => rfl
  | ext h1 h2 => exact absurd h2 (I _ _ h1)
/-- a run gets to a call, or it is one that shows nothing -/
theorem first_call (h : covered p = true) {x t y} (g : Smallstep.star (VStep cfg xi ext sh N) (Ge p) x t y) : (t = Events.E0 ∧ VRun cfg xi ext sh N (Ge p) x y) ∨ ∃ z, VRun cfg xi ext sh N (Ge p) x z ∧ Calls cfg xi ext sh N (Ge p) z := by
  induction g with
  | star_refl => exact .inl ⟨rfl, .nil⟩
  | star_step x t1 y t2 z t a _ e ih =>
    by_cases I : Inside (Ge p) x
    · obtain rfl := silent h a I
      rcases ih with ⟨rfl, r⟩ | ⟨z, r, c⟩
      · exact .inl ⟨e, .cons a I r⟩
      · exact .inr ⟨z, .cons a I r, c⟩
    · unfold Inside at I
      simp only [Classical.not_forall, Classical.not_not] at I
      obtain ⟨b, ef, h1, h2⟩ := I
      exact .inr ⟨x, .nil, b, ef, t1, y, h1, h2, a⟩
/-- the state in which the machine of `AnyReturn.lean` begins -/
def first (p : X86.Asm.program) (m0 : mem) : VSt := ⟨true, [], X86.Asm.initial_regset p, m0⟩
/-- every behaviour of the program ends, or goes on for ever and always shows something again -/
def Lively (cfg : Config.CompilerConfig) (xi : ExternalCalls.ExternalCalls) (ext : AST.external_function → _root_.Int) (sh : Z → val → val) (N : Nat) (p : X86.Asm.program) : Prop :=
  ∀ beh, program_behaves (Any.semantics cfg xi ext sh N p) beh → (∃ t r, beh = .Terminates t r) ∨ ∃ T, beh = .Reacts T
/-- what has been shown so far is the beginning of a behaviour -/
theorem part_of {m0} (hm : Genv.init_mem p = some m0) {t x} (g : Smallstep.star (VStep cfg xi ext sh N) (Ge p) (first p m0) t x) {beh} (s : Behaviors.state_behaves (Any.semantics cfg xi ext sh N p) x beh) : program_behaves (Any.semantics cfg xi ext sh N p) (behavior_app t beh) :=
  .program_runs (first p m0) _ ⟨m0, hm, rfl⟩ (Behaviors.state_behaves_app (Any.semantics cfg xi ext sh N p) (first p m0) t x beh g s)
/-- **From every state that is reached, the program gets to a call or to its end** -/
theorem settles (h : covered p = true) (lv : Lively cfg xi ext sh N p) {m0} (hm : Genv.init_mem p = some m0) {t x} (g : Smallstep.star (VStep cfg xi ext sh N) (Ge p) (first p m0) t x) : ∃ y, VRun cfg xi ext sh N (Ge p) x y ∧ (Calls cfg xi ext sh N (Ge p) y ∨ ∃ r, Ended y r) := by
  obtain ⟨beh, s⟩ := Behaviors.state_behaves_exists (Any.semantics cfg xi ext sh N p) x
  have q := lv _ (part_of hm g s)
  cases s with
  | state_terminates t' y r a f =>
    rcases first_call h a with ⟨_, r'⟩ | ⟨z, r', c⟩
    · exact ⟨y, r', .inr ⟨r, f⟩⟩
    · exact ⟨z, r', .inl c⟩
  | state_reacts T f =>
    refine Smallstep.forever_reactive_casesOn (motive := fun x _ => ∃ y, VRun cfg xi ext sh N (Ge p) x y ∧ (Calls cfg xi ext sh N (Ge p) y ∨ ∃ r, Ended y r)) (fun x y t' T a ne f => ?_) f
    rcases first_call h a with ⟨e, _⟩ | ⟨z, r', c⟩
    · exact absurd e ne
    · exact ⟨z, r', .inl c⟩
  | state_diverges => rcases q with ⟨_, _, e⟩ | ⟨_, e⟩ <;> cases e
  | state_goes_wrong => rcases q with ⟨_, _, e⟩ | ⟨_, e⟩ <;> cases e
theorem star_of {x y} (g : VRun cfg xi ext sh N (Ge p) x y) : Smallstep.star (VStep cfg xi ext sh N) (Ge p) x Events.E0 y := by
  induction g with
  | nil => exact .star_refl _
  | cons a _ _ ih => exact .star_step _ _ _ _ _ _ a ih rfl
theorem star_then {x t y t' z} (g : Smallstep.star (VStep cfg xi ext sh N) (Ge p) x t y) (g' : Smallstep.star (VStep cfg xi ext sh N) (Ge p) y t' z) : Smallstep.star (VStep cfg xi ext sh N) (Ge p) x (Events.Eapp t t') z :=
  Smallstep.star_trans _ _ _ _ _ _ _ g _ _ _ g' rfl
/-- addresses may be changed where there is no block yet -/
theorem placed_more (h : covered p = true) {adr2 adr : Values.block → Word} {x y} (g : Placed_ cfg xi ext sh N (Ge p) adr2 top x y) : (∀ b, Mem.valid_block y.m b → adr b = adr2 b) → Placed_ cfg xi ext sh N (Ge p) adr top x y ∧ ∀ b, Mem.valid_block x.m b → Mem.valid_block y.m b := by
  induction g with
  | nil => exact fun _ => ⟨.nil, fun _ => id⟩
  | @cons x y z a I F _ ih =>
    intro e
    obtain ⟨P, v⟩ := ih e
    have key : (∀ b, Mem.valid_block x.m b → Mem.valid_block y.m b) ∧ (y.L.length = x.L.length + 1 → Mem.valid_block y.m x.m.nextblock) := by
      rcases step_blocks h a I with ⟨n, ne⟩ | ⟨sz, _, _, n, _, _⟩
      · exact ⟨fun b k => by unfold Mem.valid_block at k ⊢; rw [n]; exact k, fun l => absurd l ne⟩
      · have r : Mem.alloc x.m .Z0 sz = ((Mem.alloc x.m .Z0 sz).1, x.m.nextblock) := rfl
        refine ⟨fun b k => ?_, fun _ => ?_⟩
        · have := Mem.valid_block_alloc _ _ _ _ _ r b k; unfold Mem.valid_block at this ⊢; rw [n]; exact this
        · have := Mem.valid_new_block _ _ _ _ _ r; unfold Mem.valid_block at this ⊢; rw [n]; exact this
    exact ⟨.cons a I (fun l => by rw [e _ (v _ (key.2 l))]; exact F l) P, fun b k => v b (key.1 b k)⟩
theorem run_who (h : covered p = true) (hs : Genv.find_symbol (Ge p) p.prog_main = some sb) {x y} (g : VRun cfg xi ext sh N (Ge p) x y) : Who sb x → (∀ e ∈ fr x.L, 0 < intOfZ e.2) → Who sb y ∧ ∀ e ∈ fr y.L, 0 < intOfZ e.2 := by
  induction g with
  | nil => exact fun a b => ⟨a, b⟩
  | cons a I _ ih => exact fun w q => ih (who_step h hs a I w) (step_pos h a q)
/-- the processor goes along with a run whose frames are placed -/
theorem placed_num [End] (h : covered p = true) (hs : Genv.find_symbol (Ge p) p.prog_main = some sb) {adr : Values.block → Word} (B : Loaded rd wr p sb top N sym ent C code adr) {x y} (g : Placed_ cfg xi ext (shows C) N (Ge p) adr top x y) :
    Who sb x → ∀ {st}, Is rd wr C top N adr x st → Leads rd wr code (Is rd wr C top N adr y) st := by
  induction g with
  | nil => exact fun _ _ i => .here i
  | cons a I F _ ih => exact fun w _ i => (step_num h hs B a I w F i).imp fun _ i' => ih (who_step h hs a I w) i'

/-! ## Part 4. The machine and the program -/
/-- **What is true at any time**: the machine is on its way to a state `x` of the program in which it calls an external function or ends, and which it reaches showing just what the machine has shown.  `adr1` says where the blocks are that there are in `x`; it doesn't matter what else it says -/
structure On [End] (cfg : Config.CompilerConfig) (xi : ExternalCalls.ExternalCalls) (ext : AST.external_function → _root_.Int) (rd wr : Word → Bool) (p : X86.Asm.program) (sb : Values.block) (top N : Nat) (C : Values.block → ptrofs → Word) (code : Code) (m0 : mem) (adr0 : Values.block → Word)
    (z : St × Word) (t : Events.trace) (x : VSt) (adr1 : Values.block → Word) : Prop where
  run : Smallstep.star (VStep cfg xi ext (shows C) N) (Ge p) (first p m0) t x
  rest : Calls cfg xi ext (shows C) N (Ge p) x ∨ ∃ r, Ended x r
  old : ∀ b, Mem.valid_block m0 b → Mem.valid_block x.m b
  same : ∀ b, Mem.valid_block m0 b → adr1 b = adr0 b
  who : Who sb x
  pos : ∀ e ∈ fr x.L, 0 < intOfZ e.2
  leads : ∀ adr : Values.block → Word, (∀ b, Mem.valid_block x.m b → adr b = adr1 b) → Leads rd wr code (Is rd wr C top N adr x) z
section
variable [End] (h : covered p = true) (hs : Genv.find_symbol (Ge p) p.prog_main = some sb) (lv : Lively cfg xi ext (shows C) N p) {m0 : mem} (hm : Genv.init_mem p = some m0) {adr0 : Values.block → Word}
  (B : ∀ adr, (∀ b, Mem.valid_block m0 b → adr b = adr0 b) → Loaded rd wr p sb top N sym ent C code adr)
include h hs lv hm B
/-- from a state that the processor has, it gets to the next call or to the end -/
theorem goes_on {z t y} {adr1 : Values.block → Word} (g : Smallstep.star (VStep cfg xi ext (shows C) N) (Ge p) (first p m0) t y) (old : ∀ b, Mem.valid_block m0 b → Mem.valid_block y.m b) (same : ∀ b, Mem.valid_block m0 b → adr1 b = adr0 b) (w : Who sb y) (q : ∀ e ∈ fr y.L, 0 < intOfZ e.2)
    (i : ∀ adr : Values.block → Word, (∀ b, Mem.valid_block y.m b → adr b = adr1 b) → Is rd wr C top N adr y z) : ∃ x adr2, On cfg xi ext rd wr p sb top N C code m0 adr0 z t x adr2 := by
  obtain ⟨x, r, c⟩ := settles h lv hm g
  obtain ⟨adr2, e2, P⟩ := place_frames h (B adr1 same).zone r q adr1
  have vx := (placed_more h P fun _ _ => rfl).2
  obtain ⟨w', q'⟩ := run_who h hs r w q
  refine ⟨x, adr2, ?_, c, fun b v => vx b (old b v), fun b v => (e2 b (old b v)).trans (same b v), w', q', fun adr e => ?_⟩
  · have := star_then g (star_of r); rwa [show Events.Eapp t Events.E0 = t from List.append_nil t] at this
  · have a1 : ∀ b, Mem.valid_block y.m b → adr b = adr1 b := fun b v => (e b (vx b v)).trans (e2 b v)
    exact placed_num h hs (B adr fun b v => (a1 b (old b v)).trans (same b v)) (placed_more h P e).1 w (i adr a1)
/-- what a call leaves -/
theorem after_call {x t y b ef} (pc : x.rs .PC = .Vptr b Ptrofs.zero) (hf : Genv.find_funct_ptr (Ge p) b = some (.External ef)) (g : VStep cfg xi ext (shows C) N (Ge p) x t y) : x.t = true ∧ y.t = false ∧ y.L = x.L ∧ y.rs .PC = x.rs .RA := by
  cases g with
  | go n => cases pc.symm.trans n.1; cases hf.symm.trans n.2.1
  | push n => cases pc.symm.trans n.1; cases hf.symm.trans n.2.1
  | pop n => cases pc.symm.trans n.1; cases hf.symm.trans n.2.1
  | ext h1 h2 _ st =>
    refine ⟨rfl, rfl, rfl, ?_⟩
    cases st with
    | exec_step_internal _ _ _ _ _ _ _ _ h3 h4 => cases h1.symm.trans h3; cases h2.symm.trans h4
    | exec_step_builtin _ _ _ _ _ _ _ _ _ _ _ _ _ h3 h4 => cases h1.symm.trans h3; cases h2.symm.trans h4
    | exec_step_external _ _ _ _ _ _ _ _ _ _ _ _ _ e => rw [e]; rfl
variable (G : Gates (Ge p) C code gate) (M : Meets cfg xi ext (shows C) N (Ge p) rd wr C top m0 adr0 Out Good) (Gd : ∀ t x, Smallstep.star (VStep cfg xi ext (shows C) N) (Ge p) (first p m0) t x → Good x)
include G M Gd
/-- **One step of the machine** -/
theorem on_step {z t x adr1} (o : On cfg xi ext rd wr p sb top N C code m0 adr0 z t x adr1) {t1 z'} (g : CStep rd wr code gate Out z t1 z') : ∃ x' adr2, On cfg xi ext rd wr p sb top N C code m0 adr0 z' (Events.Eapp t t1) x' adr2 := by
  cases g with
  | instr g =>
    refine ⟨x, adr1, by rw [show Events.Eapp t Events.E0 = t from List.append_nil t]; exact o.run, o.rest, o.old, o.same, o.who, o.pos, fun adr e => ?_⟩
    have c : code z.2 ≠ none := by cases g with | go c _ => intro n; cases c.symm.trans n
    cases o.leads adr e with
    | here i =>
      refine absurd ?_ c
      rcases o.rest with ⟨b, ef, _, _, pc, hf, _⟩ | ⟨r, _, _, f⟩
      · rw [i.2.1 _ _ pc]; exact G.no_code _ _ (G.at_ _ _ hf)
      · cases f with | final_state_intro _ _ _ pc _ => rw [i.2.2 pc]; exact G.stop.1
    | step _ a => exact a _ g
  | @world s a ef _ s' ga ou =>
    -- the machine is at the call, whatever `adr1` says of other blocks
    have there : ∀ adr : Values.block → Word, (∀ b, Mem.valid_block x.m b → adr b = adr1 b) → Is rd wr C top N adr x (s, a) := fun adr e => by
      cases o.leads adr e with
      | here i => exact i
      | step k _ =>
        obtain ⟨_, k⟩ := k
        cases k with | go c _ => cases c.symm.trans (G.no_code _ _ ga)
    have i1 := there adr1 fun _ _ => rfl
    rcases o.rest with ⟨b, ef', t0, y0, pc, hf, st⟩ | ⟨r, _, _, f⟩
    · have e : gate a = some ef' := by rw [show a = _ from i1.2.1 _ _ pc]; exact G.at_ _ _ hf
      cases ga.symm.trans e
      obtain ⟨y, g, nb, n⟩ := (M adr1 o.same x s b ef t0 y0 pc hf st (Gd _ _ o.run) i1.1).2 _ _ ou
      obtain ⟨xt, yt, yL, ypc⟩ := after_call h hs lv hm B pc hf g
      have vb : ∀ b, Mem.valid_block y.m b ↔ Mem.valid_block x.m b := fun b => by unfold Mem.valid_block; rw [nb]
      refine goes_on h hs lv hm B (star_then o.run (.star_step _ _ _ _ _ _ g (.star_refl _) (List.append_nil _).symm)) (fun b v => (vb b).2 (o.old b v)) o.same ⟨?_, fun e => (by rw [yt] at e; cases e), by rw [yL]; exact o.who.frames⟩ (by rw [yL]; exact o.pos) fun adr e => ?_
      · rw [ypc, yL, yt]; exact o.who.ra xt
      · have i := there adr fun b v => e b ((vb b).2 v)
        obtain ⟨y', g', _, n'⟩ := (M adr (fun b v => (e b ((vb b).2 (o.old b v))).trans (o.same b v)) x s b ef t0 y0 pc hf st (Gd _ _ o.run) i.1).2 _ _ ou
        cases ((AnyReturn.any_determinate (cfg := cfg) (xi := xi) (ext := ext) (sh := shows C) (N := N) p).sd_determ _ _ _ _ _ g g').2 rfl
        refine ⟨n', ?_⟩
        have := (i.1.ra xt).1
        unfold RetAt at this
        rw [show W (s.g rsp).toNat = s.g rsp by simp] at this
        exact ypc ▸ this
    · cases f with
      | final_state_intro _ _ _ pc _ =>
        have : a = stop := i1.2.2 pc
        cases ga.symm.trans (this ▸ G.stop.2)
theorem on_run {z0 z t x adr1} (o : On cfg xi ext rd wr p sb top N C code m0 adr0 z0 Events.E0 x adr1) (g : CRun rd wr code gate Out z0 t z) : ∃ x' adr2, On cfg xi ext rd wr p sb top N C code m0 adr0 z t x' adr2 := by
  induction g with
  | nil => exact ⟨_, _, o⟩
  | snoc _ g ih => obtain ⟨_, _, o⟩ := ih; exact on_step h hs lv hm B G M Gd o g
/-- it isn't stuck, and there is a next call or an end -/
theorem on_speaks {z t x adr1} (o : On cfg xi ext rd wr p sb top N C code m0 adr0 z t x adr1) : Speaks rd wr code gate Out z := (o.leads adr1 fun _ _ => rfl).imp fun y i => .here (by
  rcases o.rest with ⟨b, ef, t0, y0, pc, hf, st⟩ | ⟨r, _, _, f⟩
  · exact .inr ⟨ef, by rw [i.2.1 _ _ pc]; exact G.at_ _ _ hf, (M adr1 o.same x y.1 b ef t0 y0 pc hf st (Gd _ _ o.run) i.1).1⟩
  · cases f with | final_state_intro _ _ _ pc _ => exact .inl (i.2.2 pc))
/-- where it ends, the program ends -/
theorem on_end {s t x adr1} (o : On cfg xi ext rd wr p sb top N C code m0 adr0 (s, stop) t x adr1) : ∃ r, program_behaves (Any.semantics cfg xi ext (shows C) N p) (.Terminates t r) ∧ (s.g rax).setWidth 32 = bi r := by
  cases o.leads adr1 fun _ _ => rfl with
  | step k _ => obtain ⟨_, k⟩ := k; cases k with | go c _ => cases c.symm.trans G.stop.1
  | here i =>
    rcases o.rest with ⟨b, ef, t0, y0, pc, hf, st⟩ | ⟨r, f1, f2, f⟩
    · have := G.at_ _ _ hf
      rw [← i.2.1 _ _ pc] at this
      cases this.symm.trans G.stop.2
    · refine ⟨r, .program_runs (first p m0) _ ⟨m0, hm, rfl⟩ (Behaviors.state_behaves.state_terminates (L := Any.semantics cfg xi ext (shows C) N p) (s := first p m0) t x r o.run ⟨f1, f2, f⟩), ?_⟩
      cases f with
      | final_state_intro _ _ _ _ ax =>
        have : Holds adr1 (x.rs (.IR .RAX)) _ := i.1.regs .RAX (by decide)
        rw [show x.rs (.IR .RAX) = .Vint r from ax] at this; exact this
/-- **A compiled program with external functions on the processor.**  The machine begins at the program's first function with nothing on the stack but the address `stop`, to which it returns at the end.  Then at any time, after any run, whatever external functions have answered:
    what it has shown is the beginning of a behaviour of the program (that of `AnyReturn.lean`, and by `any_iff` that of CompCert's semantics); it gets to another call or to the end, whatever happens; and if it is at the end, the program ends there, with the exit code that is in eax -/
theorem on_cpu {s : St} (I : ∀ adr, (∀ b, Mem.valid_block m0 b → adr b = adr0 b) → Inv rd wr adr top N [] m0 ∧ Same adr m0 s.mem) (sp : (s.g rsp).toNat = top - 8) (z : rd8 s.mem (s.g rsp) = stop) {t y} (g : CRun rd wr code gate Out (s, C sb Ptrofs.zero) t y) :
    (∃ beh, program_behaves (Any.semantics cfg xi ext (shows C) N p) beh ∧ behavior_prefix t beh) ∧ Speaks rd wr code gate Out y ∧
    (y.2 = stop → ∃ r, program_behaves (Any.semantics cfg xi ext (shows C) N p) (.Terminates t r) ∧ (y.1.g rax).setWidth 32 = bi r) := by
  have lo := (B adr0 fun _ _ => rfl).zone.low
  have pc : X86.Asm.initial_regset p .PC = .Vptr sb Ptrofs.zero := by
    show Genv.symbol_address _ _ _ = _
    unfold Genv.symbol_address; rw [hs]
  obtain ⟨x, adr1, o⟩ := goes_on (z := (s, C sb Ptrofs.zero)) (y := first p m0) (adr1 := adr0) h hs lv hm B (.star_refl _) (fun _ => id) (fun _ _ => rfl) ⟨fun fb o e => by cases pc.symm.trans e; exact ⟨fun _ => rfl, fun _ => rfl⟩, fun _ _ _ e => (by cases e), trivial⟩ nofun fun adr e => by
    obtain ⟨i, sm⟩ := I adr e
    refine ⟨⟨i, nofun, fun r nr => ?_, rfl, ?_, bit_undef _, bit_undef _, bit_undef _, bit_undef _, sm, trivial, fun _ => ⟨?_, fun _ => rfl, fun _ => rfl⟩⟩, ?_⟩
    · cases r <;> first | exact trivial | exact absurd rfl nr
    · show ((s.g rsp).toNat : _root_.Int) = (top : _root_.Int) - 0 - 8
      omega
    · show Place C stop Vnullptr (rd8 s.mem (W (s.g rsp).toNat))
      rw [show W (s.g rsp).toNat = s.g rsp by simp, z]
      exact ⟨fun _ _ e => (by cases e), fun _ => rfl⟩
    · exact ⟨fun fb o h => by cases pc.symm.trans h; rfl, fun h => by cases pc.symm.trans h⟩
  obtain ⟨x', adr2, o⟩ := on_run h hs lv hm B G M Gd o g
  refine ⟨?_, on_speaks h hs lv hm B G M Gd o, fun e => ?_⟩
  · obtain ⟨beh, b⟩ := Behaviors.state_behaves_exists (Any.semantics cfg xi ext (shows C) N p) x'
    exact ⟨_, part_of hm o.run b, beh, rfl⟩
  · obtain ⟨y1, y2⟩ := y
    cases (show y2 = stop from e)
    exact on_end h hs lv hm B G M Gd o
end
/-- **The program is loaded and about to begin**: where its functions, its instructions and its data are (`Loaded`, `Inv`, `Same`: every byte of its memory has an address of its own, outside of the part for the stack, and there the processor has what the program begins with); where external functions are (`Gates`);
    and rsp points to the uppermost word of the stack, which is the address `stop`, where the program ends (`fair` in `Loaded` says when that may be another one than 0).  `C sb 0` is the address of the first instruction -/
structure Ready [End] (rd wr : Word → Bool) (p : X86.Asm.program) (sb : Values.block) (top N : Nat) (sym ent : AST.ident → Word) (C : Values.block → ptrofs → Word) (code : Code) (gate : Word → Option AST.external_function) (m0 : mem) (adr0 : Values.block → Word) (s : St) : Prop where
  main : Genv.find_symbol (Ge p) p.prog_main = some sb
  mem0 : Genv.init_mem p = some m0
  loaded : ∀ adr, (∀ b, Mem.valid_block m0 b → adr b = adr0 b) → Loaded rd wr p sb top N sym ent C code adr
  memory : ∀ adr, (∀ b, Mem.valid_block m0 b → adr b = adr0 b) → Inv rd wr adr top N [] m0 ∧ Same adr m0 s.mem
  gates : Gates (Ge p) C code gate
  sp : (s.g rsp).toNat = top - 8
  back : rd8 s.mem (s.g rsp) = stop
/-- `on_cpu` with these hypotheses together -/
theorem on_ready [End] {m0 : mem} {adr0 : Values.block → Word} {s : St} (A : Ready rd wr p sb top N sym ent C code gate m0 adr0 s) (h : covered p = true) (lv : Lively cfg xi ext (shows C) N p) (M : Meets cfg xi ext (shows C) N (Ge p) rd wr C top m0 adr0 Out Good)
    (Gd : ∀ t x, Smallstep.star (VStep cfg xi ext (shows C) N) (Ge p) (first p m0) t x → Good x) {t y} (g : CRun rd wr code gate Out (s, C sb Ptrofs.zero) t y) :
    (∃ beh, program_behaves (Any.semantics cfg xi ext (shows C) N p) beh ∧ behavior_prefix t beh) ∧ Speaks rd wr code gate Out y ∧
    (y.2 = stop → ∃ r, program_behaves (Any.semantics cfg xi ext (shows C) N p) (.Terminates t r) ∧ (y.1.g rax).setWidth 32 = bi r) :=
  on_cpu h A.main lv A.mem0 A.loaded A.gates M Gd A.memory A.sp A.back g
end
end PlainWorld
#print axioms PlainWorld.on_ready
