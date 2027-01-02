-- SPDX-License-Identifier: LicenseRef-INRIA-CompCert
/-
  Programs that the verified compiler has made, with the library of `Library.lean`: twelve external functions, for characters, messages, new processes and the end.

  This is `Guest.lean` once more, for more functions, which are all treated in the same way: `ext` in `LibClight.lean` says how each is declared in Rust, `efF` what CompCert makes of it, and `evC` which event a call is.
  `layout` and `text` put the compiled code between the bytes of `Library.lean`; `fits` is the computed check, in which Lean's kernel decodes the bytes again.
  `Fits.able`: if the check gives `true`, and the program never falls silent and never ends, then all holds that `Library.lean` asks of compiled code (`Able`).
  `Fits.poss`: after the calls `A` there is a state only if the same calls are the beginning of a behaviour of the program in CompCert's semantics.

  This file depends on code under INRIA's non-commercial license (see ../README.md).
-/
import Guest
import StackTable
import LibClight
open Evaluate MIR.Cl
open CompCert4Lean CompCert4Lean.Common CompCert4Lean.Common.AST CompCert4Lean.Common.Events CompCert4Lean.Common.Values CompCert4Lean.Common.Memory CompCert4Lean.Common.Memtype CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Lib.Integers
open CompCert4Lean.Foundation.Numbers.Rocq.Coq (Z zOfInt intOfZ positive posToNat posOfNat)
open CompCert4Lean.X86.Asm (instruction regset)
open CompCert4Lean.Common.Behaviors (program_behaves behavior_prefix program_behavior)
open AnyReturn (VSt VStep Any.semantics Fine)
open Machine Lower PlainCalls PlainWorld
open Linked (Place)
open Solo.Hosted (codeL dat top mainA Returned Ways backTo)
open Many.Library (Fn Call Able head tail)
open Many.Piped (Dressed dress)
open Guest (mainB zeros codeOK Rt Cp codeP gateP Begin fin theirs returned_is returns bi_I)
open MIR (Ev)
open MIR.Cl.Lib (ext exts fns fns_all Keeps)
set_option maxRecDepth 100000
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace GuestLib

/-! ## The functions of the library, for CompCert -/
def efF (f : Fn) : external_function := .EF_external (cstr (ext f).name) (ext f).sg
theorem _root_.MIR.Cl.Lib.names_ne : ∀ {f g : Fn}, cstr (ext f).name = cstr (ext g).name → f = g := by
  intro f g
  cases f <;> cases g <;> first | exact fun _ => rfl | exact fun e => absurd e (by decide +kernel)
theorem efF_inj {f g : Fn} (h : efF f = efF g) : f = g := by injection h with h; exact MIR.Cl.Lib.names_ne h
/-- the arguments that a call has -/
def args (c : Call) : List Nat := match c.fn.ar with | 0 => [] | 1 => [c.a] | _ => [c.a, c.b]
def evC (c : Call) : event := .Event_syscall (cstr (ext c.fn).name) ((args c).map fun n : Nat => .EVint (I n)) (.EVint (I c.r))
/-- each of them needs only its return address on the stack -/
abbrev need := Guest.need
/-- **What the library does at a call**: it answers what `Library.lean` allows, in the lower half of rax; there has to be a return address that may be read -/
inductive LOut (rd : Word → Bool) : Outside
  | go {s s' : Machine.St} {v : Word} (f : Fn) : may rd 8 (s.g rsp) = true → f.can (Many.Library.low v) → Returned s s' v → LOut rd (efF f) s [evC (f.call s (Many.Library.low v))] s'
theorem LOut.which {rd ef s t s'} (h : LOut rd ef s t s') : may rd 8 (s.g rsp) = true ∧ ∃ f v, ef = efF f ∧ f.can (Many.Library.low v) ∧ t = [evC (f.call s (Many.Library.low v))] ∧ Returned s s' v := by
  cases h with | go f m c r => exact ⟨m, f, _, rfl, c, rfl, r⟩
/-- the calling convention -/
structure Conv (cf : Config.CompilerConfig) : Prop where
  zero : ∀ f : Fn, f.ar = 0 → X86.Conventions1.loc_arguments cf (ef_sig (efF f)) = []
  one : ∀ f : Fn, f.ar = 1 → X86.Conventions1.loc_arguments cf (ef_sig (efF f)) = [.One (.R .DI)]
  two : ∀ f : Fn, f.ar = 2 → X86.Conventions1.loc_arguments cf (ef_sig (efF f)) = [.One (.R .DI), .One (.R .SI)]
theorem conv : Conv Prototype.cfg := ⟨(fun f h => by cases f <;> first | rfl | cases h), (fun f h => by cases f <;> first | rfl | cases h), fun f h => by cases f <;> first | rfl | cases h⟩
/-- the external functions of the program are these -/
def allOurs (p : X86.Asm.program) : Bool := p.prog_defs.all fun d => match d.2 with | .Gfun (.External ef) => fns.any fun f => decide (ef = efF f) | _ => true
theorem ours_is {p b ef} (h : allOurs p = true) (hf : Genv.find_funct_ptr (Ge p) b = some (.External ef)) : ∃ f, ef = efF f := by
  obtain ⟨id, m⟩ := Genv.find_funct_ptr_inversion _ _ _ _ _ hf
  obtain ⟨f, _, h⟩ := List.any_eq_true.1 (List.all_eq_true.1 h _ m : (fns.any fun f => decide (ef = efF f)) = true)
  exact ⟨f, of_decide_eq_true h⟩
theorem low_is {n : int} {x : Word} (h : x.setWidth 32 = bi n) : I (Many.Library.low x) = n :=
  bv_inj (n := 32) ((bi_I _).trans (Eq.trans (BitVec.eq_of_toNat_eq (by simp [Many.Library.low])) h))
/-- the arguments in the registers are those of the event -/
theorem args_ev {cf : Config.CompilerConfig} (Vc : Conv cf) {ge} {rs : regset} {m : mem} (f : Fn) {vs : List val} {evs : List eventval} {s : Machine.St} {r : Nat} {adr : Values.block → Word} (ha : X86.Asm.extcall_arguments cf rs m (ef_sig (efF f)) vs)
    (h : eventval_list_match ge evs ((ef_sig (efF f)).sig_args.map proj_xtype) vs) (r5 : Holds adr (rs (.IR .RDI)) (s.g 5)) (r4 : Holds adr (rs (.IR .RSI)) (s.g 4)) : evs = (args (f.call s r)).map fun n : Nat => .EVint (I n) := by
  have one : ∀ {v : val} {e : eventval} {x : Word}, eventval_match ge e .Tint v → Holds adr v x → e = .EVint (I (Many.Library.low x)) := fun {v e x} a b => by
    cases a; exact congrArg _ (low_is b).symm
  have a0 := Vc.zero f; have a1 := Vc.one f; have a2 := Vc.two f
  cases f
  case get => cases KernelRuns.args_none (a0 rfl) ha; cases h; rfl
  case recv => cases KernelRuns.args_none (a0 rfl) ha; cases h; rfl
  case exit => cases KernelRuns.args_none (a0 rfl) ha; cases h; rfl
  case take => cases KernelRuns.args_none (a0 rfl) ha; cases h; rfl
  case whom => cases KernelRuns.args_none (a0 rfl) ha; cases h; rfl
  case hear => cases KernelRuns.args_none (a0 rfl) ha; cases h; rfl
  case knock =>
    cases KernelRuns.args_one (a1 rfl) ha
    cases h; rename_i h t; cases t
    cases one h r5; rfl
  case only =>
    cases KernelRuns.args_one (a1 rfl) ha
    cases h; rename_i h t; cases t
    cases one h r5; rfl
  case wait =>
    cases KernelRuns.args_one (a1 rfl) ha
    cases h; rename_i h t; cases t
    cases one h r5; rfl
  case put =>
    cases KernelRuns.args_one (a1 rfl) ha
    cases h; rename_i h t; cases t
    cases one h r5; rfl
  case start =>
    cases KernelRuns.args_one (a1 rfl) ha
    cases h; rename_i h t; cases t
    cases one h r5; rfl
  case send =>
    cases KernelRuns.args_two (a2 rfl) ha
    cases h; rename_i h t; cases t; rename_i h' t; cases t
    cases one h r5; cases one h' r4; rfl
/-- the answer is in the lower half of rax -/
theorem res_ax {adr : Values.block → Word} (f : Fn) {x : Word} : Holds adr (resV (ef_sig (efF f)).sig_res (.EVint (I (Many.Library.low x)))) x := by
  have : x.setWidth 32 = bi (I (Many.Library.low x)) := by rw [bi_I]; exact BitVec.eq_of_toNat_eq (by simp [Many.Library.low])
  cases f <;> first | exact this | exact trivial
/-- **`LOut` agrees with the semantics of external calls** -/
theorem meets [End] {cf : Config.CompilerConfig} (V : KernelRuns.Sysv cf) (Vc : Conv cf) {p : X86.Asm.program} (o : allOurs p = true) {rd wr : Word → Bool} (pg : ∀ a, rd a = true → a.toNat / 4096 = dat / 4096) {C : Values.block → ptrofs → Word} {tp N : Nat} (Zn : Zone rd wr tp N) {m0 : mem} {adr0 : Values.block → Word} :
    Meets cf io need (shows C) N (Ge p) rd wr C tp m0 adr0 (LOut rd) (fun _ => True) := by
  rintro adr _ ⟨t, L, rs, m⟩ s b ef t0 ⟨_, _, _, m0⟩ pc hf g _ R
  obtain ⟨et, room, vs, v0, ha, hc⟩ := KernelRuns.ext_inv pc hf g
  cases (show t = true from et)
  have M := OutsideNums.outside_map Zn R
  have S := R.same
  have r5 : Holds adr (rs (.IR .RDI)) (s.g 5) := R.regs .RDI (by decide)
  have r4 : Holds adr (rs (.IR .RSI)) (s.g 4) := R.regs .RSI (by decide)
  obtain ⟨f, rfl⟩ := ours_is o hf
  have room' : AnyReturn.used L + (8 : Nat) ≤ N := room
  -- the return address may be read
  have ra : may rd 8 (s.g rsp) = true := by
    have sp : ((s.g rsp).toNat : _root_.Int) = tp - AnyReturn.used L - 8 := R.rsp_
    have u : 0 ≤ AnyReturn.used L := (used_pos R.inv).1
    have lo := Zn.low
    have := may_W (f := rd) 8 (s.g rsp).toNat fun j h => (Zn.own _ (by omega) (by omega)).1
    rwa [show W (s.g rsp).toNat = s.g rsp by simp] at this
  have hc : IOSem (cstr (ext f).name) _ (Genv.to_senv (Ge p)) vs m t0 v0 m0 := hc
  generalize em : m0 = m0' at hc g
  cases hc with
  | intro evs r0 get ty valid =>
  have go : ∀ {s' : Machine.St} {v : Word}, Returned s s' v → ∃ y, VStep cf io need (shows C) N (Ge p) ⟨true, L, rs, m⟩ [evC (f.call s (Many.Library.low v))] y ∧ y.m.nextblock = m.nextblock ∧ Num rd wr C tp N adr y s' := fun {s' v} K => by
    generalize er : Many.Library.low v = r
    have K1 := returned_is K
    obtain ⟨b1, b2, b3⟩ := KernelRuns.back_regs V R K1 (show Holds adr (resV (ef_sig (efF f)).sig_res (.EVint (I r))) _ by rw [← er, ← K.ax]; exact res_ax (adr := adr) f)
    have hc' : IOSem (cstr (ext f).name) (ef_sig (efF f)) (Genv.to_senv (Ge p)) vs m [evC (f.call s r)] (resV (ef_sig (efF f)).sig_res (.EVint (I r))) m := by
      have := IOSem.intro (nm := cstr (ext f).name) (sg := ef_sig (efF f)) vs m evs (.EVint (I r)) get (by cases f <;> rfl) trivial
      rwa [args_ev Vc (r := r) f ha get r5 r4] at this
    exact ⟨_, KernelRuns.ext_do pc hf V room ha hc' (by cases f <;> rfl), rfl, OutsideNums.back_num Zn R (e := 8) (by decide) room' M S (fun _ _ _ => id) (fun _ _ => rfl) (fun a (h : theirs a = true) => Classical.byContradiction fun n => (of_decide_eq_true h : a.toNat / 4096 ≠ dat / 4096) (pg a (by cases e : rd a; exact absurd e n; rfl))) K1 b1 b2 b3⟩
  constructor
  · obtain ⟨s', K⟩ := returns s (OneCpu.W 0)
    exact ⟨_, s', .go f ra (show f.can (Many.Library.low (OneCpu.W 0)) from f.zero) K⟩
  · intro t s' ou
    obtain ⟨_, f', r, e, _, rfl, K⟩ := ou.which
    cases efF_inj e
    exact go K

/-! ## The check -/
/-- the external functions are where the library has them -/
def gatesOK (T : List Place) (p : X86.Asm.program) : Bool := (p.prog_defs.zip T).all fun x => match x.1.2 with | .Gfun (.External ef) => fns.all fun f => !decide (ef = efF f) || decide (x.2.1 = f.adr) | _ => true
/-- the compiled functions end before the library begins.  (Functions of the library that a program doesn't use aren't in the table: the compiler leaves them out.  Static data are in the page for data) -/
def below (T : List Place) : Bool := T.all fun x => x.2.isEmpty || decide (x.1 + x.2.sum ≤ Solo.Parrot.base + 3584) || decide (dat ≤ x.1)
/-- the bytes: between those of the library, in one page -/
def dressedOK (l : List Nat) : Bool := decide (l.take 72 = head) && decide (l.drop 3584 = tail) && decide (l.length ≤ 4096)
theorem dressed_is {l : List Nat} (h : dressedOK l = true) : Dressed head tail l := by
  unfold dressedOK at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨a, b⟩, c⟩ := h
  refine ⟨c, fun j x e => ?_⟩
  unfold Many.Piped.sk at e
  split at e
  · rw [← a, List.getElem?_take_of_lt (by assumption)] at e; exact e
  · split at e
    · rw [← b, List.getElem?_drop, show 3584 + (j - 3584) = j by omega] at e; exact e
    · cases e
/-- **The check**, as in `Guest.lean`: `T` says where the definitions of the program `p` are, `l` is the list of all bytes, static data end at `hi`, and the program needs `N` bytes of stack -/
def fits (T : List Place) (l : List Nat) (hi N : Nat) (p : X86.Asm.program) : Bool :=
  covered p && Loads.loadable p && allOurs p && Linked.fits T dat hi p && Linked.sepAll T && Linked.clear T top N && Linked.free T 0 && zeros p && gatesOK T p && below T && codeOK T l p && dressedOK l &&
  decide (Linked.base T (mainB p) = mainA) && decide (dat + 8 ≤ hi) && decide (hi ≤ dat + 4096) && decide (N + 16 ≤ 4096) && AnyReturn.stills p
/-- **What is asked of a program** besides the check: whatever its return addresses show, it ends or always shows something again -/
structure Fits (cf : Config.CompilerConfig) (T : List Place) (l : List Nat) (hi N : Nat) (p : X86.Asm.program) : Prop where
  ok : fits T l hi N p = true
  sysv : KernelRuns.Sysv cf
  conv : Conv cf
  lively : ∀ sh, Fine sh → Lively cf io need sh N p
/-- these calls, in this order, are what has been shown -/
inductive Told : List Call → trace → Prop
  | nil : Told [] E0
  | snoc {A t} (f : Fn) (s : Machine.St) {r : Nat} : Told A t → f.can r → Told (A ++ [f.call s r]) (Eapp t [evC (f.call s r)])
/-- **The states of the compiled code** -/
def Been (T : List Place) (hi N : Nat) (p : X86.Asm.program) (A : List Call) (z : Machine.St × Word) : Prop := ∃ s0 t, Begin s0 ∧ CRun (Rt hi N) (Rt hi N) (codeP T p) (gateP T p) (LOut (Rt hi N)) (s0, Cp T p (mainB p) Ptrofs.zero) t z ∧ Told A t
section
variable {cf : Config.CompilerConfig} {T : List Place} {l : List Nat} {hi N : Nat} {p : X86.Asm.program}
theorem Fits.all (F : Fits cf T l hi N p) : (covered p = true ∧ Loads.loadable p = true ∧ allOurs p = true ∧ Linked.fits T dat hi p = true ∧ Linked.sepAll T = true ∧ Linked.clear T top N = true ∧ Linked.free T 0 = true) ∧
    (zeros p = true ∧ gatesOK T p = true ∧ below T = true ∧ codeOK T l p = true ∧ dressedOK l = true) ∧ Linked.base T (mainB p) = mainA ∧ dat + 8 ≤ hi ∧ hi ≤ dat + 4096 ∧ N + 16 ≤ 4096 ∧ AnyReturn.stills p = true := by
  have := F.ok
  unfold fits at this
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨a1, a2⟩, a4⟩, a5⟩, a6⟩, a7⟩, a8⟩, a9⟩, b1⟩, b2⟩, b4⟩, b5⟩, b7⟩, b8⟩, b9⟩, c1⟩, c2⟩ := this
  exact ⟨⟨a1, a2, a4, a5, a6, a7, a8⟩, ⟨a9, b1, b2, b4, b5⟩, b7, b8, b9, c1, c2⟩
theorem Fits.ready (F : Fits cf T l hi N p) : ∃ m0, @Loads.Plan p (mainB p) (Linked.base T) (Linked.off T) (Linked.adr T) fin m0 top N (Rt hi N) (Rt hi N) (Linked.room T) ∧ ∀ {s}, Begin s →
    @Ready fin (Rt hi N) (Rt hi N) p (mainB p) top N (Loads.sym p (Linked.adr T)) (Loads.ent p (mainB p) (Linked.base T) (Linked.off T)) (Cp T p) (codeP T p) (gateP T p) m0 (Linked.adr T) s := by
  obtain ⟨⟨a1, a2, a4, a5, a6, a7, a8⟩, ⟨a9, _⟩, _, b8, b9, c1, _⟩ := F.all
  exact Guest.ready_of a1 a2 a5 a6 a7 a8 a9 b8 b9 c1
theorem Fits.code (F : Fits cf T l hi N p) {a x} (h : codeP T p a = some x) : codeL l a = some x := by
  obtain ⟨_, P, _⟩ := F.ready
  obtain ⟨⟨_, a2, _, a5, _⟩, ⟨_, _, _, b4, _⟩, _⟩ := F.all
  exact Guest.code_of a2 a5 b4 P h
/-- what it has shown is the beginning of a behaviour, it gets to the next call or to its end, and at the end the program ends in CompCert's semantics too -/
theorem Fits.runs (F : Fits cf T l hi N p) {s t z} (B : Begin s) (g : CRun (Rt hi N) (Rt hi N) (codeP T p) (gateP T p) (LOut (Rt hi N)) (s, Cp T p (mainB p) Ptrofs.zero) t z) :
    (∃ beh, program_behaves (Any.semantics cf io need (shows (Cp T p)) N p) beh ∧ behavior_prefix t beh) ∧ @Speaks (Rt hi N) (Rt hi N) (codeP T p) (gateP T p) (LOut (Rt hi N)) fin z ∧
    (z.2 = 0 → ∃ r, program_behaves (Any.semantics cf io need (shows (Cp T p)) N p) (.Terminates t r)) := by
  letI := fin
  obtain ⟨m0, P, R⟩ := F.ready
  obtain ⟨⟨a1, _, a4, _⟩, _, _, b8, b9, c1, _⟩ := F.all
  obtain ⟨a, b, c⟩ := on_ready (R B) a1 (F.lively _ (shows_fine _)) (meets F.sysv F.conv a4 (fun _ => Guest.ok_page b8 b9 c1) P.zone) (fun _ _ _ => trivial) g
  exact ⟨a, b, fun e => let ⟨r, h, _⟩ := c e; ⟨r, h⟩⟩
/-- where the external functions are -/
theorem Fits.gate_at (F : Fits cf T l hi N p) {a ef} (h : gateP T p a = some ef) : ∃ f : Fn, ef = efF f ∧ a = OneCpu.W f.adr := by
  obtain ⟨⟨_, _, a4, a5, _⟩, ⟨_, b1, _⟩, _⟩ := F.all
  obtain ⟨b, rfl, hf⟩ := Loads.gate_no h
  obtain ⟨id, e', _, e⟩ := Linked.at_def a5 (Linked.fun_def hf)
  have g := List.all_eq_true.1 b1 ((id, .Gfun (.External ef)), Linked.tb T b) (List.mem_of_getElem? (i := posToNat b - 1) (List.getElem?_zip_eq_some.2 ⟨e, e'⟩))
  obtain ⟨f, rfl⟩ := ours_is a4 hf
  have g := List.all_eq_true.1 g f (fns_all f)
  rw [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq] at g
  exact ⟨f, rfl, congrArg _ (g.resolve_left fun n => n rfl)⟩
/-- the compiled code is below the library -/
theorem Fits.below_ (F : Fits cf T l hi N p) {a x} (c : codeP T p a = some x) : a.toNat < Solo.Parrot.base + 3584 := by
  obtain ⟨⟨_, a2, _, a5, _⟩, ⟨_, _, h, _, dr⟩, _⟩ := F.all
  have high := (Solo.Hosted.codeL_in (fun e => nomatch (F.code c).symm.trans e)).2
  have len := (dressed_is dr).len
  obtain ⟨sb, hs⟩ := Loads.main_there a2
  have mb : mainB p = sb := by unfold mainB; rw [hs]; rfl
  obtain ⟨fb, j, rfl, lt⟩ := Loads.code_no c
  have ne := Loads.flat_body lt
  obtain ⟨t, le, po⟩ := Linked.at_fun a5 (mb ▸ hs) ne
  have := List.all_eq_true.1 h _ (List.mem_of_getElem? t)
  rw [Loads.flat_size ((Loads.bodies a2).2 fb), ← le] at lt
  rw [Bool.or_eq_true, Bool.or_eq_true] at this
  rcases this with (z | b) | d
  · rw [List.isEmpty_iff.1 z] at lt; cases lt
  · have b := of_decide_eq_true b
    have pos := of_decide_eq_true (List.all_eq_true.1 po _ (List.getElem_mem lt))
    have o : Linked.off T fb j < (Linked.tb T fb).2.sum := by
      unfold Linked.off
      conv => rhs; rw [← List.take_append_drop j (Linked.tb T fb).2, List.sum_append, List.drop_eq_getElem_cons lt, List.sum_cons]
      omega
    have bb : Solo.Parrot.base = 4194304 := rfl
    show (OneCpu.W (Linked.base T fb + Linked.off T fb j)).toNat < _
    unfold Linked.base
    rw [OneCpu.W_nat (by omega)]; omega
  · -- static data aren't code, which is in the page of the program
    have d := of_decide_eq_true d
    have pos := of_decide_eq_true (List.all_eq_true.1 po _ (List.getElem_mem lt))
    have o : Linked.off T fb j < (Linked.tb T fb).2.sum := by
      unfold Linked.off
      conv => rhs; rw [← List.take_append_drop j (Linked.tb T fb).2, List.sum_append, List.drop_eq_getElem_cons lt, List.sum_cons]
      omega
    have big := List.all_eq_true.1 F.all.1.2.2.2.2.2.1 _ (List.mem_of_getElem? t)
    rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at big
    have big := big.1.2
    unfold Linked.Place.top at big
    have bb : Solo.Parrot.base = 4194304 := rfl
    have dd : dat = 4259840 := rfl
    have high : (OneCpu.W (Linked.base T fb + Linked.off T fb j)).toNat < Solo.Parrot.base + l.length := high
    unfold Linked.base at high
    rw [OneCpu.W_nat (by omega)] at high
    omega
theorem adr_big (f : Fn) : Solo.Parrot.base + 3584 ≤ f.adr ∧ f.adr < 2 ^ 32 := by cases f <;> decide
theorem adr_inj {f g : Fn} (h : OneCpu.W f.adr = OneCpu.W g.adr) : f = g := by
  have := congrArg BitVec.toNat h
  rw [OneCpu.W_nat (by have := (adr_big f).2; omega), OneCpu.W_nat (by have := (adr_big g).2; omega)] at this
  revert this; cases f <;> cases g <;> decide
/-- at a call the return address may be read -/
theorem Fits.at_gate (F : Fits cf T l hi N p) {s0 s : Machine.St} {a : Word} {ef} (B : Begin s0) (ga : gateP T p a = some ef) (w : @Speaks (Rt hi N) (Rt hi N) (codeP T p) (gateP T p) (LOut (Rt hi N)) fin (s, a)) : may (Rt hi N) 8 (s.g rsp) = true := by
  letI := fin
  obtain ⟨m0, P, R⟩ := F.ready
  have G := (R B).gates
  unfold Speaks at w
  generalize ez : (s, a) = z at w
  cases w with
  | here h =>
    subst ez
    rcases h with h | ⟨ef, _, t', s', ou⟩
    · cases (show a = stop from h); cases ga.symm.trans G.stop.2
    · exact ou.which.1
  | step k _ =>
    subst ez
    obtain ⟨y, k⟩ := k
    cases k with
    | go c _ => cases c.symm.trans (G.no_code _ _ ga)
/-- where a function of the library is, a state of the compiled program is a call of it -/
theorem Fits.gate_is (F : Fits cf T l hi N p) {s0 s : Machine.St} {f : Fn} (w : @Speaks (Rt hi N) (Rt hi N) (codeP T p) (gateP T p) (LOut (Rt hi N)) fin (s, OneCpu.W f.adr)) : gateP T p (OneCpu.W f.adr) = some (efF f) := by
  unfold Speaks at w
  generalize ez : (s, OneCpu.W f.adr) = z at w
  have big := adr_big f
  cases w with
  | here h =>
    subst ez
    rcases h with h | ⟨ef, ga, _⟩
    · have := congrArg BitVec.toNat (show OneCpu.W f.adr = 0 from h)
      rw [OneCpu.W_nat (by omega)] at this
      have b : Solo.Parrot.base = 4194304 := rfl
      have z : (0 : Word).toNat = 0 := rfl
      omega
    · obtain ⟨f', e, a⟩ := F.gate_at ga
      cases adr_inj a; rw [← e]; exact ga
  | step k _ =>
    subst ez
    obtain ⟨y, k⟩ := k
    cases k with
    | go c _ =>
      have := F.below_ c
      rw [OneCpu.W_nat (by omega)] at this; omega
/-- **The compiled program is as `Library.lean` asks**, if it never ends: it can begin with an empty stack and zeros, every way leads to a call, and after a call it goes on, whatever the answer was -/
theorem Fits.able (F : Fits cf T l hi N p) (on : ∀ {A s}, ¬ Been T hi N p A (s, 0)) : Able l (Rt hi N) (Rt hi N) (Been T hi N p) := by
  obtain ⟨_, _, b7, b8, b9, c1, _⟩ := F.all
  refine ⟨fun a => Guest.ok_page b8 b9 c1, fun a => Guest.ok_page b8 b9 c1, fun s sp z => ?_, fun {A z} b => ?_, fun {A s s'} f {v} ⟨s0, t, B, g, to⟩ ok R => ?_⟩
  · refine ⟨s, _, ⟨sp, z⟩, ?_, .nil⟩
    have : Cp T p (mainB p) Ptrofs.zero = OneCpu.W mainA := by
      show Lower.W (Linked.base T (mainB p) + Linked.off T (mainB p) (Loads.before p (mainB p) (mainB p) (bvp Ptrofs.zero).toNat)) = _
      rw [show (bvp Ptrofs.zero).toNat = 0 by rw [show bvp Ptrofs.zero = 0#64 from bv_zero (n := 64)]; rfl, b7]; rfl
    rw [this]; exact .nil
  · obtain ⟨s0, t, B, g, to⟩ := b
    have L := (F.runs B g).2.1
    unfold Speaks at L
    induction L generalizing t with
    | @here z h =>
      rcases h with h | ⟨ef, ga, t', s', ou⟩
      · obtain ⟨z1, z2⟩ := z
        cases (show z2 = 0 from h)
        exact absurd ⟨s0, t, B, g, to⟩ on
      · obtain ⟨f, _, e⟩ := F.gate_at ga
        exact .here ⟨⟨s0, t, B, g, to⟩, ⟨f, e⟩, ou.which.1⟩
    | @step z a k ih =>
      obtain ⟨y, a⟩ := a
      have up : ∀ {x y}, Machine.Step (Rt hi N) (Rt hi N) (codeP T p) x y → Machine.Step (Rt hi N) (Rt hi N) (codeL l) x y := fun h => by cases h with | go c e => exact .go (F.code c) e
      refine .step ⟨y, up a⟩ fun y' g' => ?_
      have g' : Machine.Step (Rt hi N) (Rt hi N) (codeP T p) z y' := by
        cases a with
        | go c e =>
          cases g' with
          | go c' e' => cases (F.code c).symm.trans c'; exact .go c e'
      exact ih y' g' (t := t) (by have := g.snoc (.instr g'); rwa [show Eapp t E0 = t from List.append_nil t] at this) to
  · have w := (F.runs B g).2.1
    have ga := F.gate_is (s0 := s0) w
    exact ⟨s0, _, B, g.snoc (.world ga (.go f (F.at_gate B ga w) ok R)), .snoc f s to ok⟩
end

/-! ## From the behaviours of the compiled program to its calls -/
open Many.Library (evOf evs)
open MIR.Locks (Proto norm)
theorem split {X : List Ext} : ∀ {t t' : List event} {w}, EvT X w (t ++ t') → ∃ w1 w2, w = w1 ++ w2 ∧ EvT X w1 t ∧ EvT X w2 t'
  | [], _, w, h => ⟨[], w, rfl, .nil, h⟩
  | e :: t, t', w, h => by
    cases h with
    | cons a h => obtain ⟨w1, w2, rfl, b, c⟩ := split h; exact ⟨_ :: w1, w2, rfl, .cons a b, c⟩
/-- what the program shows, seen from the logic: the same events in a history that follows the protocol -/
theorem seen {σ : Type} {P : Proto σ} {t : trace} {beh : program_behavior} (E : Keeps P beh) (q : behavior_prefix t beh) : ∃ w, EvT exts w t ∧ P.Ok w := by
  have q := KernelRuns.seen_of q
  obtain ⟨T, rfl, k⟩ := E
  obtain ⟨n, rfl⟩ := q
  exact k n
theorem enc32 {n : Int} {a : Nat} (h : eventval.EVint (I n) = .EVint (I a)) (l : a < 4294967296) : n % 4294967296 = (a : Int) := by
  injection h with h
  have := congrArg (fun k => intOfZ (Lib.Integers.Int.unsigned k)) h
  rw [uI, uI] at this; omega
theorem low_lt (x : Word) : Many.Library.low x < 4294967296 := Nat.mod_lt _ (by decide)
/-- a call as an event of the logic: its arguments are the ones in the registers, modulo 2^32, and the answer is the same number -/
theorem call_ev {f : Fn} {s : Machine.St} {r : Nat} (ok : f.can r) {w} (h : EvT exts w [evC (f.call s r)]) : ∃ e, w = [e] ∧ norm e = evOf (f.call s r) ∧ 0 ≤ e.2.2 ∧ e.2.2 < 4294967296 := by
  cases h with
  | cons a h =>
    cases h
    rename_i ev
    obtain ⟨g, m, n, l, r0, e, ty, an⟩ := a
    obtain ⟨n1, xs, k⟩ := ev
    dsimp only at n l e an
    refine ⟨_, rfl, ?_⟩
    obtain ⟨f', _, rfl⟩ := List.mem_map.1 m
    injection e with e1 e2 e3
    subst n
    obtain rfl : f = f' := MIR.Cl.Lib.names_ne (f := f) (g := f') e1
    subst e3
    have l5 := low_lt (s.g 5)
    have l4 := low_lt (s.g 4)
    cases f with
    | get =>
      cases xs with
      | cons _ _ => cases l
      | nil =>
        have an : k = ansN MIR.i32 (.EVint (I r)) := an
        have ok : r < 256 := ok
        have : k = (r : Int) := by rw [an]; unfold ansN; dsimp only; rw [uI, w_i32]; split <;> omega
        subst this; exact ⟨rfl, by dsimp only; omega, by dsimp only; omega⟩
    | recv =>
      cases xs with
      | cons _ _ => cases l
      | nil =>
        have an : k = ansN MIR.u32 (.EVint (I r)) := an
        have ok : r < 2 ^ 32 := ok
        have : k = (r : Int) := by rw [an]; unfold ansN; dsimp only; rw [uI, w_u32]; omega
        subst this; exact ⟨rfl, by dsimp only; omega, by dsimp only; omega⟩
    | take =>
      cases xs with
      | cons _ _ => cases l
      | nil =>
        have an : k = ansN MIR.u32 (.EVint (I r)) := an
        have ok : r < 2 ^ 32 := ok
        have : k = (r : Int) := by rw [an]; unfold ansN; dsimp only; rw [uI, w_u32]; omega
        subst this; exact ⟨rfl, by dsimp only; omega, by dsimp only; omega⟩
    | whom =>
      cases xs with
      | cons _ _ => cases l
      | nil =>
        have an : k = ansN MIR.u32 (.EVint (I r)) := an
        have ok : r < 17 := ok
        have : k = (r : Int) := by rw [an]; unfold ansN; dsimp only; rw [uI, w_u32]; omega
        subst this; exact ⟨rfl, by dsimp only; omega, by dsimp only; omega⟩
    | hear =>
      cases xs with
      | cons _ _ => cases l
      | nil =>
        have an : k = ansN MIR.u32 (.EVint (I r)) := an
        have ok : r < 2 ^ 16 := ok
        have : k = (r : Int) := by rw [an]; unfold ansN; dsimp only; rw [uI, w_u32]; omega
        subst this; exact ⟨rfl, by dsimp only; omega, by dsimp only; omega⟩
    | knock =>
      cases xs with
      | nil => cases l
      | cons a xs => cases xs with
        | cons _ _ => cases l
        | nil =>
          have an : k = ansN MIR.u32 (.EVint (I r)) := an
          have ok : r = 0 ∨ r = 4 := ok
          have q : k = (r : Int) := by rw [an]; unfold ansN; dsimp only; rw [uI, w_u32]; omega
          have e2 : [eventval.EVint (I (Many.Library.low (s.g 5)))] = [.EVint (I a)] := e2
          injection e2 with e2
          have := enc32 e2.symm l5
          subst q
          refine ⟨?_, by dsimp only; omega, by dsimp only; omega⟩
          unfold norm; dsimp only [List.map]; rw [this]; rfl
    | only =>
      cases xs with
      | nil => cases l
      | cons a xs => cases xs with
        | cons _ _ => cases l
        | nil =>
          have an : k = ansN MIR.u32 (.EVint (I r)) := an
          have ok : r = 0 ∨ r = 4 := ok
          have q : k = (r : Int) := by rw [an]; unfold ansN; dsimp only; rw [uI, w_u32]; omega
          have e2 : [eventval.EVint (I (Many.Library.low (s.g 5)))] = [.EVint (I a)] := e2
          injection e2 with e2
          have := enc32 e2.symm l5
          subst q
          refine ⟨?_, by dsimp only; omega, by dsimp only; omega⟩
          unfold norm; dsimp only [List.map]; rw [this]; rfl
    | wait =>
      cases xs with
      | nil => cases l
      | cons a xs => cases xs with
        | cons _ _ => cases l
        | nil =>
          have an : k = ansN MIR.u32 (.EVint (I r)) := an
          have ok : r < 2 ^ 32 := ok
          have q : k = (r : Int) := by rw [an]; unfold ansN; dsimp only; rw [uI, w_u32]; omega
          have e2 : [eventval.EVint (I (Many.Library.low (s.g 5)))] = [.EVint (I a)] := e2
          injection e2 with e2
          have := enc32 e2.symm l5
          subst q
          refine ⟨?_, by dsimp only; omega, by dsimp only; omega⟩
          unfold norm; dsimp only [List.map]; rw [this]; rfl
    | exit =>
      cases xs with
      | cons _ _ => cases l
      | nil =>
        have an : k = 0 := an
        subst an; exact ⟨rfl, Int.le_refl _, (by decide : (0 : Int) < 4294967296)⟩
    | put =>
      cases xs with
      | nil => cases l
      | cons a xs => cases xs with
        | cons _ _ => cases l
        | nil =>
          have an : k = 0 := an
          have e2 : [eventval.EVint (I (Many.Library.low (s.g 5)))] = [.EVint (I a)] := e2
          injection e2 with e2
          have := enc32 e2.symm l5
          subst an
          refine ⟨?_, Int.le_refl _, (by decide : (0 : Int) < 4294967296)⟩
          unfold norm; dsimp only [List.map]; rw [this]; rfl
    | start =>
      cases xs with
      | nil => cases l
      | cons a xs => cases xs with
        | cons _ _ => cases l
        | nil =>
          have an : k = ansN MIR.u32 (.EVint (I r)) := an
          have ok : r < 100 := ok
          have q : k = (r : Int) := by rw [an]; unfold ansN; dsimp only; rw [uI, w_u32]; omega
          have e2 : [eventval.EVint (I (Many.Library.low (s.g 5)))] = [.EVint (I a)] := e2
          injection e2 with e2
          have := enc32 e2.symm l5
          subst q
          refine ⟨?_, by dsimp only; omega, by dsimp only; omega⟩
          unfold norm; dsimp only [List.map]; rw [this]; rfl
    | send =>
      cases xs with
      | nil => cases l
      | cons a xs => cases xs with
        | nil => cases l
        | cons b xs => cases xs with
          | cons _ _ => cases l
          | nil =>
            have an : k = ansN MIR.u32 (.EVint (I r)) := an
            have ok : r < 100 := ok
            have q : k = (r : Int) := by rw [an]; unfold ansN; dsimp only; rw [uI, w_u32]; omega
            have e2 : [eventval.EVint (I (Many.Library.low (s.g 5))), .EVint (I (Many.Library.low (s.g 4)))] = [.EVint (I a), .EVint (I b)] := e2
            injection e2 with e2 e4
            injection e4 with e4
            have h1 := enc32 e2.symm l5
            have h2 := enc32 e4.symm l4
            subst q
            refine ⟨?_, by dsimp only; omega, by dsimp only; omega⟩
            unfold norm; dsimp only [List.map]; rw [h1, h2]; rfl
/-- **The calls of the compiled program are the events of the logic's history** -/
theorem told {A : List Call} {t : trace} (h : Told A t) : ∀ {w}, EvT exts w t → w.map norm = evs A ∧ ∀ e ∈ w, 0 ≤ e.2.2 ∧ e.2.2 < 4294967296 := by
  induction h with
  | nil => intro w h; cases h; exact ⟨rfl, nofun⟩
  | snoc f s h ok ih =>
    intro w e
    obtain ⟨w1, w2, rfl, a, b⟩ := split e
    obtain ⟨x, rfl, n, l⟩ := call_ev ok b
    obtain ⟨i1, i2⟩ := ih a
    refine ⟨?_, fun e m => ?_⟩
    · rw [List.map_append, i1]
      show _ ++ [norm x] = List.map evOf _
      rw [List.map_append, n]; rfl
    · rcases List.mem_append.1 m with m | m
      · exact i2 e m
      · cases List.mem_singleton.1 m; exact l
section
variable {cf : Config.CompilerConfig} {T : List Place} {l : List Nat} {hi N : Nat} {p : X86.Asm.program} {σ : Type} {P : Proto σ}
/-- **A program that keeps to a protocol**: in the bytes `l` is compiled code that is as `Library.lean` asks, and its calls follow the protocol -/
structure Follows (P : Proto σ) (q : Many.Library.Prog) : Prop where
  dressed : Dressed head tail q.l
  able : Able q.l q.rd q.wr q.B
  ok : ∀ {A z}, q.B A z → P.Ok (evs A)
  bytes : q.l.all (fun x => decide (x < 256)) = true
theorem Fits.follows (F : Fits cf T l hi N p) (b : l.all (fun x => decide (x < 256)) = true) (pl : P.Plain) (E : ∀ {sh}, Fine sh → ∀ {beh}, program_behaves (Any.semantics cf io need sh N p) beh → Keeps P beh) : Follows P ⟨l, Rt hi N, Rt hi N, Been T hi N p⟩ := by
  refine ⟨dressed_is F.all.2.1.2.2.2.2, F.able fun {A s} ⟨s0, t, B, g, to⟩ => ?_, fun {A z} ⟨s0, t, B, g, to⟩ => ?_, b⟩
  · obtain ⟨_, _, e⟩ := F.runs B g
    obtain ⟨r, h⟩ := e rfl
    obtain ⟨_, e, _⟩ := E (shows_fine _) h
    cases e
  · obtain ⟨⟨beh, h, q⟩, _⟩ := F.runs B g
    obtain ⟨w, ev, S⟩ := seen (E (shows_fine _) h) q
    obtain ⟨a, b⟩ := told to ev
    rw [← a, pl S b]; exact S
end

/-! ## Modules that are compiled -/
abbrev mk (fs : List Cfrontend.Clight.function) : Cfrontend.Clight.program := progX fs exts 0
section
open StackBound (cost)
variable {σ : Type} {P : Proto σ} {M : TModule} {cf : Config.CompilerConfig} {H : Hints} {T : List Place} {l : List Nat} {hi N : Nat} {Tb : StackBound.Table}
/-- **From the logic to the bytes**: a module that keeps to a protocol as a Clight program, which `mk'` makes of its functions, compiled, with the check computed by Lean's kernel -/
theorem follows_with (mk' : List Cfrontend.Clight.function → Cfrontend.Clight.program) (V : KernelRuns.Sysv cf) (Vc : Conv cf) (pl : P.Plain) (K : ∀ {fs beh}, compileX halt M exts = some fs → program_behaves (Cfrontend.Clight.semantics2 io (mk' fs)) beh → Keeps P beh) (b : l.all (fun x => decide (x < 256)) = true)
    (c : KernelRuns.okR (fun p => fits T l hi N p && StackBound.check (cost Tb) need (N : Nat) p) (Guest.asmK cf H M exts mk') = true) : Follows P ⟨l, Rt hi N, Rt hi N, Been T hi N (Guest.asmByX cf H M exts mk')⟩ := by
  obtain ⟨ok, fs, c1, c2⟩ := Guest.asmByX_ok c
  rw [Bool.and_eq_true] at ok
  have st : AnyReturn.stills (Guest.asmByX cf H M exts mk') = true := by
    have := ok.1; unfold fits at this; rw [Bool.and_eq_true] at this; exact this.2
  have E : ∀ {sh}, Fine sh → ∀ {beh}, program_behaves (Any.semantics cf io need sh N (Guest.asmByX cf H M exts mk')) beh → Keeps P beh := fun {sh} F {beh} h => by
    have := (AnyReturn.any_iff F c2 ok.2 st fun beh h => by obtain ⟨_, rfl, _⟩ := K c1 h; exact trivial).1 h
    exact K c1 (asm_from c2 (fun hb t e => by subst e; obtain ⟨_, e, _⟩ := K c1 hb; cases e) this)
  exact (⟨ok.1, V, Vc, fun _ F _ h => .inr (let ⟨T, e, _⟩ := E F h; ⟨T, e⟩)⟩ : Fits cf T l hi N _).follows b pl E
/-- ... for a program without memory of its own (`keeps_clight`) -/
theorem follows_of (V : KernelRuns.Sysv cf) (Vc : Conv cf) (pl : P.Plain) (K : ∀ {fs beh}, compileX halt M exts = some fs → program_behaves (Cfrontend.Clight.semantics2 io (mk fs)) beh → Keeps P beh) (b : l.all (fun x => decide (x < 256)) = true)
    (c : KernelRuns.okR (fun p => fits T l hi N p && StackBound.check (cost Tb) need (N : Nat) p) (Guest.asmK cf H M exts mk) = true) : Follows P ⟨l, Rt hi N, Rt hi N, Been T hi N (Guest.asmByX cf H M exts mk)⟩ := follows_with mk V Vc pl K b c
end

/-! ## An assembler and a linker for such programs -/
/-- a table for the definitions `ds`, as `place` in Guest.lean -/
def place (p : X86.Asm.program) : Nat → Nat → Nat → List (ident × globdef X86.Asm.fundef Unit) → List Place
  | _, _, _, [] => []
  | i, a, d, x :: ds => match x.2 with
    | .Gfun (.Internal _) => let ls := (Loads.flat p (mainB p) (fun _ => 0) (fun _ _ => 0) (fun _ => 0) (posOfNat (i + 1))).map Guest.lenOf; (a, ls) :: place p (i + 1) (a + ls.sum) d ds
    | .Gfun (.External ef) => (((fns.find? fun f => decide (ef = efF f)).map Fn.adr).getD 0, []) :: place p (i + 1) a d ds
    | .Gvar v => let n := (intOfZ (init_data_list_size v.gvar_init)).toNat; (d, [n]) :: place p (i + 1) a ((d + n + 15) / 16 * 16) ds
def layout (p : X86.Asm.program) : List Place := place p 0 mainA dat p.prog_defs
/-- **The bytes**: the compiled program between the bytes of the library -/
def text (p : X86.Asm.program) (T : List Place) : List Nat := dress head tail ((Guest.text p T))
end GuestLib
#print axioms GuestLib.meets
#print axioms GuestLib.Fits.able
#print axioms GuestLib.follows_of
