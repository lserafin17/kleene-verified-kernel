-- SPDX-License-Identifier: LicenseRef-INRIA-CompCert
/-
  A program that the verified compiler has made, as the first program of the kernel: compiled code behind the start-up code and the system calls of `Hosted.lean`.

  The program may call two external functions, `con_get() -> i32` and `con_put(u8)`.  `layout` says where its functions and its static data (all zeros) go, and `text` is the list of bytes, start-up code, functions and all; both are computed in Lean, by the assembler of `Decode.lean`, so no other assembler and no linker is needed.
  `Fits` is a computed check for a program, a table and a list of bytes; nothing has to be known about how these were found.  Among other things Lean's kernel decodes the bytes and finds the instructions of the compiled program.

  `Fits.hosts`: if the check gives `true`, and the program never falls silent and never ends, then all holds that `Hosted.lean` asks of compiled code: so the whole image is a safe program on the machine of `Solo.lean` (`Hosts.safe`), and what it writes and reads is what the compiled program shows in CompCert's semantics (`Fits.runs`).  `GuestTty.lean` is the first example.
  `asmByX`: the result of the compiler for a module with external functions, as in `Succeeds.lean`.

  This file depends on code under INRIA's non-commercial license (see ../README.md).
-/
import KernelCpu
import Linked
import IOAsm
import Hosted
open Evaluate MIR.Cl
open CompCert4Lean CompCert4Lean.Common CompCert4Lean.Common.AST CompCert4Lean.Common.Events CompCert4Lean.Common.Values CompCert4Lean.Common.Memory CompCert4Lean.Common.Memtype CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Lib.Integers
open CompCert4Lean.Foundation.Numbers.Rocq.Coq (Z zOfInt intOfZ positive posToNat posOfNat)
open CompCert4Lean.X86.Asm (instruction regset)
open CompCert4Lean.Common.Behaviors (program_behaves behavior_prefix)
open AnyReturn (VSt VStep Any.semantics Fine)
open Machine Lower PlainCalls PlainWorld
open Linked (Place)
open Solo (View Safe Steps)
open Solo.Hosted (codeL codeL_in crt dat top getA putA mainA Ask Returned Ways Body Hosts Placed backTo gots puts)
set_option maxRecDepth 100000
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace Guest

/-! ## Compiling a module that calls external functions -/
/-- The assembly program made of the module `M` with the external functions `X`, where `mk` makes a whole Clight program of its functions.  (An empty program if compilation fails.) -/
def asmByX (cfg : Config.CompilerConfig) (H : Hints) (M : TModule) (X : List Ext) (mk : List Cfrontend.Clight.function → Cfrontend.Clight.program) : X86.Asm.program :=
  match compileX halt M X with
  | some fs => match run cfg H (mk fs) with | .OK tp => tp | .Error _ => { prog_defs := [], prog_public := [], prog_main := .xH }
  | none => { prog_defs := [], prog_public := [], prog_main := .xH }
/-- that Clight program, for `compiler_hints` -/
def clightByX (M : TModule) (X : List Ext) (mk : List Cfrontend.Clight.function → Cfrontend.Clight.program) : Cfrontend.Clight.program := mk ((compileX halt M X).getD [])
/-- the same in a form that the kernel can compute -/
noncomputable def asmK (cfg : Config.CompilerConfig) (H : Hints) (M : TModule) (X : List Ext) (mk : List Cfrontend.Clight.function → Cfrontend.Clight.program) : Errors.res X86.Asm.program :=
  match compileX halt M X with | some fs => runK cfg H (mk fs) | none => .Error []
/-- **If the kernel computes `true` for a check `f`**, then compilation succeeds, `asmByX` is its result, and it passes the check -/
theorem asmByX_ok {cfg : Config.CompilerConfig} {H : Hints} {M : TModule} {X : List Ext} {mk : List Cfrontend.Clight.function → Cfrontend.Clight.program} {f : X86.Asm.program → Bool}
    (h : KernelRuns.okR f (asmK cfg H M X mk) = true) : f (asmByX cfg H M X mk) = true ∧ ∃ fs, compileX halt M X = some fs ∧
      Driver.Compiler.transf_clight2_program false cfg (Prototype.selectionFor cfg) Prototype.inlineCfg H.ra H.en (mk fs) = .OK (asmByX cfg H M X mk) := by
  unfold asmK at h
  cases c : compileX halt M X with
  | none => rw [c] at h; cases h
  | some fs =>
    rw [c] at h
    rw [← run_eq] at h
    dsimp only at h
    cases e : run cfg H (mk fs) with
    | Error m => rw [e] at h; cases h
    | OK tp =>
      have q : asmByX cfg H M X mk = tp := by unfold asmByX; rw [c]; dsimp only; rw [e]
      rw [e] at h
      rw [q]
      exact ⟨h, fs, rfl, e⟩

/-! ## The two external functions, on numbers -/
def getF : external_function := .EF_external (cstr "con_get") (Ext.sg ⟨"con_get", [], .int MIR.i32⟩)
def putF : external_function := .EF_external (cstr "con_put") (Ext.sg ⟨"con_put", [.int MIR.u8], .unit⟩)
/-- each of them needs only its return address on the stack -/
def need : external_function → _root_.Int | .EF_external _ _ => 8 | _ => 0
/-- the number in the lower half of a register -/
def low32 (x : Word) : int := I (x.toNat % 2 ^ 32)
def getE (c : Nat) : event := .Event_syscall (cstr "con_get") [] (.EVint (I c))
def putE (n : int) : event := .Event_syscall (cstr "con_put") [.EVint n] (.EVint Int.zero)
/-- **What the functions in `crt` do at a call**: `con_get` returns a character, `con_put` shows edi; there has to be a return address that may be read -/
inductive SOut (rd : Word → Bool) : Outside
  | got {s s' : Machine.St} {c : Nat} : may rd 8 (s.g rsp) = true → c < 256 → Returned s s' (OneCpu.W c) → SOut rd getF s [getE c] s'
  | put {s s' : Machine.St} : may rd 8 (s.g rsp) = true → Returned s s' 0 → SOut rd putF s [putE (low32 (s.g 5))] s'
theorem get_put : getF ≠ putF := by unfold getF putF; intro e; injection e with e; exact absurd e (by decide +kernel)
theorem SOut.which {rd ef s t s'} (h : SOut rd ef s t s') : may rd 8 (s.g rsp) = true ∧ ((ef = getF ∧ ∃ c, t = [getE c] ∧ c < 256 ∧ Returned s s' (OneCpu.W c)) ∨ (ef = putF ∧ t = [putE (low32 (s.g 5))] ∧ Returned s s' 0)) := by
  cases h with
  | got m l r => exact ⟨m, .inl ⟨rfl, _, rfl, l, r⟩⟩
  | put m r => exact ⟨m, .inr ⟨rfl, rfl, r⟩⟩
/-- the page of data and stack is as it was; what else there may be belongs to others, and the program can't read it -/
def theirs (a : Word) : Bool := decide (a.toNat / 4096 ≠ dat / 4096)
theorem returned_is {s s' : Machine.St} {v : Word} (h : Returned s s' v) : OutsideNums.Returns theirs 8 s s.mem s' :=
  ⟨h.sp, h.g, fun a o _ => h.mem a (Classical.byContradiction fun n => absurd ((decide_eq_true n).symm.trans o) (by decide))⟩
/-- a function can return -/
theorem returns (s : Machine.St) (v : Word) : ∃ s', Returned s s' v :=
  ⟨{ s with g := fun r => if r = 0 then v else if r = rsp then s.g rsp + 8 else s.g r }, ⟨rfl, rfl, fun r m => by show (if r = 0 then v else if r = rsp then _ else _) = _; rw [if_neg (Solo.Hosted.saved_ne m).1, if_neg (Solo.Hosted.saved_ne m).2.2], fun _ _ => rfl⟩⟩
theorem bi_I (n : Nat) : bi (I n) = BitVec.ofNat 32 n := (bv_int_repr (n := 32) _).trans (BitVec.ofInt_natCast ..)
/-- the calling convention for these two -/
structure Conv (cf : Config.CompilerConfig) : Prop where
  get : X86.Conventions1.loc_arguments cf (ef_sig getF) = []
  put : X86.Conventions1.loc_arguments cf (ef_sig putF) = [.One (.R .DI)]
theorem conv : Conv Prototype.cfg := ⟨rfl, rfl⟩
/-- the external functions of the program are these two -/
def allOurs (p : X86.Asm.program) : Bool := p.prog_defs.all fun d => match d.2 with | .Gfun (.External ef) => decide (ef = getF ∨ ef = putF) | _ => true
theorem ours_is {p b ef} (h : allOurs p = true) (hf : Genv.find_funct_ptr (Ge p) b = some (.External ef)) : ef = getF ∨ ef = putF := by
  obtain ⟨id, m⟩ := Genv.find_funct_ptr_inversion _ _ _ _ _ hf
  exact of_decide_eq_true (List.all_eq_true.1 h _ m : decide _ = true)
/-- **`SOut` agrees with the semantics of external calls** -/
theorem meets [End] {cf : Config.CompilerConfig} (V : KernelRuns.Sysv cf) (Vc : Conv cf) {p : X86.Asm.program} (o : allOurs p = true) {rd wr : Word → Bool} (pg : ∀ a, rd a = true → a.toNat / 4096 = dat / 4096) {C : Values.block → ptrofs → Word} {tp N : Nat} (Zn : Zone rd wr tp N) {m0 : mem} {adr0 : Values.block → Word} :
    Meets cf io need (shows C) N (Ge p) rd wr C tp m0 adr0 (SOut rd) (fun _ => True) := by
  rintro adr _ ⟨t, L, rs, m⟩ s b ef t0 ⟨_, _, _, m0⟩ pc hf g _ R
  obtain ⟨et, room, args, v0, ha, hc⟩ := KernelRuns.ext_inv pc hf g
  cases (show t = true from et)
  have M := OutsideNums.outside_map Zn R
  have S := R.same
  have r5 : Holds adr (rs (.IR .RDI)) (s.g 5) := R.regs .RDI (by decide)
  have room' : AnyReturn.used L + (8 : Nat) ≤ N := by rcases ours_is o hf with rfl | rfl <;> exact room
  -- the return address may be read
  have ra : may rd 8 (s.g rsp) = true := by
    have sp : ((s.g rsp).toNat : _root_.Int) = tp - AnyReturn.used L - 8 := R.rsp_
    have u : 0 ≤ AnyReturn.used L := (used_pos R.inv).1
    have lo := Zn.low
    have := may_W (f := rd) 8 (s.g rsp).toNat fun j h => (Zn.own _ (by omega) (by omega)).1
    rwa [show W (s.g rsp).toNat = s.g rsp by simp] at this
  have fin : ∀ {t v s'}, Holds adr v (s'.g rax) → Returned s s' (s'.g 0) → external_call io ef (Genv.to_senv (Ge p)) args m t v m → X86.Asm.loc_external_result (ef_sig ef) = .One (.IR .RAX) →
      ∃ y, VStep cf io need (shows C) N (Ge p) ⟨true, L, rs, m⟩ t y ∧ y.m.nextblock = m.nextblock ∧ Num rd wr C tp N adr y s' := fun {t v s'} ax K hc one => by
    have K := returned_is K
    obtain ⟨b1, b2, b3⟩ := KernelRuns.back_regs V R K ax
    exact ⟨_, KernelRuns.ext_do pc hf V room ha hc one, rfl, OutsideNums.back_num Zn R (e := 8) (by decide) room' M S (fun _ _ _ => id) (fun _ _ => rfl) (fun a (h : theirs a = true) => Classical.byContradiction fun n => (of_decide_eq_true h : a.toNat / 4096 ≠ dat / 4096) (pg a (by cases e : rd a; exact absurd e n; rfl))) K b1 b2 b3⟩
  rcases ours_is o hf with rfl | rfl
  · -- `con_get`
    have ha' := KernelRuns.args_none Vc.get ha
    subst ha'
    constructor
    · obtain ⟨s', K⟩ := returns s (OneCpu.W 0)
      exact ⟨_, s', .got ra (by decide) K⟩
    · intro t s' ou
      rcases ou.which with ⟨_, ⟨_, c, rfl, lt, K⟩ | ⟨e, _⟩⟩
      · refine fin (v := .Vint (I c)) ?_ (by rw [K.ax]; exact K) (.intro [] m [] (.EVint (I c)) .evl_match_nil rfl trivial) rfl
        show (s'.g 0).setWidth 32 = bi (I c)
        rw [K.ax, bi_I]
        exact BitVec.eq_of_toNat_eq (by simp [OneCpu.W])
      · exact absurd e get_put
  · -- `con_put`
    have ha' := KernelRuns.args_one Vc.put ha
    subst ha'
    have hc : IOSem (cstr "con_put") _ (Genv.to_senv (Ge p)) [rs (.IR .RDI)] m t0 v0 m0 := hc
    generalize ev : rs (.IR .RDI) = v at hc ha r5
    generalize em : m0 = m0' at hc g
    cases hc with
    | intro args r get ty valid =>
    obtain ⟨n, rfl, rfl⟩ : ∃ n, args = [.EVint n] ∧ v = .Vint n := by
      cases get; rename_i hd tl; cases tl
      have hd : eventval_match _ _ .Tint v := hd
      cases hd; exact ⟨_, rfl, rfl⟩
    have en : low32 (s.g 5) = n := by
      have e : (s.g 5).setWidth 32 = bi n := r5
      refine bv_inj (n := 32) ((bi_I _).trans (Eq.trans ?_ e))
      exact BitVec.eq_of_toNat_eq (by simp)
    constructor
    · obtain ⟨s', K⟩ := returns s 0
      exact ⟨_, s', .put ra K⟩
    · intro t s' ou
      rcases ou.which with ⟨_, ⟨e, _⟩ | ⟨_, rfl, K⟩⟩
      · exact absurd e.symm get_put
      · refine fin (v := resV (ef_sig putF).sig_res (.EVint Int.zero)) trivial (by rw [K.ax]; exact K) ?_ rfl
        rw [en]
        have : IOSem (cstr "con_put") (ef_sig putF) (Genv.to_senv (Ge p)) [rs (.IR .RDI)] m [putE n] (resV (ef_sig putF).sig_res (.EVint Int.zero)) m := by rw [ev]; exact .intro _ _ _ (.EVint Int.zero) get rfl trivial
        exact this

/-! ## Where everything is: the check -/
/-- the function with which the program begins -/
def mainB (p : X86.Asm.program) : Values.block := (Genv.find_symbol (Ge p) p.prog_main).getD .xH
/-- static data are zeros -/
def zeros (p : X86.Asm.program) : Bool := p.prog_defs.all fun d => match d.2 with | .Gvar v => (match v.gvar_init with | [.Init_space _] => true | _ => false) | _ => true
/-- the external functions are where `crt` has them -/
def gatesOK (T : List Place) (p : X86.Asm.program) : Bool := (p.prog_defs.zip T).all fun x => match x.1.2 with | .Gfun (.External ef) => decide (x.2.1 = if ef = getF then getA else putA) | _ => true
/-- there is an entry for this external function -/
def hasF (T : List Place) (p : X86.Asm.program) (f : external_function) : Bool := (List.range T.length).any fun i => match Genv.find_funct_ptr (Ge p) (posOfNat (i + 1)) with | some (.External ef) => decide (ef = f) | _ => false
/-- the instructions of the compiled program, at the addresses of the table, are what the bytes `l` are when they are decoded -/
def codeOK (T : List Place) (l : List Nat) (p : X86.Asm.program) : Bool := (List.range T.length).all fun i =>
  let fb := posOfNat (i + 1)
  (Loads.flat p (mainB p) (Linked.base T) (Linked.off T) (Linked.adr T) fb).zipIdx.all fun (o, j) => decide (codeL l (OneCpu.W (Linked.base T fb + Linked.off T fb j)) = some (o, OneCpu.W (Linked.base T fb + Linked.off T fb (j + 1))))
/-- the bytes, by themselves -/
def bytesOK (l : List Nat) : Bool := decide (l.take 72 = crt) && decide (l.length ≤ 65536)
/-- **The check**: `T` says where the definitions of the program `p` are, `l` is the list of all bytes, static data end at `hi`, and the program needs `N` bytes of stack -/
def fits (T : List Place) (l : List Nat) (hi N : Nat) (p : X86.Asm.program) : Bool :=
  covered p && Loads.loadable p && allOurs p && Linked.fits T dat hi p && Linked.sepAll T && Linked.clear T top N && Linked.free T 0 && zeros p && gatesOK T p && hasF T p getF && hasF T p putF && codeOK T l p && bytesOK l &&
  decide (Linked.base T (mainB p) = mainA) && decide (dat + 8 ≤ hi) && decide (hi ≤ dat + 4096) && decide (N + 16 ≤ 4096) && AnyReturn.stills p
/-- **What is asked of a program** besides the check: whatever its return addresses show, it ends or always shows something again -/
structure Fits (cf : Config.CompilerConfig) (T : List Place) (l : List Nat) (hi N : Nat) (p : X86.Asm.program) : Prop where
  ok : fits T l hi N p = true
  sysv : KernelRuns.Sysv cf
  conv : Conv cf
  lively : ∀ sh, Fine sh → Lively cf io need sh N p
/-- the program would end at the address 0.  It must not: nothing is there -/
@[reducible] def fin : End := ⟨0⟩

/-! ## The compiled program behind `crt` -/
/-- these calls, in this order, are what has been shown -/
inductive Told : List Ask → trace → Prop
  | nil : Told [] E0
  | got {T t c} : Told T t → c < 256 → Told (T ++ [.got c]) (Eapp t [getE c])
  | put {T t} (x : Word) : Told T t → Told (T ++ [.put (x.toNat % 2 ^ 32)]) (Eapp t [putE (low32 x)])
section
variable (T : List Place) (l : List Nat) (hi N : Nat) (p : X86.Asm.program)
/-- what the compiled program may read and write -/
abbrev Rt : Word → Bool := Linked.okA top N dat hi
abbrev Cp : Values.block → ptrofs → Word := Loads.C p (mainB p) (Linked.base T) (Linked.off T)
noncomputable abbrev codeP : Code := Loads.code p (mainB p) (Linked.base T) (Linked.off T) (Linked.adr T)
noncomputable abbrev gateP : Word → Option external_function := Loads.gate p (Linked.base T)
/-- how it can begin -/
structure Begin (s : Machine.St) : Prop where
  sp : s.g rsp = OneCpu.W (top - 8)
  zero : ∀ j, j < 4096 → s.mem (OneCpu.W (dat + j)) = 0
/-- **The states of the compiled code**: those that the machine of `PlainWorld.lean` gets to, when it has shown the calls `A` -/
def Been (A : List Ask) (z : Machine.St × Word) : Prop := ∃ s0 t, Begin s0 ∧ CRun (Rt hi N) (Rt hi N) (codeP T p) (gateP T p) (SOut (Rt hi N)) (s0, Cp T p (mainB p) Ptrofs.zero) t z ∧ Told A t
end
section
variable {cf : Config.CompilerConfig} {T : List Place} {l : List Nat} {hi N : Nat} {p : X86.Asm.program}
theorem ok_page {a : Word} (b8 : dat + 8 ≤ hi) (b9 : hi ≤ dat + 4096) (c1 : N + 16 ≤ 4096) (h : Rt hi N a = true) : a.toNat / 4096 = dat / 4096 := by
  have h := of_decide_eq_true h
  have t : top = 4263936 := rfl
  have d : dat = 4259840 := rfl
  omega
theorem Fits.all (F : Fits cf T l hi N p) : (covered p = true ∧ Loads.loadable p = true ∧ allOurs p = true ∧ Linked.fits T dat hi p = true ∧ Linked.sepAll T = true ∧ Linked.clear T top N = true ∧ Linked.free T 0 = true) ∧
    (zeros p = true ∧ gatesOK T p = true ∧ hasF T p getF = true ∧ hasF T p putF = true ∧ codeOK T l p = true ∧ l.take 72 = crt ∧ l.length ≤ 65536) ∧ Linked.base T (mainB p) = mainA ∧ dat + 8 ≤ hi ∧ hi ≤ dat + 4096 ∧ N + 16 ≤ 4096 := by
  have := F.ok
  unfold fits bytesOK at this
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨a1, a2⟩, a4⟩, a5⟩, a6⟩, a7⟩, a8⟩, a9⟩, b1⟩, b2⟩, b3⟩, b4⟩, b5, b6⟩, b7⟩, b8⟩, b9⟩, c1⟩, _⟩ := this
  exact ⟨⟨a1, a2, a4, a5, a6, a7, a8⟩, ⟨a9, b1, b2, b3, b4, b5, b6⟩, b7, b8, b9, c1⟩
/-- **All that `PlainWorld.lean` asks for**, for each state in which the program can begin -/
theorem ready_of (a1 : covered p = true) (a2 : Loads.loadable p = true) (a5 : Linked.fits T dat hi p = true) (a6 : Linked.sepAll T = true) (a7 : Linked.clear T top N = true) (a8 : Linked.free T 0 = true) (a9 : zeros p = true) (b8 : dat + 8 ≤ hi) (b9 : hi ≤ dat + 4096) (c1 : N + 16 ≤ 4096) : ∃ m0, @Loads.Plan p (mainB p) (Linked.base T) (Linked.off T) (Linked.adr T) fin m0 top N (Rt hi N) (Rt hi N) (Linked.room T) ∧ ∀ {s}, Begin s →
    @Ready fin (Rt hi N) (Rt hi N) p (mainB p) top N (Loads.sym p (Linked.adr T)) (Loads.ent p (mainB p) (Linked.base T) (Linked.off T)) (Cp T p) (codeP T p) (gateP T p) m0 (Linked.adr T) s := by
  letI := fin
  obtain ⟨m0, hm⟩ := Loads.has_memory a2
  obtain ⟨sb, hs⟩ := Loads.main_there a2
  have mb : mainB p = sb := by unfold mainB; rw [hs]; rfl
  have P := Linked.plan_of a5 a6 a7 a2 hm hs (by unfold top; omega) (by decide) a8
  subst mb
  refine ⟨m0, P, fun {s} B => ?_⟩
  have D : Same (Linked.adr T) m0 s.mem := Linked.shown_same a5 a2 hm fun c v h => by
    obtain ⟨id, _, q, e⟩ := Linked.at_def a5 h
    unfold Linked.fitD at q
    simp only [Bool.and_eq_true, decide_eq_true_eq] at q
    obtain ⟨⟨⟨_, q1⟩, q2⟩, q3⟩ := q
    have z := List.all_eq_true.1 a9 _ (List.mem_of_getElem? e)
    dsimp only at z
    split at z
    · rename_i n ei
      rw [ei] at q1 ⊢
      refine ⟨fun j hj => ?_, trivial⟩
      have sz : (intOfZ (init_data_list_size [.Init_space n])).toNat = (intOfZ n).toNat := by
        show (intOfZ (Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.add (Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.max n .Z0) .Z0)).toNat = _
        have z0 : intOfZ .Z0 = 0 := rfl
        rw [Lower.zadd]
        unfold Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.max; split <;> (simp only [z0] at *; omega)
      rw [sz] at q1
      unfold Place.top at q3
      rw [q1] at q3
      simp only [List.sum_cons, List.sum_nil] at q3
      unfold Linked.base
      have := B.zero ((Linked.tb T c).1 + j - dat) (by omega)
      rwa [show dat + ((Linked.tb T c).1 + j - dat) = (Linked.tb T c).1 + j by omega] at this
    · cases z
  obtain ⟨Lo, Me, Ga⟩ := Loads.load_in a1 a2 hm P (.inl rfl) D
  refine ⟨hs, hm, Lo, Me, Ga, ?_, ?_⟩
  · rw [B.sp, OneCpu.W_nat (by decide)]
  · -- the last word of the page is 0
    rw [B.sp]
    have z : ∀ j, j < 8 → s.mem (OneCpu.W (top - 8 + j)) = 0 := fun j h => by have := B.zero (4088 + j) (by omega); rwa [show dat + (4088 + j) = top - 8 + j by unfold dat top; omega] at this
    have r : ∀ n j, j + n ≤ 8 → rdN s.mem n (OneCpu.W (top - 8 + j)) = 0 := fun n => by
      induction n with
      | zero => exact fun _ _ => rfl
      | succ n ih => intro j h; unfold rdN; rw [z j (by omega), show OneCpu.W (top - 8 + j) + 1 = OneCpu.W (top - 8 + (j + 1)) from OneCpu.W_add _ 1, ih (j + 1) (by omega)]; rfl
    show BitVec.ofNat 64 (rdN s.mem 8 (OneCpu.W (top - 8))) = 0
    rw [show rdN s.mem 8 (OneCpu.W (top - 8)) = 0 from r 8 0 (by omega)]; rfl
theorem Fits.ready (F : Fits cf T l hi N p) : ∃ m0, @Loads.Plan p (mainB p) (Linked.base T) (Linked.off T) (Linked.adr T) fin m0 top N (Rt hi N) (Rt hi N) (Linked.room T) ∧ ∀ {s}, Begin s →
    @Ready fin (Rt hi N) (Rt hi N) p (mainB p) top N (Loads.sym p (Linked.adr T)) (Loads.ent p (mainB p) (Linked.base T) (Linked.off T)) (Cp T p) (codeP T p) (gateP T p) m0 (Linked.adr T) s := by
  obtain ⟨⟨a1, a2, a4, a5, a6, a7, a8⟩, ⟨a9, b1, b2, b3, b4, b5, b6⟩, b7, b8, b9, c1⟩ := F.all
  exact ready_of a1 a2 a5 a6 a7 a8 a9 b8 b9 c1
/-- what it has shown is the beginning of a behaviour, it gets to the next call or to its end, and at the end the program ends in CompCert's semantics too -/
theorem Fits.runs (F : Fits cf T l hi N p) {s t z} (B : Begin s) (g : CRun (Rt hi N) (Rt hi N) (codeP T p) (gateP T p) (SOut (Rt hi N)) (s, Cp T p (mainB p) Ptrofs.zero) t z) :
    (∃ beh, program_behaves (Any.semantics cf io need (shows (Cp T p)) N p) beh ∧ behavior_prefix t beh) ∧ @Speaks (Rt hi N) (Rt hi N) (codeP T p) (gateP T p) (SOut (Rt hi N)) fin z ∧
    (z.2 = 0 → ∃ r, program_behaves (Any.semantics cf io need (shows (Cp T p)) N p) (.Terminates t r)) := by
  letI := fin
  obtain ⟨m0, P, R⟩ := F.ready
  obtain ⟨a, b, c⟩ := on_ready (R B) F.all.1.1 (F.lively _ (shows_fine _)) (meets F.sysv F.conv F.all.1.2.2.1 (fun _ => ok_page F.all.2.2.2.1 F.all.2.2.2.2.1 F.all.2.2.2.2.2) P.zone) (fun _ _ _ => trivial) g
  exact ⟨a, b, fun e => let ⟨r, h, _⟩ := c e; ⟨r, h⟩⟩
theorem pos_block (b : Values.block) : posOfNat (posToNat b - 1 + 1) = b := by
  have := CompCert4Lean.Foundation.Numbers.Rocq.Coq.posToNat_positive b
  exact CompCert4Lean.Foundation.Numbers.Rocq.Coq.posToNat_injective (by rw [CompCert4Lean.Foundation.Numbers.Rocq.Coq.posToNat_posOfNat (by omega)]; omega)
/-- **The bytes are the instructions of the compiled program** -/
theorem code_of (a2 : Loads.loadable p = true) (a5 : Linked.fits T dat hi p = true) (b4 : codeOK T l p = true) {m0 : mem} (P : @Loads.Plan p (mainB p) (Linked.base T) (Linked.off T) (Linked.adr T) fin m0 top N (Rt hi N) (Rt hi N) (Linked.room T)) {a x} (h : codeP T p a = some x) : codeL l a = some x := by
  letI := fin
  obtain ⟨sb, hs⟩ := Loads.main_there a2
  have mb : mainB p = sb := by unfold mainB; rw [hs]; rfl
  obtain ⟨fb, j, rfl, lt⟩ := Loads.code_no h
  have e := Loads.code_is P (Loads.bodies a2).2 (fb := fb) (j := j) (List.getElem?_eq_getElem lt)
  cases (show codeP T p _ = _ from e).symm.trans h
  have ne := Loads.flat_body lt
  have t := (Linked.at_fun a5 (mb ▸ hs) ne).1
  have i := (List.getElem?_eq_some_iff.1 t).1
  have c := List.all_eq_true.1 b4 (posToNat fb - 1) (List.mem_range.2 i)
  dsimp only at c
  rw [pos_block] at c
  exact of_decide_eq_true (List.all_eq_true.1 c ((Loads.flat p (mainB p) (Linked.base T) (Linked.off T) (Linked.adr T) fb)[j], j) (List.mem_zipIdx_iff_getElem?.2 (by simp [lt])))
theorem Fits.code (F : Fits cf T l hi N p) {a x} (h : codeP T p a = some x) : codeL l a = some x := by
  obtain ⟨_, P, _⟩ := F.ready
  obtain ⟨⟨_, a2, _, a5, _⟩, ⟨_, _, _, _, b4, _⟩, _⟩ := F.all
  exact code_of a2 a5 b4 P h
/-- where the external functions are -/
theorem Fits.gate_at (F : Fits cf T l hi N p) {a ef} (h : gateP T p a = some ef) : ef = getF ∧ a = OneCpu.W getA ∨ ef = putF ∧ a = OneCpu.W putA := by
  obtain ⟨⟨_, _, a4, a5, _⟩, ⟨_, b1, _⟩, _⟩ := F.all
  obtain ⟨b, rfl, hf⟩ := Loads.gate_no h
  obtain ⟨id, e', _, e⟩ := Linked.at_def a5 (Linked.fun_def hf)
  have g := List.all_eq_true.1 b1 ((id, .Gfun (.External ef)), Linked.tb T b) (List.mem_of_getElem? (i := posToNat b - 1) (List.getElem?_zip_eq_some.2 ⟨e, e'⟩))
  have g : (Linked.tb T b).1 = if ef = getF then getA else putA := of_decide_eq_true g
  rcases ours_is a4 hf with rfl | rfl
  · rw [if_pos rfl] at g; exact .inl ⟨rfl, congrArg _ g⟩
  · rw [if_neg get_put.symm] at g; exact .inr ⟨rfl, congrArg _ g⟩
theorem Fits.gate_is (F : Fits cf T l hi N p) : gateP T p (OneCpu.W getA) = some getF ∧ gateP T p (OneCpu.W putA) = some putF := by
  letI := fin
  obtain ⟨m0, P, R⟩ := F.ready
  obtain ⟨_, ⟨_, _, b2, b3, _⟩, _⟩ := F.all
  have key : ∀ f, hasF T p f = true → ∃ a, gateP T p a = some f := fun f h => by
    unfold hasF at h
    obtain ⟨i, _, h⟩ := List.any_eq_true.1 h
    split at h
    · rename_i ef hf
      cases of_decide_eq_true h
      -- any state will do
      refine ⟨OneCpu.W (Linked.base T (posOfNat (i + 1))), ?_⟩
      have ex : ∃ x : Values.block × external_function, OneCpu.W (Linked.base T (posOfNat (i + 1))) = Lower.W (Linked.base T x.1) ∧ Genv.find_funct_ptr (Ge p) x.1 = some (.External x.2) := ⟨(_, _), rfl, hf⟩
      show Loads.gate p (Linked.base T) _ = _
      unfold Loads.gate
      rw [dif_pos ex]
      obtain ⟨c, d⟩ := Classical.choose_spec ex
      exact congrArg some (P.gates _ _ _ _ hf d c).symm
    · cases h
  obtain ⟨a, ga⟩ := key _ b2
  obtain ⟨b, gb⟩ := key _ b3
  constructor
  · rcases F.gate_at ga with ⟨_, rfl⟩ | ⟨e, _⟩
    · exact ga
    · exact absurd e get_put
  · rcases F.gate_at gb with ⟨e, _⟩ | ⟨_, rfl⟩
    · exact absurd e.symm get_put
    · exact gb
/-- at a call the return address may be read -/
theorem Fits.at_gate (F : Fits cf T l hi N p) {s0 s : Machine.St} {a : Word} {ef} (B : Begin s0) (ga : gateP T p a = some ef) (w : @Speaks (Rt hi N) (Rt hi N) (codeP T p) (gateP T p) (SOut (Rt hi N)) fin (s, a)) : may (Rt hi N) 8 (s.g rsp) = true := by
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
/-- **The compiled program is as `Hosted.lean` asks**, in all bytes `l'` that contain its instructions where the check has found them, if it never ends: it can begin with an empty stack and zeros, every way leads to a call, and after a call it goes on, whatever the answer was -/
theorem Fits.body (F : Fits cf T l hi N p) (on : ∀ {A s}, ¬ Been T hi N p A (s, 0)) {l' : List Nat} (up' : ∀ {a x}, codeP T p a = some x → codeL l' a = some x) : Body l' (Rt hi N) (Rt hi N) (Been T hi N p) := by
  obtain ⟨_, ⟨_, _, _, _, _, b5, b6⟩, b7, b8, b9, c1⟩ := F.all
  refine ⟨fun a => ok_page b8 b9 c1, fun a => ok_page b8 b9 c1, fun s sp z => ?_, fun {A z} b => ?_, fun {A s s' c} ⟨s0, t, B, g, to⟩ lt R => ?_, fun {A s s'} ⟨s0, t, B, g, to⟩ R => ?_⟩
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
      · refine .here ⟨⟨s0, t, B, g, to⟩, ?_, ou.which.1⟩
        rcases F.gate_at ga with ⟨_, e⟩ | ⟨_, e⟩
        · exact .inl e
        · exact .inr e
    | @step z a k ih =>
      obtain ⟨y, a⟩ := a
      have up : ∀ {x y}, Machine.Step (Rt hi N) (Rt hi N) (codeP T p) x y → Machine.Step (Rt hi N) (Rt hi N) (codeL l') x y := fun h => by cases h with | go c e => exact .go (up' c) e
      refine .step ⟨y, up a⟩ fun y' g' => ?_
      have g' : Machine.Step (Rt hi N) (Rt hi N) (codeP T p) z y' := by
        cases a with
        | go c e =>
          cases g' with
          | go c' e' => cases (up' c).symm.trans c'; exact .go c e'
      exact ih y' g' (t := t) (by have := g.snoc (.instr g'); rwa [show Eapp t E0 = t from List.append_nil t] at this) to
  · have w := (F.runs B g).2.1
    refine ⟨s0, _, B, g.snoc (.world F.gate_is.1 (.got ?_ lt R)), .got to lt⟩
    exact F.at_gate B F.gate_is.1 w
  · have w := (F.runs B g).2.1
    exact ⟨s0, _, B, g.snoc (.world F.gate_is.2 (.put (F.at_gate B F.gate_is.2 w) R)), .put _ to⟩
/-- ... also behind `crt` -/
theorem Fits.hosts (F : Fits cf T l hi N p) (on : ∀ {A s}, ¬ Been T hi N p A (s, 0)) : Hosts l (Rt hi N) (Rt hi N) (Been T hi N p) :=
  { F.body on F.code with begins := F.all.2.1.2.2.2.2.2.1, len := F.all.2.1.2.2.2.2.2.2 }
/-- the functions are behind the first 72 bytes -/
def high (T : List Place) : Bool := T.all fun x => x.2.isEmpty || decide (mainA ≤ x.1) && decide (x.1 + x.2.sum < 2 ^ 64)
/-- **The instructions are the same in all bytes that agree with `l` behind the first 72** -/
theorem Fits.far (F : Fits cf T l hi N p) (h : high T = true) {l' : List Nat} (e : ∀ j x, 72 ≤ j → l[j]? = some x → l'[j]? = some x) {a x} (c : codeP T p a = some x) : codeL l' a = some x := by
  have low : mainA ≤ a.toNat := by
    obtain ⟨⟨_, a2, _, a5, _⟩, _⟩ := F.all
    obtain ⟨sb, hs⟩ := Loads.main_there a2
    have mb : mainB p = sb := by unfold mainB; rw [hs]; rfl
    obtain ⟨fb, j, rfl, lt⟩ := Loads.code_no c
    have ne := Loads.flat_body lt
    obtain ⟨t, le, _⟩ := Linked.at_fun a5 (mb ▸ hs) ne
    have := List.all_eq_true.1 h _ (List.mem_of_getElem? t)
    rw [Loads.flat_size ((Loads.bodies a2).2 fb), ← le] at lt
    have hs : Linked.off T fb j ≤ (Linked.tb T fb).2.sum := by
      unfold Linked.off
      conv => rhs; rw [← List.take_append_drop j (Linked.tb T fb).2, List.sum_append]
      exact Nat.le_add_right _ _
    rw [Bool.or_eq_true, Bool.and_eq_true] at this
    rcases this with z | ⟨a, b⟩
    · rw [List.isEmpty_iff.1 z] at lt; cases lt
    · have a := of_decide_eq_true a; have b := of_decide_eq_true b
      show mainA ≤ (OneCpu.W (Linked.base T fb + Linked.off T fb j)).toNat
      unfold Linked.base
      rw [OneCpu.W_nat (by omega)]; omega
  have c := F.code c
  have hm : mainA = Solo.Parrot.base + 72 := rfl
  unfold codeL at c ⊢
  rw [if_pos (by omega)] at c ⊢
  split at c
  · rename_i o n d
    rw [Decode.decode_more d fun j x k => ?_]
    · exact c
    · split at k
      · rename_i j15; rw [if_pos j15]; exact e _ _ (by omega) k
      · cases k
  · cases c
end

/-! ## An assembler and a linker for such programs -/
/-- how many bytes an instruction takes; jumps in their long form -/
def lenOf (o : Op) : Nat := (Decode.enc [] 0 (match o with | .imm .q _ v => if v.toNat < 2 ^ 31 then 7 else 10 | _ => 100) (.op o)).length
/-- a table for the definitions `ds`, which are those from number `i` on: functions one behind the other from `a` on, data from `d` on -/
def place (p : X86.Asm.program) : Nat → Nat → Nat → List (ident × globdef X86.Asm.fundef Unit) → List Place
  | _, _, _, [] => []
  | i, a, d, x :: ds => match x.2 with
    | .Gfun (.Internal _) => let ls := (Loads.flat p (mainB p) (fun _ => 0) (fun _ _ => 0) (fun _ => 0) (posOfNat (i + 1))).map lenOf; (a, ls) :: place p (i + 1) (a + ls.sum) d ds
    | .Gfun (.External ef) => (if ef = getF then getA else putA, []) :: place p (i + 1) a d ds
    | .Gvar v => let n := (intOfZ (init_data_list_size v.gvar_init)).toNat; (d, [n]) :: place p (i + 1) a ((d + n + 15) / 16 * 16) ds
def layout (p : X86.Asm.program) : List Place := place p 0 mainA dat p.prog_defs
/-- where static data end -/
def dataEnd (p : X86.Asm.program) (T : List Place) : Nat := (p.prog_defs.zip T).foldl (fun n x => match x.1.2 with | .Gvar _ => max n x.2.top | _ => n) (dat + 8)
/-- **The bytes**: `crt`, and behind it the instructions of the compiled program -/
def text (p : X86.Asm.program) (T : List Place) : List Nat := crt ++ (List.range T.length).flatMap fun i =>
  let fb := posOfNat (i + 1)
  (Loads.flat p (mainB p) (Linked.base T) (Linked.off T) (Linked.adr T) fb).zipIdx.flatMap fun (o, j) => Decode.enc [] (Linked.base T fb + Linked.off T fb j) (Linked.base T fb + Linked.off T fb (j + 1)) (.op o)
open Lean Lean.Elab Lean.Elab.Command Lean.Meta in
/-- `numbers n : t := e` works out `e` and defines `n` as the result, written with plain numbers.  Nothing depends on how it was found: `Fits` looks at it again -/
elab "numbers " n:ident " : " t:term " := " e:term : command => liftTermElabM do
  let T ← instantiateMVars (← Term.elabType t)
  let q ← Term.elabTermEnsuringType (← `(Lean.toExpr ($e : $t))) (some (mkConst ``Expr))
  Term.synthesizeSyntheticMVarsNoPostponing
  let v ← unsafe evalExpr Expr (mkConst ``Expr) (← instantiateMVars q)
  let v := v.replace fun x => if x.isAppOfArity ``OfNat.ofNat 3 then some x.appFn!.appArg! else none
  addAndCompile (.defnDecl { name := (← getCurrNamespace) ++ n.getId, levelParams := [], type := T, value := v, hints := .abbrev, safety := .safe })
end Guest
#print axioms Guest.meets
#print axioms Guest.Fits.hosts
#print axioms Guest.asmByX_ok
