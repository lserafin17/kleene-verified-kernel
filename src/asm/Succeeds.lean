-- SPDX-License-Identifier: LicenseRef-INRIA-CompCert
/-
  That compilation succeeds, proved for given programs by letting Lean's kernel run the compiler.
  This file depends on code under INRIA's non-commercial license (see ../README.md).

  The theorems of `AsmLink.lean` hold for the assembly program "if compilation succeeds", with any
  heuristics.  So the heuristics can be a table with their answers for one program, worked out
  beforehand by the library's own ones (`compiler_hints`), and the kernel has to run only the compiler
  itself, which checks these answers.  `asmBy` is then the assembly program, and `asmBy_ok` says that it
  is what the compiler makes of the module, if a computation gives `true`.

  Main result: `asmBy_ok`.  Applications in `Runs.lean`, and pass by pass (`Stages.lean`) in `KernelCompiled.lean`.
-/
import EvalCompiler
import ClightMain
import CompCert4Lean.Prototype.Pipeline
open Lean Meta Elab Command CompCert4Lean CompCert4Lean.Common.Errors
open CompCert4Lean.Foundation.Numbers.Rocq.Coq (positive posToNat)
set_option linter.unusedVariables false

/-! ## Writing values of the compiler's types as terms -/
deriving instance ToExpr for Foundation.Numbers.Rocq.Coq.Numbers.BinNums.positive
deriving instance ToExpr for Foundation.Numbers.Rocq.Coq.Numbers.BinNums.Z
instance {bits : Nat} : ToExpr (Lib.Integers.WordCore.Word bits) where
  toExpr w := mkApp2 (mkConst ``Lib.Integers.WordCore.repr) (toExpr bits) (toExpr w.intval)
  toTypeExpr := mkApp (mkConst ``Lib.Integers.WordCore.Word) (toExpr bits)
deriving instance ToExpr for Foundation.RocqString.Rocq.Coq.Strings.String.string
deriving instance ToExpr for Lib.Floats.float
deriving instance ToExpr for Lib.Floats.float32
deriving instance ToExpr for Common.AST.typ
deriving instance ToExpr for Common.AST.xtype
deriving instance ToExpr for Common.AST.calling_convention
deriving instance ToExpr for Common.AST.signature
deriving instance ToExpr for Common.AST.memory_chunk
deriving instance ToExpr for Common.AST.external_function
deriving instance ToExpr for Common.AST.builtin_arg
deriving instance ToExpr for Common.AST.builtin_res
deriving instance ToExpr for Lib.Integers.comparison
deriving instance ToExpr for X86.Op.condition
deriving instance ToExpr for X86.Op.addressing
deriving instance ToExpr for X86.Op.operation
deriving instance ToExpr for X86.Machregs.mreg
deriving instance ToExpr for Backend.Locations.slot
deriving instance ToExpr for Backend.Locations.loc
deriving instance ToExpr for Sum
instance : ToExpr Backend.LTL.node := inferInstanceAs (ToExpr Foundation.Numbers.Rocq.Coq.Numbers.BinNums.positive)
deriving instance ToExpr for Backend.LTL.instruction
deriving instance ToExpr for Lib.Maps.PTree.tree'
deriving instance ToExpr for Lib.Maps.PTree.tree
instance : ToExpr Backend.LTL.bblock := inferInstanceAs (ToExpr (List Backend.LTL.instruction))
instance : ToExpr Backend.LTL.code := inferInstanceAs (ToExpr (Lib.Maps.PTree.tree Backend.LTL.bblock))
deriving instance ToExpr for Backend.LTL.function

namespace Evaluate
/-! ## The heuristics as a table -/
def numI (n : Lib.Integers.int) : Nat := (Foundation.Numbers.Rocq.Coq.intOfZ (Lib.Integers.Int.unsigned n)).toNat
def numL (n : Lib.Integers.int64) : Nat := (Foundation.Numbers.Rocq.Coq.intOfZ (Lib.Integers.Int64.unsigned n)).toNat
def numZ (n : Foundation.Numbers.Rocq.Coq.Z) : Nat := (Foundation.Numbers.Rocq.Coq.intOfZ n).natAbs
/-- some of the constants in an instruction -/
def constsR : Backend.RTL.instruction → List Nat
  | .Iop (.Ointconst n) _ _ _ => [numI n] | .Iop (.Olongconst n) _ _ _ => [numL n]
  | .Iop (.Olea (.Aindexed o)) _ _ _ => [numZ o] | .Iop (.Oaddlimm n) _ _ _ => [numL n]
  | .Iload _ (.Aindexed o) _ _ _ => [numZ o] | .Istore _ (.Aindexed o) _ _ _ => [numZ o]
  | .Icall _ (.inr i) _ _ _ => [posToNat i]
  | _ => []
/-- a fingerprint of a function, to find its entry among the hints -/
def keyR (f : Backend.RTL.function) : List Nat :=
  posToNat f.fn_entrypoint :: f.fn_params.map posToNat ++
    (Lib.Maps.PTree.elements f.fn_code).flatMap fun p => posToNat p.1 :: (Backend.RTL.successors_instr p.2).map posToNat ++ (
      match p.2 with
      | .Iop _ as d _ => 1 :: posToNat d :: as.map posToNat
      | .Iload _ _ as d _ => 2 :: posToNat d :: as.map posToNat
      | .Istore _ _ as d _ => 3 :: posToNat d :: as.map posToNat
      | .Icall _ _ as d _ => 4 :: posToNat d :: as.map posToNat
      | _ => [0]) ++ constsR p.2
def keyL (f : Backend.LTL.function) : List Nat :=
  posToNat f.fn_entrypoint :: (Lib.Maps.PTree.elements f.fn_code).flatMap fun p =>
    posToNat p.1 :: p.2.length :: (Backend.LTL.successors_block p.2).map posToNat
/-- What the compiler takes from its heuristics: for each function the result of register allocation,
    and the order of the blocks.  Both are checked by the compiler, not trusted. -/
structure Hints where
  alloc : List (List Nat × Backend.LTL.function)
  order : List (List Nat × List positive)
  deriving ToExpr
/-- the entry with key `k` -/
def look {A : Type} (k : List Nat) : List (List Nat × A) → Option A
  | [] => none
  | (k', a) :: l => if k == k' then some a else look k l
def Hints.ra (H : Hints) : Backend.Allocation.RegallocOracle := fun f =>
  match look (keyR f) H.alloc with | some g => .OK g | none => .Error []
def Hints.en (H : Hints) : Backend.Linearize.EnumerationService := fun f => (look (keyL f) H.order).getD []

def onOK {A B : Type} (x : res A) (f : A → res B) : res B := match x with | .OK p => f p | .Error e => .Error e
def isOK {A : Type} : res A → Bool | .OK _ => true | .Error _ => false
/-- the passes before register allocation -/
def prefixR (cfg : Config.CompilerConfig) (p : Cfrontend.Clight.program) : res Backend.RTL.program :=
  onOK (Cfrontend.Cshmgen.transl_program p) fun p => onOK (Cfrontend.Cminorgen.transl_program p) fun p =>
  onOK (Backend.Selection.sel_program cfg (Prototype.selectionFor cfg) p) fun p => onOK (Backend.RTLgen.transl_program p) fun p =>
  let p := if Driver.Compopts.optim_tailcalls cfg then Backend.Tailcall.transf_program cfg p else p
  onOK (Backend.Inlining.transf_program Prototype.inlineCfg p) fun p =>
  let p := Backend.Renumber.transf_program p
  let p := if Driver.Compopts.optim_constprop cfg then Backend.Renumber.transf_program (Backend.Constprop.transf_program false cfg p) else p
  onOK (if Driver.Compopts.optim_CSE cfg then Backend.CSE.transf_program cfg p else .OK p) fun p =>
  onOK (if Driver.Compopts.optim_redundancy cfg then Backend.Deadcode.transf_program cfg p else .OK p)
  Backend.Unusedglob.transform_program
/-- run the library's own register allocator and block ordering, and record what they say -/
def hintsFor (cfg : Config.CompilerConfig) (p : Cfrontend.Clight.program) : Except String Hints := do
  match prefixR cfg p with
  | .Error _ => throw "a pass before register allocation failed"
  | .OK r =>
    let fs := r.prog_defs.filterMap fun d => match d.2 with | .Gfun (.Internal f) => some f | _ => none
    let al ← fs.mapM fun f => match Allocator.regalloc cfg {} f with
      | .OK g => pure (keyR f, g) | .Error _ => throw "register allocation failed"
    return { alloc := al, order := al.map fun a => let g := Backend.Tunneling.tunnel_function a.2; (keyL g, Prototype.enumeration g) }

/-- `compiler_hints H := cfg, p` defines `H : Hints` as a literal: what the heuristics say for program `p` -/
elab "compiler_hints " n:ident " := " cfg:term ", " p:term : command => liftTermElabM do
  let e ← Term.elabTermEnsuringType (← `(hintsFor $cfg $p)) (some (mkApp2 (mkConst ``Except [.zero, .zero]) (mkConst ``String) (mkConst ``Hints)))
  Term.synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  match ← unsafe evalExpr (Except String Hints) (← inferType e) e with
  | .error m => throwError m
  | .ok H =>
    let name := (← getCurrNamespace) ++ n.getId
    addAndCompile (.defnDecl { name, levelParams := [], type := mkConst ``Hints, value := toExpr H, hints := .abbrev, safety := .safe })


/-! ## The theorem -/
open MIR.Cl (TModule compile halt)
/-- the compiler, as `AsmPrint.lean` runs it for the tests, but with the heuristics from a table -/
def run (cfg : Config.CompilerConfig) (H : Hints) (p : Cfrontend.Clight.program) : res X86.Asm.program :=
  Driver.Compiler.transf_clight2_program false cfg (Prototype.selectionFor cfg) Prototype.inlineCfg H.ra H.en p
/-- the same for the kernel -/
noncomputable def runK (cfg : Config.CompilerConfig) (H : Hints) (p : Cfrontend.Clight.program) : res X86.Asm.program :=
  Driver.Compiler.transf_clight2_program.ev false cfg (Prototype.selectionFor cfg) Prototype.inlineCfg H.ra H.en p
theorem run_eq : run = runK := by unfold run runK; rw [Driver.Compiler.transf_clight2_program.ev_eq]
/-- The assembly program made of the module `M`, where `mk` makes a whole Clight program of its
    functions.  (An empty program if compilation fails.) -/
def asmBy (cfg : Config.CompilerConfig) (H : Hints) (M : TModule) (mk : List Cfrontend.Clight.function → Cfrontend.Clight.program) : X86.Asm.program :=
  match compile halt M with
  | some fs => match run cfg H (mk fs) with | .OK tp => tp | .Error _ => { prog_defs := [], prog_public := [], prog_main := .xH }
  | none => { prog_defs := [], prog_public := [], prog_main := .xH }
/-- that Clight program, for `compiler_hints` -/
def clightBy (M : TModule) (mk : List Cfrontend.Clight.function → Cfrontend.Clight.program) : Cfrontend.Clight.program := mk ((compile halt M).getD [])
/-- Does compilation succeed?  In a form that the kernel can compute. -/
noncomputable def succeeds (cfg : Config.CompilerConfig) (H : Hints) (M : TModule) (mk : List Cfrontend.Clight.function → Cfrontend.Clight.program) : Bool :=
  match compile halt M with | some fs => isOK (runK cfg H (mk fs)) | none => false
/-- **If the kernel computes `true`, compilation succeeds,** and `asmBy` is its result. -/
theorem asmBy_ok {cfg : Config.CompilerConfig} {H : Hints} {M : TModule} {mk : List Cfrontend.Clight.function → Cfrontend.Clight.program}
    (h : succeeds cfg H M mk = true) : ∃ fs, compile halt M = some fs ∧
      Driver.Compiler.transf_clight2_program false cfg (Prototype.selectionFor cfg) Prototype.inlineCfg H.ra H.en (mk fs) = .OK (asmBy cfg H M mk) := by
  unfold succeeds at h
  cases c : compile halt M with
  | none => rw [c] at h; cases h
  | some fs =>
    rw [c] at h
    refine ⟨fs, rfl, ?_⟩
    change run cfg H (mk fs) = _
    unfold asmBy; rw [c]
    rw [← run_eq] at h
    dsimp only at h ⊢
    cases e : run cfg H (mk fs) with
    | OK tp => rfl
    | Error m => rw [e] at h; cases h
#print axioms asmBy_ok
end Evaluate
