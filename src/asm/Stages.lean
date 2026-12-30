-- SPDX-License-Identifier: LicenseRef-INRIA-CompCert
import Succeeds
open Lean Meta Elab Command CompCert4Lean CompCert4Lean.Common.Errors
set_option linter.unusedVariables false
namespace Evaluate
section
open Foundation.Numbers.Rocq.Coq.Numbers.BinNums (positive)
instance : ToExpr Backend.RTL.node := inferInstanceAs (ToExpr positive)
instance : ToExpr Backend.Registers.reg := inferInstanceAs (ToExpr positive)
instance : ToExpr Backend.Cminor.label := inferInstanceAs (ToExpr positive)
instance : ToExpr Cfrontend.Csharpminor.label := inferInstanceAs (ToExpr positive)
instance : ToExpr Cfrontend.Clight.label := inferInstanceAs (ToExpr positive)
instance : ToExpr Backend.Linear.label := inferInstanceAs (ToExpr positive)
instance : ToExpr Backend.Mach.label := inferInstanceAs (ToExpr positive)
end
end Evaluate
deriving instance ToExpr for Foundation.Numbers.Rocq.Coq.Numbers.BinNums.N
deriving instance ToExpr for Cfrontend.Ctypes.signedness
deriving instance ToExpr for Cfrontend.Ctypes.intsize
deriving instance ToExpr for Cfrontend.Ctypes.floatsize
deriving instance ToExpr for Cfrontend.Ctypes.attr
deriving instance ToExpr for Cfrontend.Ctypes.type
deriving instance ToExpr for Cfrontend.Cop.unary_operation
deriving instance ToExpr for Cfrontend.Cop.binary_operation
deriving instance ToExpr for Cfrontend.Clight.expr
deriving instance ToExpr for Cfrontend.Clight.statement, Cfrontend.Clight.labeled_statements
deriving instance ToExpr for Cfrontend.Clight.function
deriving instance ToExpr for Backend.Cminor.unary_operation
deriving instance ToExpr for Backend.Cminor.binary_operation
deriving instance ToExpr for Backend.Cminor.constant
deriving instance ToExpr for Backend.Cminor.expr
deriving instance ToExpr for Backend.Cminor.stmt
deriving instance ToExpr for Backend.Cminor.function
deriving instance ToExpr for Cfrontend.Csharpminor.constant
instance : ToExpr Cfrontend.Csharpminor.unary_operation := inferInstanceAs (ToExpr Backend.Cminor.unary_operation)
instance : ToExpr Cfrontend.Csharpminor.binary_operation := inferInstanceAs (ToExpr Backend.Cminor.binary_operation)
deriving instance ToExpr for Cfrontend.Csharpminor.expr
deriving instance ToExpr for Cfrontend.Csharpminor.stmt, Cfrontend.Csharpminor.lbl_stmt
deriving instance ToExpr for Cfrontend.Csharpminor.function
deriving instance ToExpr for Backend.CminorSel.expr, Backend.CminorSel.exprlist, Backend.CminorSel.condexpr
deriving instance ToExpr for Backend.CminorSel.exitexpr
deriving instance ToExpr for Backend.CminorSel.stmt
deriving instance ToExpr for Backend.CminorSel.function
deriving instance ToExpr for Backend.RTL.instruction
instance : ToExpr Backend.RTL.code := inferInstanceAs (ToExpr (Lib.Maps.PTree.tree Backend.RTL.instruction))
deriving instance ToExpr for Backend.RTL.function
deriving instance ToExpr for Backend.Linear.instruction
instance : ToExpr Backend.Linear.code := inferInstanceAs (ToExpr (List Backend.Linear.instruction))
deriving instance ToExpr for Backend.Linear.function
deriving instance ToExpr for Backend.Mach.instruction
instance : ToExpr Backend.Mach.code := inferInstanceAs (ToExpr (List Backend.Mach.instruction))
deriving instance ToExpr for Backend.Mach.function
deriving instance ToExpr for Common.AST.fundef

namespace Evaluate
open MIR.Cl (TModule compile halt)
/-- values that can be written as terms; `g` is the term to write for a global variable -/
class Quote (T : Type) where
  type : Expr
  quote (g : Expr) : T → Expr
instance {F : Type} [ToExpr F] : Quote (List F) := ⟨toTypeExpr (List F), fun _ => toExpr⟩
open Common.AST in
instance {F : Type} [ToExpr F] : Quote (program F Unit) where
  type := mkApp2 (mkConst ``program) (toTypeExpr F) (mkConst ``Unit)
  quote g p :=
    let D := mkApp2 (mkConst ``globdef) (toTypeExpr F) (mkConst ``Unit)
    let I := toTypeExpr ident
    let P := mkApp2 (mkConst ``Prod [0, 0]) I D
    let defs := p.prog_defs.foldr (fun d l => mkApp3 (mkConst ``List.cons [0]) P
      (mkApp4 (mkConst ``Prod.mk [0, 0]) I D (toExpr d.1) (match d.2 with
        | .Gfun f => mkApp3 (mkConst ``globdef.Gfun) (toTypeExpr F) (mkConst ``Unit) (toExpr f)
        | .Gvar _ => mkApp3 (mkConst ``globdef.Gvar) (toTypeExpr F) (mkConst ``Unit) g)) l) (mkApp (mkConst ``List.nil [0]) P)
    mkApp5 (mkConst ``program.mk) (toTypeExpr F) (mkConst ``Unit) defs (toExpr p.prog_public) (toExpr p.prog_main)
instance : Quote Cfrontend.Csharpminor.program := inferInstanceAs (Quote (Common.AST.program (Common.AST.fundef Cfrontend.Csharpminor.function) Unit))
instance : Quote Backend.Cminor.program := inferInstanceAs (Quote (Common.AST.program (Common.AST.fundef Backend.Cminor.function) Unit))
instance : Quote Backend.CminorSel.program := inferInstanceAs (Quote (Common.AST.program (Common.AST.fundef Backend.CminorSel.function) Unit))
instance : Quote Backend.RTL.program := inferInstanceAs (Quote (Common.AST.program (Common.AST.fundef Backend.RTL.function) Unit))
instance : Quote Backend.LTL.program := inferInstanceAs (Quote (Common.AST.program (Common.AST.fundef Backend.LTL.function) Unit))
instance : Quote Backend.Linear.program := inferInstanceAs (Quote (Common.AST.program (Common.AST.fundef Backend.Linear.function) Unit))
instance : Quote Backend.Mach.program := inferInstanceAs (Quote (Common.AST.program (Common.AST.fundef Backend.Mach.function) Unit))
/-- what is left of a program's definitions after a pass over them -/
abbrev Defs (F : Type) := List (Common.AST.ident × Common.AST.globdef F Unit)
instance {F : Type} [ToExpr F] : Quote (Defs F) where
  type := mkApp (mkConst ``Defs) (toTypeExpr F)
  quote g l := (Quote.quote g ({ prog_defs := l, prog_public := [], prog_main := .xH } : Common.AST.program F Unit)).getArg! 2
instance : Quote (Defs Backend.RTL.fundef) := inferInstanceAs (Quote (Defs (Common.AST.fundef Backend.RTL.function)))
instance : Quote (Defs Backend.LTL.fundef) := inferInstanceAs (Quote (Defs (Common.AST.fundef Backend.LTL.function)))
def quoteRes {T : Type} [Quote T] : res T → Except String (Expr × (Expr → Expr))
  | .OK x => .ok (Quote.type T, fun g => Quote.quote g x) | .Error _ => .error "the result is an error"

/-- `literal L := fun a => f a at d with g` computes `f d`, writes the result as a term, with `g a` in
    the place of every global variable, and has the kernel check `L.eq : ∀ a, f a = .OK (L a)`. -/
elab "literal " n:ident " := " f:term " at " d:term " with " g:term : command => liftTermElabM <| withOptions (Elab.async.set · false) do
  let name := (← getCurrNamespace) ++ n.getId
  let fe ← Term.elabTerm f none
  Term.synthesizeSyntheticMVarsNoPostponing
  let fe ← instantiateMVars fe
  let .forallE _ A R _ ← whnf (← inferType fe) | throwError "not a function"
  let R ← whnfR R
  let some T := (if R.isAppOfArity ``res 1 then some R.appArg! else none) | throwError "not of type `res`: {R}"
  let de ← Term.elabTermEnsuringType d (some A)
  let ge ← Term.elabTerm g none
  Term.synthesizeSyntheticMVarsNoPostponing
  let ge ← instantiateMVars ge
  let q ← mkAppM ``quoteRes #[mkApp fe (← instantiateMVars de)]
  match ← unsafe evalExpr (Except String (Expr × (Expr → Expr))) (← inferType q) q with
  | .error m => throwError m
  | .ok (_, q) =>
    let value := .lam `a A (q (mkApp ge (.bvar 0)).headBeta) .default
    addAndCompile (.defnDecl { name, levelParams := [], type := .forallE `a A T .default, value, hints := .abbrev, safety := .safe })
    -- the computation, in a form that the kernel can run
    let r := name ++ `run
    addDecl (.defnDecl { name := r, levelParams := [], type := .forallE `a A R .default, value := fe, hints := .abbrev, safety := .safe })
    let (c, _) ← (copy r).run { memo := ({} : Std.HashMap Name (Option (Name × Name))).insert ``WellFounded.fix (some (``fixD, ``fix_eq_fixD)) }
    let rhs := mkApp2 (mkConst ``res.OK [0]) T (mkApp (mkConst name) (.bvar 0))
    let stmt (f : Name) := Expr.forallE `a A (mkApp3 (mkConst ``Eq [1]) R (mkApp (mkConst f) (.bvar 0)) rhs) .default
    let refl := Expr.lam `a A (mkApp2 (mkConst ``Eq.refl [1]) R rhs) .default
    match c with
    | none => addDecl (.thmDecl { name := name ++ `eq, levelParams := [], type := stmt r, value := refl })
    | some (ev, eq) =>
      addDecl (.thmDecl { name := name ++ `eq_ev, levelParams := [], type := stmt ev, value := refl })
      let F := Expr.forallE `a A R .default
      let e1 := mkApp6 (mkConst ``congrFun [1, 1]) A (.lam `a A R .default) (mkConst r) (mkConst ev) (mkConst eq) (.bvar 0)
      let pf := Expr.lam `a A (mkAppN (mkConst ``Eq.trans [1]) #[R, mkApp (mkConst r) (.bvar 0), mkApp (mkConst ev) (.bvar 0), rhs, e1, mkApp (mkConst (name ++ `eq_ev)) (.bvar 0)]) .default
      addDecl (.thmDecl { name := name ++ `eq, levelParams := [], type := stmt r, value := pf })

/-! ## A pass over a few functions at a time

The kernel keeps what it has computed until a theorem is finished, so a pass over a big program can need
more memory than there is.  Most passes treat each function by itself, and can be cut into pieces. -/
open Common.AST in
/-- a pass over a list of definitions that treats each function by itself -/
def over {A B : Type} (f : A → res B) : Defs A → res (Defs B) := transf_globdefs (fun _ => f) (fun _ v => .OK v)
open Common.AST in
theorem over_append {A B : Type} {f : A → res B} : ∀ {l l' : Defs A} {a b}, over f l = .OK a → over f l' = .OK b → over f (l ++ l') = .OK (a ++ b)
  | [], _, _, _, h, h' => by cases h; exact h'
  | (i, .Gfun x) :: l, l', a, b, h, h' => by
    unfold over transf_globdefs at h
    show transf_globdefs _ _ ((i, .Gfun x) :: (l ++ l')) = _
    unfold transf_globdefs
    cases e : f x with
    | Error m => simp only [e] at h; cases h
    | OK g =>
      simp only [e] at h ⊢
      cases e2 : over f l with
      | Error m => unfold over at e2; rw [e2] at h; cases h
      | OK t =>
        have q := over_append e2 h'
        unfold over at e2 q; rw [e2] at h; cases h; rw [q]; rfl
  | (i, .Gvar v) :: l, l', a, b, h, h' => by
    unfold over transf_globdefs at h
    show transf_globdefs _ _ ((i, .Gvar v) :: (l ++ l')) = _
    unfold transf_globdefs
    simp only [transf_globvar] at h ⊢
    cases e2 : over f l with
    | Error m => unfold over at e2; rw [e2] at h; cases h
    | OK t =>
      have q := over_append e2 h'
      unfold over at e2 q; rw [e2] at h; cases h; rw [q]; rfl
/-- the definitions number `m` to `m + s - 1`, then the rest -/
theorem over_step {A B : Type} {f : A → res B} {l : Defs A} (m s : Nat) {a b} (h : over f ((l.drop m).take s) = .OK a) (h' : over f (l.drop (m + s)) = .OK b) :
    over f (l.drop m) = .OK (a ++ b) := by
  have := over_append h h'
  rwa [← List.drop_drop, List.take_append_drop] at this
/-- a program with other definitions -/
def withDefs {A B : Type} (p : Common.AST.program A Unit) (l : Defs B) : Common.AST.program B Unit := { prog_defs := l, prog_public := p.prog_public, prog_main := p.prog_main }
theorem over_partial {A B : Type} {f : A → res B} {p : Common.AST.program A Unit} {l} (h : over f (p.prog_defs.drop 0) = .OK l) :
    Common.AST.transform_partial_program f p = .OK (withDefs p l) := by
  rw [List.drop_zero] at h; unfold over at h
  unfold Common.AST.transform_partial_program Common.AST.transform_partial_program2
  rw [h]; rfl
theorem over_total {A B : Type} {f : A → B} {p : Common.AST.program A Unit} {l} (h : over (fun x => .OK (f x)) (p.prog_defs.drop 0) = .OK l) :
    Common.AST.transform_program f p = withDefs p l := by
  have := over_partial h
  rw [show Common.AST.transform_partial_program (fun x => .OK (f x)) p = _ from Common.AST.transform_program_partial_program A B Unit f p] at this
  cases this; rfl

/-- `pieces L n k := f of p at d with g` is `literal` for the pass `over (f a)` over the definitions of
    the program `p a`: `n` definitions at a time, in `k` pieces.  `L.eq` is the result for all of them. -/
elab "pieces " L:ident n:num k:num " := " f:term " of " p:term " at " d:term " with " g:term : command => do
  let n := n.getNat; let k := k.getNat
  let num (i : Nat) : TSyntax `term := ⟨Syntax.mkNumLit (toString i)⟩
  let piece (i : Nat) (post : String := "") : Ident := mkIdent (.str .anonymous s!"{L.getId}_{i}" |> fun x => if post = "" then x else .str x post)
  for i in [0:k] do
    let l ← if i + 1 < k then `(((($p a).prog_defs.drop $(num (i * n))).take $(num n))) else `((($p a).prog_defs.drop $(num (i * n))))
    let l : TSyntax `term := ⟨l⟩
    elabCommand (← `(command| literal $(piece i) := fun a => over ($f a) $l at $d with $g))
  let mut e ← `($(piece (k - 1)) a)
  let mut t ← `($(piece (k - 1) "eq") a)
  for j in [1:k] do
    let i := k - 1 - j
    e ← `($(piece i) a ++ $e)
    t ← `(over_step $(num (i * n)) $(num n) ($(piece i "eq") a) $t)
  elabCommand (← `(command| def $L := fun a => $e))
  elabCommand (← `(command| theorem $(mkIdent (L.getId ++ `eq)) a : over ($f a) (($p a).prog_defs.drop 0) = .OK ($L a) := $t))

/-! ## Putting the passes together -/
open Backend in
/-- **The compiler as a sequence of passes**, for a configuration without optimizations: if each pass has
    the result given, the whole compiler has the last one. -/
theorem run_of {cfg : Config.CompilerConfig} {H : Hints} {p : Cfrontend.Clight.program} {p1 p2 p3 p4 p5 p6 p7 p8 p9 tp}
    (o1 : Driver.Compopts.optim_tailcalls cfg = false) (o2 : Driver.Compopts.optim_constprop cfg = false) (o3 : Driver.Compopts.optim_CSE cfg = false)
    (o4 : Driver.Compopts.optim_redundancy cfg = false) (o5 : Driver.Compopts.debug cfg = false)
    (h1 : Cfrontend.Cshmgen.transl_program p = .OK p1) (h2 : Cfrontend.Cminorgen.transl_program p1 = .OK p2)
    (h3 : Selection.sel_program cfg (Prototype.selectionFor cfg) p2 = .OK p3) (h4 : RTLgen.transl_program p3 = .OK p4)
    (h5 : Inlining.transf_program Prototype.inlineCfg p4 = .OK p5) (h6 : Unusedglob.transform_program (Renumber.transf_program p5) = .OK p6)
    (h7 : Allocation.transf_program false cfg H.ra p6 = .OK p7) (h8 : Linearize.transf_program false H.en (Tunneling.tunnel_program p7) = .OK p8)
    (h9 : Stacking.transf_program cfg (CleanupLabels.transf_program p8) = .OK p9) (h10 : X86.Asmgen.transf_program p9 = .OK tp) : run cfg H p = .OK tp := by
  unfold run Driver.Compiler.transf_clight2_program Driver.Compiler.transf_cminor_program Driver.Compiler.transf_rtl_program
  simp only [Driver.Compiler.apply_partial, Driver.Compiler.apply_total, Driver.Compiler.partial_if, Driver.Compiler.total_if, Driver.Compiler.time, Driver.Compiler.print,
    o1, o2, o3, o4, o5, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, Bool.false_eq_true, ite_false]
open Backend in
/-- the same for a configuration with all optimizations -/
theorem run_opt_of {cfg : Config.CompilerConfig} {H : Hints} {p : Cfrontend.Clight.program} {p1 p2 p3 p4 p5 p6 p7 p8 p9 q1 q2 tp}
    (o1 : Driver.Compopts.optim_tailcalls cfg = true) (o2 : Driver.Compopts.optim_constprop cfg = true) (o3 : Driver.Compopts.optim_CSE cfg = true)
    (o4 : Driver.Compopts.optim_redundancy cfg = true) (o5 : Driver.Compopts.debug cfg = false)
    (h1 : Cfrontend.Cshmgen.transl_program p = .OK p1) (h2 : Cfrontend.Cminorgen.transl_program p1 = .OK p2)
    (h3 : Selection.sel_program cfg (Prototype.selectionFor cfg) p2 = .OK p3) (h4 : RTLgen.transl_program p3 = .OK p4)
    (h5 : Inlining.transf_program Prototype.inlineCfg (Tailcall.transf_program cfg p4) = .OK p5)
    (k1 : CSE.transf_program cfg (Renumber.transf_program (Constprop.transf_program false cfg (Renumber.transf_program p5))) = .OK q1)
    (k2 : Deadcode.transf_program cfg q1 = .OK q2) (h6 : Unusedglob.transform_program q2 = .OK p6)
    (h7 : Allocation.transf_program false cfg H.ra p6 = .OK p7) (h8 : Linearize.transf_program false H.en (Tunneling.tunnel_program p7) = .OK p8)
    (h9 : Stacking.transf_program cfg (CleanupLabels.transf_program p8) = .OK p9) (h10 : X86.Asmgen.transf_program p9 = .OK tp) : run cfg H p = .OK tp := by
  unfold run Driver.Compiler.transf_clight2_program Driver.Compiler.transf_cminor_program Driver.Compiler.transf_rtl_program
  simp only [Driver.Compiler.apply_partial, Driver.Compiler.apply_total, Driver.Compiler.partial_if, Driver.Compiler.total_if, Driver.Compiler.time, Driver.Compiler.print,
    o1, o2, o3, o4, o5, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, k1, k2, Bool.false_eq_true, ite_true, ite_false]
/-- `asmBy_ok` from a run of the compiler -/
theorem asmBy_of {cfg : Config.CompilerConfig} {H : Hints} {M : TModule} {mk : List Cfrontend.Clight.function → Cfrontend.Clight.program} {fs}
    (c : compile halt M = some fs) (r : isOK (run cfg H (mk fs)) = true) : ∃ fs, compile halt M = some fs ∧
      Driver.Compiler.transf_clight2_program false cfg (Prototype.selectionFor cfg) Prototype.inlineCfg H.ra H.en (mk fs) = .OK (asmBy cfg H M mk) :=
  asmBy_ok (by unfold succeeds; rw [c, ← run_eq]; exact r)
/-- the translation to Clight, with a result that `literal` accepts -/
def clightOf (M : TModule) : res (List Cfrontend.Clight.function) := match compile halt M with | some fs => .OK fs | none => .Error []
theorem clightOf_ok {M : TModule} {fs} (h : clightOf M = .OK fs) : compile halt M = some fs := by
  unfold clightOf at h; cases c : compile halt M <;> rw [c] at h <;> cases h; rfl
theorem isOK_iff {A : Type} {x : res A} : isOK x = true ↔ ∃ a, x = .OK a := by cases x <;> simp [isOK]
#print axioms run_of
#print axioms run_opt_of
#print axioms asmBy_of
end Evaluate
