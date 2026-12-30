-- SPDX-License-Identifier: LicenseRef-INRIA-CompCert
/-
  The table of stack sizes for the check in `StackBound.lean`, computed from the assembly program.
  This file depends on code under INRIA's non-commercial license (see ../README.md).

  `stack_table T := e` works out, for the program `e : res X86.Asm.program` and what external functions need, how many
  bytes a call of each function takes: its own frame and the largest of the functions that it calls.  The result is a
  term, and nothing depends on how it was found: `check` looks at it again.  With a wrong table the check
  fails, or the bound is larger than necessary.
-/
import StackBound
import Stages
open Lean Meta Elab Command CompCert4Lean CompCert4Lean.Common CompCert4Lean.Common.AST CompCert4Lean.Common.Errors
open CompCert4Lean.Foundation.Numbers.Rocq.Coq (positive)
namespace StackBound
abbrev Table := List (positive × Int)
/-- the bytes for a function, by the table -/
def cost (T : Table) (i : ident) : Int := (T.lookup i).getD 0
/-- the check for the result of a compilation -/
def checkR (T : Table) (ext : external_function → Int) (N : Int) : res X86.Asm.program → Bool
  | .OK p => check (cost T) ext N p
  | .Error _ => false
theorem checkR_ok {T ext N r p} (h : checkR T ext N r = true) (e : r = .OK p) : check (cost T) ext N p = true := by subst e; exact h
/-- the functions that a function calls directly -/
def callees (f : X86.Asm.function) : List ident := (body f).filterMap fun | .Pcall_s j _ => some j | _ => none
def jumps (f : X86.Asm.function) : List ident := (body f).filterMap fun | .Pjmp_s j _ => some j | _ => none
def frameOf (f : X86.Asm.function) : Int := match f.fn_code with | .Pallocframe sz _ _ :: _ => size sz | _ => 0
/-- one round: the entries for all functions whose callees have one -/
def round (p : X86.Asm.program) (T : Table) : Table :=
  p.prog_defs.foldl (init := T) fun T (i, d) => match d with
    | .Gfun (.Internal f) =>
      if (T.lookup i).isSome then T else
      match (callees f).mapM (T.lookup ·), (jumps f).mapM (T.lookup ·) with
      | some l, some m => (i, max (frameOf f + l.foldl max 0) (m.foldl max 0)) :: T
      | _, _ => T
    | _ => T
def table (ext : external_function → Int) : res X86.Asm.program → Except String (Table × Int)
  | .Error _ => .error "not compiled"
  | .OK p =>
    let T0 : Table := p.prog_defs.filterMap fun (i, d) => match d with | .Gfun (.External ef) => some (i, ext ef) | _ => none
    let T := (List.range p.prog_defs.length).foldl (fun T _ => round p T) T0
    match T.lookup p.prog_main with
    | some n => .ok (T.reverse, n)
    | none => .error "recursion, or a call of an unknown function"
/-- `stack_table T, N := ext, r` defines the table `T` for the program `r` and the bytes `N` for its `main` -/
elab "stack_table " t:ident ", " n:ident " := " ext:term ", " r:term : command => liftTermElabM do
  let e ← Term.elabTermEnsuringType (← `(table $ext $r)) (some (← Term.elabType (← `(Except String (Table × Int)))))
  Term.synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  match ← unsafe evalExpr (Except String (Table × Int)) (← inferType e) e with
  | .error m => throwError m
  | .ok (T, N) =>
    let ns ← getCurrNamespace
    addAndCompile (.defnDecl { name := ns ++ t.getId, levelParams := [], type := mkConst ``Table, value := toExpr T, hints := .abbrev, safety := .safe })
    addAndCompile (.defnDecl { name := ns ++ n.getId, levelParams := [], type := mkConst ``Int, value := toExpr N, hints := .abbrev, safety := .safe })
    logInfo m!"{n.getId} = {N}"
end StackBound
