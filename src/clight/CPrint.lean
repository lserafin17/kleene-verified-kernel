-- SPDX-License-Identifier: Apache-2.0
/-
  Prints translated functions as C, to compare them with compiled Rust.  Not verified and not part
  of the chain of proofs; CompCert takes the Clight terms directly.
-/
import ClightGen
namespace MIR.Cl.Print
open CompCert4Lean.Foundation.Numbers.Rocq.Coq (posToNat intOfZ)
open CompCert4Lean.Lib
open CompCert4Lean.Cfrontend CompCert4Lean.Cfrontend.Clight CompCert4Lean.Cfrontend.Ctypes

def num (p : CompCert4Lean.Common.AST.ident) : String := toString (posToNat p)
def ty : type → String
  | .Tvoid => "void"
  | .Tint .I8 .Signed _ => "int8_t" | .Tint .I8 .Unsigned _ => "uint8_t"
  | .Tint .I16 .Signed _ => "int16_t" | .Tint .I16 .Unsigned _ => "uint16_t"
  | .Tint _ .Signed _ => "int32_t" | .Tint _ .Unsigned _ => "uint32_t"
  | .Tlong .Signed _ => "int64_t" | .Tlong .Unsigned _ => "uint64_t"
  | .Tpointer t _ => ty t ++ " *" | _ => "?"
def op : Cop.binary_operation → String
  | .Oadd => "+" | .Osub => "-" | .Omul => "*" | .Odiv => "/" | .Omod => "%" | .Oand => "&" | .Oor => "|"
  | .Oxor => "^" | .Oshl => "<<" | .Oshr => ">>" | .Oeq => "==" | .One => "!=" | .Olt => "<" | .Ogt => ">"
  | .Ole => "<=" | .Oge => ">="
def ex : expr → String
  | .Econst_int i t => s!"(({ty t}){intOfZ (Integers.Int.unsigned i)}U)"
  | .Econst_long i t => s!"(({ty t}){intOfZ (Integers.Int64.unsigned i)}ULL)"
  | .Evar i _ => s!"f{num i}" | .Etempvar i _ => s!"x{num i}"
  | .Ederef a _ => s!"(*{ex a})" | .Ebinop o a b _ => s!"({ex a} {op o} {ex b})"
  | .Ecast a t => s!"(({ty t}){ex a})"
  -- the buffer for the slots of results is the only variable whose address is taken
  | .Eaddrof (.Evar _ _) t => s!"(({ty t})buf)" | _ => "?"
partial def st : statement → String
  | .Sskip => ";" | .Sset i a => s!"x{num i} = {ex a};" | .Sassign a b => s!"{ex a} = {ex b};"
  | .Scall r f as => (match r with | some i => s!"x{num i} = " | none => "") ++ s!"{ex f}({", ".intercalate (as.map ex)});"
  | .Ssequence a b => st a ++ "\n  " ++ st b
  | .Sifthenelse c a b => s!"if ({ex c}) \{ {st a} } else \{ {st b} }"
  | .Sloop a b => s!"for (;; ) \{ {st a} {st b} }"
  | .Sreturn none => "return;" | .Sreturn (some a) => s!"return {ex a};"
  | .Slabel l a => s!"L{num l}: {st a}" | .Sgoto l => s!"goto L{num l};" | _ => "?"
def args (ps : List (CompCert4Lean.Common.AST.ident × type)) : String :=
  if ps.isEmpty then "void" else ", ".intercalate (ps.map fun p => s!"{ty p.2} x{num p.1}")
def head (i : Nat) (f : function) : String := s!"{ty f.fn_return} f{num (fid i)}({args f.fn_params})"
def fn (i : Nat) (f : function) : String :=
  head i f ++ " {\n  " ++ String.join (f.fn_vars.map fun p => match p.2 with
    | .Tarray _ n _ => s!"uint64_t buf[{intOfZ n}]; " | _ => "?") ++ String.join (f.fn_temps.map fun p => s!"{ty p.2} x{num p.1}; ") ++ "\n  " ++ st f.fn_body ++ "\n}\n"
/-- the module as a C file; a panic calls function number 1000 -/
def panicS : statement := .Scall none (.Evar (fid 1000) (.Tfunction [] .Tvoid CompCert4Lean.Common.AST.cc_default)) []
def file (M : TModule) : String :=
  match compile panicS M with
  | none => "#error not translated: " ++ ", ".intercalate (M.filterMap fun (n, F) =>
      match fnE panicS (sigsFrom 0 M) F with | none => some n | some _ => none) ++ "\n"
  | some fs => "#include <stdint.h>\n#include <setjmp.h>\njmp_buf jb;\nvoid f1001(void) { longjmp(jb, 1); }\n" ++
      String.join (fs.zipIdx.map fun (f, i) => head i f ++ ";\n") ++
      String.join (M.zipIdx.map fun ((n, _), i) => s!"#define {n}_ f{num (fid i)}\n") ++
      String.join (fs.zipIdx.map fun (f, i) => fn i f)
end MIR.Cl.Print
