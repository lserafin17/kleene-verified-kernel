-- SPDX-License-Identifier: LicenseRef-INRIA-CompCert
/-
  Runs CompCert4Lean's compiler on translated modules and prints the assembly, for testing.
  Not verified: this printer.  The instructions that it writes for calls, returns and frames are those of `frame` in PlainCalls.lean,
  whose theorems are about them.  (In CompCert, printing and the expansion of the two instructions for frames are outside the theorem.)
-/
import CPrint
import ClightBoot
import CompCert4Lean.Prototype.Pipeline
namespace MIR.Cl.AsmPrint
open CompCert4Lean.Foundation.Numbers.Rocq.Coq (posToNat intOfZ Z)
open CompCert4Lean.Lib CompCert4Lean.X86.Asm CompCert4Lean.Common
open CompCert4Lean

/-- the compiler, with the library's own register allocator and other heuristics -/
def compileAsm (opt : Bool) (p : Cfrontend.Clight.program) : Errors.res X86.Asm.program :=
  let cfg := if opt then Prototype.optimizedCfg else Prototype.cfg
  Driver.Compiler.transf_clight2_program false cfg (Prototype.selectionOf false cfg) Prototype.inlineCfg
    (Prototype.regallocOf false cfg {}) Prototype.enumeration p

def r64 : ireg → String
  | .RAX => "%rax" | .RBX => "%rbx" | .RCX => "%rcx" | .RDX => "%rdx" | .RSI => "%rsi" | .RDI => "%rdi"
  | .RBP => "%rbp" | .RSP => "%rsp" | .R8 => "%r8" | .R9 => "%r9" | .R10 => "%r10" | .R11 => "%r11"
  | .R12 => "%r12" | .R13 => "%r13" | .R14 => "%r14" | .R15 => "%r15"
def r32 : ireg → String
  | .RAX => "%eax" | .RBX => "%ebx" | .RCX => "%ecx" | .RDX => "%edx" | .RSI => "%esi" | .RDI => "%edi"
  | .RBP => "%ebp" | .RSP => "%esp" | r => r64 r ++ "d"
def r16 : ireg → String
  | .RAX => "%ax" | .RBX => "%bx" | .RCX => "%cx" | .RDX => "%dx" | .RSI => "%si" | .RDI => "%di"
  | .RBP => "%bp" | .RSP => "%sp" | r => r64 r ++ "w"
def r8 : ireg → String
  | .RAX => "%al" | .RBX => "%bl" | .RCX => "%cl" | .RDX => "%dl" | .RSI => "%sil" | .RDI => "%dil"
  | .RBP => "%bpl" | .RSP => "%spl" | r => r64 r ++ "b"
def cc : testcond → String
  | .Cond_e => "e" | .Cond_ne => "ne" | .Cond_b => "b" | .Cond_be => "be" | .Cond_ae => "ae" | .Cond_a => "a"
  | .Cond_l => "l" | .Cond_le => "le" | .Cond_ge => "ge" | .Cond_g => "g" | .Cond_p => "p" | .Cond_np => "np"
def ncc : testcond → String
  | .Cond_e => "ne" | .Cond_ne => "e" | .Cond_b => "ae" | .Cond_be => "a" | .Cond_ae => "b" | .Cond_a => "be"
  | .Cond_l => "ge" | .Cond_le => "g" | .Cond_ge => "l" | .Cond_g => "le" | .Cond_p => "np" | .Cond_np => "p"
def i32 (n : Integers.int) : String := "$" ++ toString (intOfZ (Integers.Int.signed n))
def i64v (n : Integers.int64) : Int := intOfZ (Integers.Int64.signed n)
def small (n : Integers.int64) : Bool := -2147483648 ≤ i64v n ∧ i64v n ≤ 2147483647
/-- a 64-bit operand; the machine has no large immediates here, so those come from memory -/
def i64 (n : Integers.int64) : String :=
  if small n then "$" ++ toString (i64v n) else s!".LQ{intOfZ (Integers.Int64.unsigned n)}(%rip)"
/-- the constants in memory that the printed lines use -/
def lits (ls : List String) : List String :=
  (ls.filterMap fun l => match l.splitOn ".LQ" with
    | [_, r] => (r.splitOn "(").head? | _ => none).eraseDups
def sym (i : AST.ident) : String := s!"f{posToNat i}"
def adr : addrmode → String
  | .Addrmode b o c =>
    let k := match c with | .inl z => toString (intOfZ z) | .inr (i, ofs) => s!"{sym i}+{intOfZ (Integers.Ptrofs.unsigned ofs)}"
    let base := match b with | some r => r64 r | none => match o, c with | none, .inr _ => "%rip" | _, _ => ""
    match o with
    | none => if base = "" then k else s!"{k}({base})"
    | some (r, s) => s!"{k}({base},{r64 r},{intOfZ s})"
def ins (f : Nat) (n : Nat) : instruction → Except String (List String)
  | .Pmov_rr d s => ok s!"movq {r64 s}, {r64 d}" | .Pmovl_ri d n => ok s!"movl {i32 n}, {r32 d}"
  | .Pmovq_ri d n => ok (if small n then s!"movq {i64 n}, {r64 d}" else s!"movabsq ${i64v n}, {r64 d}")
  | .Pmov_rs d id => ok s!"leaq {sym id}(%rip), {r64 d}"
  | .Pmovl_rm d a => ok s!"movl {adr a}, {r32 d}" | .Pmovq_rm d a => ok s!"movq {adr a}, {r64 d}"
  | .Pmovl_mr a s => ok s!"movl {r32 s}, {adr a}" | .Pmovq_mr a s => ok s!"movq {r64 s}, {adr a}"
  | .Pmov_rm_a d a => ok s!"movq {adr a}, {r64 d}" | .Pmov_mr_a a s => ok s!"movq {r64 s}, {adr a}"
  | .Pmovb_mr a s => ok s!"movb {r8 s}, {adr a}" | .Pmovw_mr a s => ok s!"movw {r16 s}, {adr a}"
  | .Pmovzb_rr d s => ok s!"movzbl {r8 s}, {r32 d}" | .Pmovzb_rm d a => ok s!"movzbl {adr a}, {r32 d}"
  | .Pmovsb_rr d s => ok s!"movsbl {r8 s}, {r32 d}" | .Pmovsb_rm d a => ok s!"movsbl {adr a}, {r32 d}"
  | .Pmovzw_rr d s => ok s!"movzwl {r16 s}, {r32 d}" | .Pmovzw_rm d a => ok s!"movzwl {adr a}, {r32 d}"
  | .Pmovsw_rr d s => ok s!"movswl {r16 s}, {r32 d}" | .Pmovsw_rm d a => ok s!"movswl {adr a}, {r32 d}"
  | .Pmovzl_rr d s => ok s!"movl {r32 s}, {r32 d}" | .Pmovsl_rr d s => ok s!"movslq {r32 s}, {r64 d}"
  | .Pmovls_rr _ => .ok []
  | .Pleal d a => ok s!"leal {adr a}, {r32 d}" | .Pleaq d a => ok s!"leaq {adr a}, {r64 d}"
  | .Pnegl d => ok s!"negl {r32 d}" | .Pnegq d => ok s!"negq {r64 d}"
  | .Paddl_ri d n => ok s!"addl {i32 n}, {r32 d}" | .Paddq_ri d n => ok s!"addq {i64 n}, {r64 d}"
  | .Psubl_rr d s => ok s!"subl {r32 s}, {r32 d}" | .Psubq_rr d s => ok s!"subq {r64 s}, {r64 d}"
  | .Pimull_rr d s => ok s!"imull {r32 s}, {r32 d}" | .Pimulq_rr d s => ok s!"imulq {r64 s}, {r64 d}"
  | .Pimull_ri d n => ok s!"imull {i32 n}, {r32 d}, {r32 d}" | .Pimulq_ri d n => ok (if small n then s!"imulq {i64 n}, {r64 d}, {r64 d}" else s!"imulq {i64 n}, {r64 d}")
  | .Pimull_r s => ok s!"imull {r32 s}" | .Pimulq_r s => ok s!"imulq {r64 s}"
  | .Pmull_r s => ok s!"mull {r32 s}" | .Pmulq_r s => ok s!"mulq {r64 s}"
  | .Pcltd => ok "cltd" | .Pcqto => ok "cqto"
  | .Pdivl s => ok s!"divl {r32 s}" | .Pdivq s => ok s!"divq {r64 s}"
  | .Pidivl s => ok s!"idivl {r32 s}" | .Pidivq s => ok s!"idivq {r64 s}"
  | .Pandl_rr d s => ok s!"andl {r32 s}, {r32 d}" | .Pandq_rr d s => ok s!"andq {r64 s}, {r64 d}"
  | .Pandl_ri d n => ok s!"andl {i32 n}, {r32 d}" | .Pandq_ri d n => ok s!"andq {i64 n}, {r64 d}"
  | .Porl_rr d s => ok s!"orl {r32 s}, {r32 d}" | .Porq_rr d s => ok s!"orq {r64 s}, {r64 d}"
  | .Porl_ri d n => ok s!"orl {i32 n}, {r32 d}" | .Porq_ri d n => ok s!"orq {i64 n}, {r64 d}"
  | .Pxorl_r d => ok s!"xorl {r32 d}, {r32 d}" | .Pxorq_r d => ok s!"xorq {r64 d}, {r64 d}"
  | .Pxorl_rr d s => ok s!"xorl {r32 s}, {r32 d}" | .Pxorq_rr d s => ok s!"xorq {r64 s}, {r64 d}"
  | .Pxorl_ri d n => ok s!"xorl {i32 n}, {r32 d}" | .Pxorq_ri d n => ok s!"xorq {i64 n}, {r64 d}"
  | .Pnotl d => ok s!"notl {r32 d}" | .Pnotq d => ok s!"notq {r64 d}"
  | .Psall_ri d n => ok s!"sall {i32 n}, {r32 d}" | .Psalq_ri d n => ok s!"salq {i32 n}, {r64 d}"
  | .Pshrl_ri d n => ok s!"shrl {i32 n}, {r32 d}" | .Pshrq_ri d n => ok s!"shrq {i32 n}, {r64 d}"
  | .Psarl_ri d n => ok s!"sarl {i32 n}, {r32 d}" | .Psarq_ri d n => ok s!"sarq {i32 n}, {r64 d}"
  | .Psall_rcl d => ok s!"sall %cl, {r32 d}" | .Psalq_rcl d => ok s!"salq %cl, {r64 d}"
  | .Pshrl_rcl d => ok s!"shrl %cl, {r32 d}" | .Pshrq_rcl d => ok s!"shrq %cl, {r64 d}"
  | .Psarl_rcl d => ok s!"sarl %cl, {r32 d}" | .Psarq_rcl d => ok s!"sarq %cl, {r64 d}"
  | .Prorl_ri d n => ok s!"rorl {i32 n}, {r32 d}" | .Prorq_ri d n => ok s!"rorq {i32 n}, {r64 d}"
  | .Pcmpl_rr a b => ok s!"cmpl {r32 b}, {r32 a}" | .Pcmpq_rr a b => ok s!"cmpq {r64 b}, {r64 a}"
  | .Pcmpl_ri a n => ok s!"cmpl {i32 n}, {r32 a}" | .Pcmpq_ri a n => ok s!"cmpq {i64 n}, {r64 a}"
  | .Ptestl_rr a b => ok s!"testl {r32 b}, {r32 a}" | .Ptestq_rr a b => ok s!"testq {r64 b}, {r64 a}"
  | .Ptestl_ri a n => ok s!"testl {i32 n}, {r32 a}" | .Ptestq_ri a n => ok (if small n then s!"testq {i64 n}, {r64 a}" else s!"testq {r64 a}, {i64 n}")
  | .Pcmov c d s => ok s!"cmov{cc c} {r64 s}, {r64 d}"
  | .Psetcc c d => .ok [s!"set{cc c} {r8 d}", s!"movzbl {r8 d}, {r32 d}"]
  | .Pjmp_l l => ok s!"jmp {lb l}" | .Pjcc c l => ok s!"j{cc c} {lb l}"
  | .Pjcc2 c d l => .ok [s!"j{ncc c} .LT{f}_{n}", s!"j{cc d} {lb l}", s!".LT{f}_{n}:"]
  | .Pcall_s s _ => ok s!"call {sym s}" | .Pjmp_s s _ => ok s!"jmp {sym s}" | .Pret => ok "ret"
  | .Plabel l => .ok [lb l ++ ":"] | .Pnop => ok "nop"
  | .Pallocframe z _ link =>
    let a := frame z
    .ok [s!"subq ${a}, %rsp", s!"leaq {a + 8}(%rsp), %rax", s!"movq %rax, {intOfZ (Integers.Ptrofs.unsigned link)}(%rsp)"]
  | .Pfreeframe z _ _ => ok s!"addq ${frame z}, %rsp"
  | _ => .error "instruction not covered by the test printer"
where
  ok (s : String) : Except String (List String) := .ok [s]
  lb (l : X86.Asm.label) : String := s!".L{f}_{posToNat l}"
  /-- 16-byte alignment; the return address already takes 8 bytes -/
  frame (z : Z) : Int := (intOfZ z + 15) / 16 * 16 - 8
/-- The frame of the function with which a program begins: CompCert's semantics has 0 there for the old rsp and for the return address, and `frame` in PlainCalls.lean stores these.
    That is right for any real return address if the size of the frame isn't a multiple of 16 (`skew`), since then this address is 8 bytes higher; so it is for the kernel.  Otherwise the 0 would overwrite the address, with which the caller has to go on, and the frame is made as in all other functions; this case isn't covered by the theorems, unless the program ends at 0 -/
def first : instruction → Option (List String)
  | .Pallocframe z ra link => if intOfZ z % 16 = 0 then none else
    let at_ (o : Integers.ptrofs) := s!"movq %rax, {intOfZ (Integers.Ptrofs.unsigned o)}(%rsp)"
    some [s!"subq ${ins.frame z}, %rsp", "movq $0, %rax", at_ link, at_ ra]
  | _ => none
-- `main`: the program begins with this function.  (No comment for documentation here: testing/insn/run.sh cuts this file in front of the next line)
def fn (id : AST.ident) (f : X86.Asm.function) (main : Bool := false) : Except String String := do
  let ls ← f.fn_code.zipIdx.mapM fun (i, n) => match if main then first i else none with
    | some l => .ok l
    | none => ins (posToNat id) n i
  return s!"\t.globl {sym id}\n{sym id}:\n" ++ String.join (ls.flatten.map fun l => "\t" ++ l ++ "\n")
/-- `whole`: this is a whole program, which begins with its function `prog_main`; not a module whose functions a test harness calls -/
def program (p : X86.Asm.program) (whole : Bool := true) : Except String String := do
  let fs ← p.prog_defs.filterMapM fun (i, d) => match d with
    | .Gfun (.Internal f) => some <$> fn i f (whole && posToNat i = posToNat p.prog_main) | _ => pure none
  let vs := p.prog_defs.filterMap fun (i, d) => match d with
    | .Gvar v => match v.gvar_init with
      | [.Init_space n] => some s!"\t.local {sym i}\n\t.comm {sym i},{intOfZ n},16\n"
      -- memory with contents gets a section of its own, so that a linker script can place it
      | l => some (s!"\t.section .kernel,\"aw\",@progbits\n\t.globl {sym i}\n{sym i}:\n" ++ String.join (l.map fun d => match d with
        | .Init_space n => s!"\t.zero {intOfZ n}\n" | .Init_int64 n => s!"\t.quad {intOfZ (Integers.Int64.unsigned n)}\n"
        | _ => "\t.error \"static data not covered by the test printer\"\n"))
    | _ => none
  let cs := lits ((String.join fs).splitOn "\n")
  let data := if cs.isEmpty then "" else "\t.section .rodata\n\t.balign 8\n" ++ String.join (cs.map fun c => s!".LQ{c}: .quad {c}\n")
  return "\t.text\n" ++ String.join fs ++ String.join vs ++ data ++ "\t.section .note.GNU-stack,\"\",@progbits\n"
open CompCert4Lean.Foundation.RocqString.Rocq.Coq.Strings.String in
def chars : string → List Char | .EmptyString => [] | .String c s => Char.ofNat c.toNat :: chars s
def msg : Errors.errcode → String
  | .MSG s => String.ofList (chars s) | .CTX p | .POS p => s!" {posToNat p} "
open Cfrontend.Ctypes in
/-- declares the harness's panic function, number 1000 -/
def withPanic (p : Cfrontend.Clight.program) : Cfrontend.Clight.program :=
  { p with prog_defs := p.prog_defs ++ [(fid 1000, .Gfun (.External
      (.EF_external (cstr "panic") (signature_of_type [] .Tvoid AST.cc_default)) [] .Tvoid AST.cc_default))] }
/-- compile a module; a panic calls the test harness, as in `CPrint` -/
def run (opt : Bool) (M : TModule) : IO Unit := do
  match compile Print.panicS M with
  | none => throw (IO.userError "not translated to Clight")
  | some fs =>
    match compileAsm opt (withPanic (progE fs 0)) with
    | .Error e => throw (IO.userError ("CompCert4Lean refused the program: " ++ String.join (e.map msg)))
    | .OK p => match program p false with
      | .ok s => IO.print s
      | .error e => throw (IO.userError e)
/-- compile exactly the program of the theorems, in which a panic stops for ever -/
def runMain (opt : Bool) (M : TModule) (prog : List Cfrontend.Clight.function → Cfrontend.Clight.program := fun fs => progE fs 0) : IO Unit := do
  match compile halt M with
  | none => throw (IO.userError "not translated to Clight")
  | some fs => match compileAsm opt (prog fs) with
    | .Error e => throw (IO.userError ("CompCert4Lean refused the program: " ++ String.join (e.map msg)))
    | .OK p => match program p with
      | .ok s => IO.print s
      | .error e => throw (IO.userError e)
end MIR.Cl.AsmPrint
