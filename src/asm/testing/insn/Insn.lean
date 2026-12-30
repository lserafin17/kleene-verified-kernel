-- SPDX-License-Identifier: LicenseRef-INRIA-CompCert
/-
  Compares `Machine.lean` with a real processor, for the instructions that the compiler's printer writes for CompCert's instructions (`Lower.lean`).

    Insn gen SEED N     writes tests.s, with N random instructions
    Insn check SEED N   reads what `driver.c` has printed from its input, and compares

  `ins` and what it needs are copied from `AsmPrint.lean` (by run.sh, into Printer.lean).
-/
import Lower
import Printer
open CompCert4Lean CompCert4Lean.X86.Asm CompCert4Lean.Lib CompCert4Lean.Lib.Integers
open CompCert4Lean.Foundation.Numbers.Rocq.Coq (intOfZ zOfInt posOfNat)
open Machine Lower

instance : Inhabited ireg := ⟨.RAX⟩
instance : Inhabited testcond := ⟨.Cond_e⟩
abbrev G := StateM StdGen
def rnd (n : Nat) : G Nat := do let g ← get; let (x, g) := randNat g 0 (n - 1); set g; return x
def pick {A} [Inhabited A] (l : Array A) : G A := do return l[← rnd l.size]!
def regs : Array ireg := #[.RAX, .RBX, .RCX, .RDX, .RSI, .RDI, .RBP, .R8, .R9, .R10, .R11, .R12, .R13, .R14, .R15]
def r : G ireg := pick regs
def big : G Int := do
  match ← rnd 6 with
  | 0 => return (← rnd 300) - 150
  | 1 => pick #[0, 1, -1, 2^31, 2^31 - 1, -2^31, 2^32, 2^32 - 1, 2^63 - 1, -2^63, 2^47, 511, 4095, 0x000ffffffffff000]
  | 2 => return (← rnd (2^32)) - 2^31
  | _ => return (← rnd (2^64)) - 2^63
def n32 : G Integers.int := do return Integers.Int.repr (zOfInt (← big))
def n64 : G Integers.int64 := do return Integers.Int64.repr (zOfInt (← big))
def symId : Common.AST.ident := posOfNat 900
def scale : G Int := pick #[1, 2, 4, 8]
/-- an address for `lea`: any -/
def anyAddr : G addrmode := do
  let b ← if (← rnd 5) = 0 then pure none else some <$> r
  let i ← if (← rnd 2) = 0 then pure none else do pure (some ((← r), zOfInt (← scale)))
  let c ← if b.isNone ∧ i.isNone ∨ (← rnd 6) = 0 then pure (.inr (symId, Ptrofs.repr (zOfInt (← rnd 200)))) else .inl <$> zOfInt <$> (do if (← rnd 2) = 0 then return (← rnd 300) - 150 else return (← rnd (2^32)) - 2^31)
  return .Addrmode b i c
/-- an address for loads and stores, which the driver can bring into its buffer by changing one register -/
def memAddr : G addrmode := do
  match ← rnd 6 with
  | 0 => return .Addrmode none none (.inr (symId, Ptrofs.repr (zOfInt (16 + (← rnd 32)))))
  | 1 => return .Addrmode none (some ((← r), zOfInt (← scale))) (.inr (symId, Ptrofs.repr (zOfInt (← rnd 32))))
  | 2 => return .Addrmode (some .RSP) none (.inl (zOfInt (← rnd 200)))
  | 3 => return .Addrmode (some (← r)) none (.inl (zOfInt ((← rnd 4000) - 2000)))
  | _ =>
    let b ← r; let i ← r; let s ← scale
    return .Addrmode (some b) (if b = i then none else some (i, zOfInt s)) (.inl (zOfInt ((← rnd 4000) - 2000)))
def tc : G testcond := pick #[.Cond_e, .Cond_ne, .Cond_b, .Cond_be, .Cond_ae, .Cond_a, .Cond_l, .Cond_le, .Cond_ge, .Cond_g]
def lbl : label := posOfNat 1
def amount (n : Nat) : G Integers.int := do return Integers.Int.repr (zOfInt ((← rnd n : Nat) : Int))
/-- what is tested: an instruction of CompCert, a call or a return, or an instruction of the model with its text -/
inductive T | i (i : instruction) | call | ret | o (o : Op) (txt : String) (a : Option addrmode)
instance : Inhabited T := ⟨.ret⟩
def kinds : Array (G T) :=
  let i (g : G instruction) : G T := .i <$> g
  #[i (.Pmov_rr <$> r <*> r), i (.Pmovl_ri <$> r <*> n32), i (.Pmovq_ri <$> r <*> n64), i ((.Pmov_rs · symId) <$> r),
    i (.Pmovl_rm <$> r <*> memAddr), i (.Pmovq_rm <$> r <*> memAddr), i (.Pmovl_mr <$> memAddr <*> r), i (.Pmovq_mr <$> memAddr <*> r), i (.Pmov_rm_a <$> r <*> memAddr), i (.Pmov_mr_a <$> memAddr <*> r),
    i (.Pmovb_mr <$> memAddr <*> r), i (.Pmovw_mr <$> memAddr <*> r), i (.Pmovzb_rr <$> r <*> r), i (.Pmovzb_rm <$> r <*> memAddr), i (.Pmovsb_rr <$> r <*> r), i (.Pmovsb_rm <$> r <*> memAddr),
    i (.Pmovzw_rr <$> r <*> r), i (.Pmovzw_rm <$> r <*> memAddr), i (.Pmovsw_rr <$> r <*> r), i (.Pmovsw_rm <$> r <*> memAddr), i (.Pmovzl_rr <$> r <*> r), i (.Pmovsl_rr <$> r <*> r), i (.Pmovls_rr <$> r),
    i (.Pleal <$> r <*> anyAddr), i (.Pleaq <$> r <*> anyAddr), i (.Pnegl <$> r), i (.Pnegq <$> r), i (.Paddl_ri <$> r <*> n32), i (.Paddq_ri <$> r <*> n64), i (.Psubl_rr <$> r <*> r), i (.Psubq_rr <$> r <*> r),
    i (.Pimull_rr <$> r <*> r), i (.Pimulq_rr <$> r <*> r), i (.Pimull_ri <$> r <*> n32), i (.Pimulq_ri <$> r <*> n64), i (.Pimull_r <$> r), i (.Pimulq_r <$> r), i (.Pmull_r <$> r), i (.Pmulq_r <$> r),
    i (pure .Pcltd), i (pure .Pcqto), i (.Pdivl <$> r), i (.Pdivq <$> r), i (.Pidivl <$> r), i (.Pidivq <$> r), i (.Pdivl <$> r), i (.Pdivq <$> r), i (.Pidivl <$> r), i (.Pidivq <$> r),
    i (.Pandl_rr <$> r <*> r), i (.Pandq_rr <$> r <*> r), i (.Pandl_ri <$> r <*> n32), i (.Pandq_ri <$> r <*> n64),
    i (.Porl_rr <$> r <*> r), i (.Porq_rr <$> r <*> r), i (.Porl_ri <$> r <*> n32), i (.Porq_ri <$> r <*> n64), i (.Pxorl_r <$> r), i (.Pxorq_r <$> r), i (.Pxorl_rr <$> r <*> r), i (.Pxorq_rr <$> r <*> r),
    i (.Pxorl_ri <$> r <*> n32), i (.Pxorq_ri <$> r <*> n64), i (.Pnotl <$> r), i (.Pnotq <$> r),
    i (.Psall_ri <$> r <*> amount 32), i (.Psalq_ri <$> r <*> amount 64), i (.Pshrl_ri <$> r <*> amount 32), i (.Pshrq_ri <$> r <*> amount 64), i (.Psarl_ri <$> r <*> amount 32), i (.Psarq_ri <$> r <*> amount 64), i (.Prorl_ri <$> r <*> amount 32), i (.Prorq_ri <$> r <*> amount 64),
    i (.Psall_rcl <$> r), i (.Psalq_rcl <$> r), i (.Pshrl_rcl <$> r), i (.Pshrq_rcl <$> r), i (.Psarl_rcl <$> r), i (.Psarq_rcl <$> r),
    i (.Pcmpl_rr <$> r <*> r), i (.Pcmpq_rr <$> r <*> r), i (.Pcmpl_ri <$> r <*> n32), i (.Pcmpq_ri <$> r <*> n64), i (.Ptestl_rr <$> r <*> r), i (.Ptestq_rr <$> r <*> r), i (.Ptestl_ri <$> r <*> n32), i (.Ptestq_ri <$> r <*> n64),
    i (.Pcmov <$> tc <*> r <*> r), i (.Pcmov <$> tc <*> r <*> r), i (.Psetcc <$> tc <*> r), i (.Psetcc <$> tc <*> r), i (pure (.Pjmp_l lbl)), i ((.Pjcc · lbl) <$> tc), i ((.Pjcc · lbl) <$> tc), i ((.Pjcc · lbl) <$> tc), pure .call, pure .ret]
/-- an address on the stack or elsewhere, for push and pop -/
def pAddr : G addrmode := do
  if (← rnd 2) = 0 then return .Addrmode (some .RSP) none (.inl (zOfInt ((← rnd 3) * 8 - 8))) else return .Addrmode (some (← r)) none (.inl (zOfInt ((← rnd 4000) - 2000)))
def stackOps : Array (G T) := #[
  (do let a ← r; return .o (.push (reg a)) s!"pushq {Printer.r64 a}" none), (do return .o (.push 7) "pushq %rsp" none),
  (do let n ← rnd (2^32); let n : Int := n - 2^31; return .o (.pushi (BitVec.ofInt 64 n)) s!"pushq ${n}" none),
  (do let a ← pAddr; return .o (.pushm (addr (fun _ => 0) a)) s!"pushq {Printer.adr a}" (some a)), (do let a ← r; return .o (.pop (reg a)) s!"popq {Printer.r64 a}" none), (do return .o (.pop 7) "popq %rsp" none),
  (do let a ← pAddr; return .o (.popm (addr (fun _ => 0) a)) s!"popq {Printer.adr a}" (some a))]
def allKinds := kinds ++ stackOps
def tests (seed n : Nat) : Array T := ((Array.range n).mapM fun k => allKinds[k % allKinds.size]! : G _).run' (mkStdGen seed)

/-- the memory operand: what the driver needs to choose the registers -/
def operand : T → Option addrmode
  | .i i => match i with
    | .Pmovl_rm _ a | .Pmovq_rm _ a | .Pmov_rm_a _ a | .Pmovzb_rm _ a | .Pmovsb_rm _ a | .Pmovzw_rm _ a | .Pmovsw_rm _ a
    | .Pmovl_mr a _ | .Pmovq_mr a _ | .Pmov_mr_a a _ | .Pmovb_mr a _ | .Pmovw_mr a _ => some a
    | _ => none
  | .o _ _ a => a
  | _ => none
/-- kind (0 none, 1 call, 2 ret, 3 memory, 4 division, 5 push or pop with memory), base, index, scale, constant, symbol -/
def info (t : T) : List Int := match t with
  | .call => [1, -1, -1, 0, 0, 0] | .ret => [2, -1, -1, 0, 0, 0]
  | .i (.Pdivl s) => [4, (reg s).val, 32, 0, 0, 0] | .i (.Pdivq s) => [4, (reg s).val, 64, 0, 0, 0] | .i (.Pidivl s) => [4, (reg s).val, 32, 1, 0, 0] | .i (.Pidivq s) => [4, (reg s).val, 64, 1, 0, 0]
  | _ => match operand t with
    | none => [0, -1, -1, 0, 0, 0]
    | some (.Addrmode b i c) => [match t with | .o .. => 5 | _ => 3, (b.map fun r => ((reg r).val : Int)).getD (-1), (i.map fun r => ((reg r.1).val : Int)).getD (-1), (i.map fun r => intOfZ r.2).getD 0, match c with | .inl n => intOfZ n | .inr (_, o) => intOfZ (Ptrofs.unsigned o), match c with | .inl _ => 0 | _ => 1]
def names : Array String := #["rax", "rbx", "rcx", "rdx", "rsi", "rdi", "rbp", "rsp", "r8", "r9", "r10", "r11", "r12", "r13", "r14", "r15"]
def gen (seed n : Nat) : IO Unit := do
  let ts := tests seed n
  let mut out := "\t.text\n"
  let mut consts : List String := []
  let mut tab := "\t.data\n\t.globl table, ntests\nntests: .quad " ++ toString n ++ "\ntable:\n"
  for k in [0:n] do
    let t := ts[k]!
    let ls ← match t with
      | .i i => match Printer.ins k 0 i with | .ok ls => pure ls | .error e => throw (IO.userError e)
      | .call => pure [s!"call .L{k}_1"] | .ret => pure ["ret"] | .o _ t _ => pure [t]
    consts := Printer.lits ls ++ consts
    out := out ++ s!"t{k}:\n\tjmp enter\nb{k}:\n" ++ String.join (ls.map fun l => "\t" ++ l ++ "\n") ++ s!"n{k}:\n\tmovq $0, took\n\tjmp leave\n.L{k}_1:\n\tmovq $1, took\n\tjmp leave\n"
    tab := tab ++ s!"\t.quad b{k}, n{k}, .L{k}_1" ++ String.join ((info t).map fun x => s!", {x}") ++ "\n"
  IO.println (out ++ tab ++ "\t.section .rodata\n\t.balign 8\n" ++ String.join (consts.eraseDups.map fun c => s!".LQ{c}: .quad {c}\n") ++ "\t.section .note.GNU-stack,\"\",@progbits")

def hex (s : String) : Nat := s.foldl (fun a c => a * 16 + (if c.isDigit then c.toNat - 48 else c.toNat - 87)) 0
def flagsOf (n : Nat) : Flags := ⟨n.testBit 6, n.testBit 0, n.testBit 7, n.testBit 11⟩
/-- a block of code, at addresses of its own; what comes behind the last instruction is `nxt` -/
def run (E : Env) (nxt : Word) : List Op → St → Option (St × Word)
  | [], s => some (s, nxt)
  | [o], s => exec E nxt o s
  | o :: os, s => do let (s, _) ← exec E nxt o s; run E nxt os s
def check (seed n : Nat) : IO Unit := do
  let ts := tests seed n
  let i ← IO.getStdin
  let mut buf : Nat := 0
  let mut cases := 0
  let mut bad := 0
  let mut faults := 0
  let mut seen : Array Nat := Array.replicate allKinds.size 0
  repeat
    let l ← i.getLine
    if l.isEmpty then break
    let w := (l.trimAscii.toString.splitOn " ").toArray
    if w[0]! = "buf" then buf := hex w[1]!; continue
    -- k nxt tgt | 16 registers, flags, 64 bytes | fault took | the same
    let k := w[0]!.toNat!
    let t := ts[k]!
    let nxt : Word := BitVec.ofNat 64 (hex w[1]!); let tgt : Word := BitVec.ofNat 64 (hex w[2]!)
    let g0 := (Array.range 16).map fun j => BitVec.ofNat 64 (hex w[3 + j]!)
    let f0 := flagsOf (hex w[19]!)
    let bytes (s : String) : Array (BitVec 8) := let c := s.toList.toArray; (Array.range 64).map fun j => BitVec.ofNat 8 (hex (String.ofList [c[2 * j]!, c[2 * j + 1]!]))
    let m0 := bytes w[20]!
    let inb (a : Word) : Bool := buf ≤ a.toNat && a.toNat < buf + 64
    let s : St := ⟨fun r => g0[r.val]!, f0, fun a => if inb a then m0[a.toNat - buf]! else 0⟩
    let ops ← match t with
      | .i i => match lower (fun _ => BitVec.ofNat 64 buf) (fun _ => some tgt) i with | some o => pure o | none => throw (IO.userError s!"not covered: test {k}")
      | .call => pure [.call tgt] | .ret => pure [.ret] | .o o _ _ => pure [o]
    let g1 := (Array.range 16).map fun j => BitVec.ofNat 64 (hex w[23 + j]!)
    let f1 := flagsOf (hex w[39]!)
    let m1 := bytes w[40]!
    let res := run ⟨inb, inb, f1⟩ nxt ops s
    let ok := match res with
      | none => w[21]! == "1"
      | some (s', ip) => w[21]! == "0" && (ip == if w[22]! == "1" then tgt else nxt) && (Array.range 16).all (fun j => s'.g (Fin.ofNat 16 j) == g1[j]!) && s'.fl == f1 && (Array.range 64).all fun j => s'.mem (BitVec.ofNat 64 (buf + j)) == m1[j]!
    cases := cases + 1
    if res.isNone then faults := faults + 1
    seen := seen.modify (k % allKinds.size) (· + 1)
    if !ok then
      bad := bad + 1
      if bad ≤ 10 then
        let txt := match t with | .i i => (match Printer.ins k 0 i with | .ok ls => toString ls | .error e => e) | .call => "call" | .ret => "ret" | .o _ t _ => t
        IO.println s!"DIFFERENT: test {k}: {txt}\n  {l}"
        match res with | none => IO.println "  model: no result" | some (s', ip) => IO.println s!"  model: {repr ((Array.range 16).map fun j => s'.g (Fin.ofNat 16 j))} {repr s'.fl} {repr ip}"
  IO.println s!"{cases} cases, {ts.size} instructions of {allKinds.size} kinds (each at least {seen.foldl min cases} cases), {faults} without a result, {bad} differences"
  if bad > 0 || cases = 0 then IO.Process.exit 1
def main : List String → IO Unit
  | ["gen", s, n] => gen s.toNat! n.toNat!
  | ["check", s, n] => check s.toNat! n.toNat!
  | _ => throw (IO.userError "gen SEED N or check SEED N")
