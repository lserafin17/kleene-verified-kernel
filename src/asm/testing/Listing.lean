-- SPDX-License-Identifier: LicenseRef-INRIA-CompCert
/- Prints the code that the theorems of asm/KernelImage.lean are about (`Spots.whole`), one instruction per line: address, address of the next one, instruction; asm/testing/places.py compares it with the disassembled file.
   lake env lean --run testing/Listing.lean true     (in asm/; `false`: without CompCert's optimizations)
   `bytes true`: prints the bytes that the theorems of asm/KernelStarts.lean ask for: address, bytes; but for the page tables and the kernel's structure.   `boot true`: the start-up code, as the first form; of the instructions with 32 bits the addresses are physical ones.
   `decode`: reads lines with an address and bytes, and prints length and instruction, or - if Decode.lean and StartUp.lean have no answer -/
import KernelStarts
open Machine KernelRuns CompCert4Lean CompCert4Lean.Common
open OneCpu (XOp)
def n64 : List String := ["rax","rbx","rcx","rdx","rsi","rdi","rbp","rsp","r8","r9","r10","r11","r12","r13","r14","r15"]
def r (z : Size) (d : Reg) : String := let i := d.val
  "%" ++ if i < 8 then (match z with
    | .q => n64 | .l => ["eax","ebx","ecx","edx","esi","edi","ebp","esp"] | .w => ["ax","bx","cx","dx","si","di","bp","sp"] | .b => ["al","bl","cl","dl","sil","dil","bpl","spl"])[i]!
  else n64[i]! ++ (match z with | .q => "" | .l => "d" | .w => "w" | .b => "b")
def sz : Width → Size | .l => .l | .q => .q
def sx : Size → String | .b => "b" | .w => "w" | .l => "l" | .q => "q"
def ws (w : Width) : String := sx (sz w)
def ad (a : Addr) : String := s!"[{(a.base.map (r .q)).getD ""};{(a.index.map (r .q ·.1)).getD ""};{(a.index.map (toString ·.2.toNat)).getD ""};{a.disp.toNat}]"
def im (w : Width) (n : Word) : String := s!"${n.toNat % 2 ^ w.bits}"
def cn (c : Cond) : String := ((toString (repr c)).splitOn ".").getLast!
def bn (b : Bin) : String := ((toString (repr b)).splitOn ".").getLast!
def sn (b : Sh) : String := ((toString (repr b)).splitOn ".").getLast!
def tx : Op → String
  | .mov w d s => s!"mov{ws w} {r (sz w) s} {r (sz w) d}" | .imm w d n => s!"mov{ws w} {im w n} {r (sz w) d}"
  | .lea w d a => s!"lea{ws w} {ad a} {r (sz w) d}"
  | .load .q _ d a => s!"movq {ad a} {r .q d}" | .load .l _ d a => s!"movl {ad a} {r .l d}"
  | .load z s d a => s!"mov{if s then "s" else "z"}{sx z}l {ad a} {r .l d}"
  | .store z a s => s!"mov{sx z} {r z s} {ad a}"
  | .ext z s d x => s!"mov{if s then "s" else "z"}{sx z}l {r z x} {r .l d}"
  | .sxd d s => s!"movslq {r .l s} {r .q d}" | .neg w d => s!"neg{ws w} {r (sz w) d}" | .not w d => s!"not{ws w} {r (sz w) d}"
  | .bin o w d s => s!"{bn o}{ws w} {r (sz w) s} {r (sz w) d}" | .bini o w d n => s!"{bn o}{ws w} {im w n} {r (sz w) d}"
  | .sh o w d n => s!"{sn o}{ws w} ${n} {r (sz w) d}" | .shc o w d => s!"{sn o}{ws w} %cl {r (sz w) d}"
  | .mul w s x => s!"{if s then "imul" else "mul"}{ws w} {r (sz w) x}" | .sxa .l => "cltd" | .sxa .q => "cqto"
  | .div w s x => s!"{if s then "idiv" else "div"}{ws w} {r (sz w) x}"
  | .cmp w a b => s!"cmp{ws w} {r (sz w) b} {r (sz w) a}" | .cmpi w a n => s!"cmp{ws w} {im w n} {r (sz w) a}"
  | .test w a b => s!"test{ws w} {r (sz w) b} {r (sz w) a}" | .testi w a n => s!"test{ws w} {im w n} {r (sz w) a}"
  | .cmov c d s => s!"cmov{cn c}q {r .q s} {r .q d}" | .setb c d => s!"set{cn c} {r .b d}" | .nop => "nop"
  | .jmp t => s!"jmp {t.toNat}" | .jcc c t => s!"j{cn c} {t.toNat}" | .call t => s!"call {t.toNat}" | .ret => "ret"
  | .push s => s!"pushq {r .q s}" | .pushi n => s!"pushq {im .q n}" | .pushm a => s!"pushq {ad a}" | .pop d => s!"popq {r .q d}" | .popm a => s!"popq {ad a}"
def txt : XOp → String
  | .op o => tx o | .cld => "cld clac" | .cr3 x => s!"movq {r .q x} %cr3" | .iretq => "iretq" | .inb => "inb (%dx) %al" | .outb => "outb %al (%dx)"
  | .lidt t => s!"lidt ${t.base.toNat} ${t.limit}" | .wait => "sti hlt"
def list (S : Spots) {N : Nat} (ok : S.Fine N) : Errors.res X86.Asm.program → IO Unit
  | .OK p => do
    let l := (S.whole ok p).toArray
    for x in l do for (a, o, n) in Linked.items x do IO.println s!"{a.toNat} {n.toNat} {txt o}"
  | _ => throw (IO.userError "not compiled")
def ins : Decode.Ins → String
  | .x o => txt o
  | .bin b d a => s!"{bn b}q {ad a} {r .q d}" | .cmp d a => s!"cmpq {ad a} {r .q d}" | .test d a => s!"testq {r .q d} {ad a}"
  | .lidt a => s!"lidt {ad a}"
def sys : StartUp.Sys → String
  | .lgdt a => s!"lgdt {ad a}" | .ltr x => s!"ltr {r .l x}" | .out p => s!"outb %al ${p}"
  | .seg k x => s!"movl {r .l x} %{(["es", "cs", "ss", "ds", "fs", "gs"][k]?).getD "?"}"
def bop : StartUp.BOp → String | .old o => txt o | .sys i => sys i
def ear : Early.Ins → String
  | .cli => "cli" | .imm x n => s!"movl ${n} {r .l x}" | .cr k x => s!"movl {r .l x} %cr{k}" | .wrmsr => "wrmsr" | .lgdt a => s!"lgdtl [;;;{a}]" | .far k n => s!"ljmp ${k} ${n}" | .big x n => s!"movq ${n} {r .q x}" | .jmp x => s!"jmp *{r .q x}"
def boot (F : Early.Front) (A : StartUp.Book) : IO Unit := do
  let mut i := 0
  for o in Early.front F A do IO.println s!"{Early.phys (F.loc i)} {Early.phys (F.loc (i + 1))} {ear o}"; i := i + 1
  i := 0
  for o in StartUp.boot A do IO.println s!"{A.loc i} {A.loc (i + 1)} {bop o}"; i := i + 1
def dig (c : Char) : Nat := if c.isDigit then c.toNat - 48 else c.toNat - 87
def dec (l : String) : String := match l.splitOn " " with
  | [a, h] =>
    let cs := h.toList.toArray
    let B : Decode.Bytes := fun j => if j < 15 ∧ 2 * j + 1 < cs.size then some (dig cs[2 * j]! * 16 + dig cs[2 * j + 1]!) else none
    match Decode.decode B (BitVec.ofNat 64 a.toNat!), StartUp.decodeSys B (BitVec.ofNat 64 a.toNat!) with | some (i, n), _ => s!"{n} {ins i}" | none, some (i, n) => s!"{n} {sys i}" | none, none => "-"
  | _ => "?"
partial def decAll (h : IO.FS.Stream) : IO Unit := do
  let l ← h.getLine
  if !l.isEmpty then IO.println (dec l.trimAscii.toString); decAll h
def hex (b : Nat) : String := String.ofList [Nat.digitChar (b / 16), Nat.digitChar (b % 16)]
def main (args : List String) : IO Unit :=
  if args == ["decode"] then do decAll (← IO.getStdin)
  else if args.head? == some "bytes" then do for (a, l) in (if args == ["bytes", "true"] then fileOf Opt.front Opt.book Opt.spots.us.at Opt.frontBytes Opt.bootBytes Opt.text else fileOf front book spots.us.at frontBytes bootBytes text) do IO.println s!"{a} {String.join (l.map hex)}"
  else if args.head? == some "boot" then (if args == ["boot", "true"] then boot Opt.front Opt.book else boot front book)
  else if args == ["true"] then list Opt.spots Opt.spots_fine (X86.Asmgen.transf_program (Opt.L9 fun _ => 0)) else list spots spots_fine (X86.Asmgen.transf_program (L9 fun _ => 0))
