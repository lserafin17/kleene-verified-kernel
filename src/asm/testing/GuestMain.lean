-- SPDX-License-Identifier: LicenseRef-INRIA-CompCert
/- Writes the bytes of the theorems in GuestTty.lean, `Guest.Tty.text` and `Guest.Tty.Opt.text`, to testing/boot/tty_false.bin and tty_true.bin, for `solo.py tty` and `solo.py ttytrace`,
   and those of GuestPipe.lean, the two programs of the pipe, to pipe_first_*.bin and pipe_second_*.bin, for `solo.py pipe`,
   and looks whether the program without optimizations, printed, is the one that the tests with external calls run (`compare_io.sh`).  (The other one is compiled a little differently there, with jumps instead of calls at the end of functions.)  From asm/, after `lake build GuestPipe AsmPrint`: lake env lean --run testing/GuestMain.lean -/
import AsmPrint
import GuestPipe
open MIR.Cl CompCert4Lean
def main : IO Unit := do
 for (opt, tp, l, st) in [(false, Guest.Tty.ttyAsm, Guest.Tty.text, Guest.Tty.stack), (true, Guest.Tty.Opt.ttyAsm, Guest.Tty.Opt.text, Guest.Tty.Opt.stack)] do
  let s ← IO.ofExcept (AsmPrint.program tp)
  let s2 ← match AsmPrint.compileAsm opt (Guest.clightByX Tty.progT Tty.exts Guest.Tty.mk) with
    | .OK p => IO.ofExcept (AsmPrint.program p) | .Error _ => throw (IO.userError "no program")
  unless opt || s == s2 do throw (IO.userError "different programs")
  IO.FS.writeBinFile s!"../testing/boot/tty_{opt}.bin" ⟨(l.map UInt8.ofNat).toArray⟩
  IO.println s!"optimized: {opt}: {l.length} bytes, {st} bytes of stack"
  for (name, l) in [("first", Many.Piped.dress Many.Piped.headA Many.Piped.tailA (Guest.Pipe.lines opt)), ("second", Many.Piped.dress Many.Piped.headB Many.Piped.tailB (Guest.Pipe.filt opt))] do
    IO.FS.writeBinFile s!"../testing/boot/pipe_{name}_{opt}.bin" ⟨(l.map UInt8.ofNat).toArray⟩
    IO.println s!"pipe, {name}, optimized: {opt}: {l.length} bytes"
  IO.println s!"the filter: {(Guest.Pipe.filt opt).length} bytes, {if opt then Guest.Filter.Opt.stack else Guest.Filter.stack} bytes of stack"
