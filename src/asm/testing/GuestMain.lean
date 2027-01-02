-- SPDX-License-Identifier: LicenseRef-INRIA-CompCert
/- Writes the bytes of the theorems in GuestTty.lean, `Guest.Tty.text` and `Guest.Tty.Opt.text`, to testing/boot/tty_false.bin and tty_true.bin, for `solo.py tty` and `solo.py ttytrace`,
   and those of GuestPipe.lean, the two programs of the pipe, to pipe_first_*.bin and pipe_second_*.bin, for `solo.py pipe`,
   and those of GuestLocks.lean, the program that starts the others, the lock server and a client, to locks_0_*.bin to locks_2_*.bin, for `solo.py locks`,
   and those of GuestAmong.lean, the lock server and the client that ask the kernel who has sent a message, to guard_1_*.bin and guard_2_*.bin, for `solo.py guard`,
   and those of GuestStoreAmong.lean, the store and the program that uses it, to store_1_*.bin and store_2_*.bin, for `solo.py stored`,
   and that of GuestPorter.lean, the porter that answers everybody who knocks, to porter_*.bin, for `solo.py porter`,
   and that of GuestDesk.lean, the desk that listens to one at a time, to desk_*.bin, for `solo.py desk`,
   and looks whether the program without optimizations, printed, is the one that the tests with external calls run (`compare_io.sh`).  (The other one is compiled a little differently there, with jumps instead of calls at the end of functions.)  From asm/, after `lake build GuestPipe GuestLocks GuestAmong GuestStoreAmong GuestPorter AsmPrint`: lake env lean --run testing/GuestMain.lean -/
import AsmPrint
import GuestPipe
import GuestLocks
import GuestAmong
import GuestStoreAmong
import GuestPorter
import GuestDesk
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
  for (k, n) in [(0, if opt then GuestLocks.Starter.Opt.stack else GuestLocks.Starter.stack), (1, if opt then GuestLocks.Keeper.Opt.stack else GuestLocks.Keeper.stack), (2, if opt then GuestLocks.Writer.Opt.stack else GuestLocks.Writer.stack)] do
    let l := (GuestLocks.prog opt opt opt k).l
    IO.FS.writeBinFile s!"../testing/boot/locks_{k}_{opt}.bin" ⟨(l.map UInt8.ofNat).toArray⟩
    IO.println s!"locks, page {k}, optimized: {opt}: {l.length} bytes, {n} bytes of stack"
  for (k, n) in [(1, if opt then GuestGuard.Server.Opt.stack else GuestGuard.Server.stack), (2, if opt then GuestGuard.Member.Opt.stack else GuestGuard.Member.stack)] do
    let l := (GuestGuard.prog opt opt k).l
    IO.FS.writeBinFile s!"../testing/boot/guard_{k}_{opt}.bin" ⟨(l.map UInt8.ofNat).toArray⟩
    IO.println s!"guard, page {k}, optimized: {opt}: {l.length} bytes, {n} bytes of stack"
  for (k, n) in [(1, if opt then GuestStore.Server.Opt.stack else GuestStore.Server.stack), (2, if opt then GuestStore.Scribe.Opt.stack else GuestStore.Scribe.stack)] do
    let l := (GuestStore.prog opt opt k).l
    IO.FS.writeBinFile s!"../testing/boot/store_{k}_{opt}.bin" ⟨(l.map UInt8.ofNat).toArray⟩
    IO.println s!"store, page {k}, optimized: {opt}: {l.length} bytes, {n} bytes of stack"
  let l := (GuestPorter.prog_ opt 1).l
  IO.FS.writeBinFile s!"../testing/boot/porter_{opt}.bin" ⟨(l.map UInt8.ofNat).toArray⟩
  IO.println s!"porter, optimized: {opt}: {l.length} bytes, {if opt then GuestPorter.Opt.stack else GuestPorter.stack} bytes of stack"
  let l := (GuestDesk.prog_ opt 1).l
  IO.FS.writeBinFile s!"../testing/boot/desk_{opt}.bin" ⟨(l.map UInt8.ofNat).toArray⟩
  IO.println s!"desk, optimized: {opt}: {l.length} bytes, {if opt then GuestDesk.Opt.stack else GuestDesk.stack} bytes of stack"
  IO.println s!"the filter: {(Guest.Pipe.filt opt).length} bytes, {if opt then Guest.Filter.Opt.stack else Guest.Filter.stack} bytes of stack"
