-- SPDX-License-Identifier: LicenseRef-INRIA-CompCert
/- Checks that `kernelAsm img` of KernelCompiled.lean and `Opt.kernelAsm img` of KernelCompiledOpt.lean, the very terms of the theorems, are printed as the programs that testing/boot/build_cc.sh runs in QEMU with OPT=false and OPT=true,
   for an image of zeros and one of arbitrary words (or, with an argument, a file like testing/boot/image.bin).  From asm/: lake env lean --run testing/KernelRunsMain.lean -/
import AsmPrint
import KernelCompiledOpt
open MIR.Cl KernelRuns CompCert4Lean
def check (name : String) (img : Nat → Nat) : IO Unit := do
 for (opt, tp) in [(false, kernelAsm img), (true, Opt.kernelAsm img)] do
  let s ← IO.ofExcept (AsmPrint.program tp)
  let s2 ← match AsmPrint.compileAsm opt (Evaluate.clightBy TrapC.progT fun fs => KernelMain.progK fs img 0x400000) with
    | .OK p => IO.ofExcept (AsmPrint.program p) | .Error _ => throw (IO.userError "no program")
  unless s == s2 do throw (IO.userError (name ++ ": different programs"))
  IO.println s!"{name}, optimized: {opt}: the same program, {(s.splitOn "\n").length} lines, {s.length} characters"
def main (as : List String) : IO Unit := do
  check "zeros" fun _ => 0
  check "arbitrary" fun i => (i * 0x9e3779b97f4a7c15 + 12345) % 2 ^ 64
  for f in as do
    let b ← IO.FS.readBinFile f
    check f fun i => (List.range 8).foldr (fun j n => n * 256 + (b.get! (8 * i + j)).toNat) 0
