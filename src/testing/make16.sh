#!/bin/sh
# SPDX-License-Identifier: Apache-2.0
# Makes Tests16.lean from tests16.rs: the translator's output, and a harness for arrays of structures, arrays and enums.
sed '/^fn main/,$d' tests16.rs > cut16.rs
rustc --crate-type=lib -C panic=abort -C debug-assertions=off -C overflow-checks=on -C opt-level=0 --emit=mir=cut16.mir cut16.rs 2>/dev/null
{ echo '/- Made by make16.sh; compares Core MIR with compiled Rust. -/'
  echo 'import Calls'; echo 'open MIR MIR.Calls'; echo 'namespace T16'
  python3 ../mir2lean.py --structs=cut16.rs --module=prog --boot=kstart cut16.mir || echo "translation failed"
  cat <<'END'
/-! The frame of the function called lies in cells from 4096 on, uninitialized at the start; for `boot` and `fill` there are
the 58 cells of a table instead, all zeros.  There is no other memory. -/
def base : Nat := 4096
def cellsMax : Nat := 260
/-- tabulates locals and memory now and then, so that long runs do not exhaust the interpreter's stack -/
def tidy : Calls.Cfg → Calls.Cfg
  | .run f ss t h s k =>
    let a := (Array.range 700).map s
    let c := (Array.range cellsMax).map fun i => h (.ptr (base + i))
    .run f ss t (fun | .ptr p => if base ≤ p ∧ p < base + cellsMax then c[p - base]! else none | _ => none)
      (fun x => a.getD x .uninit) k
  | c => c
partial def go (c : Calls.Cfg) : Calls.Cfg :=
  match exec prog 100 [] c [] with
  | (.run f ss t h s k, _) => go (tidy (.run f ss t h s k))
  | (c, _) => c
def showR (c : Calls.Cfg) : String := match c with
  | .done _ s => match s 0 with | .int n => toString n | _ => "not an integer"
  | .panic => "panic" | .ub => "undefined behaviour" | .run .. => "unfinished"
def runOne (l : String) : String :=
  match l.trimAscii.toString.splitOn " " with
  | f :: as =>
    let args := as.map fun x => Val.int x.toInt!
    let table := f == "boot" || f == "fill"
    let n := if table then 58 else (frames.lookup f).getD 0
    let h : FailKAT.Heap Val := fun | .ptr p => if base ≤ p ∧ p < base + n then some (if table then .int 0 else .uninit) else none | _ => none
    let start := fun (g : String) (h : FailKAT.Heap Val) (vs : List Val) => go (Calls.enter prog g (some 0) h (argL vs) [])
    if f == "fill" then
      match start "fill" h (.ptr base :: args) with
      | .done h' _ => showR (start "sum" h' [.ptr base])
      | c => showR c
    else if f == "boot" then showR (start "boot" h [.ptr base])
    else showR (start f h (args ++ if n = 0 then [] else [.ptr base]))
  | [] => ""
end T16
partial def main : IO Unit := do
  let l ← (← IO.getStdin).getLine
  if l.isEmpty then return
  IO.println (T16.runOne l); main
END
} > Tests16.lean
