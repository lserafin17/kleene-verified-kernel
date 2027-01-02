-- SPDX-License-Identifier: Apache-2.0
/-
  Runs the kernel of `Trap.lean`, the very program that is verified there, on the inputs of gen_inputs10.py, and prints
  what tests10.rs prints.  Reads and writes by programs follow the model of the processor (`X86.user`) with the CR3 that
  `trap` returned, while tests10.rs uses the kernel's own `find` for them.
  Usage: lake env lean --run testing/Tests10.lean < testing/inputs10.txt
-/
import Trap
import Std.Data.HashMap
open FailKAT MIR MIR.Calls MIR.Calls.Paging
/-! The interpreter represents locals and memory by nested functions.  Here every step is one of `exec`,
    but the memory is kept in a hash table, and the locals are tabulated now and then. -/
abbrev Cells := Std.HashMap Nat Val
def look (H : Cells) : FailKAT.Heap Val := fun
  | .ptr a => if 4096 ≤ a ∧ a < 4096 + 131479 + 8192 then some (H.getD a (.int 0)) else none | _ => none
def tidy : Calls.Cfg → Calls.Cfg
  | .run f ss t h s k => let a := (Array.range 160).map s; .run f ss t h (fun x => a.getD x .uninit) k
  | c => c
partial def go (H : Cells) (n : Nat) (c : Calls.Cfg) : Cells × Calls.Cfg :=
  let c := if n % 50 = 0 then tidy c else c
  match c with
  | .run f (.store p o :: ss) t h s k =>
    match (exec Process.Trap.prog 1 [] (.run f (.store p o :: ss) t h s k) []).1, s p with
    | .run f ss t h' s' k, .ptr a =>
      let H := H.insert a ((h' (.ptr a)).getD .uninit)
      go H (n + 1) (.run f ss t (look H) s' k)
    | c, _ => (H, c)
  | .run .. => go H (n + 1) (exec Process.Trap.prog 1 [] c []).1
  | c => (H, c)
def nat (H : Cells) (a : Nat) : Nat := match H.getD a (.int 0) with | .int n => n.toNat | _ => 0
/-- the kernel's memory, the registers, CR3 -/
structure M where
  H : Cells := {}
  r : Array Nat := Array.replicate 18 0
  c : Nat := 0
  a : Nat := 256
/-- where the processor finds the word; the memory around the frames is empty -/
def place (m : M) (va : Nat) (a : X86.Acc) : Option Nat :=
  (X86.user (fun k => if 2097152 ≤ k ∧ k < 2097152 + 131072 then nat m.H (4100 + (k - 2097152)) else 0) m.c va a).map (· / 8 - 2097152 + 4100)
def frameAt := 4096 + 131141
def tab (H : Cells) (a n : Nat) := toString ((List.range n).map fun i => nat H (a + i))
partial def ops (m : M) (out : String) : List String → String
  | "b" :: i :: v :: l => set m out i.toNat! v l
  | "p" :: k :: v :: l => set m out (4 + k.toNat!) v l
  | "t" :: k :: v :: l => set m out (131076 + k.toNat!) v l
  | "k" :: k :: v :: l => set m out (131124 + k.toNat!) v l
  | "i" :: k :: v :: l => set m out (131479 + k.toNat!) v l
  | "C" :: v :: l => ops { m with c := v.toNat! } out l
  | "A" :: v :: l => ops { m with a := v.toNat! } out l
  | "B" :: pc :: l => call m out "boot" pc l
  | "R" :: i :: v :: l => user m out l (some { m with r := m.r.set! i.toNat! v.toNat! })
  | "L" :: i :: va :: l => user m out l ((place m va.toNat! .read).map fun a => { m with r := m.r.set! i.toNat! (nat m.H a) })
  | "X" :: i :: va :: l => user m out l ((place m va.toNat! .exec).map fun a => { m with r := m.r.set! i.toNat! (nat m.H a) })
  | "W" :: va :: v :: l => user m out l ((place m va.toNat! .write).map fun a => { m with H := m.H.insert a (.int v.toInt!) })
  | "T" :: why :: l => if m.c = 0 then ops m (out ++ "halted ") l else
      -- entering: the registers are stored, as `Step.trap` says
      let m := { m with H := (List.range 18).foldl (fun H i => H.insert (frameAt + i) (.int (m.r[i]!))) m.H }
      match go m.H 1 (Calls.enter Process.Trap.prog "console" (some 0) (look m.H) (argL [.ptr 4096, .int why.toInt!]) []) with
      | (H, .done _ s) =>
        let first := match s 0 with | .int n => s!"{n} " | _ => "? "
        -- as in the main loop: a program that asks for a character gets the answer
        match s 0 with
        | .int 257 =>
          match go H 1 (Calls.enter Process.Trap.prog "hear" (some 0) (look H) (argL [.ptr 4096, .int m.a]) []) with
          | (H, .done _ _) => call { m with H := H } out "trap" why l first
          | _ => out ++ "hear?"
        | _ => call { m with H := H } out "trap" why l first
      | _ => out ++ "console?"
  | _ =>
    let H := m.H
    let ws := (H.toList.filter fun x => 4100 ≤ x.1 ∧ x.1 < 4100 + 131072 ∧ nat H x.1 ≠ 0).mergeSort fun a b => a.1 ≤ b.1
    out ++ s!"| {tab H 4096 4} {tab H 135172 16} {tab H 135188 16} {tab H 135204 16} | {nat H 135220} {tab H 135221 16} {tab H 135237 18} {tab H 135255 288} {tab H 135543 16} {tab H 135559 16} |"
      ++ String.join (ws.map fun x => s!" {x.1 - 4100}:{nat H x.1}")
where
  set (m : M) (out : String) (a : Nat) (v : String) (l : List String) := ops { m with H := m.H.insert (4096 + a) (.int v.toInt!) } out l
  user (m : M) (out : String) (l : List String) (m' : Option M) :=
    if m.c = 0 then ops m (out ++ "halted ") l else match m' with | some m' => ops m' out l | none => ops m (out ++ "fault ") l
  -- `first` is printed only if the call doesn't panic, as in tests10.rs
  call (m : M) (out f x : String) (l : List String) (first : String := "") : String :=
    match go m.H 1 (Calls.enter Process.Trap.prog f (some 0) (look m.H) (argL [.ptr 4096, .int x.toInt!]) []) with
    | (H, .done _ s) =>
      -- leaving: CR3 and the registers are loaded
      let c := match s 0 with | .int n => n.toNat | _ => 0
      ops ⟨H, (Array.range 18).map fun i => nat H (frameAt + i), c, m.a⟩ (out ++ first ++ s!"{c} {tab H frameAt 18} ") l
    | (_, .panic) => out ++ "panic" | (_, .ub) => out ++ "UB" | _ => out ++ "?"
partial def loop (i : IO.FS.Stream) : IO Unit := do
  let l ← i.getLine
  if l.isEmpty then return
  IO.println (ops {} "" (l.trimAscii.toString.splitOn " ")); loop i
def main : IO Unit := do loop (← IO.getStdin)
