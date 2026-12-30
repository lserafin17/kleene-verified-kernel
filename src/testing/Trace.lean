-- SPDX-License-Identifier: Apache-2.0
/- Compares `deliver` and `exec` of Entry.lean with what QEMU does: reads boot/trace.txt (written by boot/trace.py) from standard input. -/
import Entry
open MIR MIR.Calls.Paging MIR.Calls.Paging.Process.Trap.Entry
/-- `frame`, and one word of the kernel's frames: the last entry `e` of the top table that `cr3` names, if that is one of them -/
def heap (f : Array Nat) (cr3 e : Nat) : FailKAT.Heap Val := fun x => match x with
  | .ptr a => if a < 131141 then (if a = 4 + (cr3 / 4096 - 4096) * 512 + 511 then some (.int e) else none) else (f[a - 131141]?).map fun n => .int n
  | _ => none
def fn (a : Array Nat) (d : Nat := 0) : Nat → Nat := fun i => (a[i]?).getD d
/-- the parts that are compared: place, registers, two flags, CR3, the 8 words below the top of the stack, `frame` -/
def pic (y : Lay) (s : Cpu) : Array Nat :=
  #[match s.mode with | .kern l => l | .user => 1000 | .halted => 2000] ++ (Array.range 16).map s.g ++ #[s.df.toNat, s.zf.toNat, s.cr3]
    ++ (Array.range 8).map (fun i => s.stk (y.top - 64 + 8 * i)) ++ (Array.range 18).map fun i => (word 0 s.h (131141 + i)).getD 0
/-- the same state from QEMU's numbers -/
def ofPic (X : X86.PMem) (y : Lay) (v : Array Nat) : Cpu :=
  ⟨X, heap (v.extract 28 46) v[19]! v[46]!, fn (v.extract 1 17), 0, 0, v[17]! == 1, v[18]! == 1, v[19]!, fun a => v[20 + (a - (y.top - 64)) / 8]!, .kern v[0]!⟩
/-- the layout that the linker has chosen, if it is as `Lay` demands -/
def lay (kv top : Nat) (loc : Array Nat) : Option Lay :=
  let f := fun pc => let a := loc.getD pc 0; if KV ≤ a ∧ a + 16 ≤ KV + 4092 * 4096 then a else KV
  if h : kv + 32 = KV + 4096 * 4096 ∧ KV + 65536 ≤ top ∧ top ≤ KV + 4092 * 4096 ∧ top % 16 = 0 ∧ (List.range 71).all (fun pc => f pc = loc.getD pc 0) then
    some ⟨kv, top, 65536, 60000, f, h.1, h.2.1, h.2.2.1, fun pc => by simp only [f]; split <;> omega, h.2.2.2.1, by decide, by omega⟩
  else none
/-- the kernel's own tables, as QEMU has them in its memory -/
def tables (v : Array Nat) : X86.PMem := fun k =>
  if k = 4092 * 512 + 511 then v[2]! else if k = 4094 * 512 + 510 then v[3]! else if k / 512 = 4093 then v[4 + k % 512]! else 0
/-- `KTab`, computed -/
def isKTab (X : X86.PMem) : Bool := X (4092 * 512 + 511) = kent && X (4094 * 512 + 510) = 4093 * 4096 + 35 && (List.range 512).all fun i => X (4093 * 512 + i) = i * 2097152 + 227
partial def main : IO UInt32 := do
  let inp ← IO.getStdin
  let mut y := lay0
  let mut X : X86.PMem := fun _ => 0
  let mut mapped := 0
  let mut s : Option Cpu := none      -- what the model expects next
  let mut last : Array Nat := #[]
  let mut n := 0
  let mut bad := 0
  let mut trips := 0
  let mut calls := 0
  let mut seen : Array Bool := Array.replicate 71 false
  repeat
    let l ← inp.getLine
    if l.isEmpty then break
    let ws := l.trimAscii.toString.splitOn " "
    let v := ((ws.drop 1).filterMap String.toNat?).toArray
    match ws.head! with
    | "B" =>
      match lay v[0]! v[1]! (v.extract 516 587) with
      | some z => y := z
      | none => bad := bad + 1; IO.println "the linker's layout isn't one of `Lay`"
      X := tables v
      -- the start-up code has done its work
      if !isKTab X then bad := bad + 1; IO.println "the kernel's own tables are wrong"
      s := none
    | "S" =>
      if let some m := s then
        n := n + 1
        if pic y m != v.extract 0 46 then bad := bad + 1; IO.println s!"different: {pic y m}\n    QEMU: {v}"
      last := v
      let c := ofPic X y v
      let pc := v[0]!
      -- the instruction can be fetched, by the model's page tables; QEMU has fetched it
      mapped := mapped + 1
      if !(List.range 16).all (fun b => c.at 0 (y.loc pc + b) .exec) then bad := bad + 1; IO.println s!"not mapped at {pc}"
      seen := seen.set! pc true
      match code[pc]? with
      | some (.call _) =>
        -- the compiled function: it is called correctly, and what it does is not the model's business
        calls := calls + 1
        if c.g 5 != y.kv || c.df || c.g 7 != y.top || c.cr3 != kcr3 then bad := bad + 1; IO.println s!"wrong call at {pc}"
        s := none
      | some i => match exec y 0 pc c i with
        | some m => s := some m
        | none => bad := bad + 1; IO.println s!"the model stops at {pc}"; s := none
      | none => bad := bad + 1; s := none
    | "U" =>
      n := n + 1
      if let some m := s then
        let e := (Array.range 16).map m.g ++ #[m.ip, m.fl, m.cr3]
        if m.mode != .user || e != v then bad := bad + 1; IO.println s!"different: {e}\n    QEMU: {v}"
      else bad := bad + 1
      s := none
    | "H" => if let some m := s then if m.mode != .halted then bad := bad + 1
             s := none
    | "D" =>
      trips := trips + 1
      -- the program's state, cs, ss, cr3, the kind of the event with its number, the error code
      let t ← inp.getLine
      let w := ((t.trimAscii.toString.splitOn " ").drop 1 |>.filterMap String.toNat?).toArray
      let e : Event := match v[21]! with | 0 => .int v[22]! | 1 => .exc v[22]! | _ => .irq v[22]!
      -- `ip` is where the program would go on: after an instruction `int` that is allowed (two bytes), and after an instruction
      -- that was executed as a single step
      let ip := if v[21]! = 0 && (idt v[22]!).2 then v[16]! + 2 else if v[21]! = 1 && v[17]!.testBit 8 then w[23]! else v[16]!
      let u : Cpu := ⟨X, heap (last.extract 28 46) v[20]! w[46]!, fn v, ip, v[17]!, false, false, v[20]!, fun a => 0, .user⟩
      if !legal v[17]! then bad := bad + 1; IO.println "a program has flags that aren't legal"
      if !(List.range 8).all (fun i => u.at 0 (y.top - 8 - 8 * i) .write) then bad := bad + 1; IO.println "the stack isn't mapped"
      let m := deliver y u e v[18]! v[19]! v[23]!
      let (a, b) := (pic y m, w)
      let k := if e.vec.2 then 2 else 3
      n := n + 1
      -- for an exception the processor sets RF in the stored flags; the program is stopped anyway
      let f := fun (x : Nat) => if v[21]! = 1 || e.why = 2 then x ||| 65536 else x
      if a.extract 0 20 != b.extract 0 20 || (a.extract (20 + k) 28).modify (5 - k) f != (b.extract (20 + k) 28).modify (5 - k) f then
        bad := bad + 1; IO.println s!"entering, different: {a.extract 0 28}\n    QEMU: {b.extract 0 28}\n   {v}"
      seen := seen.set! w[0]! true
      match code[w[0]!]? with
      | some i => s := exec y 0 w[0]! (ofPic X y w) i
      | none => s := none
    | _ => bad := bad + 1; IO.println l
  IO.println s!"{trips} times into the kernel, {calls} calls, {n} states compared, {mapped} instructions fetched through the page tables, {bad} differences; {(seen.toList.filter id).length} of {code.length} instructions met, not {(List.range 71).filter fun i => !seen[i]!}"
  return if bad = 0 then 0 else 1
