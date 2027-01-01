-- SPDX-License-Identifier: Apache-2.0
/- Compares `uexec` of UserCode.lean, and `deliver` of Entry.lean as it is used there, with what QEMU does: reads boot/trace_cc.txt (written by boot/trace_cc.py) from standard input.
   It also looks whether the linker's layout is one of `ULay`, and whether each call is as `Called` says and each return as `Kept` says.  (The last three fields of `ULay`, which only OneCpu.lean uses, are 0 here.) -/
import UserCode
open MIR MIR.Calls.Paging MIR.Calls.Paging.Process.Trap.Entry MIR.Calls.Paging.Process.Trap.Entry.UserCode
def heap (f : Array Nat) (cr3 e : Nat) : FailKAT.Heap Val := fun x => match x with
  | .ptr a => if a < 131141 then (if a = 4 + (cr3 / 4096 - 4096) * 512 + 511 then some (.int e) else none) else (f[a - 131141]?).map fun n => .int n
  | _ => none
def fn (a : Array Nat) (d : Nat := 0) : Nat → Nat := fun i => (a[i]?).getD d
/-- where the words of the picture are: 12 words of the processor's stack, 13 of the caller's, KSP -/
def places (u : ULay) (sp : Nat) : Array Nat := (Array.range 12).map (fun i => u.int.top - 96 + 8 * i) ++ (Array.range 13).map (fun i => sp - 88 + 8 * i) ++ #[u.ksp]
def pic (u : ULay) (sp : Nat) (s : Cpu) : Array Nat :=
  #[match s.mode with | .kern l => l | .user => 1000 | .halted => 2000] ++ (Array.range 16).map s.g ++ #[s.df.toNat, s.zf.toNat, s.cr3]
    ++ (places u sp).map s.stk ++ (Array.range 18).map fun i => (word 0 s.h (131141 + i)).getD 0
def ofPic (X : X86.PMem) (u : ULay) (sp : Nat) (v : Array Nat) : Cpu :=
  let ps := places u sp
  ⟨X, heap (v.extract 46 64) v[19]! v[64]!, fn (v.extract 1 17), 0, 0, v[17]! == 1, v[18]! == 1, v[19]!, fun a => match ps.findIdx? (· == a) with | some i => v[20 + i]! | none => 0, .kern v[0]!⟩
/-- the layout that the linker has chosen, if it is as `ULay` demands -/
def lay (kv top ksp lo hi : Nat) (loc : Array Nat) : Option ULay :=
  let f := fun pc => let a := loc.getD pc 0; if KV ≤ a ∧ a + 16 ≤ KV + 2097152 then a else KV
  if h : kv + 32 = KV + 4096 * 4096 ∧ KV + 2097152 + 65536 ≤ top ∧ top ≤ KV + 4092 * 4096 ∧ top % 16 = 0 ∧ (List.range 79).all (fun pc => f pc = loc.getD pc 0) then
    let i : Lay := ⟨kv, top, 65536, 60000, f, h.1, h.2.1, h.2.2.1, fun pc => by simp only [f]; split <;> komega, h.2.2.2.1, by decide, by komega⟩
    -- the stretch with everything in it: from the end of the first two megabytes to the end of the last of the three
    let e := max (max top hi) (ksp + 8)
    let t := e + (16 - e % 16) % 16
    if g : KV + 2097152 + 65536 ≤ t ∧ t ≤ KV + 4092 * 4096 ∧ t % 16 = 0 then
      let a : Lay := ⟨kv, t, t - (KV + 2097152), 60000, f, h.1, by komega, g.2.1, i.code, g.2.2, by komega, by komega⟩
      if k : (a.top - a.room ≤ i.top - 96 ∧ i.top ≤ a.top) ∧ (a.top - a.room ≤ lo ∧ hi ≤ a.top) ∧ a.on ksp = true ∧ (i.top ≤ lo ∨ hi ≤ i.top - 96) ∧ (i.top ≤ ksp ∨ ksp + 8 ≤ i.top - 96) ∧ (ksp + 8 ≤ lo ∨ hi ≤ ksp) then
        some ⟨i, a, rfl, ksp, lo, hi, (0, 0), (0, 0), 0, k.1, k.2.1, k.2.2.1, k.2.2.2.1, k.2.2.2.2.1, k.2.2.2.2.2⟩
      else none
    else none
  else none
def tables (v : Array Nat) : X86.PMem := fun k =>
  if k = 4092 * 512 + 511 then v[5]! else if k = 4094 * 512 + 510 then v[6]! else if k / 512 = 4093 then v[7 + k % 512]! else 0
def isKTab (X : X86.PMem) : Bool := X (4092 * 512 + 511) = kent && X (4094 * 512 + 510) = 4093 * 4096 + 35 && (List.range 512).all fun i => X (4093 * 512 + i) = kpage i
def main : IO UInt32 := do
  let inp ← IO.getStdin
  let mut u := ulay0
  let mut X : X86.PMem := fun _ => 0
  let mut s : Option Cpu := none      -- what the model expects next
  let mut last : Array Nat := #[]
  let mut call : Option (Nat × Cpu) := none
  let mut sp := 0
  let mut n := 0
  let mut bad := 0
  let mut trips := 0
  let mut calls := 0
  let mut seen : Array Bool := Array.replicate 79 false
  repeat
    let l ← inp.getLine
    if l.isEmpty then break
    let ws := l.trimAscii.toString.splitOn " "
    let v := ((ws.drop 1).filterMap String.toNat?).toArray
    match ws.head! with
    | "B" =>
      match lay v[0]! v[1]! v[2]! v[3]! v[4]! (v.extract 519 598) with
      | some z => u := z
      | none => bad := bad + 1; IO.println "the linker's layout isn't one of `ULay`"
      X := tables v
      if !isKTab X then bad := bad + 1; IO.println "the kernel's own tables are wrong"
      s := none
    | "C" => sp := v[0]!; s := none; call := none; calls := calls + 1
    | "S" =>
      if let some m := s then
        n := n + 1
        if pic u sp m != v.extract 0 64 then bad := bad + 1; IO.println s!"different: {pic u sp m}\n    QEMU: {v}"
      last := v
      let c := ofPic X u sp v
      let pc := v[0]!
      if call.isNone then
        call := some (sp, c)
        -- `Called`
        if pc != entry || c.g 7 != sp || sp % 8 != 0 || sp < u.lo + 88 || u.hi < sp + 8 || c.cr3 != kcr3 then bad := bad + 1; IO.println "a wrong call"
      if !(List.range 16).all (fun b => c.at 0 (u.int.loc pc + b) .exec) then bad := bad + 1; IO.println s!"not mapped at {pc}"
      seen := seen.set! pc true
      match ucode[pc]? with
      | some i => match uexec u 0 pc c i with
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
    | "R" =>
      -- after `ret`: what the model says, and what `Kept` says
      n := n + 1
      if let some m := s then
        let e := (Array.range 16).map m.g ++ #[m.ip, m.df.toNat, m.cr3]
        if e != v.extract 0 19 then bad := bad + 1; IO.println s!"returning, different: {e}\n    QEMU: {v}"
      else bad := bad + 1
      if let some (_, c) := call then
        if v[16]! != c.stk sp || v[7]! != sp + 8 || callee.any (fun r => v[r]! != c.g r) || v[17]! != 0 || v[18]! != kcr3 || v[19]! != c.stk sp || v[20]! != c.stk (sp + 8) then
          bad := bad + 1; IO.println "the caller doesn't find what it relies on"
      s := none
    | "D" =>
      trips := trips + 1
      let t ← inp.getLine
      let w := ((t.trimAscii.toString.splitOn " ").drop 1 |>.filterMap String.toNat?).toArray
      let e : Event := match v[21]! with | 0 => .int v[22]! | 1 => .exc v[22]! | _ => .irq v[22]!
      let ip := if v[21]! = 0 && (idt v[22]!).2 then v[16]! + 2 else if v[21]! = 1 && v[17]!.testBit 8 then w[27]! else v[16]!
      let c := ofPic X u sp last
      let q : Cpu := { c with g := fn v, ip := ip, fl := v[17]!, cr3 := v[20]!, h := heap (last.extract 46 64) v[20]! w[64]!, mode := .user }
      if !legal v[17]! then bad := bad + 1; IO.println "a program has flags that aren't legal"
      let m := deliver u.int q e v[18]! v[19]! v[23]!
      -- word 2, 3, 4 from the top of the processor's stack are cs, rflags, rsp; for an exception the processor sets RF in the stored flags; the program is stopped anyway
      let f := fun (x : Nat) => if v[21]! = 1 || e.why = 2 then x ||| 65536 else x
      let a := (pic u sp m).modify (20 + 9) f
      let b := (w.extract 0 64).modify (20 + 9) f
      n := n + 1
      -- the words below the new rsp aren't pushed yet, and hold what was there; the caller's stack below its registers was used by the way out
      if a != b then bad := bad + 1; IO.println s!"entering, different: {a}\n    QEMU: {b}\n   {v}"
      last := w
      seen := seen.set! w[0]! true
      match ucode[w[0]!]? with
      | some i => s := uexec u 0 w[0]! (ofPic X u sp w) i
      | none => s := none
    | _ => bad := bad + 1; IO.println l
  IO.println s!"{calls} calls of `user`, {trips} times into the kernel, {n} states compared, {bad} differences; {(seen.toList.filter id).length} of {ucode.length} instructions met, not {(List.range 79).filter fun i => !seen[i]!}"
  return if bad = 0 then 0 else 1
