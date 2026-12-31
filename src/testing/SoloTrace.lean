-- SPDX-License-Identifier: Apache-2.0
/-
  Compares the machine of `Solo.lean` with what a program did on the kernel in QEMU, in single steps (boot/solo.py writes the trace).
  `lake env lean --run testing/SoloTrace.lean IMAGE < TRACE`.  A line: `S` or `T`, the address, rflags and the 16 registers, in decimal.  `S`: one step later, `T`: the program was interrupted, and it has to be the same state.
-/
import Solo
open Machine (Word)
open OneCpu (W)
open Solo
def show_ (s : View) : String := s!"{s.ip.toNat} zf {s.st.fl.zf} cf {s.st.fl.cf} sf {s.st.fl.sf} of {s.st.fl.of} " ++ " ".intercalate ((List.finRange 16).map fun r => toString (s.st.g r).toNat)
def same (s : View) (ip fl : Nat) (g : Array Nat) : Bool := s.ip.toNat == ip && s.st.fl == flagsOf (W fl) && (List.finRange 16).all fun r => (s.st.g r).toNat == g[r.val]!
/-- where the step that is seen leads in `Solo.lean`, and its name; what is left open there (flags, answers) is taken from what is seen -/
def step (s : View) (fl : Nat) (g : Array Nat) : Option (View × String) :=
  if s.calls then
    let a := W g[0]!
    let pg := (s.st.g 5).toNat / 4096
    match (s.st.g 0).toNat with
    | 7 => some (s.back 0, "write")
    | 8 => some ({ s.back 0 with st := (s.back 0).st.put 5 (W g[5]!) }, "read")
    | 10 => if a.toNat ≤ 1 then some (s.back a, "sleep") else none
    | 1 => if a = 0 then (if (s.st.g 5).toNat < 2 ^ 47 && (List.range 4096).all (fun i => !s.rd (W (pg * 4096 + i))) then some ((s.back 0).page pg (s.st.g 4 != 0), "page") else none)
        else if a.toNat < 100 then some (s.back a, "no page") else none
    | _ => none
  else s.next.bind fun (o, n) => (Machine.exec ⟨s.rd, s.wr, flagsOf (W fl)⟩ n o s.st).map fun (st, ip) => ({ s with st := st, ip := ip }, (((reprPrec o 0).pretty.takeWhile fun c => !c.isWhitespace).toString.replace "Machine.Op." ""))
/-- the bytes that have changed as a table, so that memory doesn't become a chain of functions -/
partial def main (as : List String) : IO UInt32 := do
  let b ← IO.FS.readBinFile as.head!
  let img (i : Nat) : Nat := (List.range 8).foldr (fun j n => n * 256 + (b.get! (8 * i + j)).toNat) 0
  let i ← IO.getStdin
  let mut s := first img
  let mut n := 0
  let mut t := 0
  let mut bad := 0
  let mut start := true
  let mut kinds : List (String × Nat) := []
  repeat
    let l ← i.getLine
    if l.isEmpty then break
    let w := l.trimAscii.toString.splitOn " "
    let v := (w.drop 1).map String.toNat! |>.toArray
    let (ip, fl, g) := (v[0]!, v[1]!, v.extract 2 18)
    if w.head! == "P" then s := first img; start := true; continue
    if start || w.head! == "T" then
      if !start then t := t + 1
      -- the first program begins with its flags all clear
      if !same s ip fl g then bad := bad + 1; IO.println s!"{l.trimAscii}: the model has {show_ s}"
      start := false
    else
      n := n + 1
      match step s fl g with
      | none => bad := bad + 1; IO.println s!"{l.trimAscii}: no step from {show_ s}"; break
      | some (s', k) =>
        kinds := if kinds.any (·.1 == k) then kinds.map fun x => if x.1 == k then (k, x.2 + 1) else x else kinds ++ [(k, 1)]
        if !same s' ip fl g then bad := bad + 1; IO.println s!"{l.trimAscii}: {k} leads to {show_ s'}"; break
        s := s'
  IO.println s!"{n} steps and {t} interrupts compared, {bad} differences; {kinds}"
  return if bad == 0 then 0 else 1
