-- SPDX-License-Identifier: Apache-2.0
/-
  A program in machine code, verified on the machine of `Solo.lean`: it writes back what is typed.

    start:  mov   $8, %eax          # a character, please
            int   $128
            cmp   $255, %rdi        # 256: there is none
            ja    wait
            mov   $7, %eax          # write it
            int   $128
            jmp   start
    wait:   mov   $10, %eax         # sleep until something is typed
            int   $128
            jmp   start

  34 bytes (`bytes`).  Main theorems: `safe`: it never does anything that is forbidden or unknown; `echoes`: at every moment, what it has written is what it has read, in this order, but for the last character, which may still be on its way.
  `asm/KernelSolo.lean` has the same about the kernel in the finished file with this program in its image.
-/
import Solo
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option autoImplicit false
set_option linter.deprecated false
namespace Solo
open Machine (Word Reg Flags St Op Env rdN wrN may exec)
open MIR.Calls.Paging.Process.Trap (Io)
open MIR.Calls.Paging.Process.Trap.Entry.Port (onWire)
open OneCpu (W)
open X86 (Acc)
open Decode (Ins Bytes decode)

namespace Parrot
/-- the program -/
def bytes : List Nat := [0xb8, 8, 0, 0, 0,  0xcd, 0x80,  0x48, 0x81, 0xff, 0xff, 0, 0, 0,  0x77, 9,  0xb8, 7, 0, 0, 0,  0xcd, 0x80,  0xeb, 0xe7,  0xb8, 10, 0, 0, 0,  0xcd, 0x80,  0xeb, 0xde]
/-- where it is: at the address at which the kernel starts the first program -/
def base : Nat := 4194304
/-- the characters among what has been read: other answers are none -/
def read (es : List Io) : List Nat := es.filterMap fun | .inp x => if x < 256 then some x else none | _ => none
def written (es : List Io) : List Nat := es.filterMap fun | .out c => some c | _ => none
/-- **the invariant**: where the program is, what is in the registers there, and what has been written so far -/
def Inv (es : List Io) (s : View) : Prop := Code s base bytes ∧ ∃ k, s.ip = W (base + k) ∧
  ((k = 0 ∨ k = 5 ∧ s.st.g 0 = 8 ∨ k = 23 ∨ k = 25 ∨ k = 30 ∧ s.st.g 0 = 10 ∨ k = 32) ∧ read es = written es ∨
   k = 7 ∧ read es = written es ++ (if (s.st.g 5).toNat < 256 then [(s.st.g 5).toNat] else []) ∨
   k = 14 ∧ read es = written es ++ (if (s.st.g 5).toNat < 256 then [(s.st.g 5).toNat] else []) ∧ (Machine.Cond.a.holds s.st.fl = true ↔ 256 ≤ (s.st.g 5).toNat) ∨
   (k = 16 ∨ k = 21 ∧ s.st.g 0 = 7) ∧ (s.st.g 5).toNat < 256 ∧ read es = written es ++ [(s.st.g 5).toNat])
theorem read_app (a b : List Io) : read (a ++ b) = read a ++ read b := List.filterMap_append
theorem written_app (a b : List Io) : written (a ++ b) = written a ++ written b := List.filterMap_append
/-- the ten instructions -/
theorem ins : ∀ {s : View}, Code s base bytes →
    (s.ip = W (base + 0) → s.next = some (.imm .l 0 8, W (base + 5))) ∧ (s.ip = W (base + 7) → s.next = some (.cmpi .q 5 255, W (base + 14))) ∧ (s.ip = W (base + 14) → s.next = some (.jcc .a (W (base + 25)), W (base + 16))) ∧
    (s.ip = W (base + 16) → s.next = some (.imm .l 0 7, W (base + 21))) ∧ (s.ip = W (base + 23) → s.next = some (.jmp (W (base + 0)), W (base + 25))) ∧ (s.ip = W (base + 25) → s.next = some (.imm .l 0 10, W (base + 30))) ∧
    (s.ip = W (base + 32) → s.next = some (.jmp (W (base + 0)), W (base + 34))) := fun C =>
  ⟨fun h => C.next (n := 5) h (by decide +kernel), fun h => C.next (n := 7) h (by decide +kernel), fun h => C.next (n := 2) h (by decide +kernel), fun h => C.next (n := 5) h (by decide +kernel), fun h => C.next (n := 2) h (by decide +kernel), fun h => C.next (n := 5) h (by decide +kernel), fun h => C.next (n := 2) h (by decide +kernel)⟩
theorem flag (x : Word) : Machine.Cond.a.holds (Machine.subFlags (n := 64) x 255) = true ↔ 256 ≤ x.toNat := by
  unfold Machine.Cond.holds Machine.subFlags
  simp only [Bool.not_eq_true', Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq, BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_ofNat]
  have k : (255 : Word).toNat = 255 := rfl
  constructor
  · intro ⟨a, b⟩
    have : x.toNat ≠ 255 := fun e => b (BitVec.eq_of_toNat_eq e)
    omega
  · intro h; exact ⟨by omega, fun e => by rw [e] at h; exact absurd h (by decide)⟩
/-- `int 128` leaves the code as it is -/
theorem call_step {s s' : View} {es : List Io} (g : Step s es s') (c : s.calls) (n1 : s.st.g 0 ≠ 1) : s'.ip = s.ip + 2 ∧ s'.st.mem = s.st.mem ∧ s'.ex = s.ex ∧
    (s.st.g 0 = 7 → es = [.out ((s.st.g 5).toNat % 256)]) ∧ (s.st.g 0 = 8 → es = [.inp (s'.st.g 5).toNat]) ∧ (s.st.g 0 = 10 → es = []) := by
  cases g with
  | op e => rw [View.calls_next c] at e; cases e
  | out _ r => exact ⟨rfl, rfl, rfl, fun _ => rfl, fun h => by rw [r] at h; exact absurd h (by decide), fun h => by rw [r] at h; exact absurd h (by decide)⟩
  | inp x _ r => exact ⟨rfl, rfl, rfl, fun h => by rw [r] at h; exact absurd h (by decide), fun _ => by simp [St.put, View.back], fun h => by rw [r] at h; exact absurd h (by decide)⟩
  | sleep _ r => exact ⟨rfl, rfl, rfl, fun h => by rw [r] at h; exact absurd h (by decide), fun h => by rw [r] at h; exact absurd h (by decide), fun _ => rfl⟩
  | page _ r => exact absurd r n1
  | full _ r => exact absurd r n1
theorem Inv.step {es e : List Io} {s s' : View} (I : Inv es s) (g : Step s e s') : Inv (es ++ e) s' := by
  obtain ⟨C, k, ip, h⟩ := I
  obtain ⟨i0, i7, i14, i16, i23, i25, i32⟩ := ins C
  have keep : ∀ {s' : View}, s'.st.mem = s.st.mem → s'.ex = s.ex → Code s' base bytes := fun a b j x h => by rw [a, b]; exact C j x h
  rcases h with ⟨k, r⟩ | ⟨rfl, r⟩ | ⟨rfl, r, f⟩ | ⟨k, l, r⟩
  · rcases k with rfl | ⟨rfl, a⟩ | rfl | rfl | ⟨rfl, a⟩ | rfl
    · obtain ⟨rfl, _, _, _, x, rfl⟩ := g.known (i0 ip)
      cases x
      exact ⟨keep rfl rfl, 5, rfl, .inl ⟨.inr (.inl ⟨rfl, rfl⟩), by rw [List.append_nil]; exact r⟩⟩
    · obtain ⟨x1, x2, x3, _, x5, _⟩ := call_step g (C.calls ip rfl rfl) (by rw [a]; decide)
      refine ⟨keep x2 x3, 7, by rw [x1, ip]; exact OneCpu.W_add _ 2, .inr (.inl ⟨rfl, ?_⟩)⟩
      rw [x5 a, read_app, written_app, r]
      show _ ++ List.filterMap _ [_] = _ ++ [] ++ _
      rw [List.append_nil]
      by_cases c : (s'.st.g 5).toNat < 256
      · rw [if_pos c]; exact congrArg _ (List.filterMap_cons_some (if_pos c))
      · rw [if_neg c]; exact congrArg _ (List.filterMap_cons_none (if_neg c))
    · obtain ⟨rfl, _, _, _, x, rfl⟩ := g.known (i23 ip)
      cases x
      exact ⟨keep rfl rfl, 0, rfl, .inl ⟨.inl rfl, by rw [List.append_nil]; exact r⟩⟩
    · obtain ⟨rfl, _, _, _, x, rfl⟩ := g.known (i25 ip)
      cases x
      exact ⟨keep rfl rfl, 30, rfl, .inl ⟨.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))), by rw [List.append_nil]; exact r⟩⟩
    · obtain ⟨x1, x2, x3, _, _, x6⟩ := call_step g (C.calls ip rfl rfl) (by rw [a]; decide)
      exact ⟨keep x2 x3, 32, by rw [x1, ip]; exact OneCpu.W_add _ 2, .inl ⟨.inr (.inr (.inr (.inr (.inr rfl)))), by rw [x6 a, List.append_nil]; exact r⟩⟩
    · obtain ⟨rfl, _, _, _, x, rfl⟩ := g.known (i32 ip)
      cases x
      exact ⟨keep rfl rfl, 0, rfl, .inl ⟨.inl rfl, by rw [List.append_nil]; exact r⟩⟩
  · obtain ⟨rfl, _, _, _, x, rfl⟩ := g.known (i7 ip)
    cases x
    refine ⟨keep rfl rfl, 14, rfl, .inr (.inr (.inl ⟨rfl, by rw [List.append_nil]; exact r, ?_⟩))⟩
    have := flag (s.st.g 5)
    simpa [St.get] using this
  · obtain ⟨rfl, _, _, _, x, rfl⟩ := g.known (i14 ip)
    cases x
    rw [List.append_nil]
    by_cases c : 256 ≤ (s.st.g 5).toNat
    · exact ⟨keep rfl rfl, 25, if_pos (f.2 c), .inl ⟨.inr (.inr (.inr (.inl rfl))), by rw [r, if_neg (by omega), List.append_nil]⟩⟩
    · exact ⟨keep rfl rfl, 16, if_neg fun h => c (f.1 h), .inr (.inr (.inr ⟨.inl rfl, by show (s.st.g 5).toNat < 256; omega, by rw [r, if_pos (by omega)]⟩))⟩
  · rcases k with rfl | ⟨rfl, a⟩
    · obtain ⟨rfl, _, _, _, x, rfl⟩ := g.known (i16 ip)
      cases x
      exact ⟨keep rfl rfl, 21, rfl, .inr (.inr (.inr ⟨.inr ⟨rfl, rfl⟩, l, by rw [List.append_nil]; exact r⟩))⟩
    · obtain ⟨x1, x2, x3, x4, _⟩ := call_step g (C.calls ip rfl rfl) (by rw [a]; decide)
      refine ⟨keep x2 x3, 23, by rw [x1, ip]; exact OneCpu.W_add _ 2, .inl ⟨.inr (.inr (.inl rfl)), ?_⟩⟩
      rw [x4 a, read_app, written_app, r, Nat.mod_eq_of_lt l]
      exact List.append_nil _
/-- in none of these states does the program do anything that is forbidden, or unknown in `Solo.lean` -/
theorem Inv.fine {es : List Io} {s : View} (I : Inv es s) : s.Fine := by
  obtain ⟨C, k, ip, h⟩ := I
  obtain ⟨i0, i7, i14, i16, i23, i25, i32⟩ := ins C
  have low : ∀ k, k < 40 → s.ip = W (base + k) → s.ip.toNat < 2 ^ 47 ∧ (s.ip + 2).toNat < 2 ^ 47 := fun k l e => by
    rw [e, show (2 : Word) = W 2 from rfl, OneCpu.W_add, OneCpu.W_nat (by unfold base; omega), OneCpu.W_nat (by unfold base; omega)]; unfold base; omega
  rcases h with ⟨k, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨k, _⟩
  · rcases k with rfl | ⟨rfl, a⟩ | rfl | rfl | ⟨rfl, a⟩ | rfl
    · exact ⟨(low _ (by decide) ip).1, .inl ⟨_, _, i0 ip, fun _ => rfl⟩⟩
    · exact ⟨(low _ (by decide) ip).1, .inr ⟨C.calls ip rfl rfl, (low _ (by decide) ip).2, .inr (.inr (.inl a))⟩⟩
    · exact ⟨(low _ (by decide) ip).1, .inl ⟨_, _, i23 ip, fun _ => rfl⟩⟩
    · exact ⟨(low _ (by decide) ip).1, .inl ⟨_, _, i25 ip, fun _ => rfl⟩⟩
    · exact ⟨(low _ (by decide) ip).1, .inr ⟨C.calls ip rfl rfl, (low _ (by decide) ip).2, .inr (.inr (.inr a))⟩⟩
    · exact ⟨(low _ (by decide) ip).1, .inl ⟨_, _, i32 ip, fun _ => rfl⟩⟩
  · exact ⟨(low _ (by decide) ip).1, .inl ⟨_, _, i7 ip, fun _ => rfl⟩⟩
  · exact ⟨(low _ (by decide) ip).1, .inl ⟨_, _, i14 ip, fun _ => rfl⟩⟩
  · rcases k with rfl | ⟨rfl, a⟩
    · exact ⟨(low _ (by decide) ip).1, .inl ⟨_, _, i16 ip, fun _ => rfl⟩⟩
    · exact ⟨(low _ (by decide) ip).1, .inr ⟨C.calls ip rfl rfl, (low _ (by decide) ip).2, .inr (.inl a)⟩⟩
section
variable {s0 s : View} {es : List Io}
theorem inv (C : Code s0 base bytes) (h : s0.ip = W base) (g : Steps s0 es s) : Inv es s := always (I := Inv) ⟨C, 0, h, .inl ⟨.inl rfl, rfl⟩⟩ (fun _ _ _ _ => Inv.step) g
/-- **The program is safe**, wherever its 34 bytes may be executed at 0x400000, whatever is in the rest of memory and in the registers -/
theorem safe (C : Code s0 base bytes) (h : s0.ip = W base) : Safe s0 := fun _ _ g => (inv C h g).fine
/-- **It writes back what is typed**: at every moment, what it has read is what it has written, in the same order, and at most one character more, which it hasn't written yet -/
theorem echoes (C : Code s0 base bytes) (h : s0.ip = W base) (g : Steps s0 es s) : ∃ l, read es = written es ++ l ∧ l.length ≤ 1 := by
  obtain ⟨_, _, _, h⟩ := inv C h g
  rcases h with ⟨_, r⟩ | ⟨_, r⟩ | ⟨_, r, _⟩ | ⟨_, _, r⟩
  · exact ⟨[], by rw [r, List.append_nil], Nat.zero_le _⟩
  · exact ⟨_, r, by split <;> simp⟩
  · exact ⟨_, r, by split <;> simp⟩
  · exact ⟨_, r, Nat.le_refl _⟩
/-- **On the wire of the serial port**, where only characters are seen: what has come in is what has gone out, and at most one character more -/
theorem on_wire (C : Code s0 base bytes) (h : s0.ip = W base) (g : Steps s0 es s) : ∃ l, read (es.filterMap onWire) = written (es.filterMap onWire) ++ l ∧ l.length ≤ 1 := by
  obtain ⟨l, e, n⟩ := echoes C h g
  have r : ∀ es, read (es.filterMap onWire) = read es := fun es => by
    unfold read; rw [List.filterMap_filterMap]; congr 1; funext x
    cases x with
    | inp x => unfold onWire; dsimp only; split <;> simp_all
    | _ => rfl
  have w : ∀ es, written (es.filterMap onWire) = (written es).map (· % 256) := fun es => by
    unfold written; rw [List.filterMap_filterMap, List.map_filterMap]; congr 1; funext x
    cases x with
    | inp x => unfold onWire; dsimp only; split <;> rfl
    | _ => rfl
  have lt : ∀ c, c ∈ read es → c < 256 := fun c m => by
    obtain ⟨x, _, h⟩ := List.mem_filterMap.1 m
    cases x with
    | inp x => dsimp only at h; split at h <;> cases h; assumption
    | _ => cases h
  refine ⟨l, ?_, n⟩
  rw [r, w, e]
  refine congrArg (· ++ l) ((List.map_id _).symm.trans (List.map_congr_left fun c m => (Nat.mod_eq_of_lt (lt c ?_)).symm))
  rw [e]; exact List.mem_append.2 (.inl m)
end
/-- the image `img`, 64-bit words, begins with the program -/
def In (img : Nat → Nat) : Prop := ∀ j x, bytes[j]? = some x → img (j / 8) / 256 ^ (j % 8) % 256 = x
/-- **So the first program is this one** -/
theorem first_code {img : Nat → Nat} (h : In img) : Code (first img) base bytes ∧ (first img).ip = W base := by
  refine ⟨fun j x e => ?_, rfl⟩
  have l : j < 34 := (List.getElem?_eq_some_iff.1 e).1
  have v : (W (base + j)).toNat = 4194304 + j := OneCpu.W_nat (by unfold base; omega)
  have s : ∀ a, a ≠ .write → imageAt img (W (base + j)).toNat a = some (img (j / 8)) := fun a n => by
    unfold imageAt
    rw [v, if_pos ⟨by omega, by omega, n⟩, show ((4194304 + j) / 4096 - 4194304 / 4096) * 512 + (4194304 + j) % 4096 / 8 = j / 8 by omega]
  constructor
  · show (imageAt img _ .exec).isSome = true
    rw [s .exec nofun]; rfl
  · show (byteOf (imageAt img _ .read) (W (base + j))).toNat = x
    rw [s .read nofun]
    unfold byteOf
    dsimp only
    rw [v, BitVec.toNat_ofNat, show (4194304 + j) % 8 = j % 8 by omega]; exact h j x e
end Parrot
end Solo
#print axioms Solo.Parrot.safe
#print axioms Solo.Parrot.echoes
