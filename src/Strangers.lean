-- SPDX-License-Identifier: Apache-2.0
/-
  The kernel lets a stranger do no more than `Act` in `Pact.lean` says.

  In `m` a process runs, and it isn't known how it goes on.  It may have asked the kernel for anything, in any way; or a device has interrupted it, or the processor, since it has done something that isn't allowed.  Then `trap` has run once.
  `stranger_call`: what that has done to all processes is one step of `Act`: another process gets a message into its open window, or there is a new one, or nobody else has noticed anything; and what has gone over the wire is one character at most.
  `asm/OpenRuns.lean` proves with it, for the kernel in the finished file, that all programs whatsoever are on the machine of `Act`.

  Main theorem: stranger_call.
-/
import Pact
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option autoImplicit false
set_option linter.deprecated false
namespace Many
open Machine (Word Reg Flags St)
open Solo (View viewOf viewOf_congr byteOf flagsOf)
open OneCpu (W)
open MIR X86 MIR.Calls MIR.Calls.Paging MIR.Calls.Paging.Process MIR.Calls.Paging.Process.Trap
open MIR.Calls.Paging.Process.Trap.Entry.Port (onWire)
section
variable {X : PMem} {H0 : FailKAT.Heap Val} {m m1 : Mach} {q : Nat}
/-- **Whatever a stranger asks the kernel for, and however it is interrupted**, by a device, by an exception or by itself, the step of `trap` is one of `Act`.  In `m` the process `q` runs, and it isn't known how it goes on -/
theorem stranger_call (R : Reached 0 X H0 m) (r : Running 0 m q) (nk : ¬ (task m q).v.Known) {why o1 r1} (T : Talks 0 m.h why m.r o1 r1) (st : Trap.Step 0 { m with r := r1 } (.trap why) m1) :
    ∃ es, Act (net m) q es (net m1) ∧ es.filterMap onWire = o1.filterMap onWire := by
  have t : net m q = some (task m q) := net_live r.1
  have nz : m.c ≠ 0 := by cases st; assumption
  have R1 : Reached 0 X H0 { m with r := r1 } := T.reached nz R
  have r' : Running 0 { m with r := r1 } q := r
  -- the others, but for the one that gets a message and the one that is new
  have rest : ∀ x, x ≠ q → (why = 0 → r1 0 = 3 → r1 16 < 2 ^ 47 → r1 5 ≠ x) → (why = 0 → r1 0 = 0 → r1 16 < 2 ^ 47 → reg 0 m1 q 0 ≠ x) → net m1 x = net m x := fun x ne h3 h0 => by
    have nr : ¬ Running 0 { m with r := r1 } x := fun h => ne (runs_one R1 r' h)
    have e : net { m with r := r1 } x = net m x := net_regs fun h => ne (runs_one R r h)
    by_cases l : live 0 m.h x
    · exact (net_twin (m := { m with r := r1 }) l (bystander_low R1 st l nr h3)).trans e
    · rw [net_dead l]
      refine net_dead fun l' => ?_
      obtain ⟨q1, a, r2, b, c, d⟩ := born R1 (q := x) l st l'
      obtain rfl := runs_one R1 r' r2
      exact h0 (by cases a; rfl) b c d
  -- nothing for the others: whatever goes over the wire
  have quiet : (∀ x, x ≠ q → net m1 x = net m x) → ∃ es, Act (net m) q es (net m1) ∧ es.filterMap onWire = o1.filterMap onWire := fun h => by
    have e : net m1 = (net m).put q (net m1 q) := put_eq h rfl
    rw [e]
    cases T with
    | quiet => exact ⟨[], .alone t nk, rfl⟩
    | out => exact ⟨_, .speaks _ t nk, rfl⟩
    | inp => exact ⟨_, .speaks _ t nk, rfl⟩
    | rest => exact ⟨_, .speaks _ t nk, rfl⟩
  by_cases lo : r1 16 < 2 ^ 47
  rotate_left
  · exact quiet fun x ne => rest x ne (fun _ _ h => absurd h lo) fun _ _ h => absurd h lo
  by_cases w0 : why = 0
  rotate_left
  · exact quiet fun x ne => rest x ne (fun h => absurd h w0) fun h => absurd h w0
  subst w0
  have silent : r1 0 ≠ 7 → r1 0 ≠ 8 → ([] : List Io).filterMap onWire = o1.filterMap onWire := fun n7 n8 => by
    have e0 : r1 0 = m.r 0 := T.reg (by decide)
    cases T with
    | quiet => rfl
    | out h => 
      unfold asked at h
      rw [if_neg (fun h => n7 h.2.1), if_neg (fun h : Asks 0 m.r => n8 h.2.1)] at h; omega
    | inp h => exact absurd (e0.trans h.2.1) n8
    | rest => rfl
  have bd : ∀ i, i < 18 → r1 i < 2 ^ 64 := R1.regs
  have keeps_ : ∀ x, x ≠ q → live 0 m.h x → keeper 0 m1.h x = keeper 0 m.h x := fun x ne l => (keeper_step R1 (q := x) l st fun h => ne (runs_one R1 r' h.1)).2 fun _ h => ne (runs_one R1 r' h.2.1)
  by_cases n3 : r1 0 = 3
  · -- a message
    by_cases c : r1 5 = q
    · exact quiet fun x ne => rest x ne (fun _ _ _ h => ne (h.symm.trans c)) fun _ h => by omega
    rcases sends_exactly R1 r' lo st n3 with ⟨_, _, same⟩ | ⟨lt', ad, s1, s2, n0, n1, lt1, z, same, flt, j, ans, out, into⟩
    · refine quiet fun x ne => ?_
      by_cases l : live 0 m.h x
      · obtain ⟨a, _, b, _⟩ := undisturbed R1 l (.cons st (.inl fun h => ne (runs_one R1 r' h)) .nil)
        obtain ⟨c1, d, f⟩ := same x l
        exact (net_twin (m := { m with r := r1 }) l ⟨a, b, c1, d, f, writer_twin R1 st l (fun h => ne (runs_one R1 r' h)) f, keeps_ x ne l⟩).trans (net_regs fun h => ne (runs_one R r h))
      · rw [net_dead l]
        refine net_dead fun l' => ?_
        obtain ⟨_, _, _, a, _⟩ := born R1 (q := x) l st l'
        exact absurd (n3.symm.trans a) (by decide)
    · have lx : live 0 m.h (r1 5) := lt'
      obtain ⟨nt, _, rt, _⟩ := undisturbed R1 lx (.cons st (.inl fun h => c (runs_one R1 r' h)) .nil)
      have wt := window_ok R lx
      have n1 : r1 3 ≤ len 0 m.h (r1 5) := n1
      have n0 : 0 < r1 3 := n0
      have jn : j ≤ r1 3 := by rcases ans with a | a <;> (have := a.2; dsimp only at this; omega)
      have rgs : ∀ i, reg 0 { m with r := r1 } (r1 5) i = reg 0 m (r1 5) i := fun i => by
        have n : ¬ m.c = cr3 0 m.h (r1 5) := fun e => c (runs_one R r ⟨lx, e⟩)
        exact (if_neg n).trans (if_neg n).symm
      have to : net m (r1 5) = some ⟨viewOf (reg 0 m (r1 5)) (mem m (r1 5)), buf 0 m.h (r1 5), len 0 m.h (r1 5), keeper 0 m.h (r1 5)⟩ := by
        rw [net_live lx]; unfold task slot spot; rw [if_neg (by omega)]
      have B : net m1 (r1 5) = some (Task.deliver ⟨viewOf (reg 0 m (r1 5)) (mem m (r1 5)), buf 0 m.h (r1 5), len 0 m.h (r1 5), keeper 0 m.h (r1 5)⟩ q j fun k => byteOf (mem m1 (r1 5) (buf 0 m.h (r1 5) + k) .read) (W (buf 0 m.h (r1 5) + k))) := by
        have w : writer 0 m1.h (r1 5) = q := by
          obtain ⟨S, K, I, _⟩ := R1.inv
          have M := mails_of R1 r' lo st n3 lt' (by show len 0 m.h (r1 5) ≠ 0; omega) z
          exact (writer_step I lt' st M.stays).1 q M
        rw [net_live lt1]; unfold task slot spot; rw [z, if_pos rfl, w, show (q + 1) % 17 = q + 1 by have := r.1.1; omega, keeps_ _ c lx]
        refine congrArg (fun v => some (Task.mk v (q + 1) 0 (keeper 0 m.h (r1 5)))) (view_eq (st_eq (funext fun i => ?_) ?_ (funext fun a => ?_)) ?_ (funext fun a => ?_) (funext fun a => ?_) (funext fun a => ?_))
        · exact congrArg W ((rt _ (by omega)).trans (rgs _))
        · exact congrArg (fun x => flagsOf (W x)) ((rt 17 (by decide)).trans (rgs _))
        · by_cases h : buf 0 m.h (r1 5) ≤ a.toNat ∧ a.toNat < buf 0 m.h (r1 5) + 8 * j
          · show _ = if _ then _ else _
            rw [if_pos h]
            show byteOf (mem m1 (r1 5) a.toNat .read) a = byteOf (mem m1 (r1 5) (buf 0 m.h (r1 5) + (a.toNat - buf 0 m.h (r1 5))) .read) (W (buf 0 m.h (r1 5) + (a.toNat - buf 0 m.h (r1 5))))
            rw [show buf 0 m.h (r1 5) + (a.toNat - buf 0 m.h (r1 5)) = a.toNat by omega, show W a.toNat = a from BitVec.eq_of_toNat_eq (OneCpu.W_nat a.isLt)]
          · show _ = if _ then _ else _
            rw [if_neg h]
            show byteOf (mem m1 (r1 5) a.toNat .read) a = byteOf (mem m (r1 5) a.toNat .read) a
            have := out a.toNat .read (by show Outside (buf 0 m.h (r1 5)) j a.toNat; unfold Outside; omega)
            unfold mem; rw [show sees 0 m1 (r1 5) a.toNat .read = sees 0 m (r1 5) a.toNat .read from this]
        · exact congrArg W ((rt 16 (by decide)).trans (rgs _))
        all_goals exact some_iff (flt _ _)
      refine ⟨[], ?_, silent (by omega) (by omega)⟩
      have := Act.sends (o := net m1 q) (j := j) (m := fun k => byteOf (mem m1 (r1 5) (buf 0 m.h (r1 5) + k) .read) (W (buf 0 m.h (r1 5) + k))) t nk c to (fun h => ad ⟨lt'.1, h⟩) (by show 0 < len 0 m.h (r1 5); omega) (by show j ≤ len 0 m.h (r1 5); omega) fun i hi => by
        show (mem m (r1 5) (W (buf 0 m.h (r1 5) + i)).toNat .write).isSome = true
        rw [OneCpu.W_nat (by omega)]
        refine Option.isSome_iff_ne_none.2 ?_
        unfold mem; rw [sees_word R lx (va' := buf 0 m.h (r1 5) + 8 * (i / 8)) (by omega)]
        exact (into (i / 8) (by omega)).1
      rw [← B] at this
      have e : net m1 = ((net m).put q (net m1 q)).put (r1 5) (net m1 (r1 5)) := put_eq (fun x ne => by
        by_cases xq : x = q
        · rw [xq, put_same]
        · rw [put_ne xq]; exact rest x xq (fun _ _ _ h => ne h.symm) fun _ h => by omega) rfl
      rw [e]; exact this
  by_cases n0 : r1 0 = 0
  · by_cases c : reg 0 m1 q 0 < 16
    · -- a new process
      obtain ⟨_, _, z⟩ := launches_all R1 r' lo st n0
      obtain ⟨n1, li, _, f, u, V, W'⟩ := call_starts R1 r' lo st n0 c
      have n1 : ¬ live 0 m.h (reg 0 m1 q 0) := n1
      have ne : reg 0 m1 q 0 ≠ q := fun e => n1 (by rw [e]; exact r.1)
      have hy : r1 4 / 4096 < 2 ^ 52 := by have := bd 4 (by decide); omega
      have z := z c
      generalize reg 0 m1 q 0 = i at *
      have B : net m1 i = some (child (r1 5) (bytes (viewOf r1 (mem { m with r := r1 } q)) (r1 4 / 4096 * 4096))) := by
        have w : writer 0 m1.h i = 16 := by
          obtain ⟨S, K, I, _⟩ := R1.inv
          unfold writer; rw [mark_born I (q := i) n1 st li]; rfl
        have k' : keeper 0 m1.h i = 16 := by
          obtain ⟨S, K, I, _⟩ := R1.inv
          show warden (mark 0 m1.h i) = 16
          rw [mark_born I (q := i) n1 st li]; rfl
        rw [net_live li]; unfold task slot spot
        rw [z, if_pos rfl, w, k', ← newborn_child, ← view_newborn hy V f W']
      refine ⟨[], ?_, silent (by omega) (by omega)⟩
      have := Act.starts (o := net m1 q) (pc := r1 5) (m := bytes (viewOf r1 (mem { m with r := r1 } q)) (r1 4 / 4096 * 4096)) t nk c (net_dead n1)
      rw [← B] at this
      have e : net m1 = ((net m).put q (net m1 q)).put i (net m1 i) := put_eq (fun x nx => by
        by_cases xq : x = q
        · rw [xq, put_same]
        · rw [put_ne xq]; exact rest x xq (fun _ h => by omega) fun _ _ _ h => nx h.symm) rfl
      rw [e]; exact this
    · refine quiet fun x ne => ?_
      by_cases l : x < 16
      · exact rest x ne (fun _ h => by omega) fun _ _ _ h => c (h ▸ l)
      · rw [net_dead fun h => l h.1, net_dead fun h => l h.1]
  · exact quiet fun x ne => rest x ne (fun _ h => absurd h n3) fun _ h => absurd h n0
end
end Many
#print axioms Many.stranger_call
