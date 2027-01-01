# A page table that the processor uses; isolation of programs

Status: results marked **[Lean]** are checked in `src/Paging.lean` (Lean 4.38.0-rc2, no `sorry`, only Lean's three standard axioms). This is about Core MIR; the whole kernel, with this code in it, goes to assembly since 2026-12-25 (`claude/kernel-clight.md`).

The page table of `claude/structs.md` was a data structure without a connection to the processor. This one has four levels in the format of x86-64, and the theorems say **what a program in user mode can read, write and execute**.

## The hardware model

`X86.walk` is the processor's translation of an address, and `X86.user` an access in user mode. Physical memory is a function from words to numbers. The model covers four levels, present, writable, user and no-execute bits combined over the levels, large pages with their alignment rule, the reserved bit in the top level, and invalid (non-canonical) addresses. It also says whether the processor would have to set accessed or dirty bits.

Since 2026-12-25 there is also `X86.kern`, an access by the kernel itself. Until the night of 2026-12-31 the user bit didn't matter for it, only the others did. Now SMEP and SMAP are on, and the kernel can't use a page that programs may use (`claude/rights.md`, also for the flag AC, which can switch SMAP off).

This model is trusted, like the assembly semantics. It assumes paging on, four levels rather than five, the no-execute feature switched on, no protection keys, and 52 physical address bits.

## The code

    #[repr(C)] pub struct Phys { map: [u64; 4], mem: [u64; 131072] }      // 256 frames of 4096 bytes
    pub fn new_space(m: &mut Phys) -> usize
    pub fn map(m: &mut Phys, root: usize, va: usize, w: bool) -> u8

`new_space` makes an address space in which only the kernel is mapped, `map` gives the page at `va` a new frame full of zeros and creates the tables on the way. A page is either writable or executable, never both. Frame 0 lies at physical address 16 MB. All accessed and dirty bits are set from the start, so the processor has no reason to write to a table.

## The kernel's own part

The last entry of every top table, number 511, belongs to the kernel. `new_space` writes it: present, writable, accessed, **not for programs**. It names frame 4094 of the machine, below the kernel's 256 frames, where the start-up code has put a table of level 3. `KTab` says what must be there: that table, one of level 2 with 512 large pages, and a top table of the kernel's own in frame 4092. (They are in the file since 2026-12-30, so no code writes them.) Together they map the first gigabyte of the physical memory at `KV`, -2 GB.

- **`Good.kern`. [Lean]** In every address space the kernel reaches physical address `a` at `KV + a`: for reading everywhere, for executing only below 2 MB, where its code is, and for writing only from 2 MB on; anything else faults. Until 2026-12-31 the theorem said that every kind of access works everywhere. See `claude/rights.md`.
- **`KTab.kern`. [Lean]** The same with the kernel's own top table, whatever is in the 256 frames.
- **`space_only`, `own_only`. [Lean]** At all other addresses the kernel reaches nothing, neither with a program's page tables nor with its own (`reach`). For this `KTab` also asks that the other entries of the kernel's own tables are 0.
- **`high_none`. [Lean]** No program finds anything in the last 512 GB, whatever the tables below say.

An example shows that it is this entry that matters: with a zero in its place the kernel doesn't find itself.

## The invariant

Each used frame has exactly one **role**: a table of a certain level, or a page, of a certain address space, for a certain part of the addresses. `Good` says that the entries and the roles agree in both directions, and that every top table has the kernel's entry. Since a frame has only one role, no two address spaces can share one, and no page is also a table.

- **`walk_good`. [Lean]** Every walk below the last 512 GB ends in a fault or in a page of its own address space, with the permission of its role.
- **`Good.walk_link`. [Lean]** Entering a frame in a table changes the translation of exactly one page of one address space; if the frame is a table, of none.

## Results about the code

For what rustc 1.100.1 emits, in any larger memory:

- **`map_correct`. [Lean]** For **every** address, valid or not, `map` never panics and does nothing undefined. It answers: done, no such address, mapped already, or no frame left. If done, the page was not mapped before, its frame was free and is now full of zeros, and **no other address of any address space is translated differently**. Otherwise no address at all is (tables may have been added). Since 2026-12-25 this speaks of the addresses below the last 512 GB; for those above, `Good.kern` and `high_none` say what is there, before and after.
- **`Mapped.cost`, `Mapped.enough`. [Lean]** Since 2026-12-29 `Mapped` says exactly how many frames `map` takes (`Took`): the `need m s va` that are missing, the page and the tables that aren't there yet, from 1 to 4; none if there is no such address or the page is mapped already. It answers "no frame left" only if so many weren't free. `need` is defined with the processor's own way through the tables (`X86.lacking`, `Good.need_eq`). **`Good.need_near`:** only the page itself is missing if there is a page anywhere in the same 2 MB. The kernel uses this for the share of the memory that every process is guaranteed (`claude/shares.md`).
- Since 2026-12-25 `Mapped` also says that at most four frames were taken, and that each of them belongs to the address space `s` now (`Grew`). `boot` needs the first, to be sure that it doesn't run out of memory (`claude/loading.md`); the second shows that no frame is lost when a process ends (`claude/exit.md`).
- **`new_space_correct`. [Lean]** The same for `new_space`; in the new address space every access of a program faults.
- **`Mapped.usable`. [Lean]** After `map` the program reads zeros in the page, and reads back what it writes if the page is writable; if not, writing faults.
- **`PI.machine`. [Lean]** links the memory of Core MIR with the physical memory of the hardware model.

## Results about programs in user mode

Any programs, any addresses, any sequence of writes:

- **`Good.isolation`. [Lean]** What programs in other address spaces write, a program never sees: every read and every instruction fetch gives what it gave before, or faults as before.
- **`Good.confined`, `PI.confined`. [Lean]** No table changes, nothing outside the 256 frames changes, no page of another address space changes, and the kernel's invariant still holds, so the kernel can go on.
- **`Good.disjoint`. [Lean]** Two address spaces never share memory, and none maps a frame twice.
- **`Good.wx`. [Lean]** No page that some program can write can be executed by any program.

**Not vacuous. [Lean]** `PI.zero`: memory full of zeros satisfies the invariant. `good2`: two address spaces that use the same address, where each program reads what it wrote itself. And two examples where the invariant fails: with a shared page one program sees the other's writes, and a program that can write to a table reaches any memory it likes.

## Checks

The comparisons with compiled Rust and with the emulator were repeated on 2026-12-25, with the kernel's entry; the altered hardware models were not.

- **Compiled Rust against Core MIR:** 1,220 inputs with 2,998 calls, 449 of them panicking (from arbitrary memory and arguments): address spaces built from nothing, memory running out at every step, old data in free frames, invalid addresses. No differences, in results or memory. (`testing/tests7.rs`)
- **The hardware model against another implementation:** 4,978 accesses in ring 3 (reads, writes, fetches), run in QEMU's processor emulation as packaged in Unicorn, half with tables made by the compiled Rust code and half with random ones: all permission combinations, large pages, misaligned ones, reserved bits, tables used at several levels. No differences, and the emulated processor never changed an entry of the kernel's tables. (`testing/mmu.py`; 22 more accesses outside of the emulated memory were left out.) This is an emulator, not a real processor. On 2026-12-25: 7,462 accesses, among them 2,496 by the kernel itself in ring 0, with the page tables of programs and with its own. No differences.
- **Altered hardware models:** 17 versions with one rule left out or changed. 16 give different answers on these questions. The other one is equivalent: the large-page bit in the last level has no effect in the model either way.
- **Altered programs:** 70 chosen at random out of 149 with one change each. The unchanged proofs rejected 58. The other 12 loosen an overflow or bounds check that never fails there. (`testing/mutate7.py`) For the new version of `new_space`, all 22 altered programs: 17 rejected; four loosen such a check, and one writes a sum of separate bits as "exclusive or". Of 24 altered programs chosen at random from the whole file, 17 were rejected; the proofs show that the other 7 meet the same specification.

## Limits

- Permissions can't be changed. This file has no way to take anything out of an address space. Since 2026-12-25 a program can give back pages that it can write (`claude/release.md`), an address space is given back when its process ends (`claude/exit.md`), and there is a model of remembered translations, in which writing CR3 is enough to make the processor forget (`Tlb.lean`); see `claude/tlb.md`. The model in this document has no remembered translations. Mapping alone doesn't need them, because x86-64 doesn't remember that a page was missing.
- **The kernel's part** has two kinds of memory since 2026-12-31, code that can't be written and data that can't be executed (`claude/rights.md`). `KTab` is about the tables in the file, which `places.py compare` compares with it.
- **Writes are of whole, aligned words** in the theorems. A shorter write is one of a changed word, and a longer one two writes, but no theorem says so.
- "Whatever a program does" means its reads, writes and fetches. System calls, interrupts, registers, devices and other processors are not in the model. Timing isn't either.
- That CR3 names the right frame, and that the frames really lie at 16 MB, is assumed: no code sets up the processor yet.
- **Down to assembly:** done since 2026-12-25, as part of the whole kernel (`claude/kernel-clight.md`).
- `map` takes the frame of the top table as a number and trusts it. For any other number the theorem says nothing, and the code may panic or damage another table. The system calls of `claude/processes.md` look it up themselves, in a table of processes.
- No shared memory, no large pages, 256 frames.
