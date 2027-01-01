# The kernel's own rights: code that can't be written, data that can't be executed

Status: results marked **[Lean]** are checked in `src/Paging.lean`, `src/Trap.lean`, `src/OneCpu.lean`, `src/StartUp.lean`, `src/TlbBytes.lean` and `src/asm/KernelTlb.lean` (Lean 4.38.0-rc2, no `sorry`, no `native_decide`, only Lean's three standard axioms). The last one depends on files under INRIA's non-commercial license. First version: 2026-12-31, step 9(f) of the log.

Until now the kernel's own part of every address space was coarse: the first gigabyte of the physical memory, all of it readable, writable and executable for the kernel. It is proved that the kernel never writes to its code (`Mid.keeps` in `src/asm/ByteRuns.lean`), but the processor would have let it. **Now the processor doesn't let it, and that is in the model:** a write to the code, or a jump into data, is a failure of the machine, and it is proved that no step fails.

## The rule

| Physical address | At `KV` + address | The kernel may |
|---|---|---|
| below 2 MB: all of the kernel's code, its constants | first large page | read, execute |
| from 2 MB on: the tables for interrupts, stacks, page tables, the kernel's structure, all 256 frames | the other 511 large pages | read, write |

`kmay a acc` in `Paging.lean` says this, and `KTab`, what the kernel's own page tables contain, asks for it: entry 0 of the table of level 2 is 225 (present, accessed, dirty, large), and entry `i` is `i` · 2 MB + 227 + 2^63 (writable, not executable). There is no new table, instruction or system call. **The kernel's code is the same, instruction by instruction; only its addresses changed**, because the linker script puts the data behind the first two megabytes.

## Results

- **`Good.kern`, `KTab.kern`. [Lean]** In every address space, and with the kernel's own top table, an access of the kernel to `KV + a` leads to `a` if `kmay` allows it, **and faults if not**. `kernel_mapped` (`Trap.lean`) and `system_kernel` (`Process.lean`) say it for the running system.
- **`given_not_run`** (`Trap.lean`)**. [Lean]** Wherever in the physical memory a program can read, write or execute, the kernel can't execute at `KV` + that address: neither with its own page tables, nor with those in use, nor with those of any process. (For the program's own, low addresses see "Limits".) So a wrong jump of the kernel to an address in its own part never runs what a program has written. And no program reaches the first two megabytes.
- **`code_locked`** (`OneCpu.lean`, and for the machine with the start-up code's instructions `StartUp.lean`)**. [Lean]** While the page tables are like this, no step of the kernel changes a byte of the first two megabytes, **whatever the next instruction is**. This doesn't use what the kernel's code is.
- **`write_fails`, `fetch_fails`. [Lean]** The machine fails if the next instruction would store a word in the code, or if it lies among the data. So these rights are really used, and "no step fails" says more than before.
- **`Current`** (`TlbBytes.lean`)**. [Lean]** It has a new part, `rights`, and its part `kern` is stronger: at every moment the page tables in memory, and every combination of old entries that the processor may use instead, give the kernel these rights and no others. `kernel_remembers` contains `Current`, so this holds for the kernel in the finished file, from the first instruction of compiled code on, for ever, for every image, optimized or not.
- **`WorksT.guarded`** (`asm/KernelTlb.lean`)**. [Lean]** The same spelled out for a run of the finished kernel, together with `Current.locked`: no step of the kernel changes a byte of the first two megabytes.

All earlier theorems about the finished file hold: `kernel_image`, `kernel_bytes`, `kernel_starts`, `kernel_loaded`, `kernel_remembers`, `kernel_notices`, `kernel_serves`, `kernel_comes`.

## What changed in definitions and main theorems

- **`KTab`** asks for other page tables. It is a hypothesis of nearly all theorems about the machine; the file has these tables, compared by `places.py compare`.
- **`Good.kern`, `KTab.kern`, `kernel_mapped`, `system_kernel` have another text.** They said that every kind of access works everywhere in the gigabyte. That is false now, on purpose. In return they say what faults.
- **The machines fail in more cases:** `Sees` (`Entry.lean`, `UserCode.lean`, `Port.lean`), `Finds` (`Tlb.lean`), `Act.dark` (`OneCpu.lean`), `Right` (`TlbBytes.lean`) ask for exactly the rights of `kmay` instead of all rights. So "never fails" is stronger, with the same text.
- **Layouts have to fit:** `Lay`, `ULay`, `PLay`, `Rights`, `Spots.Fine`, `WaitsAt.near`, `Book.Fine`, `Front.Fine` ask that code ends below 2 MB, and that stacks, the word `ksp` and the descriptor table are behind. Theorems for every layout therefore speak about fewer layouts than before. For the finished file nothing is left to assume: its addresses meet this, by computation.
- **`Sees.frame_word`** and `kernel_range` have another text too: the first leaves out executing, the second says where code and data are.
- **`kernel_boots`** has another condition for the address `stop` where the kernel ends: outside of the first 1.5 MB, where this example has the compiled code now (before: outside of the stretch from 256 to 512 MB).
- The proof that nobody writes to the code (`Mid.keeps`) is still used: it also covers programs, and the tables for interrupts, which lie among the data.

No main theorem was removed.

## Checks

- All five packages built from empty folders (CompCert4Lean's own files were built before, in the same run), 1,120 jobs in `asm/`; after a last change of a comment `asm/` once more. Axiom audit of all 27,122 constants. Commit `bdeec69`; a new clone is identical.
- **The file** (`places.py compare`): the 22,905 bytes that the theorems ask for (16,857 with optimizations), 4,938 and 3,299 instructions, the 61 of the start-up code, the page tables, and where the loader puts each segment: no difference.
- **In QEMU:** 190 runs of all 19 scenarios with the verified compiler's kernel, 19 without its optimizations, 76 with rustc's, and 6 with somebody who types slowly: all as they should be. 38 runs looked at from the first instruction on (`look.py`): as the theorems say.
- **Single steps against the model**, in which every fetch and every access goes through the page tables that QEMU has in its memory: 569,762 states of the arrangement of `Entry.lean`, 214,097 of `user` (this run was cut off after 2,974 calls). No differences.
- **That the processor uses these bits:** two altered start-up codes, one with a store to the code and one with a jump to an instruction among the data. With the new page tables both end in a reset at once; with the old ones both run to the end without a mistake, as does the unaltered kernel.
- **Altered definitions and statements:** 40, all rejected, some only because a hypothesis that was removed is used or a term no longer fits; eleven controls accepted. The addresses of the file as it was before are refused, with and without optimizations (`Spots.Fine` and `Book.Fine` are false for them).
- **Not done:** set 10 and the other comparisons of Core MIR with compiled Rust, since no function of the kernel and no translator changed; `run_stack.sh`; `places.py bytes`, since the decoder is the same. The new entries of the page tables weren't compared with an emulator access by access, as was done for the old ones on 2026-12-25 (the script is archived).

## Limits

- **Only two kinds of memory.** The tables for interrupts, the kernel's own page tables and constants of rustc's part (`.data`) are writable for the kernel, though only the start-up code writes there. With large pages of 2 MB a third kind (readable only) would need two more megabytes and another entry; it isn't done. That the kernel leaves its page tables alone is proved (`Tables.step`), but the processor doesn't enforce it. A kernel that writes to them could give itself any right.
- **The low half.** While a program's page tables are in use, the processor would let the kernel execute, read and write the program's pages at the program's own addresses (SMEP and SMAP are off, as `X86.kern` says). In the model such an access is a failure all the same (`Proc.at` allows only the kernel's gigabyte), so it is proved that it never happens; but no hardware stops it.
- That the processor honours these bits is trusted: bit 1 for the kernel needs CR0.WP, bit 63 needs EFER.NXE; `Early.front_runs` proves that both are set. It was tried in QEMU only.
- The machine code is in the first two megabytes together with constants. They can be executed.
- It is a second line of defence. For the code that is proved it changes nothing, since that never makes such an access. It matters if a trusted part is wrong, such as the decoder or the model of the processor.

## Next

1. SMEP and SMAP, if the processor has them: two bits in CR4, a stricter `X86.kern`, and a look at CPUID.
2. A third kind of memory for the tables that nobody writes after the start.
