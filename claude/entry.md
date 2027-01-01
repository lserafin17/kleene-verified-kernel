# The machine code around the kernel

Status: results marked **[Lean]** are checked in `src/Entry.lean` (Lean 4.38.0-rc2, no `sorry`, only Lean's three standard axioms). The model of the processor in it is trusted; it was compared with QEMU, not with a real processor.

`claude/traps.md` assumed two pieces of machine code: the one that stores a program's registers and calls `trap`, and the one that loads the next program's registers and lets it go on. Here they are written and proved. With them the kernel runs in QEMU, with real programs in user mode.

## The code

71 instructions (68 until the evening of 2026-12-30), as a list in Lean (`code`). `testing/Stub.lean` prints this list for the assembler, so what runs is what was proved, up to the printer, the assembler and the linker.

1. **Five places to enter:** a system call (instruction 0), the timer (3), the serial port (6), and errors without (9) and with (10) an error code from the processor. Each puts its reason (0, 1, 3 or 2) on the stack, so that everything looks the same afterwards, from instruction 11 on.
2. **In:** the 18 registers go to `frame`; then the direction flag and AC are cleared (`cld` and, since the night of 2026-12-31, `clac`, which are one instruction in the list), CR3 gets the kernel's own top table, and `trap` is called.
3. **Out:** the answer goes to CR3, five words for `iretq` go on the stack, the registers are loaded, and `iretq` returns to user mode. If the answer is 0, the processor halts.
4. **Start:** call `boot`, then go out as above.

The table of interrupts (`idt`) belongs to it: only vector 128 can be used by programs. If a program tries `int` with any other number, that is an error of the program, not the timer, and not the serial port.

**The serial port has a way in of its own** since the evening of 2026-12-30: vector 36, line 4 of the interrupt controller, leads to instruction 6, with the reason 3. `trap` then does what it does for the timer, and wakes everybody who sleeps, because a character may have come in (`claude/sleep.md`). Every other device counts as the timer. So an interrupt that comes without reason only costs a switch, and with vector 36 it also wakes programs that find nothing new.

## The model

`Cpu` has the sixteen registers, rip, rflags, CR3, the kernel's stack and the memory. `exec` says what each kind of instruction does, or that it fails; `deliver` what the processor does when it enters the kernel. While a program runs, it may change its registers in any way, but only those flags that a program can change (`legal`), and write where its page tables allow. It can be interrupted at any moment.

**Every access of the kernel goes through the page tables that CR3 names** (since 2026-12-25): fetching each instruction, each word on the stack, each word of the structure. If the walk faults, or leads to another place than `address - KV`, that is a failure, like a bad `iretq`. While a program runs, the whole kernel has to be mapped (`Sees`), because the processor may need its stack and tables at any moment; if not, that is a failure too (`Go.lost`). `Lay` says where things are: everything in the first gigabyte at `KV` (-2 GB), the frames at 16 MB, the stack below the kernel's own tables. Since 2026-12-31 the kernel can execute only the first two megabytes and write only behind them, and `Sees` asks for exactly these rights; so `Lay` has the code there and the stack behind it (`claude/rights.md`).

Of the compiled functions only this is assumed: they do what Core MIR says, the answer is in rax, and rsp and the stack above it are as before. All other registers may hold anything afterwards. In return the code has to call them correctly (`Ready`).

Part of `Ready` is that the function finds the kernel's memory **at every moment, whatever it writes to that memory**. With a program's page tables that can't hold, since they lie in frames that `trap` itself manages (example in Part 7). This is why the code changes CR3 before the call: the kernel's own tables lie outside of these frames and never change. The other way would have been to prove that `trap` never touches the entry for the kernel on its way, which the present specifications, about beginning and end only, can't say. The price is one more change of CR3 per interrupt, after which the processor has to translate again. That is common practice in other kernels for other reasons.

`Reach` says that a state is reached from the start by any steps, in the kernel or outside, one instruction at a time.

## Results

- **`trip`. [Lean]** From an interrupt to the next moment outside of the kernel, the machine does exactly what `Step.trap` of `Trap.lean` says, with the right reason. So this rule is no longer an assumption.
- **`never_fails`. [Lean]** No instruction of the kernel's code ever faults, no function is called wrongly, and no program gets flags that a program can't have. That covers `iretq`: the address, the segments and the flags are always in order. And it covers the page tables: the kernel never loses itself.
- **`always_mapped`. [Lean]** While a program runs, its page tables contain the whole kernel, and the program itself finds nothing there.
- **`Sees.frame_word`. [Lean]** The two views of the frames agree: a word of the frames that compiled code finds in the kernel's structure is, by the same page tables, the physical word that the processor finds when it translates addresses.
- **`kernel_ends`. [Lean]** From every state, on every path, the kernel's code comes to an end after finitely many steps.
- **`is_reached`. [Lean]** While a program runs, the state is one that `Trap.lean` talks about. All theorems there apply.
- **`unnoticed`. [Lean]** A program is interrupted by a device, the timer or another one, and runs again any time later. Then its sixteen registers, rip and rflags are as they were, and so is every word that it finds in memory, except in its window for messages. This statement is about the processor alone.
- **`first_runs`. [Lean]** After the start-up code's jump, the first program runs, at the right address, with zeros in its registers, and by the page tables in CR3 it finds the image and nothing else.
- **`same_program`, `first_stays`. [Lean]** (2026-12-25) What the processor could fetch for a program, it can fetch at any later time when the same page tables are in use, as long as the program doesn't end (`Lasts`; afterwards another program may have the same top table). So the first program is the image until it ends. See `claude/loading.md` and `claude/exit.md`.
- **`ends_free`. [Lean]** (2026-12-25) A program executes `int 128` with 6 in rax, or causes an exception. When the kernel's code has come to its end, every frame that the page tables gave to this program is free; and if the processor halts then, all are. See `claude/exit.md`.
- **`gives_back`. [Lean]** (2026-12-25) When a program that has given a page back runs again, every access to the page faults, and everything else is as before. See `claude/release.md`.

All this for a start with the kernel's own tables in place and in use, and with zeros and the image in the kernel's structure (`Starts`, `KTab`, `Image`).

`unnoticed` asks that the program is at an address below 2^47, as in `Trap.lean`.

## What the machine demands of the kernel

`claude/traps.md` said that these demands have to be written down. The list so far, all proved here:

- The address for `iretq` is canonical (`returns_low`).
- The flags for `iretq` are those of a program. They come from the kernel's memory, so a wrong word there would give a program the right to use devices, or switch interrupts off. New invariant: `Flags`.
- The direction flag is clear when compiled code runs. The processor doesn't do that. A program could otherwise make string instructions in the kernel run backwards. The same holds for AC, with which a program could switch off SMAP for the kernel (`claude/rights.md`); `df` in the model is true if one of the two is set.
- The stack is aligned for the call, and empty again at the end.
- The kernel is mapped in every address space, for itself only, before a program runs there (`kernel_mapped` in `Trap.lean`).
- After `int`, the stored address is that of the next instruction; after an error, that of the instruction that failed. The comparison with QEMU showed that the model has to say this: `ip` is where the program would go on.

## Checks

All numbers here are from the code with 68 instructions, before the serial port had its way in. For the tests since then see `claude/sleep.md`.

The first two were repeated on 2026-12-25 with programs that are loaded by verified code only (`claude/loading.md`); no unverified line maps the kernel or loads a program any more. The machine code is the same as before that, so the altered versions were not repeated.

- **Runs in QEMU:** 220 runs with three to nine programs each: 16,773 system calls, 23,219 interrupts by the timer, 1,525 errors. Some programs fill all registers and flags with random numbers and check again and again that nothing changes; some ask for memory with the direction flag set; some send messages; some launch others or publish code. 33 kinds of program try what they must not do: other interrupt vectors, `cli`, `mov cr3`, the kernel's memory, a page of code, vector instructions, `syscall`, single steps, a bad stack. All results as they should be. The test kernel also looks at CR3 before each call of `trap`. The kernel is rustc's compilation of `tests10.rs`, optimized.
- **Instruction by instruction:** 16,607 trips through the kernel in single steps, 963,761 states compared with `exec` and `deliver`: registers, two flags, CR3, stack, `frame`. The model uses the kernel's page tables as they are in QEMU's memory; they meet `KTab`, the linker's layout meets `Lay`, and all 947,190 instructions were where the model's walk finds them. No differences. (A first run reported three. They were a mistake of the script `trace.py`: when a device interrupts just before an instruction `int`, it took this for the instruction. The stored address tells them apart, and now it looks at that.) One instruction was never met, the jump after `hlt`, which only a non-maskable interrupt could reach.
- **Altered code, new version:** 64 changes: ten to the instructions around the change of CR3, the others chosen at random. The proofs reject all, and QEMU notices 63. The last one jumps from the start to a second call of `trap`, which happens to do no visible harm in these runs.
- **Altered code, first version:** 142 changes, one at a time. The proofs reject 141; the other changes a number that nobody reads. The runs in QEMU notice 135. The last seven are that one, changes that only affect programs that are stopped anyway or that a gate would let in to be stopped, and one in the start that has no effect there. For the direction flag, the test kernel has to look itself: rustc's code for `trap` happens to use no string instructions. Most of these runs were made before that look was added.

## Limits

- (Since 2026-12-30 this is verified for the compiled kernel, on the machine of `StartUp.lean`: see `claude/start.md`.) **What happens before the start isn't verified** for the arrangement of this document: the kernel's own page tables, segments, tables, interrupt controller, timer; and that the linker puts zeros and the image into the kernel's structure.
- **Where compiled code reads and writes** isn't in the model address by address: `trap` works on Core MIR's memory, and `Ready` only says that every address in the kernel's gigabyte is reached throughout. That code, stack, the kernel's tables and its structure don't overlap is the linker's work; `Lay` demands only some of it.
- Until 2026-12-31 the kernel could write everything, its own code included, and execute everything. Now its page tables don't allow that (`claude/rights.md`). In single steps this was compared again that day: 569,762 states, no difference.
- **`trap` is called as Core MIR.** That compiled code does the same is proved for this kernel too since 2026-12-25 (`claude/kernel-clight.md`), but for another arrangement: there the kernel is one program that calls user mode, while here machine code calls `trap`. CompCert's theorem doesn't cover functions called from elsewhere. For that arrangement the same instructions are proved in another order, on the model of this document, and there both halves fit together (`claude/user-code.md`). In the tests of this document rustc compiles `trap`. How much stack it needs is a number in the model (`need`), not a result.
- **Only an emulator.** QEMU may be wrong, or more forgiving than a processor. Remembered translations (TLB) aren't in the model of `Entry.lean`. `Tlb.lean` adds them, and all results of this document hold with them, because every way into the kernel and out of it changes CR3, which makes the processor forget (`claude/tlb.md`).
- **No interrupts inside the kernel.** Every gate disables them. Non-maskable interrupts and machine checks aren't covered; the table would treat them as errors of the program.
- **Vector registers:** the test kernel forbids them to programs (CR0.EM). It is compiled without them, except in functions for printing that are never called. The model doesn't mention them. Segment registers and their bases aren't saved, so programs could pass messages through them.
- The interrupt controller must need no acknowledgement, as in the tests.
- **When a device interrupts isn't in the model.** Any of their vectors can come at any moment while a program runs. So nothing is proved about the serial port really interrupting when a character has come in.
