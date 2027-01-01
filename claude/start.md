# From the loader to the kernel

Status: results marked **[Lean]** are checked in `src/StartUp.lean` and `src/Early.lean` (main package, no CompCert) and in `src/asm/StartRuns.lean` and `src/asm/KernelStarts.lean` (Lean 4.38.0-rc2, no `sorry`, no `native_decide`, only Lean's three standard axioms). The files in `asm/` depend on code under INRIA's non-commercial license. First version: 2026-12-30.

Until then the theorems about the kernel in the finished file (`kernel_bytes`, see `claude/machine.md`) began two instructions before the kernel is called, in a state that was assumed (`Start`). What led there was assembly that nobody had looked at closely, and a Rust function, `setup`, compiled by rustc. And where an interrupt leads, and on which stack, were parameters of the model. **Now the theorem begins with the first instruction that the loader starts, and the processor finds the tables for interrupts in its memory.**

## Results

- **`kernel_loaded`, `Opt.kernel_loaded`. [Lean]** If the processor is at the first instruction, with 32 bits and without paging, and memory contains what the file contains (`AtEntry`), then the first fifteen instructions can be executed and lead to 64 bits with paging set up as `kern` in `Paging.lean` assumes; from there, on every path, the start-up code does its work and calls the kernel, and then everything holds that `WorksF` says, for ever, for every image of the first program: no step fails; whenever a program runs, the bytes and registers show a state of the running system; a program always runs again, or the end comes, or the kernel waits for the port (`putc`, until it is free; since the evening of 2026-12-30 also `rest`, while all programs sleep, until something is typed: `claude/sleep.md`); at the end no process is left. Nothing is asked of registers, EFER, CR4, the descriptor tables, the interrupt controllers, or other memory.
- **`kernel_starts`, `Opt.kernel_starts`. [Lean]** The same from `start64` on, the first instruction at a high address.
- **`loaded_there`, `Opt.loaded_there`. [Lean]** There are such states, for every image.

`WorksF` is `WorksB` of `kernel_bytes` word for word, on a machine that is closer to a real one.

**Later the same day: with remembered translations.** `kernel_remembers` (`src/asm/KernelTlb.lean`) says the same for a processor that may use old entries of the page tables; see "On the machine of bytes" in `claude/tlb.md`. For it `Proc.at` in `OneCpu.lean` was made stricter: the kernel may use only addresses in its gigabyte. So `kernel_loaded` too says more than when this document was written.

**In the evening of 2026-12-30: the serial port interrupts.** The start-up code has six more instructions for it, 61 instead of 55 in all, and the first interrupt controller lets line 4 through, not only the timer's line 0. The theorems above hold with that. What it is for: `claude/sleep.md`.

**On 2026-12-31: a second interrupt table.** While all programs sleep the kernel halts with another interrupt table (`claude/sleep.md`, "The processor halts"). It is data in the file, like the first one: 640 bytes, of which the entries 32 to 39 are used, all leading to one instruction of `rest` (`Book.idle`, `Book.wake`). The start-up code is the same, instruction by instruction. IDTR is part of the state of `OneCpu.lean` now (`Proc.idtr`), and `lidt` is decoded in `Decode.lean`, since the running kernel executes it too. `Set` says of both tables where they lead, each while it is loaded.

## What was changed in the start-up code

- **`setup` is gone.** The interrupt table, the task state segment and the global descriptor table are data in the file. An entry of the interrupt table has the address of the code in three parts, which an assembler can't write; the linker can, so `link.ld` makes them (`idt.sh` writes the 256 entries from the table that Lean prints).
- The interrupt controllers and the timer are set up by 26 instructions in `start.s`. No instruction of the start-up code uses a stack.
- Since the evening of 2026-12-30 six instructions after these tell the serial port to interrupt when a character has come in: 1 goes to port 0x3f9 and 11 to port 0x3fc. The mask of the first controller is 0xee (before: 0xfe), so lines 0 and 4 are on.
- The direction flag is cleared, which the loader doesn't promise; since the night of 2026-12-31 also AC, by `clac`, which counts as one instruction with `cld` in the lists.

## The machine (`StartUp.lean`)

`Full` is the state of `OneCpu.lean`, and GDTR, IDTR, TR and two interrupt controllers of the kind 8259. Everything else is the machine of `Decode.lean`, which executes the bytes in its memory. New:

- **An interrupt reads its way from memory**, through the page tables: the entry of the interrupt table, the descriptor of its code segment, the stack in the task state segment. If an entry isn't a present interrupt gate to 64-bit code of the kernel, or something can't be read or written, the machine fails. `int n` leads to exception 13 if the entry doesn't allow it for programs.
- **`iretq` looks at the descriptors** of the two selectors that it loads.
- **Programs can use no port**, or the machine fails: the map of ports in the task state segment has to begin behind its end.
- **Which interrupts devices can send** follows from what the controllers were told, bit by bit: the lines that aren't switched off, and line 7, which a controller reports when a line has gone back too early. A controller that hasn't been set up can send anything. After the start-up code the vectors 32 (timer), 36 (serial port) and 39 (line 7) are left; 39 counts as the timer.
- **The two writes to the serial port** are the rule `Act.arm` of `OneCpu.lean`; they change nothing in the model of the port.
- **An interrupt while the kernel waits** (`Move.wait`, `Full.nest`, since 2026-12-31): the interrupt table in use says where it leads; the processor stays on the stack in use, since the interrupt doesn't come from a program, and puts five words there. Which ones can come follows from the controllers, as for programs.
- Instructions `lgdt`, `lidt` (since 2026-12-31 in `Decode.lean`), `ltr`, moves to segment registers, and `out` with a constant, with their bytes (`decodeSys`). `ltr` writes to memory: it marks the descriptor as in use.

**`step_same`, `step_there`. [Lean]** If the tables are right (`Set`), every step of this machine is one of `Decode.Step`, with the addresses that `idt` in `Entry.lean` and the layout name; and where that one has a next step, so has this one. **`set_of`**: they are right if the bytes are those of `Book.data`. **`boots`**: the 46 instructions from `start64` on (40 until the evening of 2026-12-30) make it so, and change nine bytes of memory. **`go_arm`, `go_port`**: the last six of them can be executed and leave all this as it is. Nobody changes the tables later, because they lie between the addresses about which `Mid.keeps` was proved; so all theorems carry over (`full_works`, `linked_starts` in `asm/StartRuns.lean`).

## The first fifteen instructions (`Early.lean`)

The loader follows the PVH boot protocol. Its [description](https://xenbits.xen.org/docs/unstable/misc/pvh.html) says: protected mode, flat segments of 32 bits, all other writeable bits of CR0 and all bits of CR4 cleared, interrupts off, everything else unspecified. `Early.State` has CR0, CR4, EFER, and whether the code segment has 64 bits. Addresses are physical until paging is on, and then go through the page tables, in which low addresses lead to themselves for this short time (`low_kern`).

**`front_runs`. [Lean]** From any state as the loader leaves it, these instructions lead to `start64`. There CR0 has WP, CR4 has PAE, SMEP and SMAP, and EFER has NXE: what `kern` assumes was a comment until then. (SMEP and SMAP since the night of 2026-12-31: `claude/rights.md`. The kernel needs a processor that has both.) The entry for low addresses is cleared before the start-up code writes CR3 again, so a processor that remembers translations has forgotten it when compiled code begins (`boots_twice`, `boots_leads`).

## How the bytes get into the theorem

`asm/testing/places.py make` reads addresses and bytes off the file and writes them into `asm/KernelSpots.lean` (`book`, `bootBytes`, `front`, `frontBytes`). They aren't trusted: Lean's kernel decodes them and compares the result with the lists of instructions `boot` and `front` (`agree1`, `agree32`).

## Checks

The numbers are those of the first version, with 55 instructions in the start-up code, if nothing else is said.

- **The file, with the interrupt of the serial port** (evening of 2026-12-30): 22,646 bytes, or 16,672 with optimizations, and all 61 instructions of the start-up code compared as below. No difference.
- **The file.** `places.py compare`: all bytes that the theorems ask for (21,647, or 15,948 with optimizations) are those in the file, and so are the kernel's page tables; the 55 instructions of the start-up code are what `objdump` shows, for the first thirteen in its mode for 32 bits; the file asks the loader to put each segment at the physical address that the theorem has, and to start at `start32`. No difference.
- **The new decoder**, `decodeSys`, together with `decode`: 1,050,000 random strings, 330,160 decoded, all as `objdump` does. `decode32` and `decode64` were compared only on the start-up code.
- **QEMU**, stopped at the first instruction (`look.py`): 32 runs, 16 scenarios with and without optimizations. The state was as `AtEntry` says; each of the 55 instructions led where the theorems say; at `start64` CR0, CR4, EFER and CR3 were as proved; at the end GDTR, IDTR, TR and the two interrupt controllers were as `Regs` says; then each run went to its end without a mistake.
- **Whole runs in QEMU** with the new start-up code: 112 of the compiled kernel, 48 of rustc's; 1,537 calls of `user` in single steps, 110,658 states. No differences.
- **Altered versions.** 47 altered instructions, tables and rules in the main package, 11 altered definitions in `StartRuns.lean` and 11 altered addresses: all rejected, some only because a proof no longer fits; the controls were accepted. Of the 1,688 versions of the start-up code with one changed bit the check accepts two: other codes for the same instruction. Ten altered start-up codes and linker scripts were all noticed by `places.py compare`.
- **Not done:** `trace.py`, the single steps of the older arrangement of `Entry.lean`, wasn't run with the new start-up code.

## Limits

- **Trusted:** that the loader puts the file where it says and starts it as the protocol says; that memory contains the bytes of the theorem, which are compared with the file (`places.py compare`); and what the processor does: `decode`, `decodeSys`, `decode32`, `decode64`, `Machine.exec` and the machines of `OneCpu.lean`, `StartUp.lean` and `Early.lean`. The new rules are written for the values that occur; for others there is no answer, and then a theorem can't be proved.
- The new instructions were compared with `objdump` (their bytes) and by running the kernel in QEMU, not one by one with a processor as those of `Machine.lean` were.
- Of the serial port the start-up code sets up only that it interrupts. Speed, format and the bit DLAB, which has to be 0, stay as they are found; QEMU's port works so. The timer's divisor is any number.
- That the two writes make the port interrupt when a character has come in, and don't disturb its other behaviour, is trusted. The model says which interrupts can come, not when. So nothing is proved about the port keeping this promise.
- Not covered: non-maskable interrupts in the kernel, machine checks, the local and the I/O APIC (assumed to hand on what the 8259 sends), and other processors. The machine of `StartUp.lean` doesn't remember translations; that of `TlbBytes.lean`, for which the same is proved, does.
- `Early.lean` is a function from state to state: between its steps the serial port does nothing. It isn't asked there, and `kernel_starts` allows any state of it.
- After the end of the kernel, behind its `call`, nothing is proved.

## Next

1. Done the same day: a processor that remembers translations, for the machine on bytes (`claude/tlb.md`).
2. Done on 2026-12-31: finer rights, the kernel's code not writable, its data not executable (`claude/rights.md`). The start-up code has the same 61 instructions; the linker script puts the data, the tables for interrupts among them, at 2 MB, and the page tables in the file have other bits. `Book.Fine` asks that the descriptor table lies behind the first two megabytes, because `ltr` writes to it, and `Early.lean` has the kernel's rights for the low addresses too.
