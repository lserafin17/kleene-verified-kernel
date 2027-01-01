# The machine code of `putc`, `getc` and `rest`, and the serial port

Status: results marked **[Lean]** are checked in `src/Port.lean`, `src/asm/PortStack.lean` and `src/asm/KernelPort.lean` (Lean 4.38.0-rc2, no `sorry`, no `native_decide`, only Lean's three standard axioms). The last two depend on files under INRIA's non-commercial license, like everything in `src/asm/`. First version: 2026-12-29.

The kernel writes and reads characters by calling two external functions, `putc` and `getc` (`claude/console.md`, `claude/input.md`). Until now these were trusted: that they do the right thing with the device, come back, keep to the calling convention and leave the kernel's memory alone. Now their machine code is written and proved, and it runs inside the whole machine. **What programs ask for goes out at the serial port, byte for byte, and what comes in goes to the programs that ask for it, down to the instructions `in` and `out`.**

## The code

32 instructions (17 until the evening of 2026-12-30, when `rest` was added, and 22 until it halted, on 2026-12-31), as a list in Lean (`pcode`); `testing/PortStub.lean` prints it for the assembler.

    putc: 0 mov $1021, %rdx      getc:  8 mov $1021, %rdx
          1 in  %dx, %al                9 in  %dx, %al
          2 test $32, %al              10 test $1, %al
          3 jz  1                      11 mov $256, %rax
          4 mov %rdi, %rax             12 jz  16
          5 mov $1016, %rdx            13 mov $1016, %rdx
          6 out %al, %dx               14 mov $0, %rax
          7 ret                        15 in  %dx, %al
                                       16 ret

    rest: 17 mov $1021, %rdx           27 lidt idle_t
          18 in  %dx, %al              28 sti; hlt
          19 test $1, %al              29 lidt main_t
          20 jz  27                    30 mov 24(%rsp), %rsp
          21 mov $1017, %rdx           31 jmp 17
          22 mov $0, %rax
          23 out %al, %dx
          24 mov $1, %rax
          25 out %al, %dx
          26 ret

The kernel calls `rest` when all programs sleep (`claude/sleep.md`, "The processor halts"). It returns when a character has come in, and leaves it there. If none is there, it halts the processor until an interrupt comes, with another interrupt table (`idle_t`), in which all entries lead to instruction 29. Before it returns, it has the port announce the character once more (21 to 25). `sti; hlt` is one instruction of the list and of the model.

## The model

**The port** (`Uart`): is the register for the next character to be sent empty, which character has come in and hasn't been fetched, and, for the theorems only, all that has gone over the wire. The status register says the first two in bits 5 and 0 (THRE and DR in the data sheet of the [TL16C550C](https://ti.com/document-viewer/TL16C550C/datasheet/GUID-6E16A1B0-1301-4AD8-8351-FDBBF2E5B6A7)); its other bits may be anything.

**What the port does on its own** (`Own`), at any time, between any two instructions: it finishes sending, and characters come in, also over one that nobody has fetched. It doesn't get busy again and no character goes away unless the processor does something. This is the reason why it is enough to look once.

**What must not happen** (`PStep` with `none`): a character is written while the last one hasn't gone (it would be lost); one is fetched when there is none; another port is used; an instruction or the return address can't be reached.

**The port interrupts** when a character has come in, since the evening of 2026-12-30. The start-up code writes 1 to port 1017 (0x3f9), the register that says what the port interrupts for, and 11 to port 1020 (0x3fc), which lets its interrupts out (`claude/start.md`). `trap` then wakes the programs that sleep (`claude/sleep.md`). `putc`, `getc` and the model in `Port.lean` are unchanged: these two functions still look at the status and never wait for an interrupt. On the machine of `OneCpu.lean` the two writes are a rule of their own, `Act.arm`, which changes nothing in the model of the port; every other port but 1016 and 1021 is still a failure. **New and trusted:** these two writes make the port interrupt, and don't disturb its other behaviour.

## Results

About the code alone (`Port.lean`, free of the restricted license):

- **`io_step`. [Lean]** From the call to the return no step fails, there is always a next one, and at the end `Done` holds: rsp, all registers but rax and rdx, the whole stack, the memory, the direction flag and CR3 are as they must be; `putc` has sent the low byte of rdi and nothing else; `getc` has fetched the character that it answers, or answers 256 and has fetched nothing.
- **`io_ends`. [Lean]** `getc` returns after at most seventeen instructions (nine before `rest` got longer; the bound is one for all three). So does `putc` as soon as the port is ready, whatever the port does on its own meanwhile; until then it asks again.
- **`rest_halts`. [Lean]** While `rest` waits, the processor halts: at most thirteen more instructions are executed before that, or it returns.
- **Since `rest` halts, `io_step` says a little less about the stack:** all words from rsp at the call upwards are as they were; the 48 bytes below may have changed, because the processor puts five words there at an interrupt. It asks for these 48 bytes (`Roomy`).
- **`rest`. [Lean]** `Done` says for it that a character is there when it returns, that nothing has gone over the wire, and that all is kept as for the others; `io_ends`, that it returns as soon as a character is there, and that one stays there meanwhile. In all of these theorems `putc`, `getc` and `rest` are three cases of one (`Call`).
- **`get_sure`. [Lean]** `getc` answers 256 only if nothing had come in when it was called. Without this theorem a `getc` that always says 256 would satisfy the others.

The whole machine (`PortStep` in `PortStack.lean`) is that of `OneStack.lean`, but a call of `putc` or `getc` isn't one step any more. When compiled code is about to call one of them (`AsksIo`), the processor has in its registers and on its stack what compiled code has there (`MeetsIo`); then their instructions run one by one; and after `ret` compiled code goes on with rax and with whatever the processor has on the stack then. For every compiled kernel that passes the computed checks, up to 2^64 calls of `user`:

- **`port_never_fails`. [Lean]** Nothing goes wrong: neither what `one_never_fails` excludes, nor any of the failures above; and there is always room for the return address.
- **`port_whole`, `port_passes`. [Lean]** What this machine reaches, those of `WholeStack.lean` and `WholeTlb.lean` reach, with the processor in the same states, and its paths are paths there. So the theorems about histories and about what a program notices hold here. And what has gone over the wire is exactly the record of input and output that those theorems speak of, less the answers 256.
- **`port_console`. [Lean]** While a program runs, the bytes that have gone out are exactly those that programs have asked for with system call 7, each once and in the same order, and the characters that have been fetched are exactly the answers of `getc` other than 256.
- **`port_writes`, `port_reads`. [Lean]** For one program: after system call 7 its byte is the next thing that goes over the wire. After system call 8 it finds in rdi either 256 or the next thing that has gone over the wire.
- **`port_returns`. [Lean]** After a return compiled code has in its registers and on its whole stack what the processor has there, the answer of `getc` in rax, and goes on at the same address.
- **`port_goes_on`, `port_ends`, `port_starts`. [Lean]** The processor can always go on, `getc` and `putc` come back as above, and the first program does run. So nothing is true just because the machine stands still.

For the running kernel, for every image, with no hypothesis about the compiler and none about `putc` and `getc` (`KernelPort.lean`): **`kernel_ports`** with 480 bytes of stack, **`Opt.kernel_ports`** with 448 and CompCert's optimizations; `kernel_ports_not`: with less than 32 bytes the machine fails at once. [Lean]

The proof takes the machine of `WholeStack.lean` along (`PRel`). While the code of `putc` or `getc` runs, that machine waits in front of the call; when they return, it makes its one step.

## Changes in earlier files

`asm/OneStack.lean`: the proof of `one_never_fails` became a lemma of its own (`Rel.never_fails`), which says the same for any two states that belong together. No statement and no definition changed.

`testing/boot/build_cc.sh` (since 2026-12-31 `asm/testing/build_cc.sh`): the kernel made by the verified compiler runs with this code for `putc` and `getc`, not with rustc's any more. The kernel made by rustc (`build.sh`) still has the few lines in `kernel.rs`.

## Checks

- **A build from scratch** of the kernel's modules in all three packages, and an axiom audit.
- **In QEMU,** the kernel that the verified compiler makes, with this code printed and assembled: 300 runs with CompCert's optimizations (114,633 system calls, 115,474 interrupts by the timer; 21,015 characters written, 6,759 read) and 75 without (5,296 and 2,811). Every text came out complete and in order, every character that came in went to exactly one program.
- **Instruction by instruction** (`trace_port.py` and `PortTrace.lean`, in the zip that the user got from this run, like the script for the altered versions): 1,200 calls in single steps, 10,441 states compared with the model: all general registers, two flags, the next instruction, the return address. No differences, and every instruction was met. The port is a slow one there: QEMU's output goes to a pipe that is kept full most of the time, so `putc` had to ask again 463 times, and `getc` found nothing in 340 of 472 calls. Once the port had said that it was ready, it never took that back.
- **Altered versions:** 33 of the code, the model of the port, the rules of the call and the machine (another bit of the status, no waiting, another register, a port that gets busy or loses characters on its own, a status that says nothing, rsp 8 bytes off, no return address, rdi or a word of the stack not passed on, no room, another answer or record, and so on). The proofs reject all of them, some only because a proof term no longer fits.

## Limits

- **The port is a model.** It says nothing about the line settings, errors in transmission, or time. The bit DLAB has to be 0, as it is after a reset, and the start-up code doesn't write it; otherwise 1016 and 1017 are other registers.
- **When the port interrupts isn't in the model.** An interrupt can come at any moment while a program runs, also without a character. So nothing is proved about the port keeping its promise to interrupt when one has come in. If it doesn't, programs that sleep until something is typed may sleep on.
- **"Has gone out" means that the port has taken it.** That it arrives somewhere isn't said.
- **What comes in too fast is lost.** The model allows that a character comes in over one that nobody has fetched, and nothing is proved about how often that happens.
- **`putc` waits for ever if the port never gets ready.** Then the whole kernel stands, as before. `rest` waits for ever if nothing is typed; then all programs sleep, and that is what it is for. `putc` only asks again and again; `rest` halts the processor in between.
- **That 0 and then 1 at port 1017 make the port interrupt again** if a character is there is trusted, like the first two writes; it was tested in QEMU.
- `rest` wasn't compared with QEMU in single steps, as `putc` and `getc` were; but `testing/boot/waits.py` compares its instructions 27 to 30 with the rules, and `typist.py` looks at it from outside (`claude/sleep.md`). Of 16 altered versions of the older `rest` of its code and of what is said about it, the proofs in `Port.lean` reject 15. The one that they accept says that a call of `rest` leaves a mark in the record of the wire, which only `KernelOneCpu.lean` could contradict; this wasn't tried there.
- **`MeetsIo` assumes** the kernel's own page tables and a clear direction flag at the call. `user` returns with both (`Resumes`, proved), and compiled code changes neither, because CompCert has no such instruction; that last step is by reading, as for the page tables in `claude/user-code.md`.
- **Paths back to a program that has asked for a character** are not constructed on this machine, as `one_calls_back` does it for `OneStack.lean`. `port_writes` and `port_reads` have such a path as a hypothesis.
- **`get_sure`** is about the code of `getc` alone; it isn't restated for the whole machine.
- As in `claude/user-code.md`: the model of the processor (compared with QEMU only), the printer, assembler and linker, one processor, no non-maskable interrupts.

## Next

1. The line editor of `Tty.lean` between `getc` and the programs.
2. Done on 2026-12-30: a program that waits for input can sleep until something comes in (`claude/sleep.md`).
3. Small: `port_calls_back`, with a port that becomes ready.
