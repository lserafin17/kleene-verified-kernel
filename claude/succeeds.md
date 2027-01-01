# That compilation succeeds, proved

Status: results marked **[Lean]** are checked in `src/asm/` (Lean 4.38.0-rc2, no `sorry`, no `native_decide`, only Lean's three standard axioms). Everything here depends on files under INRIA's non-commercial license, like the rest of `src/asm/`. First version: 2026-12-28.

**Since the evening of 2026-12-29** the running kernel has 46 functions (`claude/children.md`), and that it compiles, with and without optimizations, has been proved again for it. The passes that are cut into pieces have nine pieces of six definitions now, instead of eight.

Until now every theorem about assembly in this project began with "if compilation succeeds". That was tested by running the compiler, but not proved, and `claude/assembly.md` said that Lean's kernel can't evaluate it. **It can**, with some help. For the programs below the assumption is gone: there is one given assembly program, and the theorem is about that one.

## Results

- **`gcd_runs`. [Lean]** The assembly program `gcdAsm`, made of `main` calling `gcd(1071, 462)`, ends with exit code 21, and has no other behaviour ("if and only if"). `gcd_opt_runs`: the same with CompCert's optimizations.
- **`kmain_runs`, `kmain_opt_runs`, `pages_runs`, `syscalls_runs`. [Lean]** The same for the page-frame allocator (25, with and without optimizations), the kernel structure with a page table (36) and the kernel with system calls (36).
- **`kernel_compiled`, `kernel_opt_compiled`. [Lean]** The running kernel, with its 42 functions, compiles, without and with CompCert's optimizations. This holds **for every image** of the first program: the image is a variable in the kernel's computation, so the theorem also shows that the code doesn't depend on it. (The first program starts at 0x400000, as in the tests.)
- **`kernel_runs`. [Lean]** So `kernelAsm img` has a behaviour, and its every behaviour is a history of the running system, whatever lawful programs do. `kernel_runs_exit`: it ends only when every process has ended, and then all memory is free.
- **`machine_starts`, `machine_never_fails`, `machine_history`. [Lean]** For the whole machine (this assembly, the machine code of `user`, programs, and a processor that remembers translations): it does get to the first program, nothing goes wrong, and all theorems of `WholeAsm.lean` and `WholeTlb.lean` apply. The same theorems hold in the namespace `Opt` for the optimized kernel.

Every other theorem with the hypothesis `CompiledKernel ...` holds without it for these two programs: give it `kernel_compiled img` or `kernel_opt_compiled img`.

## How

**1. The heuristics become a table.** The compiler's theorem holds for any register allocator and any order of blocks, because the compiler checks what they answer. So their answers for one program can be worked out beforehand, by the library's own heuristics, and written down as a term (`compiler_hints`). Lean's kernel then runs only the compiler with its checks. A wrong table can't make a wrong theorem, only a failing proof; three examples are in `Runs.lean` (`flipped_refused`, `moved_refused`, `missing_refused`).

**2. Well-founded recursion is replaced (`Evaluate.lean`).** The compiler's fixpoints, its walks through control-flow graphs and its union-find structure use `WellFounded.fix`, on which the kernel gets stuck. `fixD` is the same function unfolded 10^12 times first, and equal to it by a short proof (`fix_eq_fixD`). The command `evaluable f` copies `f` and all that it uses down to `WellFounded.fix`, puts `fixD` there, and proves that the copy is equal to `f`. For the compiler that is about 90 functions; three more, for branch tunneling, are copied by hand, because types mention what has to be replaced (`EvalCompiler.lean`). CompCert4Lean itself isn't changed.

**3. Big programs go pass by pass (`Stages.lean`).** The kernel's way of computing keeps everything until a theorem is finished, which took more than 6 GB for the running kernel. So the result of each pass is written down as a term, and a theorem for each pass says that it is right (`literal`). Passes that treat each function by itself are cut into pieces of six functions (`pieces`). `run_of` and `run_opt_of` put the passes together.

Time and memory on two processors with 7 GB: `gcd` 5 seconds, the kernel with system calls 26 seconds; `Runs.lean` as a whole two to three minutes; the running kernel three and a half minutes, optimized another five, with up to 5 GB.

## Checks

- **Clean build** of the packages with these files and all they import; axiom audit.
- **The same programs as before.** The terms that the theorems are about, printed, are character by character what `AsmPrint.lean` prints in the tests: the six programs of `Runs.lean`, and the running kernel without and with optimizations, for an image of zeros and one of arbitrary words. So the tests in QEMU (`claude/input.md`) were runs of these programs, up to the image. (`asm/testing/KernelRunsMain.lean`)
- **The six programs, assembled and run:** exit codes 21, 21, 25, 25, 36, 36, as proved. (`asm/testing/run_runs.sh`)
- **Refused:** the three wrong tables above, by theorems.

**Not done:** replaying the new theorems in a separate process. Lean's `leanchecker` ran out of memory (7 GB) on the exported form of `Runs.lean`. So these theorems were checked by the kernel during the build only, like all others here.

Not repeated: the comparisons with compiled Rust and the runs in QEMU, because neither a translator, the semantics nor a program changed.

## Limits

- **Program by program.** This is a computation for each program, not a theorem that every module compiles. `gcd_asm`, for all constants A and B, still has the assumption, because the compiler looks at the constants; `gcd_runs` is for 1071 and 462.
- **Not done yet** for `Locals.lean`, `Table.lean`, `SubsumeExamples.lean`, `echo` and `filter` in `IOAsm.lean` (the line editor there is done since 2026-12-31, `asm/GuestTty.lean`; `asmByX_ok` in `asm/Guest.lean` is `asmBy_ok` for modules with external functions), and those in `OptAsm.lean`, `CheckAsm.lean` and `PlacesAsm.lean`. It should be routine.
- **A change of the kernel** makes `KernelCompiled.lean` and `KernelCompiledOpt.lean` compute anew. Nothing in them should have to be edited, unless there are many more definitions than the 47 of now: `pieces A 6 8` makes 8 pieces of 6, where the last one takes all the rest, so memory may then get short.
- CompCert4Lean has a completeness theorem for a variant of its pipeline (`Prototype/PipelineComplete.lean`, read in this run, not used). It still assumes that the stack frames and the code are small enough after register allocation, for every function, so it wouldn't have removed the assumption without a computation either.
- The assembly is CompCert's abstract syntax. The printer, the assembler and the linker are trusted, as before, and so is Lean's kernel, which has more work to do here than usual.

## Use

    compiler_hints H := cfg, clightBy M mk          -- the table for module M; mk makes a whole program of its functions
    theorem ok : Compiled ... := asmBy_ok (by kernel_true)

for programs of up to about ten functions; for bigger ones follow `KernelCompiled.lean`.
