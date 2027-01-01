# Arrays of structures; a table of processes

Status: results marked **[Lean]** are checked in `src/` (Lean 4.38.0-rc2, no `sorry`, only Lean's three standard axioms). This extends every layer, from Core MIR to assembly. It was step 1(a) in the log.

Until now an array could hold only scalars. So the kernel in `Trap.lean` keeps its processes in several arrays side by side, one for each field. Now an array can hold anything that can be behind a pointer: structures, arrays, enums with fields, tuples, nested in any way.

    #[repr(C)] struct Proc  { state: u8, parent: u16, root: usize, regs: [u64; 4] }
    #[repr(C)] struct Table { procs: [Proc; 8], cur: usize, live: u32 }

    t.procs[i].regs[r] = v;      let p = &mut t.procs[i];      t.procs[r] = t.procs[i];

## What was added

- **Core MIR has one new expression**, `elemK p i n c`: the address of element `i` of an array of `n` elements that take `c` cells each, which is the cell `a + i * c`. Out of bounds is undefined, as with `elem`. For `c = 1` the two agree (`elemK_one`). Loads, stores and `field` are the old ones, so adequacy, the frame theorem, the logic, linking and the optimizations needed no change. `Places.lean` needed one case in one lemma.
- **The layout** (`lay`, `en`, `cells` in `clight/ClightGen.lean`): in an array, elements follow each other at a distance of `size E`, the element's size rounded up to its alignment, as in C.
- **The translation:** `elemK` becomes `(T *)((unsigned char *)p + i * size)`. It refuses if `c` isn't the number of cells of the element's type.
- **`mir2lean.py`** accepts such types and indices. That took few changes, because it already reached places by nested steps and copied values part by part.

Results:

- **`lay_ok`. [Lean]** The layout is sound for all these types: scalars are aligned, in order, don't overlap, and stay within the size.
- **`lay_elem`, `PR.elemK`. [Lean]** The translated address of an element is where the layout puts it. So the simulation theorem `sim`, and all theorems down to assembly, cover such arrays. **Their statements are unchanged.**

## Definitions that changed

- `Rv` and `evR` have the new case; `rvE` too. The meaning of the others is the same.
- `lay`, `en`, `cells`: for arrays of scalars as before (`lay_scal`, `en_scal`), new for other arrays.
- `flat`, which excluded arrays of arrays and of structures, is gone, and with it a condition in `okT`, `okS` and `rvE`. So these accept more.
- `PR` (when an address in Core MIR is a machine address) says for arrays what it already said for structures: every cell is where the layout puts it. For arrays of scalars that is equivalent to the old text (`PR.elem` is the direction that is used).
- `zeroS` declares static arrays of structures as bytes. For others nothing changed.

No main theorem was weakened or removed.

## For proofs about programs

`Records.lean` describes memory with an array of records: `recs a n c f h` is `h` with `n` records of `c` cells from address `a` on, where cell `j` of record `i` holds the integer `f i j`. Its lemmas on reading and writing a cell, also one of an array inside a record, are simplification rules. So `mir_run`, `mir_loop` and `mir_call` work on such tables without help. `recs_apart` says that a cell belongs to one record only.

## The table of processes

`Table.lean` has seven functions as compiled by rustc 1.100.1: `find`, `spawn`, `get_reg`, `set_reg`, `stop`, `turn` (round robin), and a program `kstart` that uses them. The specification speaks of a map from places to processes, `Tab`. `Is p S cur h` says that memory `h` is a table at address `p` with the processes `S`. Old data in a free place is ignored.

- **`table_step`. [Lean]** A call with any arguments, in any larger memory: nothing undefined, no panic, the table afterwards is what `Does` says about the map, and no other memory changes.
- **`table_ends`. [Lean]** It always ends.
- **`history`. [Lean]** Any finite sequence of calls gives exactly the answers that the map gives.
- **`Does.others`, `Does.kept`. [Lean]** A call changes at most the one place it is about, and a new process never takes the place of another.
- **`zero_table`. [Lean]** Memory full of zeros is a table without processes. So the invariant can be met.
- **`kstart_clight`, `kstart_asm`, `kstart_asm_runs`. [Lean]** The whole program, with a static table of zeros, always ends with exit code 43. For assembly this assumes, as before, that compilation succeeds (tested, not proved). That the translation to Clight succeeds is proved (`compiles`).
- **`layout`. [Lean]** A process takes 7 cells and 48 bytes, with gaps after the first two fields; the table 58 cells and 400 bytes.

By hand: two loop annotations, what a changed row means, the count of processes, and in `kstart` which place each call finds.

## Checks

- **Compiled Rust against Core MIR, translated C, and assembly with optimizations off and on:** 3,751 new inputs, 196 of them panicking, no differences (`testing/tests16.rs`). Random histories of a local table with copies of whole processes, multiplication of 3 by 3 matrices, a grid with three levels of nesting that holds enums, arrays of tuples and of `Option`s, a linked list in an array, elements taken out by a pattern. For `fill` the C compiler lays out an ordinary C structure, and the translated code fills it.
- **With addresses for locals** (`Places.lean`): the same functions, except `fill` and the entry function, on 3,250 inputs, with and without storage markers. No differences. Lean confirms that `place` gives the translator's output for this file too.
- **All earlier comparisons again,** because Core MIR and the translation to Clight changed: see the log of 2026-12-28.
- **The translator's old output is unchanged** for all 15 earlier source files.
- **Altered translators:** seven, such as a wrong stride. All noticed. One of them wasn't at first, because no test used an index that is a constant in the MIR; a pattern in `list` now does.
- **Altered programs:** 70 of 200 possible changes in the seven functions. 58 rejected. The other 12 loosen a bounds check or an array bound that never fails there, or a test for division by zero with the constant 8.

## Limits

- **The kernel still has separate arrays.** Nothing in `Trap.lean` changed.
- `recs` holds integers only. Records with bools or pointers can be translated, but there are no such lemmas for them yet.
- Copies are written out cell by cell, up to 64 elements of an array. An array can't be an argument or a result by value.
- An enum in an array has our own layout, not rustc's, as elsewhere in memory. So such an array can't be shared with code compiled by rustc.
- No slices, no iterators, no `for` loops, and lengths are known at compile time.
- The number of cells of each element type is computed by the translator. For Clight a wrong number is refused; in Core MIR alone only the tests notice.
- Overflow checks for signed 64-bit multiplication are still missing in Clight. A first version of a test ran into that.
