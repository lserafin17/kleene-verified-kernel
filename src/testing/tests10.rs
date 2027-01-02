// SPDX-License-Identifier: Apache-2.0
// Entering and leaving the kernel: saved registers, the current process, a scheduler.  See claude/traps.md.
// Everything up to `syscall` is the same as in tests9.rs.
#[repr(C)]
pub struct Phys { map: [u64; 4], mem: [u64; 131072] }
/// `root`: for each of the 16 processes the frame of its top table, plus 1; 0 if there is no such process.
/// `buf`, `len`: the window in which it accepts a message, an address and a number of words; closed if `len` is 0
#[repr(C)]
pub struct Sys { phys: Phys, root: [usize; 16], buf: [usize; 16], len: [usize; 16] }

/// the first free frame, now marked as used; 256 if there is none
pub fn alloc(map: &mut [u64; 4]) -> usize {
    let mut i: usize = 0;
    while i < 256 {
        if (map[i / 64] >> (i % 64)) & 1 == 0 {
            map[i / 64] |= 1 << (i % 64);
            return i;
        }
        i += 1;
    }
    256
}
/// fills frame `f` with zeros
pub fn clear(mem: &mut [u64; 131072], f: usize) {
    let mut i: usize = 0;
    while i < 512 {
        mem[f * 512 + i] = 0;
        i += 1;
    }
}
/// a used frame full of zeros; 256 if there is none
pub fn new_frame(m: &mut Phys) -> usize {
    let f = alloc(&mut m.map);
    if f < 256 { clear(&mut m.mem, f); }
    f
}
/// a new address space, in which only the kernel is mapped, and for itself only: the frame of its top table; 256 if none is
/// left.  The last entry (present, writable, accessed) names the kernel's own table of level 3, in frame 4094 of the machine
pub fn new_space(m: &mut Phys) -> usize {
    let f = new_frame(m);
    if f < 256 { m.mem[f * 512 + 511] = 4094 << 12 | 35; }
    f
}
/// the table that entry `i` of table `t` points to, created if there is none; 256 if no frame is left
pub fn next_table(m: &mut Phys, t: usize, i: usize) -> usize {
    let e = m.mem[t * 512 + i];
    if e & 1 == 1 { return (e >> 12) as usize - 4096; }
    let f = new_frame(m);
    // present, writable, user, accessed
    if f < 256 { m.mem[t * 512 + i] = (f as u64 + 4096) << 12 | 39; }
    f
}
/// gives the page at `va` in the address space `root` a new frame full of zeros.
/// It is writable (and then not executable) or executable (and then not writable).
/// 0: done, 1: no such address, 2: mapped already, 3: no frame left
pub fn map(m: &mut Phys, root: usize, va: usize, w: bool) -> u8 {
    if va >= 1 << 47 { return 1; }
    let a = next_table(m, root, va >> 39);
    if a == 256 { return 3; }
    let b = next_table(m, a, (va >> 30) & 511);
    if b == 256 { return 3; }
    let c = next_table(m, b, (va >> 21) & 511);
    if c == 256 { return 3; }
    let i = c * 512 + ((va >> 12) & 511);
    if m.mem[i] & 1 == 1 { return 2; }
    let f = new_frame(m);
    if f == 256 { return 3; }
    let e = (f as u64 + 4096) << 12;
    // present, user, accessed, dirty; and writable, not executable
    m.mem[i] = if w { e | 9223372036854775911 } else { e | 101 };
    0
}

/// frame `i` is no longer in use
pub fn free(map: &mut [u64; 4], i: usize) {
    map[i / 64] &= !(1 << (i % 64));
}
/// the table that entry `i` of table `t` points to; 256 if there is none
pub fn step(m: &Phys, t: usize, i: usize) -> usize {
    let e = m.mem[t * 512 + i];
    if e & 1 == 1 { (e >> 12) as usize - 4096 } else { 256 }
}
/// takes the page at `va` out of the address space `root`; its frame is free again.  The tables on the way stay.
/// 0: done, 1: no such address, 2: not mapped
pub fn unmap(m: &mut Phys, root: usize, va: usize) -> u8 {
    if va >= 1 << 47 { return 1; }
    let a = step(m, root, va >> 39);
    if a == 256 { return 2; }
    let b = step(m, a, (va >> 30) & 511);
    if b == 256 { return 2; }
    let c = step(m, b, (va >> 21) & 511);
    if c == 256 { return 2; }
    let i = c * 512 + ((va >> 12) & 511);
    let e = m.mem[i];
    if e & 1 == 0 { return 2; }
    m.mem[i] = 0;
    // bits 52 to 63 of an entry don't belong to the address
    free(&mut m.map, ((e >> 12) & 1099511627775) as usize - 4096);
    0
}
/// the frame that entry `i` of table `t` names, a table or a page; 256 if there is none
pub fn child(m: &Phys, t: usize, i: usize) -> usize {
    let e = m.mem[t * 512 + i];
    // bits 52 to 63 of an entry don't belong to the address
    if e & 1 == 1 { ((e >> 12) & 1099511627775) as usize - 4096 } else { 256 }
}
/// takes entry `i` out of table `t`; the frame `c` that it named is free again
pub fn unlink(m: &mut Phys, t: usize, i: usize, c: usize) {
    m.mem[t * 512 + i] = 0;
    free(&mut m.map, c);
}
/// gives back all pages in a table of level 1
pub fn empty1(m: &mut Phys, t: usize) {
    let mut i: usize = 0;
    while i < 512 {
        let c = child(m, t, i);
        if c != 256 { unlink(m, t, i, c); }
        i += 1;
    }
}
/// gives back everything below a table of level 2
pub fn empty2(m: &mut Phys, t: usize) {
    let mut i: usize = 0;
    while i < 512 {
        let c = child(m, t, i);
        if c != 256 { empty1(m, c); unlink(m, t, i, c); }
        i += 1;
    }
}
/// gives back everything below a table of level 3
pub fn empty3(m: &mut Phys, t: usize) {
    let mut i: usize = 0;
    while i < 512 {
        let c = child(m, t, i);
        if c != 256 { empty2(m, c); unlink(m, t, i, c); }
        i += 1;
    }
}
/// gives back the address space `root`: all its pages, all its tables, and the top table.  The last entry of that is the
/// kernel's, whose tables stay
pub fn discard(m: &mut Phys, root: usize) {
    let mut i: usize = 0;
    while i < 511 {
        let c = child(m, root, i);
        if c != 256 { empty3(m, c); unlink(m, root, i, c); }
        i += 1;
    }
    free(&mut m.map, root);
}
/// where in `mem` the word at `va` of the address space `root` is; 131072 if a program there could not
/// read it (`w` false) or write it (`w` true)
pub fn find(m: &Phys, root: usize, va: usize, w: bool) -> usize {
    if va >= 1 << 47 { return 131072; }
    let a = step(m, root, va >> 39);
    if a == 256 { return 131072; }
    let b = step(m, a, (va >> 30) & 511);
    if b == 256 { return 131072; }
    let c = step(m, b, (va >> 21) & 511);
    if c == 256 { return 131072; }
    let e = m.mem[c * 512 + ((va >> 12) & 511)];
    if e & 1 == 0 { return 131072; }
    if w { if e & 2 == 0 { return 131072; } }
    (((e >> 12) & 1099511627775) as usize - 4096) * 512 + ((va >> 3) & 511)
}
/// a new process with an empty address space (`launch` gives it a program): its number; 16: too many processes, 17: no frame left
pub fn spawn(s: &mut Sys) -> usize {
    let mut i: usize = 0;
    while i < 16 {
        if s.root[i] == 0 {
            let r = new_space(&mut s.phys);
            if r == 256 { return 17; }
            s.root[i] = r + 1;
            return i;
        }
        i += 1;
    }
    16
}
/// a new page at `va` for process `me`; the answers of `map`, and 4: no such process
pub fn mmap(s: &mut Sys, me: usize, va: usize, w: bool) -> usize {
    if me >= 16 { return 4; }
    let r = s.root[me];
    if r == 0 { return 4; }
    map(&mut s.phys, r - 1, va, w) as usize
}
/// process `me` accepts a message of at most `n` words at `va`, until one arrives.
/// 0: done, 1: no such address, 4: no such process, 5: too long
pub fn recv(s: &mut Sys, me: usize, va: usize, n: usize) -> usize {
    if me >= 16 { return 4; }
    if s.root[me] == 0 { return 4; }
    if va >= 1 << 47 { return 1; }
    if va & 7 != 0 { return 1; }
    if n > 512 { return 5; }
    s.buf[me] = va;
    s.len[me] = n;
    0
}
/// copies `n` words at `src` in the address space `a` to `dst` in `b`, one after the other.
/// 0: done, 6: `src` can't be read, 7: `dst` can't be written; then the words before are copied
pub fn copy(m: &mut Phys, a: usize, b: usize, src: usize, dst: usize, n: usize) -> usize {
    let mut i: usize = 0;
    while i < n {
        let x = find(m, a, src + 8 * i, false);
        if x == 131072 { return 6; }
        let y = find(m, b, dst + 8 * i, true);
        if y == 131072 { return 7; }
        m.mem[y] = m.mem[x];
        i += 1;
    }
    0
}
/// process `me` sends the `n` words at `src` to process `to`, if that accepts so many; this closes its window.
/// The answers of `copy`, and 1: no such address, 4: no such process, 5: `to` doesn't accept that
pub fn send(s: &mut Sys, me: usize, to: usize, src: usize, n: usize) -> usize {
    if me >= 16 { return 4; }
    if to >= 16 { return 4; }
    let a = s.root[me];
    if a == 0 { return 4; }
    let b = s.root[to];
    if b == 0 { return 4; }
    if src >= 1 << 47 { return 1; }
    if src & 7 != 0 { return 1; }
    if n == 0 { return 5; }
    if n > s.len[to] { return 5; }
    let dst = s.buf[to];
    s.len[to] = 0;
    copy(&mut s.phys, a - 1, b - 1, src, dst, n)
}
/// frame `f` becomes a copy of frame `g`
pub fn copy_frame(m: &mut Phys, f: usize, g: usize) {
    let mut i: usize = 0;
    while i < 512 {
        m.mem[f * 512 + i] = m.mem[g * 512 + i];
        i += 1;
    }
}
/// a new executable page at `va` for process `q`, a copy of frame `f`; the answers of `mmap`
pub fn paste(s: &mut Sys, q: usize, va: usize, f: usize) -> usize {
    let r = mmap(s, q, va, false);
    if r != 0 { return r; }
    let y = find(&s.phys, s.root[q] - 1, va, false);
    copy_frame(&mut s.phys, y / 512, f);
    0
}
/// process `me` is over: all its pages and tables are free again, and so is its number
pub fn quit(s: &mut Sys, me: usize) {
    if me >= 16 { return; }
    let a = s.root[me];
    if a == 0 { return; }
    discard(&mut s.phys, a - 1);
    s.root[me] = 0;
    s.len[me] = 0;
}
/// a new process, whose program is a copy of the page at `y` of process `me`; in the new process it is the page at `pc`.
/// The number of the process, or 16: too many processes, 17: no frame left, 18: no such page or address
pub fn launch(s: &mut Sys, me: usize, pc: usize, y: usize) -> usize {
    if me >= 16 { return 18; }
    let a = s.root[me];
    if a == 0 { return 18; }
    let x = find(&s.phys, a - 1, y, false);
    if x == 131072 { return 18; }
    if pc >= 1 << 47 { return 18; }
    let q = spawn(s);
    if q >= 16 { return q; }
    if paste(s, q, pc, x / 512) != 0 { quit(s, q); return 17; }
    q
}
/// a new executable page at `va` for process `me`, a copy of its page at `y`: so it can run what it has written or received.
/// The answers of `mmap`, and 6: `y` can't be read
pub fn publish(s: &mut Sys, me: usize, va: usize, y: usize) -> usize {
    if me >= 16 { return 4; }
    let a = s.root[me];
    if a == 0 { return 4; }
    let x = find(&s.phys, a - 1, y, false);
    if x == 131072 { return 6; }
    paste(s, me, va, x / 512)
}
/// the page at `va` of process `me` is gone, and its frame is free again.  Only pages that the process can write: programs stay.
/// 0: done, 4: no such process, 6: no such page
pub fn release(s: &mut Sys, me: usize, va: usize) -> usize {
    if me >= 16 { return 4; }
    let a = s.root[me];
    if a == 0 { return 4; }
    if find(&s.phys, a - 1, va, true) == 131072 { return 6; }
    unmap(&mut s.phys, a - 1, va) as usize
}
/// the entry point: process `me` asks for service `nr`, with whatever it has in three registers
pub fn syscall(s: &mut Sys, me: usize, nr: usize, x: usize, y: usize, z: usize) -> usize {
    if nr == 0 { return launch(s, me, x, y); }
    if nr == 1 { return mmap(s, me, x, y != 0); }
    if nr == 2 { return recv(s, me, x, y); }
    if nr == 3 { return send(s, me, x, y, z); }
    if nr == 4 { return publish(s, me, x, y); }
    if nr == 5 { return release(s, me, x); }
    99
}

/// `cur`: the process that is running, 16 if none is; `ready`: a word for each process, 0 if there is none.  Bit 0 is set then; bit c + 1 is set
/// if process `c` is there and this one has started it, and bit c + 17 if that one is over and this one hasn't been told (`ended`).
/// Bit 34 is set if the process sleeps (`nap`), and bit 33 if something has happened that it might have slept for (`wake`)
/// `frame`: the registers of the processor, stored by the code that enters the kernel and loaded by the code that leaves it:
/// rax, rbx, rcx, rdx, rsi, rdi, rbp, rsp, r8 to r15, rip, rflags
/// `regs`: the same 18 registers for each process that is not running
/// `held`: how many frames each process has, its pages and its tables; 0 if there is no such process
/// `name`: a word for each number of a process, which stays when the process is over.  From bit 16 on: how many processes with this number there have been.
/// Bits 0 to 15: who has hailed this process, which is to call it by its name (`hail`)
#[repr(C)]
pub struct Kernel { sys: Sys, cur: usize, ready: [usize; 16], frame: [usize; 18], regs: [usize; 288], held: [usize; 16], name: [usize; 16], image: [u64; 8192] }

/// the registers of the processor become those of process `q`
pub fn save(k: &mut Kernel, q: usize) {
    let mut i: usize = 0;
    while i < 18 {
        k.regs[q * 18 + i] = k.frame[i];
        i += 1;
    }
}
/// ... and the other way round
pub fn load(k: &mut Kernel, q: usize) {
    let mut i: usize = 0;
    while i < 18 {
        k.frame[i] = k.regs[q * 18 + i];
        i += 1;
    }
}
/// process `q` can run, from address `pc` on, with zeros in the other registers and interrupts enabled;
/// but not if `pc` is in the upper half of the addresses (see `trap`)
pub fn start(k: &mut Kernel, q: usize, pc: usize) {
    let mut i: usize = 0;
    while i < 18 {
        k.regs[q * 18 + i] = 0;
        i += 1;
    }
    k.regs[q * 18 + 16] = pc;
    k.regs[q * 18 + 17] = 514;
    if pc < 1 << 47 {
        k.ready[q] = 1;
        // a name that no process has had before; but the last one, 2^48 - 1, is given again and again
        let g = k.name[q] / 65536;
        k.name[q] = if g < 281474976710655 { g * 65536 + 65536 } else { g * 65536 };
    }
}
/// whose turn it is after `q`: the next process that can run; 16 if there is none
pub fn pick(k: &Kernel, q: usize) -> usize {
    let mut i: usize = 1;
    while i <= 16 {
        let n = (q + i) % 16;
        // bit 0 and not bit 34: there is such a process, and it doesn't sleep
        if k.ready[n] & 17179869185 == 1 { return n; }
        i += 1;
    }
    16
}
/// lets process `q` run: its registers go to `frame`, and the answer is what belongs in CR3 (the number of the frame of the
/// top table); 0 if `q` is 16, and then the processor halts
pub fn resume(k: &mut Kernel, q: usize) -> usize {
    k.cur = q;
    if q == 16 { return 0; }
    load(k, q);
    k.sys.root[q] + 4095
}
/// how many frames are in use
pub fn in_use(map: &[u64; 4]) -> usize {
    let mut n: usize = 0;
    let mut i: usize = 0;
    while i < 256 {
        if (map[i / 64] >> (i % 64)) & 1 == 1 { n += 1; }
        i += 1;
    }
    n
}
/// how many frames `map` takes for the page at `va`: one for the page and one for each table that isn't there yet; 0 if there is
/// no such address, or if it is mapped already
pub fn need(m: &Phys, root: usize, va: usize) -> usize {
    if va >= 1 << 47 { return 0; }
    let a = step(m, root, va >> 39);
    if a == 256 { return 4; }
    let b = step(m, a, (va >> 30) & 511);
    if b == 256 { return 3; }
    let c = step(m, b, (va >> 21) & 511);
    if c == 256 { return 2; }
    if m.mem[c * 512 + ((va >> 12) & 511)] & 1 == 0 { 1 } else { 0 }
}
/// whether process `me` may take `more` frames: only if after that every other process, also one that doesn't exist yet,
/// could still have 12
pub fn may_grow(k: &Kernel, me: usize, more: usize) -> bool {
    let mut n = k.held[me] + more;
    let mut i: usize = 0;
    while i < 16 {
        if i != me {
            let c = k.held[i];
            if c > 12 { n += c; } else { n += 12; }
        }
        i += 1;
    }
    n <= 256
}
/// `syscall`, for a process that gets no more than its share of the memory: a request for a page (1 and 4) is refused with 3 if
/// `may_grow` says so.  Afterwards `held` is right again; services 2, 3 and those above 5 don't change it.
/// Service 7 writes a character, service 8 reads one; that is done already (see `console` and `hear`), and what is left is the answer
pub fn serve(k: &mut Kernel, me: usize, nr: usize, x: usize, y: usize, z: usize) -> usize {
    if nr == 7 || nr == 8 { return 0; }
    if nr == 1 || nr == 4 {
        let d = need(&k.sys.phys, k.sys.root[me] - 1, x);
        if !may_grow(k, me, d) { return 3; }
    }
    if nr == 2 || nr == 3 || nr > 5 { return syscall(&mut k.sys, me, nr, x, y, z); }
    let a = in_use(&k.sys.phys.map);
    let r = syscall(&mut k.sys, me, nr, x, y, z);
    let b = in_use(&k.sys.phys.map);
    if nr == 0 {
        if r < 16 { k.held[r] = b - a; }
    } else {
        k.held[me] = k.held[me] + b - a;
    }
    r
}
/// the program was interrupted, and its registers are in `frame`.  `why`: 0 for a system call, 1 for the timer, 3 for the
/// serial port, anything else for something that the program did wrong; then the process is over.  So it is if it asks for that, with 6 in rax, and if
/// it would go on in the upper half of the addresses, because the processor faults in the kernel if that returns to an address
/// that isn't canonical.  A process that ends is noted for the one that has started it, which can ask with service 9 (`ended`).
/// With service 10 a program sleeps (`nap`), until its window has been closed by a message, or some process is over, or the port has interrupted,
/// because a character is there.
/// With service 11 it asks who has used its window since it opened it with service 2 (`sender`); `sign` keeps that up to date.
/// With services 12 and 13 it knocks at another process, which is never refused, and asks who has knocked (`knock`).
/// With service 14 it says that from now on only one process may use its window; messages of others are refused then, as if the window were closed (`aside`).
/// With services 15 and 16 it asks who a process is, and hails one by its name (`hail`).
/// The answer is that of `resume`
pub fn trap(k: &mut Kernel, why: usize) -> usize {
    let me = k.cur;
    if me >= 16 { return 0; }
    save(k, me);
    if (why > 1 && why != 3) || k.frame[16] >= 1 << 47 || (why == 0 && k.frame[0] == 6) {
        k.ready[me] = 0;
        k.held[me] = 0;
        leave(k, me);
        wake(k, 0, 16);
        quit(&mut k.sys, me);
    } else if why == 0 && k.frame[0] == 9 {
        let r = ended(k, me);
        k.regs[me * 18] = r;
    } else if why == 0 && k.frame[0] == 10 {
        let r = nap(k, me);
        k.regs[me * 18] = r;
    } else if why == 0 && k.frame[0] == 11 {
        let r = sender(k, me);
        k.regs[me * 18] = r;
    } else if why == 0 && aside(k, me, k.frame[0]) {
        // 12 to 16, or a message to a process that takes messages from somebody else only
        let r = knock(k, me, k.frame[0], k.frame[5]);
        k.regs[me * 18] = r;
    } else if why == 0 {
        let nr = k.frame[0];
        let x = k.frame[5];
        let r = serve(k, me, nr, x, k.frame[4], k.frame[3]);
        k.regs[me * 18] = r;
        if nr == 0 { if r < 16 { start(k, r, x); adopt(k, me, r); } }
        // the window of `me` is open now, and nobody has used it
        if nr == 2 { if r == 0 { sign(k, me, 16); } }
        // the window of `x` is closed now, by `me`
        if nr == 3 { if r == 0 || r > 5 { wake(k, x, x + 1); sign(k, x, me); } }
    } else if why == 3 {
        wake(k, 0, 16);
    }
    let q = pick(k, me);
    resume(k, q)
}
/// frame `f` becomes a copy of page `j` of the image
pub fn fill(m: &mut Phys, f: usize, img: &[u64; 8192], j: usize) {
    let mut i: usize = 0;
    while i < 512 {
        m.mem[f * 512 + i] = img[j * 512 + i];
        i += 1;
    }
}
/// a new executable page at `va` for process `q`, a copy of page `j` of the image; the answers of `mmap`
pub fn unpack(k: &mut Kernel, q: usize, va: usize, j: usize) -> usize {
    let r = mmap(&mut k.sys, q, va, false);
    if r != 0 { return r; }
    let y = find(&k.sys.phys, k.sys.root[q] - 1, va, false);
    fill(&mut k.sys.phys, y / 512, &k.image, j);
    0
}
/// the first process, in a kernel full of zeros except for `image`: its program is the 16 pages of the image, from `pc` on
pub fn boot(k: &mut Kernel, pc: usize) -> usize {
    if pc >= 1 << 47 { return resume(k, 16); }
    let r = spawn(&mut k.sys);
    if r >= 16 { return resume(k, 16); }
    let mut j: usize = 0;
    while j < 16 {
        if unpack(k, r, pc + 4096 * j, j) != 0 { return resume(k, 16); }
        j += 1;
    }
    k.held[r] = in_use(&k.sys.phys.map);
    start(k, r, pc);
    resume(k, r)
}
/// what the interrupted program asks of the outside world: with 7 in rax to write the low byte of rdi, which is the answer here; with 8 in rax to
/// read a character: 257; with 10 to sleep, if nobody else is awake and there is no note (`nap` will answer 1 then): 258; else 256.
/// The kernel's main loop calls this before `trap`.  Then it writes the character, or gets one and calls `hear`, or waits until one has come in
pub fn console(k: &Kernel, why: usize) -> usize {
    if why != 0 || k.frame[16] >= 1 << 47 { return 256; }
    if k.frame[0] == 7 { return k.frame[5] & 255; }
    if k.frame[0] == 8 { return 257; }
    let me = k.cur;
    if k.frame[0] == 10 && me < 16 && k.ready[me] & 8589934592 == 0 && pick(k, me) == me { return 258; }
    256
}
/// the interrupted program finds `x` in rdi, when it goes on: what it has read
pub fn hear(k: &mut Kernel, x: usize) {
    k.frame[5] = x;
}
/// process `c` is over: `ended` will tell that to the process that has started it, if that one is still there; and nobody learns any longer that `c` has hailed him (`hail`)
pub fn leave(k: &mut Kernel, c: usize) {
    let mut q: usize = 0;
    while q < 16 {
        let w = k.ready[q];
        if (w >> (c + 1)) & 1 == 1 { k.ready[q] = (w & !(1 << (c + 1))) | (1 << (c + 17)); }
        k.name[q] &= !(1 << c);
        q += 1;
    }
}
/// process `me` has started process `c`
pub fn adopt(k: &mut Kernel, me: usize, c: usize) {
    k.ready[me] = (k.ready[me] | (1 << (c + 1))) & !(1 << (c + 17));
}
/// service 9: the lowest number of a process that `me` has started, that is over, and that `me` hasn't been told about; 16 if there
/// is none.  Each end is told once
pub fn ended(k: &mut Kernel, me: usize) -> usize {
    let w = k.ready[me];
    let mut c: usize = 0;
    while c < 16 {
        if (w >> (c + 17)) & 1 == 1 {
            k.ready[me] = w & !(1 << (c + 17));
            return c;
        }
        c += 1;
    }
    16
}
/// something has happened that the processes from `a` to `b` - 1 may be waiting for.  Those that sleep can run again; the others find a note, so
/// that their next `nap` ends at once
pub fn wake(k: &mut Kernel, a: usize, b: usize) {
    let mut q = a;
    while q < b {
        let w = k.ready[q];
        if w & 17179869184 != 0 {
            k.ready[q] = w & !17179869184;
        } else if w != 0 {
            k.ready[q] = w | 8589934592;
        }
        q += 1;
    }
}
/// service 10: process `me` sleeps until `wake`, unless there is a note already, which is taken away then: 0; but not if nobody else
/// could run, because then nobody would wake it: 1
pub fn nap(k: &mut Kernel, me: usize) -> usize {
    let w = k.ready[me];
    if w & 8589934592 != 0 {
        k.ready[me] = w & !8589934592;
        return 0;
    }
    if pick(k, me) == me { return 1; }
    k.ready[me] = w | 17179869184;
    0
}
/// process `c` has used the window of process `q`, and has closed it by that; or `q` has opened it, and then `c` is 16
pub fn sign(k: &mut Kernel, q: usize, c: usize) {
    k.ready[q] = (k.ready[q] & 18446743008557662207) | ((c ^ 16) << 35);
}
/// service 11: the number of the process that has used the window of `me` since `me` has opened it; 16 if nobody has
pub fn sender(k: &Kernel, me: usize) -> usize {
    ((k.ready[me] >> 35) & 31) ^ 16
}
/// service 12: process `me` knocks at process `x`: that is noted for `x`, which wakes up, if it is there, and then the answer is 0; else 4.
/// Service 13: who has knocked at `me` since it asked the last time: bit `c` stands for process `c`.
/// Service 14: from now on only process `x` can use the window of `me`, or everybody, if `x` is 16 or more: 0; 4 if there is no such process, and then nothing changes.
/// Service 3, if `aside` says so: the message is refused, with the answer for a closed window: 5.  Services 15 and 16: `hail`
pub fn knock(k: &mut Kernel, me: usize, nr: usize, x: usize) -> usize {
    if nr == 3 { return 5; }
    if nr > 14 { return hail(k, me, nr, x); }
    if nr == 13 {
        let w = k.ready[me];
        k.ready[me] = w & 18374687579183251455;
        return (w >> 40) & 65535;
    }
    if nr == 14 {
        let mut c: usize = 16;
        if x < 16 {
            if k.ready[x] == 0 { return 4; }
            c = x;
        }
        k.ready[me] = (k.ready[me] & 72057594037927935) | ((c ^ 16) << 56);
        return 0;
    }
    if x >= 16 { return 4; }
    let w = k.ready[x];
    if w == 0 { return 4; }
    k.ready[x] = w | (1 << (me + 40));
    wake(k, x, x + 1);
    0
}
/// whether `knock` is there for service `nr`: 12 to 16, and 3, a message, if the process with the number in rdi takes messages from one process only and that isn't `me`
pub fn aside(k: &Kernel, me: usize, nr: usize) -> bool {
    if nr >= 12 && nr <= 16 { return true; }
    if nr != 3 { return false; }
    let x = k.frame[5];
    if x >= 16 { return false; }
    let c = (k.ready[x] >> 56) ^ 16;
    c != 16 && c != me
}
/// The name of a process is 16 times how many processes with its number there have been, plus the number.  No two processes ever have the same one.
/// Service 15: who is the process with the number `x`?  0 if nobody is there; else twice its name, plus 1 if it has hailed `me` since `me`
/// asked this about it the last time.
/// Service 16: process `me` hails the one with the name `x`, which wakes up: 0; 4 if there is no process with this name, and then nothing changes
pub fn hail(k: &mut Kernel, me: usize, nr: usize, x: usize) -> usize {
    if nr == 15 {
        if x >= 16 { return 0; }
        if k.ready[x] == 0 { return 0; }
        let n = k.name[x] / 65536;
        let w = k.name[me];
        k.name[me] = w & !(1 << x);
        return n * 32 + x * 2 + ((w >> x) & 1);
    }
    let c = x % 16;
    if k.ready[c] == 0 { return 4; }
    let w = k.name[c];
    if w / 65536 != x / 16 { return 4; }
    k.name[c] = w | (1 << me);
    wake(k, c, c + 1);
    0
}

fn main() {
    use std::io::BufRead;
    std::panic::set_hook(Box::new(|_| {}));
    // The machine has 18 registers and CR3 (0: halted).  Each line is a sequence of: `b i v`, `p k v`, `t k v`, `k i v` set a
    // word of the bitmap, the frames, the tables of processes (48 words), the kernel's new part (cur, ready, frame, regs, held, name: 355
    // words), `i k v` a word of the image; `C v` sets CR3; `B pc` calls `boot`; and by the running program: `R i v` sets a register, `L i va` loads it from
    // memory, `X i va` fetches an instruction into it, `W va v` writes; `T why` is an interrupt.  `A v`: from now on `v` is what
    // a program gets that reads a character.  Output: what happens (at an interrupt what `console` answers, and then `trap`), and the memory afterwards
    for l in std::io::stdin().lock().lines() {
        let l = l.unwrap();
        let v: Vec<&str> = l.split_whitespace().collect();
        let mut k: Box<Kernel> = unsafe { Box::from_raw(std::alloc::alloc_zeroed(std::alloc::Layout::new::<Kernel>()) as *mut Kernel) };
        let mut out = String::new();
        let mut i = 0;
        let mut reg = [0usize; 18];
        let mut cr3 = 0usize;
        let mut answer = 256usize;
        let n = |k: usize| -> usize { v[k].parse().unwrap() };
        while i < v.len() {
            let k = &mut *k;
            let (reg, cr3, answer) = (&mut reg, &mut cr3, &mut answer);
            let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                if "RLXWT".contains(v[i]) && *cr3 == 0 { return "halted ".to_string(); }
                match v[i] {
                    "b" => k.sys.phys.map[n(i + 1)] = n(i + 2) as u64,
                    "p" => k.sys.phys.mem[n(i + 1)] = n(i + 2) as u64,
                    "t" => { let s = &mut k.sys; let j = n(i + 1); (if j < 16 { &mut s.root } else if j < 32 { &mut s.buf } else { &mut s.len })[j % 16] = n(i + 2) }
                    "k" => { let j = n(i + 1); let x = n(i + 2);
                             if j == 0 { k.cur = x } else if j < 17 { k.ready[j - 1] = x } else if j < 35 { k.frame[j - 17] = x } else if j < 323 { k.regs[j - 35] = x } else if j < 339 { k.held[j - 323] = x } else { k.name[j - 339] = x } }
                    "i" => k.image[n(i + 1)] = n(i + 2) as u64,
                    "C" => *cr3 = n(i + 1),
                    "A" => *answer = n(i + 1),
                    "B" => { *cr3 = boot(k, n(i + 1)); *reg = k.frame; return format!("{} {:?} ", cr3, reg); }
                    "R" => reg[n(i + 1)] = n(i + 2),
                    "L" => { let j = find(&k.sys.phys, *cr3 - 4096, n(i + 2), false);
                             if j == 131072 { return "fault ".to_string(); } reg[n(i + 1)] = k.sys.phys.mem[j] as usize; }
                    // an instruction is fetched only from a page that can be read and not written
                    "X" => { let m = &k.sys.phys; let j = find(m, *cr3 - 4096, n(i + 2), false);
                             if j == 131072 || find(m, *cr3 - 4096, n(i + 2), true) != 131072 { return "fault ".to_string(); } reg[n(i + 1)] = m.mem[j] as usize; }
                    "W" => { let j = find(&k.sys.phys, *cr3 - 4096, n(i + 1), true);
                             if j == 131072 { return "fault ".to_string(); } k.sys.phys.mem[j] = n(i + 2) as u64; }
                    "T" => { k.frame = *reg; let c = console(k, n(i + 1)); if c == 257 { hear(k, *answer); } *cr3 = trap(k, n(i + 1)); *reg = k.frame; return format!("{} {} {:?} ", c, cr3, reg); }
                    _ => unreachable!(),
                }
                String::new()
            }));
            match r { Ok(r) => out += &r, Err(_) => { out += "panic"; break } }
            i += match v[i] { "B" | "T" | "C" | "A" => 2, _ => 3 };
        }
        // after a panic the program is over, so the memory doesn't matter
        if !out.ends_with("panic") {
            let s = &k.sys;
            out += &format!("| {:?} {:?} {:?} {:?} | {} {:?} {:?} {:?} {:?} {:?} |", s.phys.map, s.root, s.buf, s.len, k.cur, k.ready, k.frame, k.regs, k.held, k.name);
            for (j, w) in s.phys.mem.iter().enumerate() { if *w != 0 { out += &format!(" {}:{}", j, w) } }
        }
        println!("{}", out);
    }
}
