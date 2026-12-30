// SPDX-License-Identifier: Apache-2.0
/// A table of processes: an array of structures that contain arrays.
#[repr(C)]
#[derive(Clone, Copy)]
pub struct Proc { state: u8, parent: u16, root: usize, regs: [u64; 4] }
#[repr(C)]
pub struct Table { procs: [Proc; 8], cur: usize, live: u32 }
/// The first free place, or 8.
pub fn find(t: &Table) -> usize {
    let mut i = 0;
    while i < 8 { if t.procs[i].state == 0 { return i; } i += 1; }
    8
}
/// A new process with `arg` in its first register; 8 if the table is full.
pub fn spawn(t: &mut Table, parent: u16, root: usize, arg: u64) -> usize {
    let i = find(t);
    if i == 8 { return 8; }
    let p = &mut t.procs[i];
    p.state = 1; p.parent = parent; p.root = root; p.regs = [arg, 0, 0, 0];
    t.live += 1;
    i
}
pub fn get_reg(t: &Table, i: usize, r: usize) -> Option<u64> {
    if i >= 8 || r >= 4 || t.procs[i].state == 0 { return None; }
    Some(t.procs[i].regs[r])
}
pub fn set_reg(t: &mut Table, i: usize, r: usize, v: u64) -> bool {
    if i >= 8 || r >= 4 || t.procs[i].state == 0 { return false; }
    t.procs[i].regs[r] = v;
    true
}
pub fn stop(t: &mut Table, i: usize) -> bool {
    if i >= 8 || t.procs[i].state == 0 { return false; }
    t.procs[i].state = 0; t.live -= 1;
    true
}
/// The next process in turn becomes the current one, if there is any.
pub fn turn(t: &mut Table) -> bool {
    let mut k = 0;
    while k < 8 {
        k += 1;
        let i = (t.cur + k) % 8;
        if t.procs[i].state != 0 { t.cur = i; return true; }
    }
    false
}
/// All of the above, on an empty table.
pub fn kstart(t: &mut Table) -> i32 {
    let a = spawn(t, 0, 4096, 5);
    let b = spawn(t, a as u16, 8192, 7);
    set_reg(t, b, 3, 30);
    turn(t);
    stop(t, a);
    let c = spawn(t, 1, 12288, 9);
    turn(t); turn(t);
    let x = match get_reg(t, b, 3) { Some(v) => v as i32, None => 100 };
    let y = match get_reg(t, c, 0) { Some(v) => v as i32, None => 100 };
    let z = match get_reg(t, 2, 0) { Some(v) => v as i32, None => 1 };
    x + y + z + t.cur as i32 + t.live as i32
}
/// Any history of a table; the operations are the digits of `ops`.  The table is a local.
pub fn sum(t: &Table) -> u64 {
    let mut s = t.cur as u64 * 3 + t.live as u64; let mut i = 0;
    while i < 8 {
        let p = &t.procs[i]; let mut r = 0;
        s = s.wrapping_mul(31).wrapping_add(p.state as u64 + p.parent as u64).wrapping_mul(7) ^ p.root as u64;
        while r < 4 { s = s.wrapping_mul(5).wrapping_add(p.regs[r]); r += 1; }
        i += 1;
    }
    s
}
pub fn script(ops: u64, a: u64, b: u64) -> u64 {
    let mut t = Table { procs: [Proc { state: 0, parent: 0, root: 0, regs: [0; 4] }; 8], cur: 0, live: 0 };
    let mut ops = ops; let mut a = a; let mut n = 0u64;
    while ops > 0 {
        let o = ops % 10; ops /= 10; a = a.wrapping_mul(25).wrapping_add(b);
        let i = (a >> 5) as usize % 9; let r = (a >> 9) as usize % 5;
        n = n.wrapping_mul(3).wrapping_add(match o {
            0..=3 => spawn(&mut t, a as u16, b as usize, a) as u64,
            4 => stop(&mut t, i) as u64,
            5 => turn(&mut t) as u64,
            6 => match get_reg(&t, i, r) { Some(v) => v, None => 77 },
            7 => { if i < 8 && r < 4 { t.procs[r] = t.procs[i]; } 5 }
            _ => set_reg(&mut t, i, r, b ^ a) as u64,
        });
    }
    n ^ sum(&t)
}
/// Fills a table that belongs to somebody else, so that the harness can compare the layout.
pub fn fill(t: &mut Table, a: u64) -> u32 {
    let mut i = 0;
    while i < 8 {
        let p = &mut t.procs[i];
        p.state = (a >> i) as u8; p.parent = (a >> (2 * i)) as u16; p.root = a as usize ^ i; p.regs[i % 4] = a / (i as u64 + 1);
        i += 1;
    }
    t.cur = 3; t.live = a as u32; t.live
}
/// Arrays of arrays.
pub fn mul(a: &[[u32; 3]; 3], b: &[[u32; 3]; 3], c: &mut [[u32; 3]; 3]) {
    let mut i = 0;
    while i < 3 {
        let mut j = 0;
        while j < 3 {
            let mut k = 0; c[i][j] = 0;
            while k < 3 { c[i][j] = c[i][j].wrapping_add(a[i][k].wrapping_mul(b[k][j])); k += 1; }
            j += 1;
        }
        i += 1;
    }
}
pub fn matrix(n: u32, x: u32, y: u32) -> u64 {
    let mut p = [[1, 0, 0], [0, 1, 0], [0, 0, 1]]; let m = [[x, 1, 0], [y, 0, 1], [1, x ^ y, 2]]; let mut q = [[0u32; 3]; 3];
    let mut i = 0;
    while i < n { mul(&p, &m, &mut q); p = q; let row = &mut p[(i % 3) as usize]; row[1] ^= i; i += 1; }
    (p[0][0] as u64) ^ ((p[2][1] as u64) << 13) ^ ((p[1][2] as u64) << 29)
}
/// Enums and tuples in arrays; three levels.
#[derive(Clone, Copy)]
pub enum Slot { Free, Busy(u16, bool), Wait { until: u32 } }
#[repr(C)]
#[derive(Clone, Copy)]
pub struct Cell2 { tag: u8, slot: Slot }
#[repr(C)]
pub struct Grid { rows: [[Cell2; 2]; 3], names: [(u8, u32); 3], opt: [Option<u32>; 4], last: u8 }
pub fn step(g: &mut Grid, i: usize, j: usize, x: u32) -> u32 {
    let c = &mut g.rows[i][j]; c.tag = c.tag.wrapping_add(1);
    match &mut c.slot {
        Slot::Free => { c.slot = if x % 2 == 0 { Slot::Busy(x as u16, x > 9) } else { Slot::Wait { until: x } }; }
        Slot::Busy(n, b) => { if *b { *n = n.wrapping_add(3); *b = false; } else { c.slot = Slot::Free; } }
        Slot::Wait { until } => { if *until > x { *until -= x; } else { c.slot = Slot::Busy(7, true); } }
    }
    g.opt[i] = match g.opt[j] { None => Some(x), Some(y) => if y > x { None } else { Some(y + 1) } };
    g.names[j].1 = g.names[i].1.wrapping_add(x); g.names[i].0 ^= 1; g.last = i as u8;
    match g.rows[i][j].slot { Slot::Free => 0, Slot::Busy(n, b) => n as u32 + b as u32, Slot::Wait { until } => until / 2 }
}
pub fn grid(n: u32, x: u32) -> u64 {
    let mut g = Grid { rows: [[Cell2 { tag: 0, slot: Slot::Free }; 2]; 3], names: [(1, 2), (3, 4), (5, 6)], opt: [None; 4], last: 9 };
    let mut k = 0; let mut s = 0u64; let mut x = x;
    while k < n {
        s = s.wrapping_mul(3) + step(&mut g, (x % 3) as usize, ((x >> 3) % 2) as usize, x >> 5) as u64;
        x = x.wrapping_mul(1103515245).wrapping_add(12345); k += 1;
    }
    let r = g.rows[1]; let o = g.opt[2];
    s ^ ((r[0].tag as u64) << 40) ^ ((g.names[1].1 as u64) << 8) ^ (g.names[2].0 as u64) ^ if o.is_some() { o.unwrap() as u64 } else { 1 << 50 }
}
/// Pointers to elements that are kept, and an index out of range.
#[repr(C)]
#[derive(Clone, Copy)]
pub struct Node { key: i16, next: usize }
pub fn list(a: i16, b: i16, i: usize) -> i64 {
    let mut l = [Node { key: a, next: 2 }, Node { key: b, next: 4 }, Node { key: 7, next: 1 }, Node { key: -1, next: 0 }];
    let p = &mut l[i]; p.key = p.key.wrapping_add(1); let n = p.next;
    let mut s = 0i64; let mut j = 0; let mut k = 0;
    while k < 4 { s = s.wrapping_mul(1000) + l[j].key as i64; if l[j].next == 4 { l[j].next = 3; } j = l[j].next; k += 1; }
    let [_, m, .., z] = &l;   // elements by constant numbers
    s + l[n].key as i64 + ((m.next as i64) << 2) + z.next as i64
}
fn main() {
    std::panic::set_hook(Box::new(|_| {}));
    let mut l = String::new();
    while std::io::stdin().read_line(&mut l).unwrap() > 0 {
        let v: Vec<&str> = l.split_whitespace().collect();
        let n: Vec<i128> = v[1..].iter().map(|x| x.parse().unwrap()).collect();
        let zero = || Table { procs: [Proc { state: 0, parent: 0, root: 0, regs: [0; 4] }; 8], cur: 0, live: 0 };
        let r = std::panic::catch_unwind(|| -> i128 { match v[0] {
            "script" => script(n[0] as u64, n[1] as u64, n[2] as u64) as i128, "matrix" => matrix(n[0] as u32, n[1] as u32, n[2] as u32) as i128,
            "grid" => grid(n[0] as u32, n[1] as u32) as i128, "list" => list(n[0] as i16, n[1] as i16, n[2] as usize) as i128,
            "boot" => kstart(&mut zero()) as i128,
            "fill" => { let mut t = zero(); fill(&mut t, n[0] as u64); sum(&t) as i128 }
            _ => unreachable!() } });
        println!("{}", r.map(|x| x.to_string()).unwrap_or("panic".into()));
        l.clear();
    }
}
