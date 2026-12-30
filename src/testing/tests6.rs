// SPDX-License-Identifier: Apache-2.0
/// Page-frame allocator: one bit per frame, 1 = used. Returns a free frame and marks it.
pub fn alloc(map: &mut [u64; 4]) -> Option<usize> {
    let mut i = 0;
    while i < 256 {
        if map[i / 64] >> (i % 64) & 1 == 0 { map[i / 64] |= 1 << (i % 64); return Some(i); }
        i += 1;
    }
    None
}
pub fn free(map: &mut [u64; 4], i: usize) { map[i / 64] &= !(1 << (i % 64)); }
#[derive(Clone, Copy)]
pub struct Pte(u64);
pub fn pte_new(frame: u64) -> Pte { Pte(frame << 12 | 1) }
pub fn pte_present(e: Pte) -> bool { e.0 & 1 == 1 }
pub fn pte_frame(e: Pte) -> u64 { e.0 >> 12 }
#[repr(C)]
pub struct Kernel { used: u32, map: [u64; 4], table: [Pte; 512] }
#[derive(Clone, Copy)]
#[repr(u8)]
pub enum Error { BadPage = 1, Mapped, NotMapped, NoFrame }
/// Gives page `v` a frame of its own.
pub fn map_page(k: &mut Kernel, v: usize) -> Result<usize, Error> {
    if v >= 512 { return Err(Error::BadPage); }
    if pte_present(k.table[v]) { return Err(Error::Mapped); }
    match alloc(&mut k.map) {
        None => Err(Error::NoFrame),
        Some(f) => { k.table[v] = pte_new(f as u64); k.used += 1; Ok(f) }
    }
}
/// Takes the frame of page `v` back.
pub fn unmap_page(k: &mut Kernel, v: usize) -> Result<usize, Error> {
    if v >= 512 { return Err(Error::BadPage); }
    let e = k.table[v];
    if !pte_present(e) { return Err(Error::NotMapped); }
    let f = pte_frame(e) as usize;
    k.table[v] = Pte(0);
    free(&mut k.map, f);
    k.used -= 1;
    Ok(f)
}
/// What a program can ask the kernel for.
pub enum Call { Map(usize), Unmap(usize), Count }
pub fn syscall(k: &mut Kernel, c: Call) -> Result<usize, Error> {
    match c { Call::Map(v) => map_page(k, v), Call::Unmap(v) => unmap_page(k, v), Call::Count => Ok(k.used as usize) }
}
/// A first client, which passes errors on.
pub fn client(k: &mut Kernel) -> Result<usize, Error> {
    syscall(k, Call::Map(3))?;
    let a = syscall(k, Call::Map(7))?;
    syscall(k, Call::Unmap(3))?;
    let b = syscall(k, Call::Map(9))?;
    let n = syscall(k, Call::Count)?;
    Ok(n * 16 + a * 4 + b)
}
pub fn kstart(k: &mut Kernel) -> i32 { match client(k) { Ok(n) => n as i32, Err(e) => -(e as i32) } }
/// The number that a system call returns to a program: an error is negative.
pub fn call_map(k: &mut Kernel, v: usize) -> i64 { match syscall(k, Call::Map(v)) { Ok(f) => f as i64, Err(e) => -(e as i64) } }
pub fn call_unmap(k: &mut Kernel, v: usize) -> i64 { match syscall(k, Call::Unmap(v)) { Ok(f) => f as i64, Err(e) => -(e as i64) } }
/// Other shapes: several fields, a pointer, tuples, structures by value, errors without a value.
pub enum Cmd { Nop, Put(u8, i64), Get { at: u32, neg: bool }, Ptr(*mut i64) }
pub fn cmd_new(k: u8, a: i64, p: *mut i64) -> Cmd {
    match k { 0 => Cmd::Nop, 1 => Cmd::Put(k, a), 2 => Cmd::Get { at: a as u32, neg: a < 0 }, _ => Cmd::Ptr(p) } }
pub fn cmd_run(c: Cmd, d: i64) -> i64 {
    match c { Cmd::Nop => d, Cmd::Put(a, b) => b + a as i64, Cmd::Get { at, neg } => if neg { -(at as i64) } else { at as i64 },
              Cmd::Ptr(p) => unsafe { *p += 1; *p } } }
pub fn cmd(k: u8, a: i64, p: &mut i64) -> i64 { let c = cmd_new(k, a, p); let d = cmd_run(cmd_new(0, a, p), 7); cmd_run(c, d) }
pub struct Pair { a: u32, b: u64 }
pub fn pair_step(p: Pair) -> Pair { let mut q = Pair { a: p.a, b: 7 }; q.b = p.b + 1; q.a ^= 5; q }
pub fn pair(a: u32, b: u64) -> u64 { let q = pair_step(pair_step(Pair { a, b })); q.b ^ (q.a as u64) }
pub fn div_rem(a: u32, b: u32) -> Option<(u32)> { if b == 0 { None } else { Some(a / b) } }
pub fn minmax(a: i16, b: i16) -> (i16, i16) { if a < b { (a, b) } else { (b, a) } }
pub fn spread(a: i16, b: i16) -> i32 { let (x, y) = minmax(a, b); y as i32 - x as i32 }
pub fn check(a: u32) -> Result<(), Error> { if a > 1000 { Err(Error::NoFrame) } else { Ok(()) } }
pub fn chain(a: u32, b: u32) -> Result<u32, Error> { check(a)?; check(b)?; match div_rem(a, b) { Some(q) => Ok(q + a), None => Err(Error::BadPage) } }
pub fn chained(a: u32, b: u32) -> i64 { match chain(a, b) { Ok(x) => x as i64, Err(Error::BadPage) => -1, Err(_) => -9 } }
pub fn rec(n: u32, d: Option<u64>) -> Option<u64> { if n == 0 { return d; } match d { Some(x) => rec(n - 1, if x > 5 { None } else { Some(x * 2) }), None => rec(n - 1, Some(n as u64)) } }
pub fn recur(n: u32, x: u64) -> i64 { match rec(n, Some(x)) { Some(y) => y as i64, None => -1 } }
fn main() {
    std::panic::set_hook(Box::new(|_| {}));
    let mut l = String::new();
    while std::io::stdin().read_line(&mut l).unwrap() > 0 {
        let v: Vec<&str> = l.split_whitespace().collect();
        let n: Vec<i128> = v[1..].iter().map(|x| x.parse().unwrap()).collect();
        let r = if ["call_map", "call_unmap", "kstart"].contains(&v[0]) {
            // used, four words of the bitmap, page, its entry
            let mut k = Kernel { used: n[0] as u32, map: [n[1] as u64, n[2] as u64, n[3] as u64, n[4] as u64], table: [Pte(0); 512] };
            let p = n[5] as usize;
            if p < 512 { k.table[p] = Pte(n[6] as u64); }
            std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                let r = match v[0] { "call_map" => call_map(&mut k, p), "call_unmap" => call_unmap(&mut k, p), _ => kstart(&mut k) as i64 };
                let mut c = 0u64; for (i, e) in k.table.iter().enumerate() { c = c.wrapping_add(e.0.wrapping_mul(i as u64 + 1)); }
                format!("{r} {} {} {} {} {} {c}", k.used, k.map[0], k.map[1], k.map[2], k.map[3]) }))
        } else {
            std::panic::catch_unwind(|| match v[0] {
                "cmd" => { let mut t = n[2] as i64; let r = cmd(n[0] as u8, n[1] as i64, &mut t); format!("{r} {t}") }
                "pair" => format!("{}", pair(n[0] as u32, n[1] as u64)), "spread" => format!("{}", spread(n[0] as i16, n[1] as i16)),
                "chained" => format!("{}", chained(n[0] as u32, n[1] as u32)), "recur" => format!("{}", recur(n[0] as u32, n[1] as u64)),
                _ => unreachable!() })
        };
        println!("{}", r.unwrap_or("panic".into()));
        l.clear();
    }
}
