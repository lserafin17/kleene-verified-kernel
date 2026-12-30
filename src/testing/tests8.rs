// SPDX-License-Identifier: Apache-2.0
/// Locals whose address is taken.
pub fn swap(a: &mut u64, b: &mut u64) { let t = *a; *a = *b; *b = t; }
pub fn sort2(a: &mut u64, b: &mut u64) { if *a > *b { swap(a, b); } }
/// The median of three numbers.
pub fn median(a: u64, b: u64, c: u64) -> u64 {
    let mut x = a; let mut y = b; let mut z = c;
    sort2(&mut x, &mut y); sort2(&mut y, &mut z); sort2(&mut x, &mut y);
    y
}
/// Local arrays: the decimal digits of `n`, last one first; what they give read backwards.
pub fn digits(n: u32, d: &mut [u8; 10]) -> usize {
    let mut n = n; let mut k = 0;
    while n > 0 { d[k] = (n % 10) as u8; n /= 10; k += 1; }
    k
}
pub fn reverse(n: u32) -> u64 {
    let mut d = [0u8; 10];
    let k = digits(n, &mut d);
    let mut r = 0u64; let mut i = 0;
    while i < k { r = r * 10 + d[i] as u64; i += 1; }
    r
}
/// A stack with methods, held in a local.
#[repr(C)]
pub struct Stack { len: usize, data: [i64; 4] }
impl Stack {
    pub fn new() -> usize { 0 }
    pub fn push(&mut self, x: i64) -> bool {
        if self.len == 4 { return false; }
        self.data[self.len] = x; self.len += 1; true
    }
    pub fn pop(&mut self) -> Option<i64> {
        if self.len == 0 { return None; }
        self.len -= 1; Some(self.data[self.len])
    }
}
/// `b - a` on a stack; the stack and what comes out of it are locals in memory.
pub fn minus(a: i64, b: i64) -> i64 {
    let mut s = Stack { len: 0, data: [0; 4] };
    s.push(a); s.push(b);
    let x = s.pop(); let y = s.pop();
    if x.is_none() || y.is_none() { return -1; }
    x.unwrap().wrapping_sub(y.unwrap())
}
/// All of the above in a program of its own.
pub fn kstart() -> i32 {
    let m = median(30, 10, 20) as u32;
    let r = reverse(m + 1) as i64;
    (m as i64 + r + minus(r, 17)) as i32
}
/// An entry function with static memory of its own; `boot`, made by mir2lean, calls it with that memory and with its frame.
pub fn kmain(s: &mut Stack) -> i32 {
    let mut x = 5; swap(&mut x, &mut 9);
    s.push(x as i64); s.push(minus(1, 4));
    (match s.pop() { Some(y) => y << 3, None => 0 } + s.len as i64) as i32
}
/// A calculator: runs the operations in the digits of `ops`, last one first.
pub fn rpn(ops: u32, a: i64, b: i64) -> i64 {
    let mut s = Stack { len: Stack::new(), data: [0; 4] };
    let mut ops = ops;
    while ops > 0 {
        let o = ops % 10; ops /= 10;
        match o {
            1 => { if !s.push(a) { return -1; } }
            2 => { if !s.push(b) { return -1; } }
            _ => {
                let y = s.pop(); let x = s.pop();
                if x.is_none() || y.is_none() { return -2; }
                let (x, y) = (x.unwrap(), y.unwrap());
                s.push(match o { 3 => x.wrapping_add(y), 4 => x.wrapping_sub(y), _ => if x < y { x } else { y } });
            }
        }
    }
    s.pop().unwrap()
}
/// Enums with fields in memory.
pub fn put(o: &mut Option<u32>, x: u32) -> Option<u32> { core::mem::replace(o, Some(x)) }
pub fn opts(a: u32, b: u32) -> u64 {
    let mut o = None;
    if a > 100 { o = Some(a); }
    let p = put(&mut o, b);
    let q = o.take();
    let r = o.is_some() as u64;
    let s = match &q { Some(v) => *v as u64, None => 7 };
    if let Some(v) = &mut o { *v += 1; }
    r + 2 * s + if p.is_some() { p.unwrap() as u64 * 1000 } else { 1 }
}
pub enum Ev { Key(u8, bool), Tick, Move { dx: i32, dy: i32 } }
#[repr(C)]
pub struct Win { x: i32, last: Ev, y: i32, seen: [u16; 3] }
pub fn handle(w: &mut Win, e: Ev) -> i32 {
    match &e {
        Ev::Key(c, true) => { w.x += *c as i32; w.seen[0] += 1; }
        Ev::Key(..) => {}
        Ev::Tick => { w.seen[1] += 1; if let Ev::Move { dx, dy } = &mut w.last { *dx += 1; *dy -= 1; w.x += *dx; } }
        Ev::Move { dx, dy } => { w.x += *dx; w.y += *dy; w.seen[2] += 1; }
    }
    w.last = e;
    match w.last { Ev::Key(c, _) => c as i32, Ev::Tick => -1, Ev::Move { dx, .. } => dx }
}
pub fn event(k: u8, a: i32) -> Ev { match k { 0 => Ev::Tick, 1 => Ev::Move { dx: a, dy: -7 }, _ => Ev::Key(k, a > 0) } }
pub fn window(k1: u8, k2: u8, k3: u8, a: i32) -> i64 {
    let mut w = Win { x: 10, last: event(k3, 5), y: 20, seen: [0; 3] };
    let r = handle(&mut w, event(k1, a)); let s = handle(&mut w, event(k2, a / 3)); let t = handle(&mut w, Ev::Tick);
    let v = w;
    (v.x as i64).wrapping_mul(1000) + ((v.y as i64) << 4) + v.seen[0] as i64 + ((v.seen[1] as i64) << 1) + ((v.seen[2] as i64) << 2) + r as i64 - s as i64 + t as i64
}
/// Pointers to pointers, arguments whose address is taken, a frame used several times.
pub fn bump(p: &mut u32) -> u32 { *p += 1; *p }
pub fn after(mut a: u32) -> u32 { let r = bump(&mut a); r + a }
pub fn nest(a: u32, b: u32) -> u32 {
    let mut x = a; let mut y = b;
    let mut p = &mut x;
    { let q = &mut p; **q += 2; if b > 5 { *q = &mut y; } **q += 3; }
    bump(p);
    let z = after(x) ^ after(y);
    let r = &z; *r + after(1)
}
pub fn dflt(o: Option<i32>) -> i32 { let r = &o; if r.is_none() { return -5; } match r { Some(x) => *x, None => 0 } }
pub fn dflts(a: i32) -> i32 { dflt(if a > 0 { Some(a) } else { None }) }
#[repr(C)]
#[derive(Clone, Copy)]
pub struct Pt { x: i32, y: i32 }
pub fn norm(p: &Pt) -> i64 { let q = *p; (q.x as i64).wrapping_mul(p.x as i64) + (q.y as i64).wrapping_mul(p.y as i64) }
pub fn mirror(p: Pt) -> Pt { let mut q = p; let r = &mut q; r.x = p.y; q.y = p.x; q }
pub fn points(a: i32, b: i32) -> i64 { let mut p = Pt { x: a, y: b }; let n = norm(&p); p = mirror(p); n - norm(&mirror(p)) + p.x as i64 }
/// A fresh array in every round of a loop, and a copy of an array.
pub fn rounds(n: u32) -> u32 {
    let mut s = 0; let mut i = 0;
    while i < n { let mut a = [i, 1, 2]; let b = a; a[(i % 3) as usize] += b[0]; let c = &a[1]; s += a[0] + *c * b[2]; i += 1; }
    s
}
/// Structures inside structures, a slot of a structure lent out, `swap`, several sizes of integers.
#[repr(C)]
#[derive(Clone, Copy)]
pub struct Head { kind: u8, on: bool, size: u16 }
#[repr(C)]
pub struct Packet { id: u32, head: Head, body: [u8; 5], next: Option<u16> }
impl Head { pub fn grow(&mut self, k: u16) -> &mut u16 { self.size += k; self.on = !self.on; &mut self.size } }
pub fn lend(id: u32, kind: u8, size: u16) -> u64 {
    let mut p = Packet { id, head: Head { kind, on: kind > 9, size }, body: [1, 2, 3, kind, 5], next: None };
    let h = p.head;
    { let r = p.head.grow(3); *r *= 2; }
    let mut other = h;
    core::mem::swap(&mut p.head, &mut other);
    let b = &mut p.body; b[(id % 5) as usize] ^= 7;
    let mut k = 0; let mut c = 0u64;
    while k < 5 { c = c * 3 + p.body[k] as u64; k += 1; }
    if p.head.on { p.next = Some(other.size); }
    let q = &p.next;
    c + p.head.size as u64 * 10 + other.size as u64 * 100 + if let Some(n) = *q { n as u64 } else { 1 } + other.on as u64 + p.id as u64
}
/// `Result` in memory, and as the result of a call that goes to memory.
#[derive(Clone, Copy, Debug)]
#[repr(u8)]
pub enum Bad { Zero = 3, Big }
pub fn half(a: u32) -> Result<u32, Bad> { if a == 0 { Err(Bad::Zero) } else if a > 1000 { Err(Bad::Big) } else { Ok(a / 2) } }
pub fn results(a: u32, b: u32) -> i64 {
    let mut r = half(a); let s = half(b);
    if r.is_err() && s.is_ok() { r = s; }
    if let Ok(x) = &mut r { *x += 1; }
    match &r { Ok(x) => (*x as i64).wrapping_mul(10) + half(b).expect("half") as i64, Err(e) => { let f = *e; -(f as i64) - half(b).is_ok() as i64 } }
}
fn main() {
    std::panic::set_hook(Box::new(|_| {}));
    let mut l = String::new();
    while std::io::stdin().read_line(&mut l).unwrap() > 0 {
        let v: Vec<&str> = l.split_whitespace().collect();
        let n: Vec<i128> = v[1..].iter().map(|x| x.parse().unwrap()).collect();
        let r = std::panic::catch_unwind(|| -> i128 { match v[0] {
            "median" => median(n[0] as u64, n[1] as u64, n[2] as u64) as i128, "reverse" => reverse(n[0] as u32) as i128,
            "rpn" => rpn(n[0] as u32, n[1] as i64, n[2] as i64) as i128, "minus" => minus(n[0] as i64, n[1] as i64) as i128, "kstart" => kstart() as i128, "boot" => kmain(&mut Stack { len: 0, data: [0; 4] }) as i128, "opts" => opts(n[0] as u32, n[1] as u32) as i128,
            "window" => window(n[0] as u8, n[1] as u8, n[2] as u8, n[3] as i32) as i128, "after" => after(n[0] as u32) as i128,
            "nest" => nest(n[0] as u32, n[1] as u32) as i128, "dflts" => dflts(n[0] as i32) as i128,
            "points" => points(n[0] as i32, n[1] as i32) as i128, "rounds" => rounds(n[0] as u32) as i128,
            "lend" => lend(n[0] as u32, n[1] as u8, n[2] as u16) as i128, "results" => results(n[0] as u32, n[1] as u32) as i128,
            _ => unreachable!() } });
        println!("{}", r.map(|x| x.to_string()).unwrap_or("panic".into()));
        l.clear();
    }
}
