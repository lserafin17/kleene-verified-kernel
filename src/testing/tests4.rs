// SPDX-License-Identifier: Apache-2.0
/// Page-frame allocator: one bit per frame, 1 = used. Returns a free frame and marks it, or 256.
pub fn alloc(map: &mut [u64; 4]) -> usize {
    let mut i = 0;
    while i < 256 {
        if map[i / 64] >> (i % 64) & 1 == 0 { map[i / 64] |= 1 << (i % 64); return i; }
        i += 1;
    }
    256
}
/// Marks frame i as free. Panics if there is no such frame.
pub fn free(map: &mut [u64; 4], i: usize) { map[i / 64] &= !(1 << (i % 64)); }
pub fn is_used(map: &[u64; 4], i: usize) -> bool { map[i / 64] >> (i % 64) & 1 == 1 }
/// A first client: three frames, one given back, one more.
pub fn kmain(map: &mut [u64; 4]) -> i32 {
    let a = alloc(map); let b = alloc(map); let c = alloc(map);
    free(map, b);
    let d = alloc(map);
    (a * 64 + b * 16 + c * 4 + d) as i32
}
macro_rules! ops { ($($n:ident $t:ty),*) => { $(pub fn $n(k: u32, a: $t, b: $t) -> $t {
    match k { 0 => a & b, 1 => a | b, 2 => a ^ b, 3 => !a, 4 => a << b, _ => a >> b } })* } }
ops!(b_u8 u8, b_u16 u16, b_u32 u32, b_u64 u64, b_i8 i8, b_i16 i16, b_i32 i32, b_i64 i64);
/// Shift amounts of another type than the shifted number.
pub fn sh1(a: i64, b: u8) -> i64 { (a << b) ^ (a >> b) }
pub fn sh2(a: u8, b: i64) -> u8 { (a << b) | (a >> b) }
pub fn sh3(a: i16, b: i32) -> i16 { (a >> b) ^ (a << 3) }
pub fn rotl(x: u32, n: u32) -> u32 { (x << n) | (x >> (32 - n)) }
pub fn ones(x: u64) -> u32 { let mut y = x; let mut n = 0; while y != 0 { y &= y - 1; n += 1; } n }
pub fn sum(a: &[u8; 4]) -> u32 { let mut s = 0; let mut i = 0; while i < 4 { s += a[i] as u32; i += 1; } s }
pub fn rev(a: &mut [i32; 4]) { let t = a[0]; a[0] = a[3]; a[3] = t; let t = a[1]; a[1] = a[2]; a[2] = t; }
pub fn fill(a: &mut [i16; 4], v: i16) { let mut i = 0; while i < 4 { a[i] = v ^ (i as i16); i += 1; } }
pub fn swap(p: &mut u64, v: u64) -> u64 { let t = *p; *p = v; t }
pub fn put(a: &mut [u64; 4], i: usize, v: u64) -> u64 { swap(&mut a[i], v) }
pub fn mv(a: &mut [u64; 4], i: usize, j: usize) { a[i] = a[j]; a[j] = 0; }
fn main() {
    std::panic::set_hook(Box::new(|_| {}));
    let mut l = String::new();
    while std::io::stdin().read_line(&mut l).unwrap() > 0 {
        let v: Vec<&str> = l.split_whitespace().collect();
        let n: Vec<i128> = v[1..].iter().map(|x| x.parse().unwrap()).collect();
        // four cells, then the other arguments; the cells are read as the element type of the array
        let mut m = [n[0] as u64, n[1] as u64, n[2] as u64, n[3] as u64];
        let mut o = [n[0], n[1], n[2], n[3]];
        let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { macro_rules! b { ($f:ident $t:ty) => {
              $f(n[4] as u32, n[5] as $t, n[6] as $t) as i128 } }
          macro_rules! arr { ($t:ty) => { [n[0] as $t, n[1] as $t, n[2] as $t, n[3] as $t] } }
          macro_rules! u { ($e:expr) => { { let r = $e; o = [m[0] as i128, m[1] as i128, m[2] as i128, m[3] as i128]; r } } }
          match v[0] {
            "alloc" => u!(alloc(&mut m) as i128), "free" => u!({ free(&mut m, n[4] as usize); -1 }),
            "is_used" => is_used(&m, n[4] as usize) as i128, "kmain" => u!(kmain(&mut m) as i128),
            "b_u8" => b!(b_u8 u8), "b_u16" => b!(b_u16 u16), "b_u32" => b!(b_u32 u32), "b_u64" => b!(b_u64 u64),
            "b_i8" => b!(b_i8 i8), "b_i16" => b!(b_i16 i16), "b_i32" => b!(b_i32 i32), "b_i64" => b!(b_i64 i64),
            "sh1" => sh1(n[4] as i64, n[5] as u8) as i128, "sh2" => sh2(n[4] as u8, n[5] as i64) as i128,
            "sh3" => sh3(n[4] as i16, n[5] as i32) as i128, "rotl" => rotl(n[4] as u32, n[5] as u32) as i128,
            "ones" => ones(n[4] as u64) as i128, "sum" => sum(&arr!(u8)) as i128,
            "rev" => { let mut a = arr!(i32); rev(&mut a); o = a.map(|x| x as i128); -1 }
            "fill" => { let mut a = arr!(i16); fill(&mut a, n[4] as i16); o = a.map(|x| x as i128); -1 }
            "put" => u!(put(&mut m, n[4] as usize, n[5] as u64) as i128),
            "mv" => u!({ mv(&mut m, n[4] as usize, n[5] as usize); -1 }),
            _ => unreachable!() } }));
        match r { Ok(x) => println!("{} {} {} {} {}", x, o[0], o[1], o[2], o[3]), Err(_) => println!("panic") }
        l.clear();
    }
}
