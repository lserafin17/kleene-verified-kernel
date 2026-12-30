// SPDX-License-Identifier: Apache-2.0
#![allow(unconditional_panic)]
pub fn mix(a: u8, b: u8, c: i32, d: i32) -> i32 {
    let s = a.wrapping_mul(b).wrapping_add(7);
    let mut r = c; let mut i: u8 = 0;
    while i < 5 { if (s as i32) < r { r = r.wrapping_sub(d); } else { r = r / 3 + 1; } i += 1; }
    r
}
pub fn sgn(a: i8, b: i8) -> i8 { let q = a / b; let r = a % b; if q < r { q * r } else { q - r } }
pub fn casts(a: i64, b: u16) -> i64 {
    let x = a as i8; let y = a as u32; let z = b as i16; let w = (z as i64) + (y as i64);
    if x < 0 { (x as u64 >= y as u64) as i64 - w } else { w + x as i64 }
}
pub fn bools(a: u8, b: u8) -> u8 {
    let p = a > 100; let q = b <= a; let r = p ^ q; let s = !(p & r) | (a == b);
    if s { if r != q { 1 } else { 2 } } else { a - b }
}
pub fn gcd(a: u32, b: u32) -> u32 { let mut x = a; let mut y = b; while y != 0 { let t = x % y; x = y; y = t; } x }
pub fn fact(n: u16) -> u16 { let mut r: u16 = 1; let mut i = n; while i > 1 { r = r * i; i -= 1; } r }
pub fn sw(a: i16, b: u8) -> i16 { match a { -3 => b as i16, 0 => 7, 5 => a * 100, _ => match b { 1 | 2 => a - 1, 200 => a * a, _ => -a } } }
pub unsafe fn bump(next: *mut usize, limit: usize, size: usize) -> usize {
    let cur = *next; let new = cur + size;
    if new > limit { return 0; }
    *next = new; cur
}
fn main() {
    std::panic::set_hook(Box::new(|_| {}));
    let mut l = String::new();
    while std::io::stdin().read_line(&mut l).unwrap() > 0 {
        let v: Vec<&str> = l.split_whitespace().collect();
        let n: Vec<i128> = v[1..].iter().map(|x| x.parse().unwrap()).collect();
        let mut cell: usize = 0;
        let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| match v[0] {
            "mix" => mix(n[0] as u8, n[1] as u8, n[2] as i32, n[3] as i32) as i128,
            "sgn" => sgn(n[0] as i8, n[1] as i8) as i128,
            "casts" => casts(n[0] as i64, n[1] as u16) as i128,
            "bools" => bools(n[0] as u8, n[1] as u8) as i128,
            "gcd" => gcd(n[0] as u32, n[1] as u32) as i128,
            "fact" => fact(n[0] as u16) as i128,
            "sw" => sw(n[0] as i16, n[1] as u8) as i128,
            "bump" => { cell = n[0] as usize; unsafe { bump(&mut cell, n[1] as usize, n[2] as usize) as i128 } }
            _ => unreachable!() }));
        match r { Ok(x) => println!("{} {}", x, cell), Err(_) => println!("panic") }
        l.clear();
    }
}
