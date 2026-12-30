// SPDX-License-Identifier: Apache-2.0
#![allow(unconditional_recursion)]
pub unsafe fn bump(next: *mut usize, limit: usize, size: usize) -> usize {
    let cur = *next; let new = cur + size;
    if new > limit { return 0; }
    *next = new; cur
}
pub unsafe fn pair(next: *mut usize, limit: usize, size: usize, out: *mut usize) -> usize {
    let a = bump(next, limit, size); *out = a; bump(next, limit, size)
}
pub fn fact(n: u64) -> u64 { if n == 0 { 1 } else { n * fact(n - 1) } }
pub fn even(n: u32) -> bool { if n == 0 { true } else { odd(n - 1) } }
pub fn odd(n: u32) -> bool { if n == 0 { false } else { even(n - 1) } }
pub fn gcd(a: u32, b: u32) -> u32 { let mut x = a; let mut y = b; while y != 0 { let t = x % y; x = y; y = t; } x }
/// 0 + 1 + ... + n
pub fn tri(n: u32) -> u64 { let mut s: u64 = 0; let mut i: u32 = 0; while i < n { i += 1; s += i as u64; } s }
pub unsafe fn swap(p: *mut usize, q: *mut usize) { let t = *p; *p = *q; *q = t; }
/// Puts the smaller value in `*p`.
pub unsafe fn sort2(p: *mut usize, q: *mut usize) { if *p > *q { swap(p, q); } }
/// Adds 1 to `*p`, n times.
pub unsafe fn bump_n(p: *mut u64, n: u32) { let mut i = 0; while i < n { *p += 1; i += 1; } }
/// Clamps x to lo..=hi
pub fn clamp(x: i32, lo: i32, hi: i32) -> i32 { if x < lo { lo } else if x > hi { hi } else { x } }
pub fn abs_diff(a: u32, b: u32) -> u32 { if a > b { a - b } else { b - a } }
fn main() {
    std::panic::set_hook(Box::new(|_| {}));
    let mut l = String::new();
    while std::io::stdin().read_line(&mut l).unwrap() > 0 {
        let v: Vec<&str> = l.split_whitespace().collect();
        let n: Vec<i128> = v[1..].iter().map(|x| x.parse().unwrap()).collect();
        let (mut p, mut q) = (n[0] as usize, n[1] as usize);
        let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| unsafe { match v[0] {
            "gcd" => gcd(n[2] as u32, n[3] as u32) as i128, "tri" => tri(n[2] as u32) as i128,
            "swap" => { swap(&mut p, &mut q); -1 } "sort2" => { sort2(&mut p, &mut q); -1 }
            "bump_n" => { bump_n(&mut p as *mut usize as *mut u64, n[2] as u32); -1 }
            "clamp" => clamp(n[2] as i32, n[3] as i32, n[4] as i32) as i128,
            "abs_diff" => abs_diff(n[2] as u32, n[3] as u32) as i128,
            "pair" => pair(&mut p, n[2] as usize, n[3] as usize, &mut q) as i128,
            "fact" => fact(n[2] as u64) as i128, "even" => even(n[2] as u32) as i128, "odd" => odd(n[2] as u32) as i128,
            _ => unreachable!() } }));
        match r { Ok(x) => println!("{} {} {}", x, p, q), Err(_) => println!("panic") }
        l.clear();
    }
}
