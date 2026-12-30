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
pub fn fib(n: u32) -> u32 { if n < 2 { n } else { fib(n - 1) + fib(n - 2) } }
pub fn ack(m: u16, n: u16) -> u16 { if m == 0 { n + 1 } else if n == 0 { ack(m - 1, 1) } else { ack(m - 1, ack(m, n - 1)) } }
pub fn egcd(a: i32, b: i32) -> i32 { if b == 0 { if a < 0 { -a } else { a } } else { egcd(b, a % b) } }
pub unsafe fn put(p: *mut usize, v: usize) { *p = v }
pub unsafe fn swap(p: *mut usize, q: *mut usize) { let t = *p; put(p, *q); put(q, t) }
pub unsafe fn sort2(p: *mut usize, q: *mut usize) -> bool { if *p > *q { swap(p, q); true } else { false } }
pub unsafe fn count(p: *mut usize, n: u8) -> u8 { if n == 0 { return 0; } put(p, *p + n as usize); let r = count(p, n - 1); r + 2 }
fn main() {
    std::panic::set_hook(Box::new(|_| {}));
    let mut l = String::new();
    while std::io::stdin().read_line(&mut l).unwrap() > 0 {
        let v: Vec<&str> = l.split_whitespace().collect();
        let n: Vec<i128> = v[1..].iter().map(|x| x.parse().unwrap()).collect();
        let (mut p, mut q) = (n[0] as usize, n[1] as usize);
        let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| unsafe { match v[0] {
            "pair" => pair(&mut p, n[2] as usize, n[3] as usize, &mut q) as i128,
            "fact" => fact(n[2] as u64) as i128, "even" => even(n[2] as u32) as i128, "odd" => odd(n[2] as u32) as i128,
            "fib" => fib(n[2] as u32) as i128, "ack" => ack(n[2] as u16, n[3] as u16) as i128,
            "egcd" => egcd(n[2] as i32, n[3] as i32) as i128,
            "swap" => { swap(&mut p, &mut q); -1 } "sort2" => sort2(&mut p, &mut q) as i128,
            "count" => count(&mut p, n[2] as u8) as i128, _ => unreachable!() } }));
        match r { Ok(x) => println!("{} {} {}", x, p, q), Err(_) => println!("panic") }
        l.clear();
    }
}
