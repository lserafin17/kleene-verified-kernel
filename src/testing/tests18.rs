// SPDX-License-Identifier: Apache-2.0
// Test set 18: functions that call external ones (input and output).  `echo` and `filter` are verified in Echo.lean,
// `tty` in Tty.lean, `keeper`, `writer` and `starter`, a lock server, its clients and the program that starts them, in Locks.lean,
// `guard` and `member`, a lock server and a client that ask the kernel who has sent a message, in Guard.lean,
// `store` and `scribe`, a server that keeps words for others and a program that uses it, in Store.lean,
// `porter`, which answers everybody who knocks, in Porter.lean,
// and `desk`, which calls everybody in who knocks, one at a time, and lets nobody else speak meanwhile, in Desk.lean.
// Reads lines "function argument / answers"; the answers are what the external functions return, one after another.
// Prints the result, "panic", or "stop" if the answers run out, and then every external call with its arguments and answer.
extern "C-unwind" {
    fn dev_read() -> u32;
    fn dev_write(x: u32);
    fn con_get() -> i32;
    fn con_put(c: u8);
    fn a8(x: i8) -> i8;
    fn b8(x: u8) -> u8;
    fn a16(x: i16) -> i16;
    fn b16(x: u16) -> u16;
    fn a64(x: i64) -> i64;
    fn b64(x: u64) -> u64;
    fn flag(b: bool, n: u16);
    fn two(x: i16, y: u64, z: u8) -> u32;
    fn msg_recv() -> u32;
    fn msg_send(to: u32, w: u32) -> u32;
    fn proc_start(page: u32) -> u32;
    fn proc_exit();
    fn msg_take() -> u32;
    fn msg_from() -> u32;
    fn knock(to: u32) -> u32;
    fn knocks() -> u32;
    fn msg_only(c: u32) -> u32;
    fn msg_wait(n: u32) -> u32;
}
pub unsafe fn echo() -> i32 {
    loop {
        let x = dev_read();
        if x != 0 { dev_write(x); }
    }
}
pub fn upper(c: u8) -> u8 { if c >= 97 && c <= 122 { c - 32 } else { c } }
pub unsafe fn filter() -> i32 {
    loop {
        let c = con_get();
        if c < 0 { return 0; }
        con_put(upper(c as u8));
    }
}
// every type as argument and as answer; the answers go into 64 bits, so that wrong upper bits would show
pub unsafe fn types(a: u64) -> u64 {
    let mut s: u64 = a;
    s = (s << 5) ^ (a8(s as i8) as i64 as u64);
    s = (s << 5) ^ (b8(s as u8) as u64);
    s = (s << 5) ^ (a16(s as i16) as i64 as u64);
    s = (s << 5) ^ (b16(s as u16) as u64);
    s = (s << 5) ^ (con_get() as i64 as u64);
    s = (s << 5) ^ (dev_read() as u64);
    s = (s << 5) ^ (a64(s as i64) as u64);
    s = (s << 5) ^ b64(s);
    flag(s & 1 == 1, s as u16);
    (s << 5) ^ (two(s as i16, s, (s >> 8) as u8) as u64)
}
// recursion with an external call on the way down and one on the way up; the sum may overflow
pub unsafe fn down(n: u64) -> u32 {
    if n == 0 { return 1; }
    let x = dev_read();
    let r = down(n - 1);
    dev_write(r);
    r + x
}
// a call whose answer nobody uses, and one in a condition
pub unsafe fn wait(n: u64) -> u64 {
    let mut i = 0;
    while i < n && b8(i as u8) != 7 {
        a8(-1);
        i += 1;
    }
    i
}
// a line editor
pub unsafe fn flush(b: *mut [u8; 80], n: usize) {
    let mut i: usize = 0;
    while i < n { con_put((*b)[i]); i += 1; }
    con_put(10);
}
pub unsafe fn tty(b: *mut [u8; 80]) -> i32 {
    let mut n: usize = 0;
    loop {
        let x = con_get();
        if x < 0 { return 0; }
        let c = x as u8;
        if c == 10 { flush(b, n); n = 0; }
        else if c == 8 { if n > 0 { n -= 1; } }
        else if n < 80 { (*b)[n] = c; n += 1; }
    }
}
// a lock server and its clients, with the library of Library.lean; each is a program of its own
pub unsafe fn post(to: u32, w: u32) { while msg_send(to, w) != 0 {} }
pub unsafe fn keeper() -> i32 {
    let mut held = false;
    let mut queue: u64 = 0;
    let mut top: u64 = 1;
    let mut n: u32 = 0;
    loop {
        let m = msg_recv();
        if m >= 16 { held = false; }
        else if n < 15 { queue += m as u64 * top; top <<= 4; n += 1; }
        if !held && n > 0 {
            let c = (queue % 16) as u32;
            queue /= 16; top /= 16; n -= 1;
            held = true;
            post(c, 1);
        }
    }
}
pub unsafe fn writer() -> i32 {
    let x = msg_recv();
    let me = x % 16;
    let k = x / 16;
    let mut n: u32 = 0;
    while n < 3 {
        post(k, me);
        msg_recv();
        let mut i: u32 = 0;
        while i < 20 { con_put(97 + me as u8); i += 1; }
        con_put(10);
        post(k, 16 + me);
        n += 1;
    }
    loop { proc_exit(); }
}
pub unsafe fn starter() -> i32 {
    let mut k = proc_start(1);
    while k >= 16 { k = proc_start(1); }
    loop {
        let c = proc_start(2);
        if c < 16 { post(c, c + 16 * k); }
    }
}
// a lock server among strangers: it goes by who has sent a message, which the kernel says, and not by what the message says
pub unsafe fn guard() -> i32 {
    let mut held: u32 = 16;
    let mut queue: u64 = 0;
    let mut top: u64 = 1;
    let mut n: u32 = 0;
    let mut t: u32 = 0;
    loop {
        if held == 16 && n > 0 {
            let x = (queue % 16) as u32;
            t += 1;
            if msg_send(x, 1) == 0 { held = x; t = 64; }
            if t == 64 { queue /= 16; top /= 16; n -= 1; t = 0; }
        } else {
            let m = msg_take();
            let c = msg_from();
            if m == 0 { if c == held { held = 16; } }
            else if c < 16 && n < 15 { queue += c as u64 * top; top <<= 4; n += 1; }
        }
    }
}
pub unsafe fn member() -> i32 {
    let mut m = msg_take();
    while m < 16 { m = msg_take(); }
    let k = m % 16;
    let me = m / 16 % 16;
    let mut n: u32 = 0;
    while n < 3 {
        post(k, 1);
        let mut a = msg_take();
        let mut s = msg_from();
        while a != 1 || s != k { a = msg_take(); s = msg_from(); }
        let mut i: u32 = 0;
        while i < 20 { con_put(97 + me as u8); i += 1; }
        con_put(10);
        post(k, 0);
        n += 1;
    }
    loop { proc_exit(); }
}
// a store: 16 words of 16 bits for each process, which only this process can change, and everybody can read
pub unsafe fn store(b: *mut [u16; 256]) -> i32 {
    let mut c: u32 = 16;
    let mut a: u32 = 0;
    let mut t: u32 = 0;
    loop {
        if t > 0 {
            t -= 1;
            if msg_send(c, a) == 0 { t = 0; }
        } else {
            let m = msg_take();
            c = msg_from();
            if c < 16 {
                let mut j = m / 65536 % 256;
                let o = m / 16777216;
                if o < 2 { j = 16 * c + j % 16; }
                if o == 0 { (*b)[j as usize] = (m % 65536) as u16; }
                else { a = (*b)[j as usize] as u32; t = 64; }
            }
        }
    }
}
pub unsafe fn fetch(k: u32, w: u32) -> u32 {
    while msg_send(k, w) != 0 {}
    let mut a = msg_take();
    let mut s = msg_from();
    while s != k { a = msg_take(); s = msg_from(); }
    a
}
pub unsafe fn fill(k: u32, b: u32) {
    let mut i: u32 = 0;
    while i < 10 { if msg_send(k, 65536 * i + b + i) == 0 { i += 1; } }
}
pub unsafe fn tell(k: u32) {
    let mut i: u32 = 0;
    while i < 10 { con_put(fetch(k, 16777216 + 65536 * i) as u8); i += 1; }
}
pub unsafe fn scribe() -> i32 {
    let mut m = msg_take();
    while m < 16 { m = msg_take(); }
    let k = m % 16;
    let me = m / 16 % 16;
    let mut n: u32 = 0;
    while n < 3 {
        fill(k, 65 + 16 * n + me);
        tell(k);
        con_put(10);
        n += 1;
    }
    loop { proc_exit(); }
}
// a porter: it knocks back at everybody who has knocked, and writes a line with their letters
pub unsafe fn porter() -> i32 {
    let mut k: u32 = 0;
    let mut c: u32 = 16;
    loop {
        if c == 16 { con_put(10); k = knocks(); c = 0; }
        else {
            let mut l: u8 = 46;
            if k % 2 == 1 { knock(c); l = 97 + c as u8; }
            con_put(l);
            k /= 2;
            c += 1;
        }
    }
}
// a desk: everybody who knocks is called in, one after the other, and may say one word; nobody else can speak meanwhile
pub unsafe fn desk() -> i32 {
    let mut k: u32 = 0;
    let mut c: u32 = 16;
    loop {
        if c == 16 { con_put(10); k = knocks(); c = 0; }
        else {
            let mut l: u8 = 46;
            if k % 2 == 1 && msg_only(c) == 0 {
                knock(c);
                let w = msg_wait(64);
                if w < 256 { con_put(97 + c as u8); l = w as u8; }
            }
            con_put(l);
            k /= 2;
            c += 1;
        }
    }
}
fn main() {
    std::panic::set_hook(Box::new(|_| {}));
    for l in std::io::stdin().lines() {
        let l = l.unwrap();
        let mut p = l.split('/');
        let mut q = p.next().unwrap().split_whitespace();
        let f = q.next().unwrap().to_string();
        let a: u64 = q.next().unwrap().parse().unwrap();
        let mut t: Vec<i128> = p.next().unwrap().split_whitespace().map(|x| x.parse().unwrap()).collect();
        t.reverse();
        unsafe { *(&raw mut TAPE) = t; *(&raw mut LOG) = String::new(); }
        let r = std::panic::catch_unwind(|| unsafe {
            match f.as_str() {
                "echo" => echo() as i128, "filter" => filter() as i128, "types" => types(a) as i128,
                "tty" => { let mut b = [0u8; 80]; tty(&mut b) as i128 } "down" => down(a) as i128, "keeper" => keeper() as i128, "writer" => writer() as i128, "starter" => starter() as i128, "guard" => guard() as i128, "member" => member() as i128, "store" => { let mut b = [0u16; 256]; store(&mut b) as i128 } "scribe" => scribe() as i128, "porter" => porter() as i128, "desk" => desk() as i128, "wait" => wait(a) as i128, _ => unreachable!(),
            }
        });
        let s = match r {
            Ok(v) => v.to_string(),
            Err(e) => if e.downcast_ref::<Stop>().is_some() { "stop".into() } else { "panic".into() },
        };
        println!("{}{}", s, unsafe { &*(&raw const LOG) });
    }
}
struct Stop;
static mut TAPE: Vec<i128> = Vec::new();
static mut LOG: String = String::new();
fn ev(n: &str, a: &[i128], answer: bool) -> i128 {
    unsafe {
        let r = if answer { match (*(&raw mut TAPE)).pop() { Some(r) => r, None => std::panic::panic_any(Stop) } } else { 0 };
        let a: Vec<String> = a.iter().map(|x| x.to_string()).collect();
        (*(&raw mut LOG)).push_str(&format!(" {}({})={}", n, a.join(","), r));
        r
    }
}
mod dev {
    use super::ev;
    #[no_mangle] extern "C-unwind" fn dev_read() -> u32 { ev("dev_read", &[], true) as u32 }
    #[no_mangle] extern "C-unwind" fn dev_write(x: u32) { ev("dev_write", &[x as i128], false); }
    #[no_mangle] extern "C-unwind" fn con_get() -> i32 { ev("con_get", &[], true) as i32 }
    #[no_mangle] extern "C-unwind" fn con_put(x: u8) { ev("con_put", &[x as i128], false); }
    #[no_mangle] extern "C-unwind" fn a8(x: i8) -> i8 { ev("a8", &[x as i128], true) as i8 }
    #[no_mangle] extern "C-unwind" fn b8(x: u8) -> u8 { ev("b8", &[x as i128], true) as u8 }
    #[no_mangle] extern "C-unwind" fn a16(x: i16) -> i16 { ev("a16", &[x as i128], true) as i16 }
    #[no_mangle] extern "C-unwind" fn b16(x: u16) -> u16 { ev("b16", &[x as i128], true) as u16 }
    #[no_mangle] extern "C-unwind" fn a64(x: i64) -> i64 { ev("a64", &[x as i128], true) as i64 }
    #[no_mangle] extern "C-unwind" fn b64(x: u64) -> u64 { ev("b64", &[x as i128], true) as u64 }
    #[no_mangle] extern "C-unwind" fn flag(b: bool, n: u16) { ev("flag", &[b as i128, n as i128], false); }
    #[no_mangle] extern "C-unwind" fn two(x: i16, y: u64, z: u8) -> u32 { ev("two", &[x as i128, y as i128, z as i128], true) as u32 }
    #[no_mangle] extern "C-unwind" fn msg_recv() -> u32 { ev("msg_recv", &[], true) as u32 }
    #[no_mangle] extern "C-unwind" fn msg_send(to: u32, w: u32) -> u32 { ev("msg_send", &[to as i128, w as i128], true) as u32 }
    #[no_mangle] extern "C-unwind" fn proc_start(page: u32) -> u32 { ev("proc_start", &[page as i128], true) as u32 }
    #[no_mangle] extern "C-unwind" fn msg_take() -> u32 { ev("msg_take", &[], true) as u32 }
    #[no_mangle] extern "C-unwind" fn msg_from() -> u32 { ev("msg_from", &[], true) as u32 }
    #[no_mangle] extern "C-unwind" fn knock(to: u32) -> u32 { ev("knock", &[to as i128], true) as u32 }
    #[no_mangle] extern "C-unwind" fn knocks() -> u32 { ev("knocks", &[], true) as u32 }
    #[no_mangle] extern "C-unwind" fn msg_only(c: u32) -> u32 { ev("msg_only", &[c as i128], true) as u32 }
    #[no_mangle] extern "C-unwind" fn msg_wait(n: u32) -> u32 { ev("msg_wait", &[n as i128], true) as u32 }
    // the program is over
    #[no_mangle] extern "C-unwind" fn proc_exit() { ev("proc_exit", &[], false); std::panic::panic_any(super::Stop) }
}
