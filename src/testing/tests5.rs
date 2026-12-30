// SPDX-License-Identifier: Apache-2.0
/// Page-frame allocator, as in tests4.rs: one bit per frame, 1 = used.
pub fn alloc(map: &mut [u64; 4]) -> usize {
    let mut i = 0;
    while i < 256 {
        if map[i / 64] >> (i % 64) & 1 == 0 { map[i / 64] |= 1 << (i % 64); return i; }
        i += 1;
    }
    256
}
pub fn free(map: &mut [u64; 4], i: usize) { map[i / 64] &= !(1 << (i % 64)); }
/// A page-table entry: bit 0 says whether it is in use, the frame number starts at bit 12.
#[derive(Clone, Copy)]
pub struct Pte(u64);
pub fn pte_new(frame: u64) -> Pte { Pte(frame << 12 | 1) }
pub fn pte_present(e: Pte) -> bool { e.0 & 1 == 1 }
pub fn pte_frame(e: Pte) -> u64 { e.0 >> 12 }
/// What the kernel knows about memory: how many frames are in use, which ones, and one page table.
#[repr(C)]
pub struct Kernel { used: u32, map: [u64; 4], table: [Pte; 512] }
/// Gives page `v` a frame of its own. False if it has one already or if no frame is left.
pub fn map_page(k: &mut Kernel, v: usize) -> bool {
    if pte_present(k.table[v]) { return false; }
    let f = alloc(&mut k.map);
    if f == 256 { return false; }
    k.table[v] = pte_new(f as u64);
    k.used += 1;
    true
}
/// Takes the frame of page `v` back. False if it has none.
pub fn unmap_page(k: &mut Kernel, v: usize) -> bool {
    let e = k.table[v];
    if !pte_present(e) { return false; }
    k.table[v] = Pte(0);
    free(&mut k.map, pte_frame(e) as usize);
    k.used -= 1;
    true
}
/// A first client: ends with two pages mapped, 7 to frame 1 and 9 to frame 0.
pub fn kstart(k: &mut Kernel) -> i32 {
    map_page(k, 3); map_page(k, 7); unmap_page(k, 3); map_page(k, 9);
    let a = pte_frame(k.table[7]) as i32;
    let b = pte_frame(k.table[9]) as i32;
    (k.used as i32) * 16 + a * 4 + b
}
/// Structures of other shapes: padding, nesting, arrays, a pointer.
#[repr(C)]
pub struct Inner { a: u8, b: u32 }
#[repr(C)]
pub struct Mix { f: bool, x: Inner, y: i16, r: [u16; 3], p: *mut i64, z: i64 }
const _: () = { use std::mem::{offset_of as o, size_of};
    assert!(o!(Kernel, map) == 8 && o!(Kernel, table) == 40 && size_of::<Kernel>() == 4136);
    assert!(o!(Inner, b) == 4 && o!(Mix, x) == 4 && o!(Mix, y) == 12 && o!(Mix, r) == 14 && o!(Mix, p) == 24 && o!(Mix, z) == 32 && size_of::<Mix>() == 40); };
pub fn total(m: &Mix) -> i64 {
    let s = if m.f { m.z } else { 1 };
    s ^ (m.x.a as i64) ^ (m.x.b as i64) ^ (m.y as i64) ^ (m.r[0] as i64) ^ ((m.r[1] as i32 * 3) as i64) ^ (m.r[2] as i64)
}
pub fn bump(i: &mut Inner, d: u8) -> u32 { i.a += d; i.b = i.b * 3 + 1; i.b }
pub fn outer(m: &mut Mix, d: u8) -> u32 { m.f = !m.f; bump(&mut m.x, d) }
pub fn put(m: &mut Mix, i: usize, v: u16) { m.r[i] = v; m.y -= v as i16; }
pub fn follow(m: &mut Mix, v: i64) -> i64 { unsafe { *m.p += v; m.z = *m.p; } m.z }
pub fn redirect(m: &mut Mix) { m.p = &mut m.z; unsafe { *m.p = 5; } }
pub fn field(m: &mut Mix) -> &mut i64 { &mut m.z }
fn main() {
    std::panic::set_hook(Box::new(|_| {}));
    let mut l = String::new();
    while std::io::stdin().read_line(&mut l).unwrap() > 0 {
        let v: Vec<&str> = l.split_whitespace().collect();
        let n: Vec<i128> = v[1..].iter().map(|x| x.parse().unwrap()).collect();
        let r = if ["map_page", "unmap_page", "kstart"].contains(&v[0]) {
            // used, four words of the bitmap, page, its entry
            let mut k = Kernel { used: n[0] as u32, map: [n[1] as u64, n[2] as u64, n[3] as u64, n[4] as u64], table: [Pte(0); 512] };
            let p = n[5] as usize;
            if p < 512 { k.table[p] = Pte(n[6] as u64); }
            std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                let r = match v[0] { "map_page" => map_page(&mut k, p) as i64, "unmap_page" => unmap_page(&mut k, p) as i64, _ => kstart(&mut k) as i64 };
                let mut c = 0u64; for (i, e) in k.table.iter().enumerate() { c = c.wrapping_add(e.0.wrapping_mul(i as u64 + 1)); }
                format!("{r} {} {} {} {} {} {c}", k.used, k.map[0], k.map[1], k.map[2], k.map[3]) }))
        } else {
            // the fields of `Mix`, what its pointer points to, then two arguments
            let mut t = n[7] as i64;
            let mut m = Mix { f: n[0] != 0, x: Inner { a: n[1] as u8, b: n[2] as u32 }, y: n[3] as i16, r: [n[4] as u16, n[5] as u16, n[6] as u16],
                p: &mut t, z: n[8] as i64 };
            std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                let r = match v[0] {
                    "total" => total(&m) as i64, "outer" => outer(&mut m, n[9] as u8) as i64,
                    "put" => { put(&mut m, n[9] as usize, n[10] as u16); -1 }
                    "follow" => follow(&mut m, n[9] as i64), "redirect" => { redirect(&mut m); -1 }
                    "field" => { *field(&mut m) = n[9] as i64; -1 }
                    "bump" => bump(&mut m.x, n[9] as u8) as i64, _ => unreachable!() };
                let own = std::ptr::eq(m.p, &m.z);
                format!("{r} {} {} {} {} {} {} {} {} {} {}", m.f as u8, m.x.a, m.x.b, m.y, m.r[0], m.r[1], m.r[2], own as u8, t, m.z) }))
        };
        println!("{}", r.unwrap_or("panic".into()));
        l.clear();
    }
}
