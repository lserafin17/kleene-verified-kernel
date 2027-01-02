// SPDX-License-Identifier: Apache-2.0
// The kernel of tests10.rs as a program for a real machine, or QEMU.  `verified.rs` is tests10.rs up to `fn main`.
// The machine code around it is that of Entry.lean, printed by Stub.lean.  What is below is only for tests, and not verified.
#![no_std]
#![no_main]
#![allow(static_mut_refs, dead_code, non_upper_case_globals)]
include!("verified.rs");
use core::arch::{asm, global_asm};
global_asm!(include_str!("start.s"), options(att_syntax));
global_asm!(include_str!("stub.s"), options(att_syntax));
/// the kernel's structure as the linker puts it into the file: zeros, and the image that programs.py has made.  No code writes to it before `boot`
const fn image() -> [u64; 8192] { unsafe { core::mem::transmute(*include_bytes!("image.bin")) } }
#[no_mangle]
#[link_section = ".kernel"]
static mut KERNEL: Kernel = Kernel { sys: Sys { phys: Phys { map: [0; 4], mem: [0; 131072] }, root: [0; 16], buf: [0; 16], len: [0; 16] }, cur: 0, ready: [0; 16], frame: [0; 18], regs: [0; 288], held: [0; 16], name: [0; 16], image: image() };
/// how often `trap` was called, by reason
#[no_mangle]
static mut COUNT: [u64; 4] = [0; 4];
/// the timer's divisor, which start.s reads
#[no_mangle]
static divisor: u32 = u16::from_le_bytes(*include_bytes!("divisor.bin")) as u32;

unsafe fn outb(p: u16, v: u8) { asm!("out dx, al", in("dx") p, in("al") v) }
/// the console: writes a character to the first serial port, as soon as that is ready.  Not verified
#[no_mangle]
unsafe extern "C" fn putc(c: u64) {
    loop { let s: u8; asm!("in al, dx", in("dx") 0x3fdu16, out("al") s); if s & 0x20 != 0 { break } }
    outb(0x3f8, c as u8);
}
/// ... and what has arrived there: a character, or 256 if there is none at the moment.  Not verified
#[no_mangle]
unsafe extern "C" fn getc() -> u64 {
    let (s, c): (u8, u8);
    asm!("in al, dx", in("dx") 0x3fdu16, out("al") s);
    if s & 1 == 0 { return 256 }
    asm!("in al, dx", in("dx") 0x3f8u16, out("al") c);
    c as u64
}
/// waits until a character has arrived, and leaves it there; in between the processor halts.  Written as in Port.lean, because link.ld makes the interrupt table for waiting lead to `port_29`.  Not verified
#[no_mangle]
#[unsafe(naked)]
unsafe extern "C" fn rest() {
    core::arch::naked_asm!("2: mov edx, 0x3fd", "in al, dx", "test al, 1", "jnz 3f", "lidt [rip + idle_t]", "sti", "hlt", ".globl port_29", "port_29: lidt [rip + main_t]", "mov rsp, [rsp + 24]", "jmp 2b",
        "3: mov edx, 0x3f9", "mov eax, 0", "out dx, al", "mov eax, 1", "out dx, al", "ret")
}
/// what a program leaves: when one ends (system call 6, or an error), its number and the first two words of its data page at 0x600000 go into a list, because the kernel frees its memory then.
/// The first word is how many have ended.  `k` is the kernel's structure as words, before `trap` is called
#[no_mangle]
static mut LOG: [u64; 1 + 3 * 8192] = [0; 1 + 3 * 8192];
#[no_mangle]
unsafe extern "C" fn note(k: *const u64, why: u64) {
    if why == 1 || why == 3 || why == 0 && *k.add(131141) != 6 { return }
    let q = *k.add(131124);
    let mut t = *k.add(131076 + q as usize) - 1;
    let mut there = true;
    for sh in [39, 30, 21, 12] {
        let e = *k.add(4 + t as usize * 512 + (0x600000 >> sh & 511));
        if e & 1 == 0 { there = false; break }
        t = (e >> 12 & 0xffffffffff) - 4096;
    }
    let n = 3 * LOG[0] as usize;
    LOG[0] += 1;
    LOG[n + 1] = q;
    for i in 0..2 { LOG[n + 2 + i] = if there { *k.add(4 + t as usize * 512 + i) } else { u64::MAX } }
}
/// what compiled code relies on when it is called: the direction flag is clear, the stack aligned, and the kernel's own page tables are in use.  Whether rustc's code would go wrong
/// without that is a matter of luck, so this looks
#[unsafe(naked)]
#[no_mangle]
unsafe extern "C" fn ktrap(k: &mut Kernel, why: usize) -> usize {
    core::arch::naked_asm!("pushfq", "pop rax", "test eax, 0x400", "jnz 2f", "lea rax, [rsp + 8]", "test al, 15", "jnz 2f", "mov rax, cr3", "cmp rax, 0xffc000", "jne 2f", "jmp {t}", "2: mov byte ptr [rip + PANICKED], 1", "3: cli", "hlt", "jmp 3b", t = sym ktrap2)
}
unsafe extern "C" fn ktrap2(k: &mut Kernel, why: usize) -> usize {
    COUNT[if why < 4 { why } else { 2 }] += 1;
    note(k as *const Kernel as *const u64, why as u64);
    // as in the main loop of clight/KernelMain.lean
    let c = console(k, why);
    if c < 256 { putc(c as u64); } else if c == 257 { hear(k, getc() as usize); } else if c == 258 { rest(); }
    trap(k, why)
}
#[no_mangle]
unsafe extern "C" fn kboot(k: &mut Kernel, pc: usize) -> usize { boot(k, pc) }
#[no_mangle]
static mut PANICKED: u64 = 0;
#[panic_handler]
fn panic(_: &core::panic::PanicInfo) -> ! { unsafe { PANICKED = 1; loop { asm!("cli", "hlt") } } }
#[no_mangle]
unsafe extern "C" fn memset(d: *mut core::ffi::c_void, v: i32, n: usize) -> *mut core::ffi::c_void {
    asm!("rep stosb", inout("rcx") n => _, inout("rdi") d => _, in("al") v as u8, options(preserves_flags)); d
}
#[no_mangle]
unsafe extern "C" fn memcpy(d: *mut core::ffi::c_void, s: *const core::ffi::c_void, n: usize) -> *mut core::ffi::c_void {
    asm!("rep movsb", inout("rcx") n => _, inout("rdi") d => _, inout("rsi") s => _, options(preserves_flags)); d
}
