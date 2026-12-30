//! Minimal `#![no_std]` standalone RV32IMAC harness linking BaoWeb's verbatim
//! `p384_verify.rs` (`0e4ba2c0ca4e255cf9e8b4635aca576015ec987939f5dea5875f3ceeb18a5d56`)
//! into a self-contained flat `.text` + `.rodata` image at `0x6009_0000` with
//! deterministic byte-loop `memcpy` / `memset` / `memcmp` and zero external calls.
#![no_std]
#![no_main]
#![allow(suspicious_runtime_symbol_definitions)]

mod p384_verify;

use core::panic::PanicInfo;

#[panic_handler]
fn panic(_: &PanicInfo) -> ! {
    loop {}
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn memcpy(dst: *mut u8, src: *const u8, n: usize) -> *mut u8 {
    let mut i = 0usize;
    while i < n {
        unsafe { *dst.add(i) = *src.add(i) };
        i += 1;
    }
    dst
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn memset(dst: *mut u8, c: i32, n: usize) -> *mut u8 {
    let mut i = 0usize;
    while i < n {
        unsafe { *dst.add(i) = c as u8 };
        i += 1;
    }
    dst
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn memcmp(a: *const u8, b: *const u8, n: usize) -> i32 {
    let mut i = 0usize;
    while i < n {
        let x = unsafe { *a.add(i) };
        let y = unsafe { *b.add(i) };
        if x != y {
            return (x as i32) - (y as i32);
        }
        i += 1;
    }
    0
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn _start(
    pk_ptr: *const u8,
    pk_len: usize,
    prehash: *const [u8; 48],
    sig_ptr: *const u8,
    sig_len: usize,
) -> u32 {
    let pk = unsafe { core::slice::from_raw_parts(pk_ptr, pk_len) };
    let sig = unsafe { core::slice::from_raw_parts(sig_ptr, sig_len) };
    match p384_verify::verify_p384_prehash_der(pk, unsafe { &*prehash }, sig) {
        Ok(()) => 0,
        Err(()) => 1,
    }
}
