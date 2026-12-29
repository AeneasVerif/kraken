#![no_std]
#![no_main]

extern crate alloc;

use alloc::string::String;
use alloc::vec::Vec;
use core::alloc::{GlobalAlloc, Layout};
use core::hint::black_box;
use core::panic::PanicInfo;
use core::sync::atomic::{AtomicUsize, Ordering};

use acme_min::AcmeHttpRequest;
use bao1x_acme_net::{
    AcmeNetConfig, AcmeNetRunner, SymCryptoMutex, register_sym_crypto,
};
use bao_traits::{Clock, CryptoError, HttpMethod, NetDevice, NetError, SymCrypto};

struct BumpAlloc;
static mut HEAP: [u8; 64 * 1024] = [0u8; 64 * 1024];
static NEXT: AtomicUsize = AtomicUsize::new(0);

unsafe impl GlobalAlloc for BumpAlloc {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        let align = layout.align().max(8);
        let size = layout.size();
        let mut cur = NEXT.load(Ordering::Relaxed);
        loop {
            let aligned = (cur + align - 1) & !(align - 1);
            let end = aligned.saturating_add(size);
            if end > 64 * 1024 {
                return core::ptr::null_mut();
            }
            match NEXT.compare_exchange_weak(cur, end, Ordering::Relaxed, Ordering::Relaxed) {
                Ok(_) => return unsafe { (&raw mut HEAP as *mut u8).add(aligned) },
                Err(c) => cur = c,
            }
        }
    }
    unsafe fn dealloc(&self, _ptr: *mut u8, _layout: Layout) {}
}

#[global_allocator]
static ALLOC: BumpAlloc = BumpAlloc;

#[panic_handler]
fn panic(_: &PanicInfo<'_>) -> ! {
    loop {
        core::hint::spin_loop();
    }
}

struct StubNet;
impl NetDevice for StubNet {
    fn mac_addr(&self) -> [u8; 6] {
        [0x02, 0xba, 0x0c, 0x10, 0x00, 0x01]
    }
    fn recv_frame(&mut self, buf: &mut [u8]) -> Option<usize> {
        let n = black_box(0usize);
        if n > 0 && n <= buf.len() {
            Some(n)
        } else {
            None
        }
    }
    fn send_frame(&mut self, frame: &[u8]) -> Result<(), NetError> {
        black_box(frame);
        Ok(())
    }
}

struct StubSym;
impl SymCrypto for StubSym {
    fn fill_random(&mut self, out: &mut [u8]) -> Result<(), CryptoError> {
        for (i, b) in out.iter_mut().enumerate() {
            *b = black_box(i as u8);
        }
        Ok(())
    }
    fn sha256(&self, data: &[u8]) -> [u8; 32] {
        black_box(data);
        [0x55; 32]
    }
    fn aes128_gcm_encrypt_in_place(
        &self,
        key: &[u8; 16],
        nonce: &[u8; 12],
        aad: &[u8],
        buf: &mut [u8],
    ) -> Result<[u8; 16], CryptoError> {
        black_box((key, nonce, aad, buf));
        Ok([0xaa; 16])
    }
    fn aes128_gcm_decrypt_in_place(
        &self,
        key: &[u8; 16],
        nonce: &[u8; 12],
        aad: &[u8],
        buf: &mut [u8],
        tag: &[u8; 16],
    ) -> Result<(), CryptoError> {
        black_box((key, nonce, aad, buf, tag));
        Ok(())
    }
}

struct StubClock(u64);
impl Clock for StubClock {
    fn now_ms(&self) -> u64 {
        self.0
    }
    fn unix_time_secs(&self) -> Option<u64> {
        Some(1_798_270_000)
    }
    fn set_unix_time_secs(&mut self, _secs: u64) {}
}

static STUB_SYM: SymCryptoMutex<StubSym> = SymCryptoMutex::new(StubSym);

#[unsafe(no_mangle)]
pub extern "C" fn _start() -> ! {
    register_sym_crypto(&STUB_SYM);
    let mut net = StubNet;
    let mut sym = StubSym;
    let clock = StubClock(100);
    let cfg = AcmeNetConfig::new(black_box(0x9e37_79b9_7f4a_7c15u64));
    let mut runner = AcmeNetRunner::new(cfg, &mut net, 100);

    let req = AcmeHttpRequest {
        method: HttpMethod::Get,
        url: String::from("https://acme-staging-v02.api.letsencrypt.org/directory"),
        content_type: None,
        accept: None,
        body: Vec::new(),
    };
    let _ = black_box(runner.start_http_request(&req, clock.unix_time_secs(), 100));
    let _ = black_box(runner.start_sntp_standalone(100, &mut sym));
    let step = runner.poll_step(&mut net, &mut sym, &clock);
    black_box(step);
    loop {
        core::hint::spin_loop();
    }
}
