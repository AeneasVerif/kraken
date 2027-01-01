#![no_std]
#![no_main]

extern crate alloc;

use alloc::string::String;
use alloc::vec;
use core::alloc::{GlobalAlloc, Layout};
use core::hint::black_box;
use core::panic::PanicInfo;
use core::sync::atomic::{AtomicUsize, Ordering};

use acme_min::{AcmeConfig, ChallengeKind};
use bao_server::{BaoServerConfig, BaoWebServer};
use bao_traits::{
    AsyncP256Sign, AsyncX25519, Clock, CryptoError, CryptoPoll, JobId, NetDevice, NetError,
    NvError, NvStore, SlotId, SymCrypto,
};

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

struct StubX25519;
impl AsyncX25519 for StubX25519 {
    fn generate_ephemeral(&mut self) -> Result<([u8; 32], [u8; 32]), CryptoError> {
        Ok((black_box([1u8; 32]), black_box([2u8; 32])))
    }
    fn submit_x25519(&mut self, sk: &[u8; 32], pk: &[u8; 32]) -> Result<JobId, CryptoError> {
        black_box((sk, pk));
        Ok(JobId(1))
    }
    fn poll_x25519(&mut self, id: JobId) -> CryptoPoll<[u8; 32]> {
        black_box(id);
        CryptoPoll::Ready(Ok(black_box([3u8; 32])))
    }
    fn cancel_x25519(&mut self, id: JobId) {
        black_box(id);
    }
    fn queue_depth(&self) -> usize {
        black_box(0)
    }
    fn queue_capacity(&self) -> usize {
        32
    }
}

struct StubP256;
impl AsyncP256Sign for StubP256 {
    fn public_key_sec1(&self) -> [u8; 65] {
        let mut pk = [0u8; 65];
        pk[0] = 0x04;
        black_box(pk)
    }
    fn submit_p256_sign(&mut self, digest: &[u8; 32]) -> Result<JobId, CryptoError> {
        black_box(digest);
        Ok(JobId(2))
    }
    fn poll_p256_sign(&mut self, id: JobId) -> CryptoPoll<[u8; 64]> {
        black_box(id);
        CryptoPoll::Ready(Ok(black_box([4u8; 64])))
    }
    fn cancel_p256_sign(&mut self, id: JobId) {
        black_box(id);
    }
}

struct StubSym;
impl SymCrypto for StubSym {
    fn fill_random(&mut self, out: &mut [u8]) -> Result<(), CryptoError> {
        black_box(out);
        Ok(())
    }
    fn sha256(&self, data: &[u8]) -> [u8; 32] {
        black_box(data);
        [0u8; 32]
    }
    fn aes128_gcm_encrypt_in_place(
        &self,
        key: &[u8; 16],
        nonce: &[u8; 12],
        aad: &[u8],
        buf: &mut [u8],
    ) -> Result<[u8; 16], CryptoError> {
        black_box((key, nonce, aad, buf));
        Ok([0u8; 16])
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

struct StubNv;
impl NvStore for StubNv {
    fn load(&self, slot: SlotId, out: &mut [u8]) -> Result<Option<usize>, NvError> {
        black_box((slot, out));
        Ok(None)
    }
    fn store(&mut self, slot: SlotId, data: &[u8]) -> Result<(), NvError> {
        black_box((slot, data));
        Ok(())
    }
}

struct StubClock(u64);
impl Clock for StubClock {
    fn now_ms(&self) -> u64 {
        black_box(self.0)
    }
    fn unix_time_secs(&self) -> Option<u64> {
        Some(black_box(1_798_264_284))
    }
    fn set_unix_time_secs(&mut self, secs: u64) {
        black_box(secs);
    }
}

#[unsafe(no_mangle)]
#[unsafe(link_section = ".text.start")]
pub extern "C" fn _start() -> ! {
    let mut net = StubNet;
    let mut x25519 = StubX25519;
    let mut p256 = StubP256;
    let mut acct_p256 = StubP256;
    let mut sym = StubSym;
    let mut nv = StubNv;
    let mut clock = StubClock(1000);

    let cfg = BaoServerConfig::default();
    let mut srv = BaoWebServer::new(cfg, &mut net, &clock);
    let _ = black_box(srv.load_from_nv(&nv));
    let _ = black_box(srv.rotate_ticket_key(&mut sym));
    let _ = black_box(srv.install_cert_chain(vec![vec![0x30u8; 64]], 100, 200, Some(&mut nv)));
    srv.set_acme_config(AcmeConfig {
        directory_url: String::from("https://acme.test/dir"),
        domains: vec![String::from("bao.example")],
        contact_email: None,
        challenge_kind: ChallengeKind::Http01,
        account_url: None,
    });

    let _ = black_box(srv.poll_step(&mut net, &mut x25519, &mut p256, &mut sym, &mut nv, &mut clock));
    let _ = black_box(srv.poll_acme(&mut acct_p256, &mut p256, &sym, &clock, &mut nv));
    let _ = black_box(srv.poll_sntp_request(&clock, &mut sym));
    let _ = black_box(srv.metrics(&clock, &x25519));

    loop {
        core::hint::spin_loop();
    }
}
