//! Hard-capped counting allocators for Baochip-1x (`no_std`) and host simulation.
//!
//! Provides two allocators:
//! - [`CappedSlabArena`]: A self-contained `no_std` coalescing free-list arena backed
//!   by a fixed `[u8; CAP]` byte array (zero OS dependency, compiles for
//!   `riscv32imac-unknown-none-elf`).
//! - [`CappedAllocator`]: An atomic-CAS hard-capped wrapper around any [`GlobalAlloc`]
//!   (e.g. `std::alloc::System` on Linux host) that enforces a strict byte cap
//!   (default **1.2 MiB** = `1_258_291` bytes) and returns `null` on overflow.

use core::alloc::{GlobalAlloc, Layout};
use core::cell::UnsafeCell;
use core::mem::{align_of, size_of};
use core::ptr::{self, NonNull};
use core::sync::atomic::{AtomicBool, AtomicUsize, Ordering};

pub use bao_traits::{AllocStats, DEFAULT_HEAP_LIMIT_BYTES};

/// Atomic hard-capped wrapper around any [`GlobalAlloc`].
///
/// Tracks live and peak bytes with lock-free CAS accounting and strictly returns
/// `null_mut()` when an allocation would exceed `limit_bytes`.
pub struct CappedAllocator<A> {
    inner: A,
    limit_bytes: AtomicUsize,
    live_bytes: AtomicUsize,
    peak_bytes: AtomicUsize,
    alloc_count: AtomicUsize,
    dealloc_count: AtomicUsize,
    failed_allocs: AtomicUsize,
}

impl<A> CappedAllocator<A> {
    /// Create a hard-capped allocator with an explicit byte limit.
    pub const fn new(inner: A, limit_bytes: usize) -> Self {
        Self {
            inner,
            limit_bytes: AtomicUsize::new(limit_bytes),
            live_bytes: AtomicUsize::new(0),
            peak_bytes: AtomicUsize::new(0),
            alloc_count: AtomicUsize::new(0),
            dealloc_count: AtomicUsize::new(0),
            failed_allocs: AtomicUsize::new(0),
        }
    }

    /// Create a hard-capped allocator using [`DEFAULT_HEAP_LIMIT_BYTES`] (1.2 MiB).
    pub const fn with_default_limit(inner: A) -> Self {
        Self::new(inner, DEFAULT_HEAP_LIMIT_BYTES)
    }

    /// Update the dynamic byte limit (useful in test harnesses).
    pub fn set_limit(&self, new_limit_bytes: usize) {
        self.limit_bytes.store(new_limit_bytes, Ordering::Release);
    }

    /// Reset `peak_bytes` to the current `live_bytes`.
    pub fn reset_peak(&self) {
        let cur = self.live_bytes.load(Ordering::Acquire);
        self.peak_bytes.store(cur, Ordering::Release);
    }

    /// Snapshot current accounting statistics.
    pub fn stats(&self) -> AllocStats {
        AllocStats {
            live_bytes: self.live_bytes.load(Ordering::Acquire),
            peak_bytes: self.peak_bytes.load(Ordering::Acquire),
            limit_bytes: self.limit_bytes.load(Ordering::Acquire),
            alloc_count: self.alloc_count.load(Ordering::Relaxed),
            dealloc_count: self.dealloc_count.load(Ordering::Relaxed),
            failed_allocs: self.failed_allocs.load(Ordering::Relaxed),
        }
    }

    fn try_reserve(&self, bytes: usize) -> bool {
        let limit = self.limit_bytes.load(Ordering::Acquire);
        let mut cur = self.live_bytes.load(Ordering::Relaxed);
        loop {
            let Some(next) = cur.checked_add(bytes) else {
                self.failed_allocs.fetch_add(1, Ordering::Relaxed);
                return false;
            };
            if next > limit {
                self.failed_allocs.fetch_add(1, Ordering::Relaxed);
                return false;
            }
            match self.live_bytes.compare_exchange_weak(
                cur,
                next,
                Ordering::AcqRel,
                Ordering::Relaxed,
            ) {
                Ok(_) => {
                    self.peak_bytes.fetch_max(next, Ordering::Relaxed);
                    return true;
                }
                Err(actual) => cur = actual,
            }
        }
    }

    fn release(&self, bytes: usize) {
        self.live_bytes.fetch_sub(bytes, Ordering::Release);
    }
}

// SAFETY: All internal accounting uses atomics; safety of `inner` is delegated.
unsafe impl<A: GlobalAlloc> GlobalAlloc for CappedAllocator<A> {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        let size = layout.size();
        if size == 0 {
            return unsafe { self.inner.alloc(layout) };
        }
        if !self.try_reserve(size) {
            return ptr::null_mut();
        }
        let ptr = unsafe { self.inner.alloc(layout) };
        if ptr.is_null() {
            self.release(size);
            self.failed_allocs.fetch_add(1, Ordering::Relaxed);
        } else {
            self.alloc_count.fetch_add(1, Ordering::Relaxed);
        }
        ptr
    }

    unsafe fn alloc_zeroed(&self, layout: Layout) -> *mut u8 {
        let size = layout.size();
        if size == 0 {
            return unsafe { self.inner.alloc_zeroed(layout) };
        }
        if !self.try_reserve(size) {
            return ptr::null_mut();
        }
        let ptr = unsafe { self.inner.alloc_zeroed(layout) };
        if ptr.is_null() {
            self.release(size);
            self.failed_allocs.fetch_add(1, Ordering::Relaxed);
        } else {
            self.alloc_count.fetch_add(1, Ordering::Relaxed);
        }
        ptr
    }

    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        unsafe { self.inner.dealloc(ptr, layout) };
        let size = layout.size();
        if size > 0 {
            self.release(size);
            self.dealloc_count.fetch_add(1, Ordering::Relaxed);
        }
    }

    unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
        let old_size = layout.size();
        if new_size == 0 {
            let new_ptr = unsafe { self.inner.realloc(ptr, layout, new_size) };
            if !new_ptr.is_null() && old_size > 0 {
                self.release(old_size);
            }
            return new_ptr;
        }
        // Reserve `new_size` up front so even a moving `inner.realloc` (which holds
        // both old and new buffers simultaneously during copy) cannot transiently
        // exceed `limit_bytes` (`XAUD06-L3`).
        if !self.try_reserve(new_size) {
            return ptr::null_mut();
        }
        let new_ptr = unsafe { self.inner.realloc(ptr, layout, new_size) };
        if new_ptr.is_null() {
            self.release(new_size);
            self.failed_allocs.fetch_add(1, Ordering::Relaxed);
        } else if old_size > 0 {
            self.release(old_size);
        }
        new_ptr
    }
}

// ---------------------------------------------------------------------------
// Self-contained `no_std` coalescing free-list arena (`CappedSlabArena`)
// ---------------------------------------------------------------------------

const NONE_OFFSET: usize = usize::MAX;

#[repr(C)]
struct FreeNode {
    size: usize,
    /// Byte offset from arena `base` to the next [`FreeNode`], or [`NONE_OFFSET`].
    next: usize,
}

#[repr(C)]
#[derive(Clone, Copy)]
struct AllocMeta {
    /// Byte offset from arena `base` to the start of the owning slab block.
    block_start: usize,
    /// Total byte size of the owning slab block.
    block_size: usize,
}

const MIN_ALIGN: usize = align_of::<FreeNode>();
const FREE_NODE_SIZE: usize = size_of::<FreeNode>();
const META_SIZE: usize = size_of::<AllocMeta>();

// Compile-time invariants relied upon by offset-based `FreeNode`/`AllocMeta` addressing.
const _: () = {
    assert!(align_of::<AlignedBuf<16>>() >= MIN_ALIGN);
    assert!(align_of::<AlignedBuf<16>>() % MIN_ALIGN == 0);
    assert!(MIN_ALIGN >= align_of::<AllocMeta>());
    assert!(MIN_ALIGN % align_of::<AllocMeta>() == 0);
    assert!(FREE_NODE_SIZE % MIN_ALIGN == 0);
    assert!(META_SIZE % MIN_ALIGN == 0);
};

#[inline]
fn align_up(addr: usize, align: usize) -> Option<usize> {
    let mask = align.checked_sub(1)?;
    addr.checked_add(mask).map(|v| v & !mask)
}

#[repr(align(16))]
struct AlignedBuf<const CAP: usize>([u8; CAP]);

struct ArenaState {
    initialized: bool,
    /// Address of `buf` when last initialized/rebased (`XAUD06-H1` move-safety guard).
    base_addr: usize,
    /// Byte offset from arena `base` to the first [`FreeNode`], or [`NONE_OFFSET`].
    head: usize,
    live_bytes: usize,
    peak_bytes: usize,
    alloc_count: usize,
    dealloc_count: usize,
    failed_allocs: usize,
    usable_cap: usize,
}

impl ArenaState {
    const fn new() -> Self {
        Self {
            initialized: false,
            base_addr: 0,
            // Keep `ArenaState::new()` all-zero so `static ALLOC: CappedSlabArena<CAP>`
            // stays in `.bss` (0 bytes in RRAM flash!) rather than `.data`.
            head: 0,
            live_bytes: 0,
            peak_bytes: 0,
            alloc_count: 0,
            dealloc_count: 0,
            failed_allocs: 0,
            usable_cap: 0,
        }
    }

    /// Ensure the arena free list is initialized and bound to `base`.
    ///
    /// Returns `true` if the arena is ready to serve allocations at `base`.
    /// If the arena was moved while `live_bytes == 0`, rebasing is trivially sound
    /// because all free-list links are relative offsets from `base` (`XAUD06-H1`).
    /// If the arena was moved while `live_bytes > 0`, returns `false` (fail closed).
    unsafe fn ensure_init(&mut self, base: *mut u8, cap: usize) -> bool {
        let cur_base = base.addr();
        if self.initialized {
            if self.base_addr == cur_base {
                return true;
            }
            if self.live_bytes == 0 {
                self.base_addr = cur_base;
                return true;
            }
            return false;
        }

        self.initialized = true;
        self.base_addr = cur_base;

        // `AlignedBuf` is `#[repr(align(16))]` and `16 % MIN_ALIGN == 0`, so offset 0
        // is always `MIN_ALIGN`-aligned.
        let usable = cap & !(MIN_ALIGN - 1);
        if usable < FREE_NODE_SIZE || usable == NONE_OFFSET {
            self.head = NONE_OFFSET;
            return true;
        }
        let node = base.cast::<FreeNode>();
        unsafe {
            node.write(FreeNode {
                size: usable,
                next: NONE_OFFSET,
            });
        }
        self.head = 0;
        self.usable_cap = usable;
        true
    }

    /// Resolve `ptr` to `(user_off, AllocMeta)` after verifying arena binding and bounds.
    unsafe fn read_meta(
        &self,
        base: *mut u8,
        cap: usize,
        ptr: *mut u8,
    ) -> Option<(usize, AllocMeta)> {
        if ptr.is_null() || !self.initialized || self.base_addr != base.addr() {
            return None;
        }
        let user_off = ptr.addr().checked_sub(base.addr())?;
        if user_off < META_SIZE || user_off > cap {
            return None;
        }
        let meta_off = user_off - META_SIZE;
        if meta_off % align_of::<AllocMeta>() != 0 {
            return None;
        }
        let meta = unsafe { base.add(meta_off).cast::<AllocMeta>().read() };
        if meta.block_start > meta_off
            || meta.block_size < FREE_NODE_SIZE
            || meta.block_start % MIN_ALIGN != 0
            || meta.block_size % MIN_ALIGN != 0
        {
            return None;
        }
        let block_end = meta.block_start.checked_add(meta.block_size)?;
        if block_end > self.usable_cap || user_off > block_end {
            return None;
        }
        Some((user_off, meta))
    }

    /// Insert `[new_off, new_off + new_size)` into the offset-sorted free list
    /// and coalesce with adjacent left/right free blocks.
    unsafe fn insert_free_block(&mut self, base: *mut u8, new_off: usize, new_size: usize) {
        let mut prev_off = NONE_OFFSET;
        let mut cur_off = self.head;

        // Keep free list sorted by offset so adjacent coalescing is O(1).
        while cur_off != NONE_OFFSET && cur_off < new_off {
            prev_off = cur_off;
            cur_off = unsafe { (*base.add(cur_off).cast::<FreeNode>()).next };
        }

        let new_node = unsafe { base.add(new_off).cast::<FreeNode>() };
        unsafe {
            new_node.write(FreeNode {
                size: new_size,
                next: cur_off,
            });
        }

        // Coalesce with `cur` (right neighbor).
        if cur_off != NONE_OFFSET && new_off + new_size == cur_off {
            let cur_node = unsafe { base.add(cur_off).cast::<FreeNode>() };
            unsafe {
                (*new_node).size += (*cur_node).size;
                (*new_node).next = (*cur_node).next;
            }
        }

        // Link and coalesce with `prev` (left neighbor).
        if prev_off == NONE_OFFSET {
            self.head = new_off;
        } else {
            let prev_node = unsafe { base.add(prev_off).cast::<FreeNode>() };
            let prev_end = prev_off + unsafe { (*prev_node).size };
            if prev_end == new_off {
                unsafe {
                    (*prev_node).size += (*new_node).size;
                    (*prev_node).next = (*new_node).next;
                }
            } else {
                unsafe { (*prev_node).next = new_off };
            }
        }
    }

    unsafe fn alloc_inner(&mut self, base: *mut u8, cap: usize, layout: Layout) -> *mut u8 {
        if !unsafe { self.ensure_init(base, cap) } {
            self.failed_allocs = self.failed_allocs.wrapping_add(1);
            return ptr::null_mut();
        }

        let req_size = layout.size().max(1);
        let req_align = layout.align().max(MIN_ALIGN);
        let base_addr = base.addr();

        let mut prev_off = NONE_OFFSET;
        let mut cur_off = self.head;

        while cur_off != NONE_OFFSET {
            let cur_node = unsafe { base.add(cur_off).cast::<FreeNode>() };
            let node_size = unsafe { (*cur_node).size };
            let node_next = unsafe { (*cur_node).next };

            let Some(node_addr) = base_addr.checked_add(cur_off) else {
                break;
            };
            let Some(user_min) = node_addr.checked_add(META_SIZE) else {
                break;
            };
            let Some(user_addr) = align_up(user_min, req_align) else {
                break;
            };
            let user_off = user_addr - base_addr;
            let Some(block_end_raw_off) = user_off.checked_add(req_size) else {
                break;
            };
            let Some(mut block_end_off) = align_up(block_end_raw_off, MIN_ALIGN) else {
                break;
            };
            if block_end_off - cur_off < FREE_NODE_SIZE {
                let Some(min_end) = cur_off.checked_add(FREE_NODE_SIZE) else {
                    break;
                };
                block_end_off = min_end;
            }
            let needed = block_end_off - cur_off;

            if node_size >= needed {
                let rem = node_size - needed;
                let (actual_block_size, replacement_next) = if rem >= FREE_NODE_SIZE {
                    let split_off = cur_off + needed;
                    let split_node = unsafe { base.add(split_off).cast::<FreeNode>() };
                    unsafe {
                        split_node.write(FreeNode {
                            size: rem,
                            next: node_next,
                        });
                    }
                    (needed, split_off)
                } else {
                    (node_size, node_next)
                };

                if prev_off == NONE_OFFSET {
                    self.head = replacement_next;
                } else {
                    unsafe { (*base.add(prev_off).cast::<FreeNode>()).next = replacement_next };
                }

                let meta_off = user_off - META_SIZE;
                let meta_ptr = unsafe { base.add(meta_off).cast::<AllocMeta>() };
                unsafe {
                    meta_ptr.write(AllocMeta {
                        block_start: cur_off,
                        block_size: actual_block_size,
                    });
                }

                self.live_bytes = self.live_bytes.saturating_add(actual_block_size);
                if self.live_bytes > self.peak_bytes {
                    self.peak_bytes = self.live_bytes;
                }
                self.alloc_count = self.alloc_count.wrapping_add(1);

                return unsafe { base.add(user_off) };
            }

            prev_off = cur_off;
            cur_off = node_next;
        }

        self.failed_allocs = self.failed_allocs.wrapping_add(1);
        ptr::null_mut()
    }

    unsafe fn dealloc_inner(&mut self, base: *mut u8, cap: usize, ptr: *mut u8) {
        let Some((_, meta)) = (unsafe { self.read_meta(base, cap, ptr) }) else {
            return;
        };

        self.live_bytes = self.live_bytes.saturating_sub(meta.block_size);
        self.dealloc_count = self.dealloc_count.wrapping_add(1);

        unsafe { self.insert_free_block(base, meta.block_start, meta.block_size) };
    }

    unsafe fn realloc_inner(
        &mut self,
        base: *mut u8,
        cap: usize,
        ptr: *mut u8,
        layout: Layout,
        new_size: usize,
    ) -> *mut u8 {
        let Some((user_off, meta)) = (unsafe { self.read_meta(base, cap, ptr) }) else {
            self.failed_allocs = self.failed_allocs.wrapping_add(1);
            return ptr::null_mut();
        };

        let block_start = meta.block_start;
        let block_size = meta.block_size;
        let block_end = block_start + block_size;

        let req_new = new_size.max(1);
        let Some(raw_end_off) = user_off.checked_add(req_new) else {
            self.failed_allocs = self.failed_allocs.wrapping_add(1);
            return ptr::null_mut();
        };
        let Some(mut needed_end_off) = align_up(raw_end_off, MIN_ALIGN) else {
            self.failed_allocs = self.failed_allocs.wrapping_add(1);
            return ptr::null_mut();
        };
        if needed_end_off - block_start < FREE_NODE_SIZE {
            let Some(min_end) = block_start.checked_add(FREE_NODE_SIZE) else {
                self.failed_allocs = self.failed_allocs.wrapping_add(1);
                return ptr::null_mut();
            };
            needed_end_off = min_end;
        }

        // Case 1: Fits in the existing block (in-place shrink or slack reuse, zero copy).
        if needed_end_off <= block_end {
            let rem = block_end - needed_end_off;
            if rem >= FREE_NODE_SIZE {
                let new_block_size = needed_end_off - block_start;
                let meta_ptr = unsafe { base.add(user_off - META_SIZE).cast::<AllocMeta>() };
                unsafe {
                    meta_ptr.write(AllocMeta {
                        block_start,
                        block_size: new_block_size,
                    });
                }
                self.live_bytes = self.live_bytes.saturating_sub(rem);
                unsafe { self.insert_free_block(base, needed_end_off, rem) };
            }
            return unsafe { base.add(user_off) };
        }

        // Case 2: Try in-place grow into an immediately adjacent right free block
        // (zero copy, avoids doubling transient peak).
        let extra_needed = needed_end_off - block_end;
        let mut prev_off = NONE_OFFSET;
        let mut cur_off = self.head;
        while cur_off != NONE_OFFSET && cur_off < block_end {
            prev_off = cur_off;
            cur_off = unsafe { (*base.add(cur_off).cast::<FreeNode>()).next };
        }
        if cur_off == block_end {
            let cur_node = unsafe { base.add(cur_off).cast::<FreeNode>() };
            let cur_size = unsafe { (*cur_node).size };
            let cur_next = unsafe { (*cur_node).next };
            if cur_size >= extra_needed {
                let rem = cur_size - extra_needed;
                let (taken, replacement_next) = if rem >= FREE_NODE_SIZE {
                    let split_off = block_end + extra_needed;
                    let split_node = unsafe { base.add(split_off).cast::<FreeNode>() };
                    unsafe {
                        split_node.write(FreeNode {
                            size: rem,
                            next: cur_next,
                        });
                    }
                    (extra_needed, split_off)
                } else {
                    (cur_size, cur_next)
                };

                if prev_off == NONE_OFFSET {
                    self.head = replacement_next;
                } else {
                    unsafe { (*base.add(prev_off).cast::<FreeNode>()).next = replacement_next };
                }

                let meta_ptr = unsafe { base.add(user_off - META_SIZE).cast::<AllocMeta>() };
                unsafe {
                    meta_ptr.write(AllocMeta {
                        block_start,
                        block_size: block_size + taken,
                    });
                }

                self.live_bytes = self.live_bytes.saturating_add(taken);
                if self.live_bytes > self.peak_bytes {
                    self.peak_bytes = self.live_bytes;
                }
                return unsafe { base.add(user_off) };
            }
        }

        // Case 3: Fallback — allocate a new block, copy existing data, free old block.
        let Ok(new_layout) = Layout::from_size_align(new_size, layout.align()) else {
            self.failed_allocs = self.failed_allocs.wrapping_add(1);
            return ptr::null_mut();
        };
        let new_ptr = unsafe { self.alloc_inner(base, cap, new_layout) };
        if new_ptr.is_null() {
            return ptr::null_mut();
        }
        let copy_len = layout.size().min(new_size);
        let old_ptr = unsafe { base.add(user_off) };
        unsafe {
            ptr::copy_nonoverlapping(old_ptr, new_ptr, copy_len);
            self.dealloc_inner(base, cap, old_ptr);
        }
        new_ptr
    }
}

/// Self-contained `no_std` fixed-capacity coalescing arena allocator.
///
/// Backed entirely by an internal `[u8; CAP]` buffer — physically impossible to
/// exceed `CAP` bytes. Suitable both as a `#[global_allocator]` on
/// `riscv32imac-unknown-none-elf` and for isolated allocation budgets in tests.
pub struct CappedSlabArena<const CAP: usize = DEFAULT_HEAP_LIMIT_BYTES> {
    lock: AtomicBool,
    state: UnsafeCell<ArenaState>,
    buf: UnsafeCell<AlignedBuf<CAP>>,
}

// SAFETY: Interior mutability is strictly serialized by `self.lock`.
unsafe impl<const CAP: usize> Sync for CappedSlabArena<CAP> {}

impl<const CAP: usize> CappedSlabArena<CAP> {
    /// Construct a new empty arena of `CAP` bytes (usable in `static`).
    pub const fn new() -> Self {
        Self {
            lock: AtomicBool::new(false),
            state: UnsafeCell::new(ArenaState::new()),
            buf: UnsafeCell::new(AlignedBuf([0u8; CAP])),
        }
    }

    /// Return the raw backing `.bss` byte region `(ptr, len)` lock-free for emergency
    /// panic/trap/reboot volatile secret scrubbing (`Audit #84 HIGH-01`).
    ///
    /// # Safety
    /// Caller must ensure no concurrent allocations/reads remain (e.g., single-core IRQ-masked
    /// panic/trap or final pre-reboot scrub after all heap-owning structs are dropped).
    #[inline]
    pub unsafe fn raw_buf_region(&self) -> (*mut u8, usize) {
        (self.buf.get().cast::<u8>(), CAP)
    }

    #[inline]
    fn with_lock<R>(&self, f: impl FnOnce(&mut ArenaState, *mut u8) -> R) -> R {
        struct UnlockGuard<'a> {
            lock: &'a AtomicBool,
            #[cfg(target_arch = "riscv32")]
            saved_mie: usize,
        }
        impl Drop for UnlockGuard<'_> {
            fn drop(&mut self) {
                self.lock.store(false, Ordering::Release);
                #[cfg(target_arch = "riscv32")]
                {
                    core::sync::atomic::compiler_fence(Ordering::SeqCst);
                    if (self.saved_mie & 0x8) != 0 {
                        // SAFETY: Restores `mstatus.MIE` (bit 3) only if it was set on entry,
                        // strictly AFTER releasing `self.lock` (`ALLOC-02` / `XAUD06-H2`).
                        // Omitting `nomem` + `SeqCst` compiler fence forbids LLVM from sinking
                        // `self.lock.store(false, Release)` past `csrsi mstatus, 8`.
                        unsafe {
                            core::arch::asm!(
                                "csrsi mstatus, 8",
                                options(nostack, preserves_flags),
                            );
                        }
                    }
                }
            }
        }
        #[cfg(target_arch = "riscv32")]
        let saved_mie: usize = {
            let prev: usize;
            // SAFETY: Single-core RV32 M-mode critical section (`ALLOC-02` / `XAUD06-H2`):
            // atomically reads `mstatus` and clears `MIE` (bit 3) before acquiring `self.lock`
            // so an IRQ/trap handler can never preempt the lock holder and deadlock.
            // Omitting `nomem` + `SeqCst` compiler fence forbids LLVM from hoisting
            // `self.lock` acquisition above `csrrci mstatus, 8`.
            unsafe {
                core::arch::asm!(
                    "csrrci {0}, mstatus, 8",
                    out(reg) prev,
                    options(nostack, preserves_flags),
                );
            }
            core::sync::atomic::compiler_fence(Ordering::SeqCst);
            prev
        };
        while self
            .lock
            .compare_exchange_weak(false, true, Ordering::Acquire, Ordering::Relaxed)
            .is_err()
        {
            core::hint::spin_loop();
        }
        let _guard = UnlockGuard {
            lock: &self.lock,
            #[cfg(target_arch = "riscv32")]
            saved_mie,
        };
        // SAFETY: `self.lock` is held exclusively for the duration of `_guard`.
        // Use raw pointer projection (`addr_of_mut!`) instead of `&mut [u8; CAP]`
        // so we never create a transient unique reference aliasing live allocations.
        let state = unsafe { &mut *self.state.get() };
        let base = unsafe { core::ptr::addr_of_mut!((*self.buf.get()).0).cast::<u8>() };
        f(state, base)
    }

    /// Allocate a raw block from the arena, returning `None` on overflow.
    pub fn try_alloc(&self, layout: Layout) -> Option<NonNull<u8>> {
        let ptr = self.with_lock(|st, base| unsafe { st.alloc_inner(base, CAP, layout) });
        NonNull::new(ptr)
    }

    /// Free a block previously returned by [`Self::try_alloc`].
    ///
    /// # Safety
    /// `ptr` must have been allocated from this arena at its current address and not yet freed.
    pub unsafe fn free(&self, ptr: NonNull<u8>) {
        self.with_lock(|st, base| unsafe { st.dealloc_inner(base, CAP, ptr.as_ptr()) });
    }

    /// Snapshot current arena accounting stats.
    pub fn stats(&self) -> AllocStats {
        self.with_lock(|st, base| {
            let _ = unsafe { st.ensure_init(base, CAP) };
            AllocStats {
                live_bytes: st.live_bytes,
                peak_bytes: st.peak_bytes,
                limit_bytes: st.usable_cap,
                alloc_count: st.alloc_count,
                dealloc_count: st.dealloc_count,
                failed_allocs: st.failed_allocs,
            }
        })
    }
}

unsafe impl<const CAP: usize> GlobalAlloc for CappedSlabArena<CAP> {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        self.with_lock(|st, base| unsafe { st.alloc_inner(base, CAP, layout) })
    }

    unsafe fn dealloc(&self, ptr: *mut u8, _layout: Layout) {
        self.with_lock(|st, base| unsafe { st.dealloc_inner(base, CAP, ptr) })
    }

    unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
        self.with_lock(|st, base| unsafe { st.realloc_inner(base, CAP, ptr, layout, new_size) })
    }
}

unsafe impl<const CAP: usize> GlobalAlloc for &CappedSlabArena<CAP> {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        unsafe { (**self).alloc(layout) }
    }

    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        unsafe { (**self).dealloc(ptr, layout) }
    }

    unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
        unsafe { (**self).realloc(ptr, layout, new_size) }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::vec::Vec;

    #[test]
    fn arena_alloc_coalesce_and_hard_cap() {
        let arena = CappedSlabArena::<4096>::new();

        // Allocate 16 blocks of 128 bytes with varying alignments.
        let mut ptrs = Vec::new();
        for i in 0..16 {
            let align = 1 << (i % 6); // 1, 2, 4, 8, 16, 32
            let layout = Layout::from_size_align(128, align).unwrap();
            let p = arena.try_alloc(layout).expect("allocation should fit");
            assert_eq!((p.as_ptr() as usize) % align, 0);
            unsafe { ptr::write_bytes(p.as_ptr(), (i & 0xff) as u8, 128) };
            ptrs.push(p);
        }

        let mid = arena.stats();
        assert!(mid.live_bytes > 2048);
        assert_eq!(mid.peak_bytes, mid.live_bytes);
        assert_eq!(mid.alloc_count, 16);

        // Overflow must return None (null) cleanly without panic.
        let huge = Layout::from_size_align(3000, 16).unwrap();
        assert!(arena.try_alloc(huge).is_none());
        assert_eq!(arena.stats().failed_allocs, 1);

        // Free in checkerboard order to exercise both left and right coalescing.
        for i in (0..ptrs.len()).step_by(2) {
            unsafe { arena.free(ptrs[i]) };
        }
        for i in (1..ptrs.len()).step_by(2) {
            unsafe { arena.free(ptrs[i]) };
        }

        let after = arena.stats();
        assert_eq!(after.live_bytes, 0);
        assert_eq!(after.dealloc_count, 16);

        // Because coalescing succeeded, a single 3800-byte block now fits!
        let big = Layout::from_size_align(3800, 16).unwrap();
        let p = arena
            .try_alloc(big)
            .expect("coalesced arena should fit 3800-byte block");
        unsafe { arena.free(p) };
        assert_eq!(arena.stats().live_bytes, 0);
    }

    #[test]
    fn capped_wrapper_enforces_exact_cap() {
        // Wrap a 64 KiB arena with a tighter 1024-byte CappedAllocator.
        let backing = CappedSlabArena::<65536>::new();
        let capped = CappedAllocator::new(&backing, 1024);

        let l512 = Layout::from_size_align(512, 8).unwrap();
        let p1 = unsafe { capped.alloc(l512) };
        let p2 = unsafe { capped.alloc(l512) };
        assert!(!p1.is_null());
        assert!(!p2.is_null());
        assert_eq!(capped.stats().live_bytes, 1024);

        // Next 1-byte alloc must fail and return null!
        let l1 = Layout::from_size_align(1, 1).unwrap();
        let p3 = unsafe { capped.alloc(l1) };
        assert!(p3.is_null());
        assert_eq!(capped.stats().failed_allocs, 1);

        unsafe {
            capped.dealloc(p1, l512);
            capped.dealloc(p2, l512);
        }
        assert_eq!(capped.stats().live_bytes, 0);
        assert_eq!(capped.stats().peak_bytes, 1024);
    }

    #[inline(never)]
    fn move_arena_to_new_stack_slot<const CAP: usize>(
        arena: CappedSlabArena<CAP>,
        old_addr: usize,
    ) -> CappedSlabArena<CAP> {
        let cur_addr = core::ptr::addr_of!(arena) as usize;
        // Stack slot or parameter slot is distinct from caller's original slot or Box.
        let _ = (cur_addr, old_addr);
        let layout = Layout::from_size_align(128, 32).unwrap();
        let p = arena
            .try_alloc(layout)
            .expect("moved arena must allocate cleanly after stats()");
        assert_eq!(p.as_ptr().addr() % 32, 0);
        // Pointer MUST reside inside the moved arena's own buffer (never old stack address).
        let buf_start = core::ptr::addr_of!(arena) as usize;
        let buf_end = buf_start + size_of::<CappedSlabArena<CAP>>();
        assert!(
            p.as_ptr().addr() >= buf_start && p.as_ptr().addr() + 128 <= buf_end,
            "returned pointer {:#x} outside moved arena [{:#x}, {:#x})",
            p.as_ptr().addr(),
            buf_start,
            buf_end
        );
        unsafe {
            ptr::write_bytes(p.as_ptr(), 0xA5, 128);
            assert_eq!(ptr::read(p.as_ptr()), 0xA5);
            assert_eq!(ptr::read(p.as_ptr().add(127)), 0xA5);
            arena.dealloc(p.as_ptr(), layout);
        }
        assert_eq!(arena.stats().live_bytes, 0);
        arena
    }

    #[test]
    fn xaud06_h1_move_after_stats_and_after_free() {
        use alloc::boxed::Box;

        // Trigger from XAUD06-H1: initialize via safe `stats()`, then move to a new stack slot
        // AND into a Box, then allocate + deallocate cleanly.
        let arena = CappedSlabArena::<4096>::new();
        let initial_stats = arena.stats();
        assert_eq!(initial_stats.live_bytes, 0);
        assert!(initial_stats.limit_bytes >= 4080);
        let addr_a = core::ptr::addr_of!(arena) as usize;

        // 1. Move to a new stack frame after `stats()`.
        let arena = move_arena_to_new_stack_slot(arena, addr_a);

        // 2. Move into heap `Box` after prior alloc + dealloc (`live_bytes == 0`).
        let boxed = Box::new(arena);
        let addr_b = core::ptr::addr_of!(*boxed) as usize;
        assert_ne!(addr_a, addr_b);

        let layout = Layout::from_size_align(256, 64).unwrap();
        let p = boxed
            .try_alloc(layout)
            .expect("boxed arena must rebase cleanly");
        assert_eq!(p.as_ptr().addr() % 64, 0);
        assert!(
            p.as_ptr().addr() >= addr_b
                && p.as_ptr().addr() + 256 <= addr_b + size_of::<CappedSlabArena<4096>>()
        );
        unsafe {
            ptr::write_bytes(p.as_ptr(), 0x5A, 256);
            boxed.free(p);
        }
        assert_eq!(boxed.stats().live_bytes, 0);
        assert_eq!(boxed.stats().alloc_count, 2);
        assert_eq!(boxed.stats().dealloc_count, 2);
    }

    #[test]
    fn xaud06_h1_move_with_live_allocs_fails_closed() {
        use alloc::boxed::Box;

        let arena = CappedSlabArena::<4096>::new();
        let layout = Layout::from_size_align(64, 8).unwrap();
        let leaked = arena.try_alloc(layout).expect("initial alloc");

        // Move arena while `live_bytes > 0` (safe in Rust since `try_alloc` returns `NonNull`).
        let moved = Box::new(arena);
        let before_fail = moved.stats().failed_allocs;
        assert!(
            moved.try_alloc(layout).is_none(),
            "arena moved with live allocations must fail closed"
        );
        assert_eq!(moved.stats().failed_allocs, before_fail + 1);

        // Passing stale pointer from moved-from location must be ignored safely.
        unsafe { moved.free(leaked) };
        assert!(moved.stats().live_bytes > 0);
    }

    #[test]
    fn slab_arena_realloc_in_place_grow_shrink_and_fallback() {
        let arena = CappedSlabArena::<512>::new();
        let l128 = Layout::from_size_align(128, 16).unwrap();

        let p = unsafe { arena.alloc(l128) };
        assert!(!p.is_null());
        for i in 0..128u8 {
            unsafe { p.add(i as usize).write(i) };
        }

        // In-place grow 128 -> 400 inside a 512-byte arena (would OOM if it had to
        // allocate 400 alongside 128, since 128 + 400 + metadata > 512!).
        let p_grown = unsafe { arena.realloc(p, l128, 400) };
        assert_eq!(p_grown, p, "grow with free right neighbor must be in-place");
        for i in 0..128u8 {
            assert_eq!(unsafe { p_grown.add(i as usize).read() }, i);
        }
        let s_grown = arena.stats();
        assert!(s_grown.peak_bytes <= 512);
        assert!(s_grown.live_bytes >= 400);

        // In-place shrink 400 -> 64 must return same pointer and release tail.
        let l400 = Layout::from_size_align(400, 16).unwrap();
        let p_shrunk = unsafe { arena.realloc(p_grown, l400, 64) };
        assert_eq!(p_shrunk, p, "shrink must be in-place");
        for i in 0..64u8 {
            assert_eq!(unsafe { p_shrunk.add(i as usize).read() }, i);
        }
        let s_shrunk = arena.stats();
        assert!(s_shrunk.live_bytes < 128);

        // Because tail was returned to free list, allocate a blocking neighbor `p2`
        // right after `p_shrunk` and verify fallback moving realloc still works.
        let l64 = Layout::from_size_align(64, 16).unwrap();
        let p2 = unsafe { arena.alloc(l64) };
        assert!(!p2.is_null());
        unsafe { ptr::write_bytes(p2, 0xCC, 64) };

        // Grow `p_shrunk` from 64 -> 200 (blocked by `p2` on right -> must relocate).
        let p_moved = unsafe { arena.realloc(p_shrunk, l64, 200) };
        assert!(!p_moved.is_null());
        assert_ne!(p_moved, p_shrunk);
        assert_eq!(p_moved.addr() % 16, 0);
        for i in 0..64u8 {
            assert_eq!(unsafe { p_moved.add(i as usize).read() }, i);
        }
        // `p2` must remain completely intact.
        for i in 0..64usize {
            assert_eq!(unsafe { p2.add(i).read() }, 0xCC);
        }

        // Oversized realloc must fail cleanly and leave `p_moved` intact.
        let l200 = Layout::from_size_align(200, 16).unwrap();
        let p_oom = unsafe { arena.realloc(p_moved, l200, 4096) };
        assert!(p_oom.is_null());
        for i in 0..64u8 {
            assert_eq!(unsafe { p_moved.add(i as usize).read() }, i);
        }

        unsafe {
            arena.dealloc(p_moved, l200);
            arena.dealloc(p2, l64);
        }
        assert_eq!(arena.stats().live_bytes, 0);
    }

    #[test]
    fn xaud06_l3_capped_allocator_realloc_enforces_transient_peak() {
        let backing = CappedSlabArena::<4096>::new();
        let capped = CappedAllocator::new(&backing, 512);

        let l300 = Layout::from_size_align(300, 8).unwrap();
        let p = unsafe { capped.alloc(l300) };
        assert!(!p.is_null());
        assert_eq!(capped.stats().live_bytes, 300);

        // Growing 300 -> 350 could transiently require 300 + 350 = 650 > 512 if inner moves,
        // so CappedAllocator must reject it to strictly enforce physical peak <= 512.
        let p_fail = unsafe { capped.realloc(p, l300, 350) };
        assert!(p_fail.is_null());
        assert_eq!(capped.stats().live_bytes, 300);
        assert_eq!(capped.stats().failed_allocs, 1);

        // Shrinking 300 -> 200 requires transient 300 + 200 = 500 <= 512, succeeds cleanly.
        let p_ok = unsafe { capped.realloc(p, l300, 200) };
        assert!(!p_ok.is_null());
        assert_eq!(capped.stats().live_bytes, 200);
        assert_eq!(capped.stats().peak_bytes, 500);

        let l200 = Layout::from_size_align(200, 8).unwrap();
        unsafe { capped.dealloc(p_ok, l200) };
        assert_eq!(capped.stats().live_bytes, 0);
    }
}
