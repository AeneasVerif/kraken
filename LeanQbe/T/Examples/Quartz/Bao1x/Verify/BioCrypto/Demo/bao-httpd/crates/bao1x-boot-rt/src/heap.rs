//! Lock-free-guarded coalescing free-list heap allocator over a dynamically supplied
//! memory region (such as [`crate::heap_region()`] = `_sheap.._eheap`) with zero fixed
//! compile-time `.bss` backing array and an atomic `HEAP_SCRUBBED` kill-switch.

use core::alloc::{GlobalAlloc, Layout};
use core::cell::UnsafeCell;
use core::ptr::{self, null_mut};
use core::sync::atomic::{AtomicBool, Ordering};

use bao_traits::AllocStats;

use crate::MieGuard;

#[repr(C)]
struct FreeNode {
    next: *mut FreeNode,
    size: usize,
}

const NODE_SIZE: usize = core::mem::size_of::<FreeNode>();

#[inline]
const fn align_up(addr: usize, align: usize) -> Option<usize> {
    let mask = align - 1;
    match addr.checked_add(mask) {
        Some(v) => Some(v & !mask),
        None => None,
    }
}

#[inline]
const fn align_down(addr: usize, align: usize) -> usize {
    addr & !(align - 1)
}

#[inline]
const fn effective_size(size: usize) -> Option<usize> {
    let min = if size < NODE_SIZE { NODE_SIZE } else { size };
    align_up(min, NODE_SIZE)
}

struct HeapInner {
    head: *mut FreeNode,
    stats: AllocStats,
}

impl HeapInner {
    const fn new() -> Self {
        Self {
            head: null_mut(),
            stats: AllocStats {
                live_bytes: 0,
                peak_bytes: 0,
                limit_bytes: 0,
                alloc_count: 0,
                dealloc_count: 0,
                failed_allocs: 0,
            },
        }
    }

    unsafe fn init(&mut self, base: *mut u8, len: usize) {
        self.head = null_mut();
        self.stats = AllocStats::default();
        if base.is_null() || len < NODE_SIZE {
            return;
        }
        let base_addr = base as usize;
        let Some(raw_end) = base_addr.checked_add(len) else {
            return;
        };
        let Some(start) = align_up(base_addr, NODE_SIZE) else {
            return;
        };
        let end = align_down(raw_end, NODE_SIZE);
        if end <= start {
            return;
        }
        let usable = end - start;
        let node = base.wrapping_add(start - base_addr) as *mut FreeNode;
        unsafe {
            ptr::write(
                node,
                FreeNode {
                    next: null_mut(),
                    size: usable,
                },
            );
        }
        self.head = node;
        self.stats.limit_bytes = usable;
    }

    #[inline]
    unsafe fn split_tail(
        base: *mut FreeNode,
        offset: usize,
        rem: usize,
        next: *mut FreeNode,
    ) -> *mut FreeNode {
        if rem >= NODE_SIZE {
            let node = (base as *mut u8).wrapping_add(offset) as *mut FreeNode;
            unsafe {
                ptr::write(node, FreeNode { next, size: rem });
            }
            node
        } else {
            next
        }
    }

    #[inline]
    unsafe fn find_insert_pos(&self, addr: usize) -> (*mut FreeNode, *mut FreeNode) {
        let mut prev: *mut FreeNode = null_mut();
        let mut cur = self.head;
        while !cur.is_null() && (cur as usize) < addr {
            prev = cur;
            cur = unsafe { (*cur).next };
        }
        (prev, cur)
    }

    unsafe fn alloc(&mut self, layout: Layout) -> *mut u8 {
        let Some(eff_size) = effective_size(layout.size()) else {
            self.stats.failed_allocs = self.stats.failed_allocs.saturating_add(1);
            return null_mut();
        };
        let eff_align = layout.align().max(NODE_SIZE);

        let mut prev: *mut FreeNode = null_mut();
        let mut cur = self.head;

        while !cur.is_null() {
            let block_start = cur as usize;
            let block_size = unsafe { (*cur).size };
            let block_next = unsafe { (*cur).next };
            let block_end = block_start + block_size;

            if let Some(alloc_start) = align_up(block_start, eff_align)
                && let Some(alloc_end) = alloc_start.checked_add(eff_size)
                && alloc_end <= block_end
            {
                let prefix = alloc_start - block_start;
                let suffix = block_end - alloc_end;
                let tail_node =
                    unsafe { Self::split_tail(cur, alloc_end - block_start, suffix, block_next) };

                if prefix >= NODE_SIZE {
                    unsafe {
                        (*cur).size = prefix;
                        (*cur).next = tail_node;
                    }
                } else if prev.is_null() {
                    self.head = tail_node;
                } else {
                    unsafe {
                        (*prev).next = tail_node;
                    }
                }

                self.stats.live_bytes = self.stats.live_bytes.saturating_add(eff_size);
                if self.stats.live_bytes > self.stats.peak_bytes {
                    self.stats.peak_bytes = self.stats.live_bytes;
                }
                self.stats.alloc_count = self.stats.alloc_count.saturating_add(1);

                return (cur as *mut u8).wrapping_add(prefix);
            }

            prev = cur;
            cur = block_next;
        }

        self.stats.failed_allocs = self.stats.failed_allocs.saturating_add(1);
        null_mut()
    }

    /// Insert `[ptr, ptr + size)` into the address-ordered free list and coalesce
    /// with immediately adjacent predecessor and/or successor free blocks.
    unsafe fn insert_free_block(&mut self, ptr: *mut u8, size: usize) {
        debug_assert!(size >= NODE_SIZE && size.is_multiple_of(NODE_SIZE));
        let addr = ptr as usize;
        let (prev, cur) = unsafe { self.find_insert_pos(addr) };

        let node = ptr as *mut FreeNode;
        unsafe {
            ptr::write(node, FreeNode { next: cur, size });
        }

        // Coalesce with successor if contiguous.
        if !cur.is_null() && addr + size == (cur as usize) {
            unsafe {
                (*node).size += (*cur).size;
                (*node).next = (*cur).next;
            }
        }

        // Coalesce with predecessor if contiguous; otherwise link after predecessor.
        if !prev.is_null() {
            let prev_end = (prev as usize) + unsafe { (*prev).size };
            if prev_end == addr {
                unsafe {
                    (*prev).size += (*node).size;
                    (*prev).next = (*node).next;
                }
            } else {
                unsafe {
                    (*prev).next = node;
                }
            }
        } else {
            self.head = node;
        }
    }

    unsafe fn dealloc(&mut self, ptr: *mut u8, layout: Layout) {
        if ptr.is_null() {
            return;
        }
        let Some(eff_size) = effective_size(layout.size()) else {
            return;
        };
        unsafe {
            self.insert_free_block(ptr, eff_size);
        }
        self.stats.live_bytes = self.stats.live_bytes.saturating_sub(eff_size);
        self.stats.dealloc_count = self.stats.dealloc_count.saturating_add(1);
    }

    unsafe fn realloc(&mut self, ptr: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
        if ptr.is_null() {
            return match Layout::from_size_align(new_size, layout.align()) {
                Ok(new_layout) => unsafe { self.alloc(new_layout) },
                Err(_) => {
                    self.stats.failed_allocs = self.stats.failed_allocs.saturating_add(1);
                    null_mut()
                }
            };
        }
        let Some(old_eff) = effective_size(layout.size()) else {
            self.stats.failed_allocs = self.stats.failed_allocs.saturating_add(1);
            return null_mut();
        };
        let Some(new_eff) = effective_size(new_size) else {
            self.stats.failed_allocs = self.stats.failed_allocs.saturating_add(1);
            return null_mut();
        };

        if new_eff == old_eff {
            return ptr;
        }

        // In-place shrink: return the freed tail directly to the coalescing free list.
        if new_eff < old_eff {
            let tail = ptr.wrapping_add(new_eff);
            let freed = old_eff - new_eff;
            unsafe {
                self.insert_free_block(tail, freed);
            }
            self.stats.live_bytes = self.stats.live_bytes.saturating_sub(freed);
            return ptr;
        }

        // Try in-place grow if an adjacent free block starts at `ptr + old_eff`.
        let needed = new_eff - old_eff;
        let grow_addr = (ptr as usize) + old_eff;
        let (prev, cur) = unsafe { self.find_insert_pos(grow_addr) };
        if !cur.is_null() && (cur as usize) == grow_addr && unsafe { (*cur).size } >= needed {
            let cur_size = unsafe { (*cur).size };
            let cur_next = unsafe { (*cur).next };
            let replacement =
                unsafe { Self::split_tail(cur, needed, cur_size - needed, cur_next) };
            if prev.is_null() {
                self.head = replacement;
            } else {
                unsafe {
                    (*prev).next = replacement;
                }
            }
            self.stats.live_bytes = self.stats.live_bytes.saturating_add(needed);
            if self.stats.live_bytes > self.stats.peak_bytes {
                self.stats.peak_bytes = self.stats.live_bytes;
            }
            return ptr;
        }

        // Fallback: allocate new block, copy existing payload, free old block.
        let Ok(new_layout) = Layout::from_size_align(new_size, layout.align()) else {
            self.stats.failed_allocs = self.stats.failed_allocs.saturating_add(1);
            return null_mut();
        };
        let new_ptr = unsafe { self.alloc(new_layout) };
        if new_ptr.is_null() {
            return null_mut();
        }
        unsafe {
            ptr::copy_nonoverlapping(ptr, new_ptr, layout.size().min(new_size));
            self.dealloc(ptr, layout);
        }
        new_ptr
    }
}

/// Coalescing free-list global allocator backed by a linker-provided SRAM region
/// (`_sheap.._eheap`) with zero static `.bss` arena and an atomic `HEAP_SCRUBBED`
/// panic/reboot kill-switch.
pub struct GuardedLinkerHeap {
    scrubbed: AtomicBool,
    locked: AtomicBool,
    inner: UnsafeCell<HeapInner>,
}

// SAFETY: Access to `inner` is serialized by `locked` (plus `MieGuard` on riscv32).
unsafe impl Sync for GuardedLinkerHeap {}

struct HeapGuard<'a> {
    heap: &'a GuardedLinkerHeap,
    _mie: MieGuard,
}

impl Drop for HeapGuard<'_> {
    #[inline(always)]
    fn drop(&mut self) {
        self.heap.locked.store(false, Ordering::Release);
    }
}

impl GuardedLinkerHeap {
    /// Create an uninitialized allocator (returns `null_mut()` until [`Self::init`] is called).
    pub const fn new() -> Self {
        Self {
            scrubbed: AtomicBool::new(false),
            locked: AtomicBool::new(false),
            inner: UnsafeCell::new(HeapInner::new()),
        }
    }

    #[inline(always)]
    fn lock(&self) -> Option<HeapGuard<'_>> {
        let mie = unsafe { MieGuard::mask() };
        #[cfg(target_arch = "riscv32")]
        {
            // Single-core with IRQs masked: `locked == true` means re-entrant access;
            // fail fast instead of deadlocking.
            if self.locked.swap(true, Ordering::Acquire) {
                return None;
            }
        }
        #[cfg(not(target_arch = "riscv32"))]
        {
            while self
                .locked
                .compare_exchange_weak(false, true, Ordering::Acquire, Ordering::Relaxed)
                .is_err()
            {
                core::hint::spin_loop();
            }
        }
        Some(HeapGuard {
            heap: self,
            _mie: mie,
        })
    }

    #[inline(always)]
    fn lock_live(&self) -> Option<HeapGuard<'_>> {
        if self.scrubbed.load(Ordering::SeqCst) {
            return None;
        }
        let guard = self.lock()?;
        if self.scrubbed.load(Ordering::SeqCst) {
            return None;
        }
        Some(guard)
    }

    /// Initialize the heap over `[base, base + len)`.
    ///
    /// No-op if the heap has already been marked scrubbed via [`Self::mark_scrubbed`].
    pub fn init(&self, base: *mut u8, len: usize) {
        if let Some(guard) = self.lock_live() {
            unsafe {
                (*guard.heap.inner.get()).init(base, len);
            }
        }
    }

    /// Permanently poison this allocator (`Ordering::SeqCst`), preventing any subsequent
    /// `alloc`/`realloc`/`dealloc` from touching heap memory during panic/trap scrubbing.
    #[inline]
    pub fn mark_scrubbed(&self) {
        self.scrubbed.store(true, Ordering::SeqCst);
    }

    /// Returns `true` once [`Self::mark_scrubbed`] has been called.
    #[inline]
    pub fn is_scrubbed(&self) -> bool {
        self.scrubbed.load(Ordering::SeqCst)
    }

    /// Snapshot live allocator telemetry (`bao_traits::AllocStats`).
    pub fn stats(&self) -> AllocStats {
        if let Some(guard) = self.lock() {
            unsafe { (*guard.heap.inner.get()).stats }
        } else {
            AllocStats::default()
        }
    }
}

impl Default for GuardedLinkerHeap {
    fn default() -> Self {
        Self::new()
    }
}

unsafe impl GlobalAlloc for GuardedLinkerHeap {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        let Some(guard) = self.lock_live() else {
            return null_mut();
        };
        unsafe { (*guard.heap.inner.get()).alloc(layout) }
    }

    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        let Some(guard) = self.lock_live() else {
            return;
        };
        unsafe { (*guard.heap.inner.get()).dealloc(ptr, layout) }
    }

    unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
        let Some(guard) = self.lock_live() else {
            return null_mut();
        };
        unsafe { (*guard.heap.inner.get()).realloc(ptr, layout, new_size) }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[repr(align(4096))]
    struct AlignedArena<const N: usize>([u8; N]);

    #[test]
    fn alloc_dealloc_and_coalesce_full_region() {
        let mut arena = AlignedArena([0u8; 4096]);
        let heap = GuardedLinkerHeap::new();
        heap.init(arena.0.as_mut_ptr(), arena.0.len());

        let s0 = heap.stats();
        assert_eq!(s0.limit_bytes, 4096);
        assert_eq!(s0.live_bytes, 0);

        let l = Layout::from_size_align(1024, 16).unwrap();
        let p1 = unsafe { heap.alloc(l) };
        let p2 = unsafe { heap.alloc(l) };
        let p3 = unsafe { heap.alloc(l) };
        let p4 = unsafe { heap.alloc(l) };
        assert!(!p1.is_null() && !p2.is_null() && !p3.is_null() && !p4.is_null());
        // Arena is now completely full.
        assert!(unsafe { heap.alloc(Layout::from_size_align(16, 16).unwrap()) }.is_null());
        assert_eq!(heap.stats().failed_allocs, 1);

        // Free out of order (p2, p4, p1, p3) to exercise both left & right coalescing.
        unsafe {
            heap.dealloc(p2, l);
            heap.dealloc(p4, l);
            heap.dealloc(p1, l);
            heap.dealloc(p3, l);
        }
        assert_eq!(heap.stats().live_bytes, 0);
        assert_eq!(heap.stats().peak_bytes, 4096);

        // Full 4096-byte contiguous allocation must succeed after coalescing.
        let full = Layout::from_size_align(4096, 16).unwrap();
        let pf = unsafe { heap.alloc(full) };
        assert!(!pf.is_null());
        unsafe { heap.dealloc(pf, full) };
        assert_eq!(heap.stats().live_bytes, 0);
    }

    #[test]
    fn respects_high_alignments_without_leaking_prefix_or_suffix() {
        let mut arena = AlignedArena([0u8; 8192]);
        let heap = GuardedLinkerHeap::new();
        heap.init(arena.0.as_mut_ptr(), arena.0.len());

        // Allocate a small block first so the next free block is not 512-byte aligned.
        let small = Layout::from_size_align(32, 8).unwrap();
        let p_small = unsafe { heap.alloc(small) };
        assert!(!p_small.is_null());

        let high = Layout::from_size_align(256, 512).unwrap();
        let p_high = unsafe { heap.alloc(high) };
        assert!(!p_high.is_null());
        assert_eq!((p_high as usize) % 512, 0);

        // Free both and verify all 8192 bytes coalesce cleanly back into one block.
        unsafe {
            heap.dealloc(p_small, small);
            heap.dealloc(p_high, high);
        }
        assert_eq!(heap.stats().live_bytes, 0);
        let whole = Layout::from_size_align(8192, 16).unwrap();
        let p_whole = unsafe { heap.alloc(whole) };
        assert!(!p_whole.is_null());
        unsafe { heap.dealloc(p_whole, whole) };
    }

    #[test]
    fn realloc_grow_in_place_shrink_and_move() {
        let mut arena = AlignedArena([0u8; 4096]);
        let heap = GuardedLinkerHeap::new();
        heap.init(arena.0.as_mut_ptr(), arena.0.len());

        let l1 = Layout::from_size_align(64, 16).unwrap();
        let p1 = unsafe { heap.alloc(l1) };
        assert!(!p1.is_null());
        unsafe {
            ptr::write_bytes(p1, 0xAB, 64);
        }

        // Grow in-place into adjacent free tail.
        let p1_grown = unsafe { heap.realloc(p1, l1, 256) };
        assert_eq!(p1_grown, p1);
        let slice = unsafe { core::slice::from_raw_parts(p1_grown, 64) };
        assert!(slice.iter().all(|&b| b == 0xAB));

        // Allocate a blocker immediately after `p1_grown`, then grow again (must move).
        let l2 = Layout::from_size_align(256, 16).unwrap();
        let blocker = unsafe { heap.alloc(l1) };
        assert!(!blocker.is_null());
        let p1_moved = unsafe { heap.realloc(p1_grown, l2, 512) };
        assert!(!p1_moved.is_null());
        assert_ne!(p1_moved, p1_grown);
        let moved_slice = unsafe { core::slice::from_raw_parts(p1_moved, 64) };
        assert!(moved_slice.iter().all(|&b| b == 0xAB));

        // In-place shrink.
        let l3 = Layout::from_size_align(512, 16).unwrap();
        let p1_shrunk = unsafe { heap.realloc(p1_moved, l3, 128) };
        assert_eq!(p1_shrunk, p1_moved);
        let l4 = Layout::from_size_align(128, 16).unwrap();

        unsafe {
            heap.dealloc(blocker, l1);
            heap.dealloc(p1_shrunk, l4);
        }
        assert_eq!(heap.stats().live_bytes, 0);
    }

    #[test]
    fn oom_and_uninitialized_return_null() {
        let uninit = GuardedLinkerHeap::new();
        let l = Layout::from_size_align(64, 8).unwrap();
        assert!(unsafe { uninit.alloc(l) }.is_null());

        let mut arena = AlignedArena([0u8; 256]);
        let heap = GuardedLinkerHeap::new();
        heap.init(arena.0.as_mut_ptr(), arena.0.len());
        assert!(unsafe { heap.alloc(Layout::from_size_align(512, 16).unwrap()) }.is_null());
        assert_eq!(heap.stats().failed_allocs, 1);
    }

    #[test]
    fn heap_scrubbed_kill_switch_poisons_alloc_realloc_and_makes_dealloc_noop() {
        let mut arena = AlignedArena([0u8; 2048]);
        let heap = GuardedLinkerHeap::new();
        heap.init(arena.0.as_mut_ptr(), arena.0.len());

        let l = Layout::from_size_align(128, 16).unwrap();
        let p = unsafe { heap.alloc(l) };
        assert!(!p.is_null());
        assert!(!heap.is_scrubbed());

        // Poison the allocator as the panic/trap scrub path does before wiping SRAM.
        heap.mark_scrubbed();
        assert!(heap.is_scrubbed());

        // Zero the backing arena (simulating SRAM scrub) to prove `dealloc` never writes back
        // free-list metadata into scrubbed memory!
        arena.0.fill(0x00);

        assert!(unsafe { heap.alloc(l) }.is_null());
        assert!(unsafe { heap.realloc(p, l, 256) }.is_null());
        assert!(unsafe { heap.realloc(p, l, 64) }.is_null());

        // `dealloc` must be a safe no-op that leaves scrubbed memory untouched.
        unsafe { heap.dealloc(p, l) };
        assert!(arena.0.iter().all(|&b| b == 0x00));
    }
}
