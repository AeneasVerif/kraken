//! Safe single-ownership `.bss` static placement primitives (`StaticSlot<T>`, `StaticBuf<T>`).
//!
//! Replaces raw `static mut` declarations in bare-metal Baochip-1x firmware binaries so
//! large drivers/buffers stay pinned in `.bss` (keeping main stack frames tiny) while
//! guaranteeing at runtime that no `&'static mut T` can ever be aliased.

use core::cell::UnsafeCell;
use core::mem::MaybeUninit;
use core::sync::atomic::{AtomicBool, Ordering};

/// Uninitialized `.bss` static slot that can be initialized **at most once** to yield
/// a unique `&'static mut T` without `static mut`.
pub struct StaticSlot<T> {
    taken: AtomicBool,
    cell: UnsafeCell<MaybeUninit<T>>,
}

// SAFETY: Access to `cell` is gated behind a one-way atomic `taken` transition
// (`false -> true`), so at most one caller ever obtains `&'static mut T`.
unsafe impl<T: Send> Sync for StaticSlot<T> {}

impl<T> StaticSlot<T> {
    /// Create a new uninitialized slot (placed in `.bss` when used in `static`).
    pub const fn new() -> Self {
        Self {
            taken: AtomicBool::new(false),
            cell: UnsafeCell::new(MaybeUninit::uninit()),
        }
    }

    /// Initialize the slot once and return a unique `&'static mut T`.
    ///
    /// Returns `None` if the slot has already been initialized.
    #[inline(always)]
    pub fn try_init(&'static self, val: T) -> Option<&'static mut T> {
        if self.taken.swap(true, Ordering::AcqRel) {
            return None;
        }
        // SAFETY: `taken` atomically transitioned `false -> true`, guaranteeing exclusive
        // ownership of `self.cell` for `'static`.
        Some(unsafe { (*self.cell.get()).write(val) })
    }

    /// Initialize the slot once and return a unique `&'static mut T`.
    ///
    /// # Panics
    /// Panics if called more than once on the same slot.
    #[inline(always)]
    pub fn init(&'static self, val: T) -> &'static mut T {
        assert!(
            !self.taken.swap(true, Ordering::AcqRel),
            "StaticSlot initialized more than once"
        );
        // SAFETY: `taken` atomically transitioned `false -> true`, guaranteeing exclusive
        // ownership of `self.cell` for `'static`.
        unsafe { (*self.cell.get()).write(val) }
    }

    /// Claim exclusive `&'static mut MaybeUninit<T>` ownership once for direct in-place
    /// initialization (`Helium #100 P0`), eliminating large stack temporaries.
    ///
    /// # Panics
    /// Panics if called more than once on the same slot.
    #[inline(always)]
    pub fn claim_uninit(&'static self) -> &'static mut MaybeUninit<T> {
        assert!(
            !self.taken.swap(true, Ordering::AcqRel),
            "StaticSlot initialized more than once"
        );
        // SAFETY: `taken` atomically transitioned `false -> true`, guaranteeing exclusive
        // ownership of `self.cell` for `'static`.
        unsafe { &mut *self.cell.get() }
    }
}

/// Const-initialized `.bss`/`.data` static buffer that hands out a unique `&'static mut T`
/// **at most once**, eliminating `static mut` for large fixed arrays and pre-initialized engines.
pub struct StaticBuf<T> {
    taken: AtomicBool,
    cell: UnsafeCell<T>,
}

// SAFETY: Access to `cell` is gated behind a one-way atomic `taken` transition
// (`false -> true`), so at most one caller ever obtains `&'static mut T`.
unsafe impl<T: Send> Sync for StaticBuf<T> {}

impl<T> StaticBuf<T> {
    /// Wrap a const-initialized value (placed in `.bss` when zero-initialized).
    pub const fn new(val: T) -> Self {
        Self {
            taken: AtomicBool::new(false),
            cell: UnsafeCell::new(val),
        }
    }

    /// Claim exclusive `&'static mut T` ownership once; returns `None` on subsequent calls.
    #[inline(always)]
    pub fn try_take(&'static self) -> Option<&'static mut T> {
        if self.taken.swap(true, Ordering::AcqRel) {
            return None;
        }
        // SAFETY: `taken` atomically transitioned `false -> true`, guaranteeing exclusive
        // ownership of `self.cell` for `'static`.
        Some(unsafe { &mut *self.cell.get() })
    }

    /// Claim exclusive `&'static mut T` ownership once.
    ///
    /// # Panics
    /// Panics if called more than once on the same buffer.
    #[inline(always)]
    pub fn take(&'static self) -> &'static mut T {
        assert!(
            !self.taken.swap(true, Ordering::AcqRel),
            "StaticBuf taken more than once"
        );
        // SAFETY: `taken` atomically transitioned `false -> true`, guaranteeing exclusive
        // ownership of `self.cell` for `'static`.
        unsafe { &mut *self.cell.get() }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn static_slot_single_init_only() {
        static SLOT: StaticSlot<[u8; 64]> = StaticSlot::new();
        let first = SLOT.try_init([0xAA; 64]).expect("first init succeeds");
        assert_eq!(first[0], 0xAA);
        first[0] = 0x55;
        assert_eq!(first[0], 0x55);
        assert!(SLOT.try_init([0xBB; 64]).is_none());
    }

    #[test]
    fn static_slot_claim_uninit_single_claim_only() {
        static SLOT: StaticSlot<[u32; 4]> = StaticSlot::new();
        let uninit = SLOT.claim_uninit();
        let val = uninit.write([1, 2, 3, 4]);
        assert_eq!(*val, [1, 2, 3, 4]);
        assert!(SLOT.try_init([9; 4]).is_none());
    }

    #[test]
    fn static_buf_single_take_only() {
        static BUF: StaticBuf<[u32; 8]> = StaticBuf::new([0u32; 8]);
        let first = BUF.try_take().expect("first take succeeds");
        first[3] = 42;
        assert_eq!(first[3], 42);
        assert!(BUF.try_take().is_none());
    }
}
