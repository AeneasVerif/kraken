//! Compact circular ring-buffer cursors backed by contiguous pre-allocated slabs.
//!
//! Each ring cursor is only 4–6 bytes (`u16` indices, supporting up to 65,535 B per slot)
//! and never allocates on the hot path.

/// Modular cursor wrap `(pos + offset) mod cap` using branch-subtract (`Elegance #9 #6`),
/// eliminating hardware `remu` division on RV32IMAC while remaining panic-free for any inputs
/// (`cap >= 1`).
#[inline(always)]
const fn wrap_add(pos: usize, offset: usize, cap: usize) -> usize {
    let mut sum = pos + offset;
    if sum >= cap {
        sum -= cap;
        if sum >= cap {
            while sum >= cap {
                sum -= cap;
            }
        }
    }
    sum
}

/// Receive circular ring cursor (`4 B`).
#[derive(Debug, Clone, Copy, Default)]
pub struct RxRingState {
    pub head: u16,
    pub len: u16,
}

impl RxRingState {
    #[inline(always)]
    pub const fn reset(&mut self) {
        self.head = 0;
        self.len = 0;
    }

    #[inline(always)]
    pub const fn is_empty(&self) -> bool {
        self.len == 0
    }

    #[inline(always)]
    pub const fn len(&self) -> usize {
        self.len as usize
    }

    #[inline(always)]
    pub const fn free(&self, cap: usize) -> usize {
        let cap = if cap > u16::MAX as usize {
            u16::MAX as usize
        } else {
            cap
        };
        cap.saturating_sub(self.len as usize)
    }

    /// Append up to available free space into `buf`, returning bytes written.
    pub fn write(&mut self, buf: &mut [u8], data: &[u8]) -> usize {
        let cap = buf.len().min(u16::MAX as usize);
        if cap == 0 || data.is_empty() {
            return 0;
        }
        let avail = cap.saturating_sub(self.len as usize);
        let n = data.len().min(avail);
        if n == 0 {
            return 0;
        }
        let tail = wrap_add(self.head as usize, self.len as usize, cap);
        let first = n.min(cap - tail);
        buf[tail..tail + first].copy_from_slice(&data[..first]);
        if first < n {
            buf[..n - first].copy_from_slice(&data[first..n]);
        }
        self.len = (self.len as usize + n) as u16;
        n
    }

    /// Read and consume up to `out.len()` bytes from `buf`.
    pub fn read(&mut self, buf: &[u8], out: &mut [u8]) -> usize {
        let cap = buf.len().min(u16::MAX as usize);
        if cap == 0 || self.len == 0 || out.is_empty() {
            return 0;
        }
        let n = (self.len as usize).min(cap).min(out.len());
        let head = wrap_add(self.head as usize, 0, cap);
        let first = n.min(cap - head);
        out[..first].copy_from_slice(&buf[head..head + first]);
        if first < n {
            out[first..n].copy_from_slice(&buf[..n - first]);
        }
        self.consume(cap, n);
        n
    }

    /// Return the 1–2 contiguous readable slices currently buffered.
    #[inline]
    pub fn peek_slices<'a>(&self, buf: &'a [u8]) -> (&'a [u8], &'a [u8]) {
        let cap = buf.len().min(u16::MAX as usize);
        let len = (self.len as usize).min(cap);
        if cap == 0 || len == 0 {
            return (&[], &[]);
        }
        let head = wrap_add(self.head as usize, 0, cap);
        let first = len.min(cap - head);
        let second = len - first;
        (&buf[head..head + first], &buf[..second])
    }

    /// Advance the read cursor by `n` bytes.
    #[inline]
    pub fn consume(&mut self, cap: usize, n: usize) {
        let cap = cap.min(u16::MAX as usize);
        if cap == 0 {
            self.reset();
            return;
        }
        let take = n.min(self.len as usize);
        self.len = (self.len as usize - take) as u16;
        if self.len == 0 {
            self.head = 0;
        } else {
            self.head = wrap_add(self.head as usize, take, cap) as u16;
        }
    }
}

/// Transmit circular ring cursor with separate `sent` (`SND.NXT - SND.UNA`) and
/// `len` (total queued) watermarks (`6 B`).
#[derive(Debug, Clone, Copy, Default)]
pub struct TxRingState {
    pub head: u16,
    /// Number of leading bytes already transmitted on the wire (`<= len`).
    pub sent: u16,
    /// Total queued bytes (unacked + unsent, `<= cap`).
    pub len: u16,
}

impl TxRingState {
    #[inline(always)]
    pub const fn reset(&mut self) {
        self.head = 0;
        self.sent = 0;
        self.len = 0;
    }

    #[inline(always)]
    pub const fn is_empty(&self) -> bool {
        self.len == 0
    }

    #[inline(always)]
    pub const fn len(&self) -> usize {
        self.len as usize
    }

    /// Bytes transmitted on the wire awaiting peer ACK (`SND.NXT - SND.UNA`).
    #[inline(always)]
    pub const fn inflight(&self) -> usize {
        self.sent as usize
    }

    /// Bytes queued by application not yet transmitted.
    #[inline(always)]
    pub const fn unsent(&self) -> usize {
        self.len.saturating_sub(self.sent) as usize
    }

    #[inline(always)]
    pub const fn free(&self, cap: usize) -> usize {
        let cap = if cap > u16::MAX as usize {
            u16::MAX as usize
        } else {
            cap
        };
        cap.saturating_sub(self.len as usize)
    }

    /// Enqueue up to free space into `buf`, returning bytes written.
    pub fn push(&mut self, buf: &mut [u8], data: &[u8]) -> usize {
        let cap = buf.len().min(u16::MAX as usize);
        if cap == 0 || data.is_empty() {
            return 0;
        }
        let avail = cap.saturating_sub(self.len as usize);
        let n = data.len().min(avail);
        if n == 0 {
            return 0;
        }
        let tail = wrap_add(self.head as usize, self.len as usize, cap);
        let first = n.min(cap - tail);
        buf[tail..tail + first].copy_from_slice(&data[..first]);
        if first < n {
            buf[..n - first].copy_from_slice(&data[first..n]);
        }
        self.len = (self.len as usize + n) as u16;
        n
    }

    /// Borrow the contiguous writable tail slice at `tail = (head + len) mod cap`
    /// bounded by both `free = cap - len` and `cap - tail` (before ring wrap).
    ///
    /// Returns an empty slice when full or `cap == 0`. Pair with [`Self::commit_contiguous`].
    #[inline]
    pub fn reserve_contiguous<'a>(&self, buf: &'a mut [u8]) -> &'a mut [u8] {
        let cap = buf.len().min(u16::MAX as usize);
        let len = self.len as usize;
        if cap == 0 || len >= cap {
            return &mut [];
        }
        let avail = cap - len;
        let tail = wrap_add(self.head as usize, len, cap);
        let contig = avail.min(cap - tail);
        &mut buf[tail..tail + contig]
    }

    /// Commit `written` bytes written into the slice returned by [`Self::reserve_contiguous`],
    /// returning the clamped byte count actually committed.
    #[inline(always)]
    pub fn commit_contiguous(&mut self, cap: usize, written: usize) -> usize {
        let cap = cap.min(u16::MAX as usize);
        if cap == 0 || written == 0 {
            return 0;
        }
        let avail = cap.saturating_sub(self.len as usize);
        let tail = wrap_add(self.head as usize, self.len as usize, cap);
        let max_contig = avail.min(cap - tail);
        let n = written.min(max_contig);
        self.len = (self.len as usize + n) as u16;
        n
    }

    /// Borrow `(part1, part2)` spanning `count` bytes starting at `offset` bytes past `head`.
    #[inline]
    pub fn slice_range<'a>(&self, buf: &'a [u8], offset: usize, count: usize) -> (&'a [u8], &'a [u8]) {
        let cap = buf.len().min(u16::MAX as usize);
        let total = (self.len as usize).min(cap);
        if cap == 0 || offset >= total || count == 0 {
            return (&[], &[]);
        }
        let n = count.min(total - offset);
        let start = wrap_add(self.head as usize, offset, cap);
        let first = n.min(cap - start);
        let second = n - first;
        (&buf[start..start + first], &buf[..second])
    }

    /// Advance `sent` by `n` newly transmitted bytes.
    #[inline(always)]
    pub fn mark_sent(&mut self, n: usize) {
        let next = (self.sent as usize).saturating_add(n).min(self.len as usize);
        self.sent = next as u16;
    }

    /// Roll back `sent` to `0` on RTO retransmission.
    #[inline(always)]
    pub const fn reset_sent(&mut self) {
        self.sent = 0;
    }

    /// Consume `acked` newly acknowledged bytes from `head`.
    #[inline]
    pub fn ack(&mut self, cap: usize, acked: usize) {
        let cap = cap.min(u16::MAX as usize);
        if cap == 0 || acked == 0 {
            return;
        }
        let take = acked.min(self.len as usize);
        self.len = (self.len as usize - take) as u16;
        self.sent = (self.sent as usize).saturating_sub(take) as u16;
        if self.len == 0 {
            self.head = 0;
        } else {
            self.head = wrap_add(self.head as usize, take, cap) as u16;
        }
    }
}
