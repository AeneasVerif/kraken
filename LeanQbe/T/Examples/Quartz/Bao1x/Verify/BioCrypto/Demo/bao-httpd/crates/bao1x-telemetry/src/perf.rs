//! Zero-float delta performance counters: live milli-IPC, CPU active/idle duty cycle,
//! and rolling 1-second throughput rates.

use crate::snapshot::ChipTelemetrySnapshot;

/// Single-window performance delta computed without floating-point arithmetic.
#[derive(Default, Clone, Copy, Debug, PartialEq, Eq)]
pub struct PerfDelta {
    /// Elapsed wall time in milliseconds (`TickTimer` delta).
    pub delta_ms: u64,
    /// Elapsed CPU clock cycles (`mcycle` delta).
    pub delta_cycles: u64,
    /// Retired RV32IMAC instructions (`minstret` delta).
    pub delta_instret: u64,
    /// Idle spin cycles reported by caller's main loop during this window.
    pub delta_idle_cycles: u64,
    /// Live instructions-per-cycle scaled by 1000 (e.g., `685` = `0.685 IPC`).
    pub milli_ipc: u32,
    /// CPU active duty cycle in permille (`0..=1000`, e.g., `125` = `12.5%` busy).
    pub active_duty_permille: u16,
}

impl PerfDelta {
    /// Effective CPU frequency normalized to cycles/second (`round(delta_cycles * 1000 / delta_ms)`).
    /// Computed on demand so [`DeltaPerfCounters::update`] avoids unused 64-bit divisions on RV32.
    #[inline]
    pub const fn cycles_per_sec(&self) -> u64 {
        compute_rate_per_sec(self.delta_cycles, self.delta_ms)
    }

    /// Effective instruction throughput normalized to instructions/second.
    /// Computed on demand so [`DeltaPerfCounters::update`] avoids unused 64-bit divisions on RV32.
    #[inline]
    pub const fn instret_per_sec(&self) -> u64 {
        compute_rate_per_sec(self.delta_instret, self.delta_ms)
    }

    /// Kilo-instructions per second (`instret_per_sec() / 1000`).
    #[inline]
    pub const fn kips(&self) -> u32 {
        (self.instret_per_sec() / 1_000) as u32
    }

    /// CPU idle duty cycle in permille (`1000 - active_duty_permille`).
    #[inline]
    pub const fn idle_duty_permille(&self) -> u16 {
        1000u16.saturating_sub(self.active_duty_permille)
    }
}

/// Stateful delta & rolling-rate performance tracker (`#![no_std]`, zero-alloc, zero-float).
///
/// Tracks `mcycle`, `minstret`, `uptime_ms`, and caller-supplied cumulative idle cycles
/// (since `wfi` is forbidden on Baochip-1x per `xous-core#843`, main loops track spin-idle
/// cycles directly via `mcycle` deltas around idle polling).
#[derive(Default, Clone, Copy, Debug, PartialEq, Eq)]
pub struct DeltaPerfCounters {
    prev_uptime_ms: u64,
    prev_mcycle: u64,
    prev_minstret: u64,
    prev_idle_cycles: u64,
    initialized: bool,
    last_delta: PerfDelta,
}

impl DeltaPerfCounters {
    /// Create an uninitialized counter tracker. The first sample seeds the baseline.
    #[inline]
    pub const fn new() -> Self {
        Self {
            prev_uptime_ms: 0,
            prev_mcycle: 0,
            prev_minstret: 0,
            prev_idle_cycles: 0,
            initialized: false,
            last_delta: PerfDelta {
                delta_ms: 0,
                delta_cycles: 0,
                delta_instret: 0,
                delta_idle_cycles: 0,
                milli_ipc: 0,
                active_duty_permille: 0,
            },
        }
    }

    /// Return the most recently computed performance window.
    #[inline]
    pub const fn last(&self) -> PerfDelta {
        self.last_delta
    }

    /// Returns `true` after at least one baseline snapshot has been recorded.
    #[inline]
    pub const fn is_initialized(&self) -> bool {
        self.initialized
    }

    /// Update counters immediately on every call.
    ///
    /// On the first call, establishes the baseline and returns `PerfDelta::default()`.
    /// Uses wrapping subtraction for 64-bit hardware counters and overflow-safe `u64` math
    /// so intermediate products never overflow without pulling in `u128` division helpers.
    pub fn update(
        &mut self,
        snap: &ChipTelemetrySnapshot,
        cumulative_idle_cycles: u64,
    ) -> PerfDelta {
        if !self.initialized {
            self.prev_uptime_ms = snap.uptime_ms;
            self.prev_mcycle = snap.mcycle;
            self.prev_minstret = snap.minstret;
            self.prev_idle_cycles = cumulative_idle_cycles;
            self.initialized = true;
            self.last_delta = PerfDelta::default();
            return self.last_delta;
        }

        let delta_ms = snap.uptime_ms.wrapping_sub(self.prev_uptime_ms);
        let delta_cycles = snap.mcycle.wrapping_sub(self.prev_mcycle);
        let delta_instret = snap.minstret.wrapping_sub(self.prev_minstret);
        let raw_idle = cumulative_idle_cycles.wrapping_sub(self.prev_idle_cycles);
        let delta_idle_cycles = if raw_idle > delta_cycles {
            delta_cycles
        } else {
            raw_idle
        };

        let milli_ipc = compute_milli_ipc(delta_instret, delta_cycles);
        let active_duty_permille = compute_active_permille(delta_cycles, delta_idle_cycles);

        self.prev_uptime_ms = snap.uptime_ms;
        self.prev_mcycle = snap.mcycle;
        self.prev_minstret = snap.minstret;
        self.prev_idle_cycles = cumulative_idle_cycles;

        self.last_delta = PerfDelta {
            delta_ms,
            delta_cycles,
            delta_instret,
            delta_idle_cycles,
            milli_ipc,
            active_duty_permille,
        };
        self.last_delta
    }

    /// Update counters only once at least `min_window_ms` (e.g., `1000 ms`) have elapsed
    /// since the previous baseline, implementing a smooth rolling 1-second measurement window.
    ///
    /// Returns `Some(delta)` when a new window closes, or `None` while accumulating.
    pub fn update_window(
        &mut self,
        snap: &ChipTelemetrySnapshot,
        cumulative_idle_cycles: u64,
        min_window_ms: u64,
    ) -> Option<PerfDelta> {
        if !self.initialized {
            self.update(snap, cumulative_idle_cycles);
            return None;
        }
        let elapsed_ms = snap.uptime_ms.wrapping_sub(self.prev_uptime_ms);
        if elapsed_ms < min_window_ms {
            return None;
        }
        Some(self.update(snap, cumulative_idle_cycles))
    }
}

/// Pure integer overflow-safe `round(a * 1000 / b)` using only `u64` math (zero `u128`
/// division bloat on RV32IMAC). Exact whenever `a <= u64::MAX / 1000` (~1.67 years at 350 MHz);
/// automatically shifts both operands right by 10 bits for astronomical deltas.
#[inline]
const fn mul1000_div_round(a: u64, b: u64) -> u64 {
    if b == 0 {
        return 0;
    }
    const LIMIT: u64 = (u64::MAX - 1000) / 1000;
    let (num, den) = if a <= LIMIT {
        (a * 1000, b)
    } else {
        let b_scaled = b >> 10;
        if b_scaled == 0 {
            return u64::MAX;
        }
        ((a >> 10) * 1000, b_scaled)
    };
    // Audit #67 LOW: Avoid saturating `num + den/2` near `u64::MAX` by rounding via remainder.
    (num / den).saturating_add(if (num % den) >= den.div_ceil(2) { 1 } else { 0 })
}

/// Pure integer milli-IPC (`round(d_instret * 1000 / d_cycle)`). Returns `0` if `d_cycle == 0`.
#[inline]
pub const fn compute_milli_ipc(delta_instret: u64, delta_cycles: u64) -> u32 {
    let q = mul1000_div_round(delta_instret, delta_cycles);
    if q > u32::MAX as u64 {
        u32::MAX
    } else {
        q as u32
    }
}

/// Pure integer CPU active duty cycle in permille (`0..=1000`).
#[inline]
pub const fn compute_active_permille(delta_cycles: u64, delta_idle_cycles: u64) -> u16 {
    let active = delta_cycles.saturating_sub(delta_idle_cycles);
    let q = mul1000_div_round(active, delta_cycles);
    if q > 1000 { 1000 } else { q as u16 }
}

/// Pure integer rolling per-second rate (`round(delta_events * 1000 / delta_ms)`).
/// Suitable for HTTP req/s, TLS handshakes/s, RX/TX bytes/s, and cycle/instruction rates.
#[inline]
pub const fn compute_rate_per_sec(delta_events: u64, delta_ms: u64) -> u64 {
    mul1000_div_round(delta_events, delta_ms)
}
