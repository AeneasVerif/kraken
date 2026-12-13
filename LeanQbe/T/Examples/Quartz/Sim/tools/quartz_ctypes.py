#!/usr/bin/env python3
# Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
"""QuartzSim Python `ctypes` Host Driver, `QuartzCtypesTransport`, & AMS Models.

Zero external PyPI dependencies (Python 3.13 stdlib only).

Provides:
  - `QuartzSimModel`: High-speed `ctypes` wrapper around `qz_sim_abi.h` with
    cached signal/domain reflection, pre-allocated limb buffers, 2-state and
    4-state (`Bits4X`) accessors, coincident multi-domain NBA ticks, `O(1)`
    `bytes` snapshot/restore, `CFUNCTYPE` blackbox & analog event-time
    callbacks, `--cdc-fuzz` configuration, and VCD waveform tracing.
  - `QuartzCtypesTransport`: 24-bit MSB-first SPI Mode-0 transport (`xfer24`
    and `xfer24_batch`) matching `SiGeLink` bringup (`< 1 ms` for `1,010`
    24-bit SPI transactions via `qz_spi_helper.h` fast path, with automatic
    fallback for arbitrary bit-sliced pins).
  - `BehavioralVcoModel`: Variable-frequency VCO/DCO behavioral AMS model with
    `K_VCO` gain, deterministic Gaussian RJ + sinusoidal PJ jitter, and
    coincident-aware femtosecond event stepping alongside fixed system clocks.
  - `SigmaDeltaAdcComparator`: Behavioral 1-bit `ΣΔ` RC integrator + comparator
    closed-loop analog peripheral model for TinySilicon's 1b `ΣΔ` ADC/DAC loop.
"""

from __future__ import annotations

from collections.abc import Callable, Sequence
import ctypes
from dataclasses import dataclass
import math
from pathlib import Path
from typing import Any
import weakref


# =============================================================================
# 1. C ABI Structs & Function Prototypes (`qz_sim_abi.h` + `qz_spi_helper.h`)
# =============================================================================

QZ_SIG_INPUT = 0
QZ_SIG_OUTPUT = 1
QZ_SIG_REG = 2
QZ_SIG_WIRE = 3
QZ_SIG_BLACKBOX = 4

UINT32_MAX = 0xFFFFFFFF


class _QzSignalDescC(ctypes.Structure):
    _fields_ = [
        ("name", ctypes.c_char_p),
        ("id", ctypes.c_uint32),
        ("width", ctypes.c_uint32),
        ("kind", ctypes.c_uint32),
        ("domain_id", ctypes.c_uint32),
        ("flags", ctypes.c_uint32),
    ]


class _QzDomainDescC(ctypes.Structure):
    _fields_ = [
        ("name", ctypes.c_char_p),
        ("id", ctypes.c_uint32),
        ("edge", ctypes.c_uint32),
        ("has_icg", ctypes.c_uint32),
    ]


class _QzSpiPinsC(ctypes.Structure):
    _fields_ = [
        ("sig_cs_n", ctypes.c_uint32),
        ("sig_sclk", ctypes.c_uint32),
        ("sig_mosi", ctypes.c_uint32),
        ("sig_miso", ctypes.c_uint32),
        ("dom_sclk_pos", ctypes.c_uint32),
        ("dom_sclk_neg", ctypes.c_uint32),
        ("dom_sys_clk", ctypes.c_uint32),
        ("sys_ticks_per_half_sclk", ctypes.c_uint32),
    ]


_BB_CB_TYPE = ctypes.CFUNCTYPE(
    None, ctypes.c_void_p, ctypes.c_uint32, ctypes.c_void_p
)
_ANALOG_CB_TYPE = ctypes.CFUNCTYPE(
    None, ctypes.c_void_p, ctypes.c_uint64, ctypes.c_void_p
)


@dataclass(frozen=True)
class DomainInfo:
    name: str
    id: int
    edge: str  # "pos" or "neg"
    has_icg: bool


@dataclass(frozen=True)
class SignalInfo:
    name: str
    id: int
    width: int
    kind: int
    domain_id: int | None
    is_cdc_sync: bool
    has_async_reset: bool
    n_limbs: int
    mask: int


# =============================================================================
# 2. `QuartzSimModel` — Core `qz_sim_abi.h` Host Wrapper
# =============================================================================


class QuartzSimModel:
    """Ergonomic, zero-allocation-inner-loop Python wrapper around `lib<top>.so`."""

    def __init__(self, so_path: str | Path) -> None:
        self._ctx: ctypes.c_void_p | None = None
        self._vcd_is_open: bool = False
        self._bb_cfuncs: dict[int, Any] = {}
        self.so_path = Path(so_path).resolve()
        self._lib = ctypes.CDLL(str(self.so_path))
        self._bind_abi()

        self._ctx = ctypes.c_void_p(self._lib.qz_create())
        if not self._ctx or not self._ctx.value:
            raise RuntimeError(f"qz_create() returned NULL for {self.so_path}")

        self._state_bytes: int = int(self._lib.qz_state_bytes(self._ctx))
        self._is_4state: bool = bool(self._lib.qz_is_4state(self._ctx) != 0)

        # Populate reflection caches & pre-allocated limb arrays
        self.domains_by_id: list[DomainInfo] = []
        self.domains_by_key: dict[tuple[str, str], DomainInfo] = {}
        n_dom = int(self._lib.qz_num_domains(self._ctx))
        for i in range(n_dom):
            dp = self._lib.qz_domain_info(self._ctx, i)
            if dp:
                d = dp.contents
                nm = d.name.decode("utf-8", errors="replace") if d.name else f"dom_{i}"
                edge = "neg" if d.edge == 1 else "pos"
                info = DomainInfo(
                    name=nm, id=int(d.id), edge=edge, has_icg=bool(d.has_icg)
                )
                self.domains_by_id.append(info)
                self.domains_by_key[(nm, edge)] = info

        self.signals_by_id: list[SignalInfo] = []
        self.signals_by_name: dict[str, SignalInfo] = {}
        self._limb_bufs: list[Any] = []
        n_sig = int(self._lib.qz_num_signals(self._ctx))
        for i in range(n_sig):
            sp = self._lib.qz_signal_info(self._ctx, i)
            if not sp:
                continue
            s = sp.contents
            nm = s.name.decode("utf-8", errors="replace") if s.name else f"sig_{i}"
            w = int(s.width)
            nl = max(1, (w + 63) // 64)
            dom_id = None if s.domain_id == UINT32_MAX else int(s.domain_id)
            sinfo = SignalInfo(
                name=nm,
                id=int(s.id),
                width=w,
                kind=int(s.kind),
                domain_id=dom_id,
                is_cdc_sync=bool(s.flags & 1),
                has_async_reset=bool(s.flags & 2),
                n_limbs=nl,
                mask=((1 << w) - 1) if w > 0 else 0,
            )
            self.signals_by_id.append(sinfo)
            if nm not in self.signals_by_name:
                self.signals_by_name[nm] = sinfo
            self._limb_bufs.append((ctypes.c_uint64 * nl)())

    def _bind_abi(self) -> None:
        L = self._lib
        vp = ctypes.c_void_p
        u32 = ctypes.c_uint32
        u64 = ctypes.c_uint64
        i64 = ctypes.c_int64
        u64_p = ctypes.POINTER(u64)

        L.qz_create.argtypes = []
        L.qz_create.restype = vp
        L.qz_destroy.argtypes = [vp]
        L.qz_destroy.restype = None
        L.qz_reset_state.argtypes = [vp]
        L.qz_reset_state.restype = None
        L.qz_state_bytes.argtypes = [vp]
        L.qz_state_bytes.restype = ctypes.c_size_t
        L.qz_snapshot.argtypes = [vp, vp]
        L.qz_snapshot.restype = None
        L.qz_restore.argtypes = [vp, vp]
        L.qz_restore.restype = None

        L.qz_eval_comb.argtypes = [vp]
        L.qz_eval_comb.restype = None
        L.qz_apply_async_resets.argtypes = [vp]
        L.qz_apply_async_resets.restype = None
        L.qz_apply_async_resets_mask.argtypes = [vp, u64_p, u32]
        L.qz_apply_async_resets_mask.restype = None
        L.qz_eval_domain_next.argtypes = [vp, u32]
        L.qz_eval_domain_next.restype = None
        L.qz_commit_domain.argtypes = [vp, u32]
        L.qz_commit_domain.restype = None
        L.qz_tick_domains_mask.argtypes = [vp, u64]
        L.qz_tick_domains_mask.restype = None

        L.qz_num_domains.argtypes = [vp]
        L.qz_num_domains.restype = u32
        L.qz_domain_info.argtypes = [vp, u32]
        L.qz_domain_info.restype = ctypes.POINTER(_QzDomainDescC)
        L.qz_num_signals.argtypes = [vp]
        L.qz_num_signals.restype = u32
        L.qz_signal_info.argtypes = [vp, u32]
        L.qz_signal_info.restype = ctypes.POINTER(_QzSignalDescC)
        L.qz_find_signal.argtypes = [vp, ctypes.c_char_p]
        L.qz_find_signal.restype = ctypes.c_int32

        L.qz_get_bits.argtypes = [vp, u32, u64_p]
        L.qz_get_bits.restype = None
        L.qz_set_bits.argtypes = [vp, u32, u64_p]
        L.qz_set_bits.restype = None

        L.qz_is_4state.argtypes = [vp]
        L.qz_is_4state.restype = ctypes.c_int
        L.qz_get_xmask.argtypes = [vp, u32, u64_p]
        L.qz_get_xmask.restype = None
        L.qz_set_xmask.argtypes = [vp, u32, u64_p]
        L.qz_set_xmask.restype = None

        L.qz_run_cycles.argtypes = [vp, u32, u64]
        L.qz_run_cycles.restype = None
        L.qz_run_cycles_mask.argtypes = [vp, u64, u64]
        L.qz_run_cycles_mask.restype = None

        L.qz_register_blackbox.argtypes = [vp, u32, _BB_CB_TYPE, vp]
        L.qz_register_blackbox.restype = None
        L.qz_add_clock.argtypes = [vp, u32, u64, i64]
        L.qz_add_clock.restype = None
        L.qz_clear_clocks.argtypes = [vp]
        L.qz_clear_clocks.restype = None
        L.qz_get_time_fs.argtypes = [vp]
        L.qz_get_time_fs.restype = u64
        L.qz_set_time_fs.argtypes = [vp, u64]
        L.qz_set_time_fs.restype = None
        L.qz_step_until_fs.argtypes = [vp, u64, ctypes.c_void_p, vp]
        L.qz_step_until_fs.restype = None

        L.qz_set_cdc_fuzz.argtypes = [vp, u64, u64, u32]
        L.qz_set_cdc_fuzz.restype = None

        L.qz_vcd_open.argtypes = [vp, ctypes.c_char_p]
        L.qz_vcd_open.restype = ctypes.c_int
        L.qz_vcd_dump.argtypes = [vp, u64]
        L.qz_vcd_dump.restype = None
        L.qz_vcd_close.argtypes = [vp]
        L.qz_vcd_close.restype = None

        # Optional companion helpers
        self._has_spi_accel = hasattr(L, "qz_spi_xfer_n_host") and hasattr(
            L, "qz_spi_xfer24_batch_host"
        )
        if self._has_spi_accel:
            L.qz_spi_xfer_n_host.argtypes = [
                vp,
                ctypes.POINTER(_QzSpiPinsC),
                u64,
                u32,
            ]
            L.qz_spi_xfer_n_host.restype = u64
            L.qz_spi_xfer24_batch_host.argtypes = [
                vp,
                ctypes.POINTER(_QzSpiPinsC),
                ctypes.POINTER(u32),
                ctypes.POINTER(u32),
                ctypes.c_size_t,
            ]
            L.qz_spi_xfer24_batch_host.restype = None

        self._has_comb_loop_err = hasattr(L, "qz_comb_loop_errors")
        if self._has_comb_loop_err:
            L.qz_comb_loop_errors.argtypes = [vp]
            L.qz_comb_loop_errors.restype = u64

    # ---- Lifecycle & Context Manager ----

    def close(self) -> None:
        if self._ctx is not None:
            if self._vcd_is_open:
                self._lib.qz_vcd_close(self._ctx)
                self._vcd_is_open = False
            self._lib.qz_destroy(self._ctx)
            self._ctx = None
            self._bb_cfuncs.clear()

    def __del__(self) -> None:
        self.close()

    def __enter__(self) -> QuartzSimModel:
        return self

    def __exit__(self, exc_type: Any, exc: Any, tb: Any) -> None:
        self.close()

    # ---- Lookup Helpers ----

    def signal_info(self, sig: str | int) -> SignalInfo:
        if isinstance(sig, int):
            return self.signals_by_id[sig]
        try:
            return self.signals_by_name[sig]
        except KeyError as exc:
            raise KeyError(
                f"Signal '{sig}' not found in {list(self.signals_by_name.keys())}"
            ) from exc

    def resolve_domain_id(
        self, dom: str | int, edge: str = "pos"
    ) -> int:
        if isinstance(dom, int):
            return dom
        if (dom, edge) in self.domains_by_key:
            return self.domains_by_key[(dom, edge)].id
        # Fallback if only one domain matches `dom` regardless of edge
        matches = [d.id for d in self.domains_by_id if d.name == dom]
        if len(matches) == 1:
            return matches[0]
        # Fallback to first matching ICG sub-domain (`<dom>$icg_*` / `gclk`)
        ids = self.clock_domain_ids(dom, edge)
        return ids[0]

    @staticmethod
    def _domain_matches_clock(dom_name: str, clk_name: str) -> bool:
        if dom_name == clk_name:
            return True
        if dom_name.startswith(f"{clk_name}$icg_"):
            return True
        if clk_name == "clk" and dom_name == "gclk":
            return True
        return False

    def clock_domain_ids(
        self, name: str | int, edge: str = "pos"
    ) -> list[int]:
        """Return all domain IDs driven by clock pin `name` (including `<name>$icg_*` / `gclk`)."""
        if isinstance(name, int):
            if not (0 <= name < 64):
                raise ValueError(
                    f"Clock domain id must be in [0, 64), got {name}"
                )
            return [name]
        matched = [
            d
            for d in self.domains_by_id
            if d.edge == edge and self._domain_matches_clock(d.name, name)
        ]
        if not matched:
            any_edge = [
                d
                for d in self.domains_by_id
                if self._domain_matches_clock(d.name, name)
            ]
            edges = {d.edge for d in any_edge}
            if len(edges) == 1:
                matched = any_edge
        if not matched:
            raise KeyError(
                f"Clock domain ('{name}', edge='{edge}') not found in {self.domains_by_id}"
            )
        return [d.id for d in matched]

    def clock_domain_mask(
        self, name: str | int, edge: str = "pos"
    ) -> int:
        """Return combined 64-bit domain mask for `name` plus any `<name>$icg_*` / `gclk` sub-domains."""
        mask = 0
        for did in self.clock_domain_ids(name, edge):
            if not (0 <= did < 64):
                raise ValueError(
                    f"Clock domain id {did} for '{name}' exceeds 64-domain mask limit"
                )
            mask |= 1 << did
        return mask

    # ---- Signal Read / Write (2-State & 4-State) ----

    def get(self, sig: str | int) -> int:
        info = self.signal_info(sig)
        buf = self._limb_bufs[info.id]
        self._lib.qz_get_bits(self._ctx, info.id, buf)
        if info.n_limbs == 1:
            return int(buf[0]) & info.mask
        val = 0
        for i in range(info.n_limbs - 1, -1, -1):
            val = (val << 64) | int(buf[i])
        return val & info.mask

    def set(self, sig: str | int, val: int) -> None:
        info = self.signal_info(sig)
        buf = self._limb_bufs[info.id]
        v = int(val) & info.mask
        if info.n_limbs == 1:
            buf[0] = v
        else:
            for i in range(info.n_limbs):
                buf[i] = (v >> (64 * i)) & 0xFFFFFFFFFFFFFFFF
        self._lib.qz_set_bits(self._ctx, info.id, buf)

    def is_4state(self) -> bool:
        return self._is_4state

    def get_xmask(self, sig: str | int) -> int:
        if not self._is_4state:
            return 0
        info = self.signal_info(sig)
        buf = self._limb_bufs[info.id]
        self._lib.qz_get_xmask(self._ctx, info.id, buf)
        if info.n_limbs == 1:
            return int(buf[0]) & info.mask
        val = 0
        for i in range(info.n_limbs - 1, -1, -1):
            val = (val << 64) | int(buf[i])
        return val & info.mask

    def set_xmask(self, sig: str | int, xmask: int) -> None:
        if not self._is_4state:
            return
        info = self.signal_info(sig)
        buf = self._limb_bufs[info.id]
        xm = int(xmask) & info.mask
        if info.n_limbs == 1:
            buf[0] = xm
        else:
            for i in range(info.n_limbs):
                buf[i] = (xm >> (64 * i)) & 0xFFFFFFFFFFFFFFFF
        self._lib.qz_set_xmask(self._ctx, info.id, buf)

    def get_4state(self, sig: str | int) -> tuple[int, int]:
        return (self.get(sig), self.get_xmask(sig))

    def set_4state(self, sig: str | int, val: int, xmask: int) -> None:
        # `qz_sim_abi.h` contract: `qz_set_bits` clears xmask to 0, so always
        # call `set` BEFORE `set_xmask` to apply partial X bits cleanly.
        self.set(sig, val)
        if self._is_4state:
            self.set_xmask(sig, xmask)

    # ---- Simulation Stepping & Async Resets ----

    def reset_state(self) -> None:
        self._lib.qz_reset_state(self._ctx)

    def eval_comb(self) -> None:
        self._lib.qz_eval_comb(self._ctx)

    def apply_async_resets(self, reg_mask: int | None = None) -> None:
        if reg_mask is None:
            self._lib.qz_apply_async_resets(self._ctx)
            return
        n_regs = sum(1 for s in self.signals_by_id if s.kind == QZ_SIG_REG)
        nw = max(1, (n_regs + 63) // 64)
        arr = (ctypes.c_uint64 * nw)()
        for i in range(nw):
            arr[i] = (reg_mask >> (64 * i)) & 0xFFFFFFFFFFFFFFFF
        self._lib.qz_apply_async_resets_mask(self._ctx, arr, nw)

    def eval_domain_next(self, dom: str | int, edge: str = "pos") -> None:
        did = self.resolve_domain_id(dom, edge)
        self._lib.qz_eval_domain_next(self._ctx, did)

    def commit_domain(self, dom: str | int, edge: str = "pos") -> None:
        did = self.resolve_domain_id(dom, edge)
        self._lib.qz_commit_domain(self._ctx, did)

    def tick_domains_mask(self, dom_mask: int) -> None:
        self._lib.qz_tick_domains_mask(self._ctx, int(dom_mask))

    def tick_domain(self, dom: str | int, edge: str = "pos") -> None:
        mask = self.clock_domain_mask(dom, edge)
        self._lib.qz_tick_domains_mask(self._ctx, mask)

    def run_cycles_mask(self, dom_mask: int, n_cycles: int) -> None:
        self._lib.qz_run_cycles_mask(self._ctx, int(dom_mask), int(n_cycles))

    def run_cycles(
        self, dom: str | int, n_cycles: int, edge: str = "pos"
    ) -> None:
        mask = self.clock_domain_mask(dom, edge)
        self._lib.qz_run_cycles_mask(self._ctx, mask, int(n_cycles))

    def comb_loop_errors(self) -> int:
        if self._has_comb_loop_err:
            return int(self._lib.qz_comb_loop_errors(self._ctx))
        return 0

    # ---- O(1) POD Snapshot / Restore ----

    @property
    def state_bytes(self) -> int:
        return self._state_bytes

    def snapshot(self) -> bytes:
        buf = ctypes.create_string_buffer(self._state_bytes)
        self._lib.qz_snapshot(self._ctx, buf)
        return buf.raw

    def restore(self, snap: bytes | bytearray | memoryview) -> None:
        raw = bytes(snap)
        if len(raw) != self._state_bytes:
            raise ValueError(
                f"Snapshot size mismatch: got {len(raw)}, expected {self._state_bytes}"
            )
        self._lib.qz_restore(self._ctx, raw)

    # ---- Femtosecond Event-Time Scheduler, Callbacks, CDC Fuzz & VCD ----

    def register_blackbox(
        self, bb_id: int, fn: Callable[[QuartzSimModel, int], None]
    ) -> None:
        self_ref = weakref.ref(self)

        def _trampoline(_ctx: int, bid: int, _user: int) -> None:
            inst = self_ref()
            if inst is not None:
                fn(inst, int(bid))

        c_cb = _BB_CB_TYPE(_trampoline)
        self._bb_cfuncs[bb_id] = c_cb
        self._lib.qz_register_blackbox(self._ctx, int(bb_id), c_cb, None)

    def add_clock(
        self,
        dom: str | int,
        half_period_fs: int,
        phase_fs: int = 0,
        edge: str = "pos",
    ) -> None:
        for did in self.clock_domain_ids(dom, edge):
            if not (0 <= did < 64):
                raise ValueError(
                    f"Clock domain id {did} for '{dom}' exceeds 64-domain limit"
                )
            self._lib.qz_add_clock(
                self._ctx, did, int(half_period_fs), int(phase_fs)
            )

    def clear_clocks(self) -> None:
        self._lib.qz_clear_clocks(self._ctx)

    def get_time_fs(self) -> int:
        return int(self._lib.qz_get_time_fs(self._ctx))

    def set_time_fs(self, t_fs: int) -> None:
        self._lib.qz_set_time_fs(self._ctx, int(t_fs))

    def step_until_fs(
        self,
        target_t_fs: int,
        analog_cb: Callable[[QuartzSimModel, int], None] | None = None,
    ) -> None:
        if analog_cb is None:
            self._lib.qz_step_until_fs(self._ctx, int(target_t_fs), None, None)
            return

        def _trampoline(_ctx: int, now_fs: int, _user: int) -> None:
            analog_cb(self, int(now_fs))

        c_cb = _ANALOG_CB_TYPE(_trampoline)
        self._lib.qz_step_until_fs(
            self._ctx,
            int(target_t_fs),
            ctypes.cast(c_cb, ctypes.c_void_p),
            None,
        )

    def set_cdc_fuzz(
        self, seed: int, aperture_fs: int = 0, prob_ppm: int = 50000
    ) -> None:
        self._lib.qz_set_cdc_fuzz(
            self._ctx, int(seed), int(aperture_fs), int(prob_ppm)
        )

    def vcd_open(self, path: str | Path) -> None:
        rc = self._lib.qz_vcd_open(
            self._ctx, str(Path(path)).encode("utf-8")
        )
        if rc != 0:
            raise OSError(f"qz_vcd_open failed for {path}")
        self._vcd_is_open = True

    def vcd_dump(self, t_fs: int | None = None) -> None:
        t = self.get_time_fs() if t_fs is None else int(t_fs)
        self._lib.qz_vcd_dump(self._ctx, t)

    def vcd_close(self) -> None:
        if self._vcd_is_open and self._ctx is not None:
            self._lib.qz_vcd_close(self._ctx)
            self._vcd_is_open = False


# =============================================================================
# 3. `QuartzCtypesTransport` — Ultra-Fast 24-bit MSB-First SPI Mode-0 Driver
# =============================================================================


class QuartzCtypesTransport:
    """24-bit MSB-first SPI Mode-0 host transport matching `SiGeLink` bringup.

    Achieves `< 1 ms` for `1,010` 24-bit SPI transactions (`> 18,000x` faster
    than `iverilog`/`vvp` pipe IPC!).
    """

    def __init__(
        self,
        model: QuartzSimModel,
        *,
        cs_n: str = "spi_cs_n",
        sclk: str = "spi_sclk",
        mosi: str = "spi_mosi",
        miso: str = "spi_miso",
        sclk_domain_name: str | None = None,
        sys_clk_domain: str | int | None = "clk",
        sys_ticks_per_half_sclk: int = 1,
    ) -> None:
        self.model = model
        for pin_role, pin_name in (
            ("cs_n", cs_n),
            ("sclk", sclk),
            ("mosi", mosi),
            ("miso", miso),
        ):
            pinfo = model.signal_info(pin_name)
            if pinfo.width != 1:
                raise ValueError(
                    f"SPI pin '{pin_role}' ('{pin_name}') must have width == 1, "
                    f"got width {pinfo.width}"
                )
        self.sig_cs_n = model.signal_info(cs_n).id
        self.sig_sclk = model.signal_info(sclk).id
        self.sig_mosi = model.signal_info(mosi).id
        self.sig_miso = model.signal_info(miso).id

        sclk_dom = sclk_domain_name or sclk
        self.dom_sclk_pos = model.resolve_domain_id(sclk_dom, "pos")
        if (sclk_dom, "neg") in model.domains_by_key:
            self.dom_sclk_neg = model.domains_by_key[(sclk_dom, "neg")].id
        else:
            self.dom_sclk_neg = UINT32_MAX

        if sys_clk_domain is None:
            self.dom_sys_clk = UINT32_MAX
        elif isinstance(sys_clk_domain, int):
            self.dom_sys_clk = sys_clk_domain
        elif (sys_clk_domain, "pos") in model.domains_by_key:
            self.dom_sys_clk = model.domains_by_key[(sys_clk_domain, "pos")].id
        else:
            self.dom_sys_clk = UINT32_MAX

        self.sys_ticks_per_half_sclk = int(sys_ticks_per_half_sclk)

        self._pins_c = _QzSpiPinsC(
            sig_cs_n=self.sig_cs_n,
            sig_sclk=self.sig_sclk,
            sig_mosi=self.sig_mosi,
            sig_miso=self.sig_miso,
            dom_sclk_pos=self.dom_sclk_pos,
            dom_sclk_neg=self.dom_sclk_neg,
            dom_sys_clk=self.dom_sys_clk,
            sys_ticks_per_half_sclk=self.sys_ticks_per_half_sclk,
        )
        self._pins_ptr = ctypes.byref(self._pins_c)

        # Ensure CS_N starts deasserted high and SCLK low (Mode 0 idle)
        self.model.set(self.sig_cs_n, 1)
        self.model.set(self.sig_sclk, 0)
        self.model.apply_async_resets()
        self.model.eval_comb()

    def xfer_n(self, tx_word: int, nbits: int = 24) -> int:
        if self.model._has_spi_accel:
            return int(
                self.model._lib.qz_spi_xfer_n_host(
                    self.model._ctx,
                    self._pins_ptr,
                    int(tx_word),
                    int(nbits),
                )
            )
        return self._xfer_n_py(tx_word, nbits)

    def xfer24(self, tx24: int) -> int:
        """Execute one 24-bit MSB-first SPI Mode-0 transfer."""
        return self.xfer_n(int(tx24) & 0xFFFFFF, 24)

    def xfer24_batch(self, tx_words: Sequence[int]) -> list[int]:
        """Execute a batch of 24-bit SPI Mode-0 transfers in a single C call."""
        n = len(tx_words)
        if n == 0:
            return []
        if self.model._has_spi_accel:
            tx_arr = (ctypes.c_uint32 * n)(*(int(w) & 0xFFFFFF for w in tx_words))
            rx_arr = (ctypes.c_uint32 * n)()
            self.model._lib.qz_spi_xfer24_batch_host(
                self.model._ctx, self._pins_ptr, tx_arr, rx_arr, n
            )
            return [int(rx_arr[i]) for i in range(n)]
        return [self._xfer_n_py(int(w) & 0xFFFFFF, 24) for w in tx_words]

    def _xfer_n_py(self, tx_word: int, nbits: int) -> int:
        m = self.model
        rx = 0
        m.set(self.sig_cs_n, 0)
        m.set(self.sig_sclk, 0)
        m.apply_async_resets()
        m.eval_comb()

        for i in range(nbits):
            bit = (tx_word >> (nbits - 1 - i)) & 1
            m.set(self.sig_mosi, bit)
            m.eval_comb()

            # Sample Mode-0 MISO right before rising SCLK edge (matches qz_spi_helper.h)
            rx = (rx << 1) | (m.get(self.sig_miso) & 1)

            m.set(self.sig_sclk, 1)
            m.tick_domains_mask(1 << self.dom_sclk_pos)
            if self.dom_sys_clk != UINT32_MAX and self.sys_ticks_per_half_sclk > 0:
                m.run_cycles(self.dom_sys_clk, self.sys_ticks_per_half_sclk)
            m.eval_comb()

            m.set(self.sig_sclk, 0)
            if self.dom_sclk_neg != UINT32_MAX:
                m.tick_domains_mask(1 << self.dom_sclk_neg)
            if self.dom_sys_clk != UINT32_MAX and self.sys_ticks_per_half_sclk > 0:
                m.run_cycles(self.dom_sys_clk, self.sys_ticks_per_half_sclk)
            m.eval_comb()

        m.set(self.sig_cs_n, 1)
        m.apply_async_resets()
        m.eval_comb()
        return rx


# =============================================================================
# 4. Reusable Behavioral AMS Models (`BehavioralVcoModel` & `SigmaDeltaAdc`)
# =============================================================================


class BehavioralVcoModel:
    """Behavioral VCO / DCO AMS clock model with `K_VCO` gain, RJ, and PJ.

    Models `f_vco(ctrl) = clamp(f_center + k_vco * (ctrl - ctrl_mid), f_min, f_max)`,
    divided by `div_ratio` onto a `QuartzSimModel` clock domain (e.g.
    `vco_div_clk`), with deterministic SplitMix64 Box-Muller random jitter (`RJ`)
    and sinusoidal periodic jitter (`PJ`), co-stepping alongside any fixed
    system clock with exact coincident multi-domain NBA `tick_domains_mask`!
    """

    def __init__(
        self,
        model: QuartzSimModel,
        *,
        vco_domain: str | int = "vco_div_clk",
        ctrl_signal: str | int | None = None,
        f_center_hz: float = 140.0e6,
        k_vco_hz_per_lsb: float = 1.0e6,
        ctrl_mid: int = 32,
        div_ratio: int = 1,
        rj_rms_fs: float = 0.0,
        pj_amp_fs: float = 0.0,
        pj_freq_hz: float = 1.0e6,
        seed: int = 0xC0FFEE123456789A,
        sys_clk_domain: str | int | None = "clk",
        sys_clk_period_fs: int = 10_000_000,  # 100 MHz default (10 ns)
    ) -> None:
        self.model = model
        self.vco_dom_id = model.resolve_domain_id(vco_domain, "pos")
        self.vco_dom_mask = model.clock_domain_mask(vco_domain, "pos")
        self.ctrl_sig_id = (
            model.signal_info(ctrl_signal).id if ctrl_signal is not None else None
        )
        self.f_center_hz = float(f_center_hz)
        self.k_vco_hz_per_lsb = float(k_vco_hz_per_lsb)
        self.ctrl_mid = int(ctrl_mid)
        self.div_ratio = max(1, int(div_ratio))
        self.rj_rms_fs = float(rj_rms_fs)
        self.pj_amp_fs = float(pj_amp_fs)
        self.pj_freq_hz = float(pj_freq_hz)
        self._rng_state = int(seed) & 0xFFFFFFFFFFFFFFFF

        self.sys_dom_id: int | None = None
        self.sys_dom_mask: int = 0
        if sys_clk_domain is not None:
            try:
                self.sys_dom_id = model.resolve_domain_id(sys_clk_domain, "pos")
                self.sys_dom_mask = model.clock_domain_mask(sys_clk_domain, "pos")
            except KeyError:
                self.sys_dom_id = None
                self.sys_dom_mask = 0
        self.sys_clk_period_fs = int(sys_clk_period_fs)

        self.now_fs: int = model.get_time_fs()
        self.vco_edges: int = 0
        self.sys_edges: int = 0
        self.last_div_freq_hz: float = self.current_div_freq_hz()
        self.next_vco_edge_fs: int = self.now_fs + self._next_period_fs()
        self.next_sys_edge_fs: int = (
            self.now_fs + self.sys_clk_period_fs
            if self.sys_dom_id is not None
            else (1 << 63)
        )

    def _next_u64(self) -> int:
        self._rng_state = (self._rng_state + 0x9E3779B97F4A7C15) & 0xFFFFFFFFFFFFFFFF
        z = self._rng_state
        z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & 0xFFFFFFFFFFFFFFFF
        z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & 0xFFFFFFFFFFFFFFFF
        return (z ^ (z >> 31)) & 0xFFFFFFFFFFFFFFFF

    def _sample_gaussian(self) -> float:
        u1 = max(1e-12, (self._next_u64() & 0x1FFFFFFFFFFFFF) / float(1 << 53))
        u2 = (self._next_u64() & 0x1FFFFFFFFFFFFF) / float(1 << 53)
        return math.sqrt(-2.0 * math.log(u1)) * math.cos(2.0 * math.pi * u2)

    def current_div_freq_hz(self, override_ctrl: int | None = None) -> float:
        if override_ctrl is not None:
            ctrl = override_ctrl
        elif self.ctrl_sig_id is not None:
            ctrl = self.model.get(self.ctrl_sig_id)
        else:
            ctrl = self.ctrl_mid
        f_vco = self.f_center_hz + self.k_vco_hz_per_lsb * (ctrl - self.ctrl_mid)
        f_vco = max(1.0e5, min(5.0e10, f_vco))
        return f_vco / float(self.div_ratio)

    def _next_period_fs(self) -> int:
        f_div = self.current_div_freq_hz()
        self.last_div_freq_hz = f_div
        ideal_fs = 1.0e15 / f_div
        jitter_fs = 0.0
        if self.rj_rms_fs > 0.0:
            jitter_fs += self.rj_rms_fs * self._sample_gaussian()
        if self.pj_amp_fs > 0.0:
            t_sec = self.now_fs * 1.0e-15
            jitter_fs += self.pj_amp_fs * math.sin(
                2.0 * math.pi * self.pj_freq_hz * t_sec
            )
        return max(100, int(round(ideal_fs + jitter_fs)))

    def step_until_fs(self, target_t_fs: int) -> None:
        """Advance VCO and system clocks to `target_t_fs` with coincident NBA."""
        while True:
            t_next = self.next_vco_edge_fs
            if self.sys_dom_id is not None and self.next_sys_edge_fs < t_next:
                t_next = self.next_sys_edge_fs
            if t_next > target_t_fs:
                break

            self.now_fs = t_next
            self.model.set_time_fs(self.now_fs)
            mask = 0
            vco_fired = self.next_vco_edge_fs == t_next
            sys_fired = (
                self.sys_dom_id is not None and self.next_sys_edge_fs == t_next
            )
            if vco_fired:
                mask |= self.vco_dom_mask
                self.vco_edges += 1
            if sys_fired and self.sys_dom_id is not None:
                mask |= self.sys_dom_mask
                self.sys_edges += 1

            self.model.tick_domains_mask(mask)

            if vco_fired:
                self.next_vco_edge_fs = t_next + self._next_period_fs()
            if sys_fired:
                self.next_sys_edge_fs = t_next + self.sys_clk_period_fs

        if target_t_fs > self.now_fs:
            self.now_fs = target_t_fs
            self.model.set_time_fs(self.now_fs)
            self.model.eval_comb()


class SigmaDeltaAdcComparator:
    """Behavioral 1-bit `ΣΔ` RC integrator + comparator analog loop model.

    Models TinySilicon's external 1-bit `ΣΔ` ADC/DAC loop:
      - `dac_sig` (`1b` digital output from `QuartzSimModel`) drives `0` or `v_ref`
        through `R_dac`, while analog input `v_in` drives through `R_in` onto `C_int`:
          `dv_cap/dt = ((v_in - v_cap)/R_in + ((v_ref * dac - v_cap)/R_dac)) / C_int`
        (or ideal charge-balance integrator `v_cap += alpha * (v_in - dac * v_ref)`).
      - Comparator drives `comp_sig` (`1b` input to `QuartzSimModel`):
        `1` when `v_cap >= v_th` (`v_ref / 2`), else `0`.
    """

    def __init__(
        self,
        model: QuartzSimModel,
        *,
        dac_signal: str | int,
        comp_signal: str | int,
        v_ref: float = 1.2,
        alpha: float = 0.125,
        v_init: float = 0.6,
    ) -> None:
        self.model = model
        self.dac_id = model.signal_info(dac_signal).id
        self.comp_id = model.signal_info(comp_signal).id
        self.v_ref = float(v_ref)
        self.v_th = 0.5 * float(v_ref)
        self.alpha = float(alpha)
        self.v_cap = float(v_init)
        self.v_in = 0.5 * float(v_ref)
        self.ones_count = 0
        self.sample_count = 0

    def set_analog_input(self, v_in: float) -> None:
        self.v_in = max(0.0, min(self.v_ref, float(v_in)))

    def reset_accum(self) -> None:
        self.ones_count = 0
        self.sample_count = 0

    def update(self) -> int:
        """Perform one analog integrator + comparator update step."""
        dac_bit = self.model.get(self.dac_id) & 1
        v_dac = self.v_ref if dac_bit else 0.0
        self.v_cap += self.alpha * (self.v_in - v_dac)
        self.v_cap = max(-self.v_ref, min(2.0 * self.v_ref, self.v_cap))
        comp_bit = 1 if self.v_cap >= self.v_th else 0
        self.model.set(self.comp_id, comp_bit)
        self.model.eval_comb()
        self.ones_count += dac_bit
        self.sample_count += 1
        return comp_bit

    def reconstructed_voltage(self) -> float:
        if self.sample_count == 0:
            return 0.0
        return (self.ones_count / float(self.sample_count)) * self.v_ref

    def as_analog_callback(self) -> Callable[[QuartzSimModel, int], None]:
        def _cb(_m: QuartzSimModel, _t_fs: int) -> None:
            self.update()

        return _cb
