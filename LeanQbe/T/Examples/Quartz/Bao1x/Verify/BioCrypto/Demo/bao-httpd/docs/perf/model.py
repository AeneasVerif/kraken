#!/usr/bin/env python3
"""
Baochip-1x (bao-httpd) End-to-End Capacity, Bottleneck & Latency Simulator.

Models the full Baochip-1x HTTPS webserver (350 MHz VexRiscv + 4x 700 MHz BIO +
SCE HW crypto + 2 MiB SRAM / 4 MiB RRAM + USB-HS / SPI W5500 transport) under
Hacker News front-page, burst, heavy-asset, and Slowloris traffic profiles.

Provides:
  1. Analytical multi-resource bottleneck & queueing bounds (CPU, BIO, SCE PKE,
     Network Link TX+RX, and SRAM Connection Pool via Little's Law).
  2. Causally-faithful multi-resource Discrete-Event Simulator (DES) with
     independent FIFO queues for VexRiscv CPU, BIO coprocessor, SCE PKE, and
     Network Link, finite SRAM connection slots, finite TLS handshake queue Q,
     ephemeral X25519 keypool with idle/batch refill, adaptive keep-alive, and
     Slowloris defense.
  3. Full parameter override via `--measured-json` so Wave 2 measured numbers
     from SA-2A, SA-2B, SA-4, SA-5, SA-7 plug straight in.
"""

from __future__ import annotations

import argparse
from collections import deque
from dataclasses import dataclass, asdict
import heapq
import json
import math
import random
import sys
from typing import Callable, Deque, Dict, List, Optional, Tuple


# ---------------------------------------------------------------------------
# Hardware & Measured Parameters (overrideable via --measured-json)
# ---------------------------------------------------------------------------

@dataclass
class HardwareParams:
    """Measured / RTL-grounded hardware & software parameters for Baochip-1x."""

    # Clocks
    vexriscv_mhz: float = 350.0
    bio_mhz: float = 700.0

    # Memory budgets (KiB)
    sram_total_kb: float = 2048.0
    rram_total_kb: float = 4096.0

    # Fixed SRAM overhead (KiB): kernel/runtime + static BSS + DMA rings + scratch + headroom
    sram_os_runtime_kb: float = 256.0
    sram_static_tls_acme_kb: float = 96.0
    sram_net_dma_rings_kb: float = 64.0
    sram_headroom_kb: float = 192.0
    sram_hs_scratch_kb: float = 64.0
    # Remaining SRAM for active TLS+TCP conn pool (with 16 KiB ephemeral pool):
    # 2048 - 256 - 96 - 64 - 192 - 64 - 16 = 1360 KiB
    #   rustls   @ 14.8 KiB/conn =>  91 max conns
    #   tls-slim @  6.8 KiB/conn => 200 max conns

    # RRAM footprints (KiB)
    rram_firmware_rustls_kb: float = 580.0
    rram_firmware_tls_slim_kb: float = 240.0
    rram_bio_blobs_kb: float = 52.0  # x25519_4bio (15.5) + ed25519_4bio (19.5) + p256_4bio (~17)

    # Per-connection SRAM footprint (KiB, including smoltcp RX/TX rings)
    # SA-4 / SA-5 Wave 2 measured overrides plug directly here:
    conn_ram_rustls_kb: float = 14.8     # ~10.8 KiB rustls ServerConnection + 4.0 KiB smoltcp rings
    conn_ram_tls_slim_kb: float = 6.8    # ~2.8 KiB tls-slim state + 4.0 KiB smoltcp rings

    # BIO crypto cycle counts from bao1x_crypto_manifest.json (Verilated bio_sim)
    bio_x25519_1core_cycles: int = 7_303_327        # 10.433 ms @ 700 MHz
    bio_x25519_3core_cycles: int = 2_482_149        #  3.546 ms @ 700 MHz
    bio_x25519_4core_cycles: int = 1_979_013        #  2.827 ms @ 700 MHz
    bio_ed25519_1core_cycles: int = 2_574_549       #  3.678 ms @ 700 MHz
    bio_ed25519_3core_cycles: int = 648_122         #  0.926 ms @ 700 MHz
    bio_ed25519_4core_phase_a_cycles: int = 541_483 #  0.774 ms @ 700 MHz (fixed-base R = r*B)
    bio_ed25519_4core_combined_cycles: int = 548_348 # 0.783 ms @ 700 MHz (full Ed25519 sign)
    bio_imem_reload_ms: float = 0.060               # ~15.5 KiB over APB @ pclk (~45-60 us)
    bio_fifo_dispatch_cpu_ms: float = 0.020         # VexRiscv MMIO FIFO push/pop overhead

    # P-256 ECDSA signing latency (ms) — SA-2A / SA-2B measured overrides
    sce_pke_p256_sign_ms: float = 2.50              # Hardware SCE PKE (runs in parallel with BIO!)
    sce_pke_dispatch_cpu_ms: float = 0.10           # VexRiscv MMIO setup/poll overhead
    bio_p256_4core_sign_ms: float = 1.80            # 4-core BIO P-256 fixed-base comb sign (shares BIO)
    sw_vexriscv_p256_sign_ms: float = 15.00         # Pure SW Rust p256 on 350 MHz RV32IMAC (blocks CPU!)

    # Symmetric crypto + TLS transcript CPU cost on 350 MHz VexRiscv (ms)
    cpu_tls_hs_parse_rustls_ms: float = 0.85        # rustls ClientHello/flight state machine
    cpu_tls_hs_parse_slim_ms: float = 0.35          # tls-slim zero-copy state machine
    cpu_tls_hs_resume_ratio: float = 0.48           # resumed HS CPU fraction vs full HS
    cpu_hkdf_sha256_sce_ms: float = 0.12            # TLS 1.3 key schedule with SCE SHA-256
    cpu_hkdf_sha256_sw_ms: float = 0.38             # TLS 1.3 key schedule in pure SW
    cpu_aead_per_kb_sce_ms: float = 0.009           # SCE HW AES-128-GCM DMA/MMIO (~9 us/KB)
    cpu_aead_per_kb_sw_ms: float = 0.120            # SW ChaCha20-Poly1305 on 350 MHz RV32IMAC (~120 us/KB)
    cpu_http_req_parse_ms: float = 0.080            # HTTP/1.1 parse + pre-compressed RRAM lookup

    # smoltcp TCP/IP CPU overhead per Ethernet packet (ms)
    cpu_smoltcp_per_pkt_ms: float = 0.028           # ~9,800 cycles @ 350 MHz per segment

    # Transport link specs: effective sustained aggregate (TX+RX) Mbps, extra driver CPU ms/pkt, bridge RTT ms
    link_usb_ncm_mbps: float = 180.0
    link_usb_ncm_cpu_pkt_ms: float = 0.010
    link_usb_ncm_rtt_ms: float = 0.35

    link_usb_ecm_mbps: float = 120.0
    link_usb_ecm_cpu_pkt_ms: float = 0.018
    link_usb_ecm_rtt_ms: float = 0.50

    link_usb_acm_mbps: float = 32.0                 # USB-HS CDC-ACM framed (COBS/SLIP + host TTY bridge)
    link_usb_acm_cpu_pkt_ms: float = 0.055
    link_usb_acm_rtt_ms: float = 1.40

    link_w5500_25mhz_mbps: float = 17.5             # 25 MHz half-duplex SPI MACRAW (~70% wire eff.)
    link_w5500_25mhz_cpu_pkt_ms: float = 0.042
    link_w5500_25mhz_rtt_ms: float = 0.80

    link_w5500_36mhz_mbps: float = 25.2             # 36 MHz half-duplex SPI MACRAW (~70% wire eff.)
    link_w5500_36mhz_cpu_pkt_ms: float = 0.036
    link_w5500_36mhz_rtt_ms: float = 0.65

    # Network / protocol constants
    mss_bytes: int = 1460
    pkt_framing_bytes: int = 66                     # Eth(14)+IP(20)+TCP(32 w/ timestamps)
    tls_full_hs_server_bytes: int = 2850            # SH + EE + ECDSA P-256 leaf+interm cert (~2.2KB) + CV + Fin
    tls_resume_hs_server_bytes: int = 390           # SH + EE + Fin (no cert chain!)
    tls_hs_client_bytes: int = 750                  # SYN + ClientHello + Fin + ACKs
    http_req_bytes: int = 450
    http_resp_hdr_bytes: int = 240
    wan_rtt_ms: float = 40.0                        # Median internet client RTT

    @property
    def x25519_1bio_ms(self) -> float:
        return self.bio_x25519_1core_cycles / (self.bio_mhz * 1e3)

    @property
    def x25519_3bio_ms(self) -> float:
        return self.bio_x25519_3core_cycles / (self.bio_mhz * 1e3)

    @property
    def x25519_4bio_ms(self) -> float:
        return self.bio_x25519_4core_cycles / (self.bio_mhz * 1e3)

    @property
    def ed25519_1bio_ms(self) -> float:
        return self.bio_ed25519_1core_cycles / (self.bio_mhz * 1e3)

    @property
    def ed25519_3bio_ms(self) -> float:
        return self.bio_ed25519_3core_cycles / (self.bio_mhz * 1e3)

    @property
    def ed25519_4bio_phase_a_ms(self) -> float:
        return self.bio_ed25519_4core_phase_a_cycles / (self.bio_mhz * 1e3)

    @property
    def ed25519_4bio_ms(self) -> float:
        return self.bio_ed25519_4core_combined_cycles / (self.bio_mhz * 1e3)

    def link_spec(self, transport: str) -> Tuple[float, float, float]:
        mapping = {
            "usb_ncm": (self.link_usb_ncm_mbps, self.link_usb_ncm_cpu_pkt_ms, self.link_usb_ncm_rtt_ms),
            "usb_ecm": (self.link_usb_ecm_mbps, self.link_usb_ecm_cpu_pkt_ms, self.link_usb_ecm_rtt_ms),
            "usb_acm": (self.link_usb_acm_mbps, self.link_usb_acm_cpu_pkt_ms, self.link_usb_acm_rtt_ms),
            "w5500_25": (self.link_w5500_25mhz_mbps, self.link_w5500_25mhz_cpu_pkt_ms, self.link_w5500_25mhz_rtt_ms),
            "w5500_36": (self.link_w5500_36mhz_mbps, self.link_w5500_36mhz_cpu_pkt_ms, self.link_w5500_36mhz_rtt_ms),
        }
        if transport not in mapping:
            raise ValueError(f"Unknown transport: {transport}")
        return mapping[transport]

    @classmethod
    def from_json(cls, path: str) -> "HardwareParams":
        with open(path, "r", encoding="utf-8") as f:
            data = json.load(f)
        base = asdict(cls())
        unknown = [k for k in data if k not in base and not k.startswith("_")]
        if unknown:
            print(f"[warn] Ignoring unknown fields in {path}: {unknown}", file=sys.stderr)
        for k, v in data.items():
            if k in base:
                base[k] = v
        return cls(**base)


# ---------------------------------------------------------------------------
# Design Configuration & Traffic Profiles
# ---------------------------------------------------------------------------

@dataclass
class DesignConfig:
    name: str
    tls_stack: str = "tls_slim"             # "rustls" | "tls_slim"
    transport: str = "usb_ncm"              # "usb_ncm" | "usb_ecm" | "usb_acm" | "w5500_25" | "w5500_36"
    x25519_mode: str = "x25519_4bio"        # "x25519_4bio" | "x25519_1bio"
    keygen_mode: str = "pool_ed25519_fb"    # "online_x25519" | "pool_x25519" | "pool_ed25519_fb"
    ephemeral_pool_size: int = 256          # 256 * 64B = 16 KiB SRAM
    sign_backend: str = "sce_pke"           # "sce_pke" | "bio_p256" | "sw_p256" | "bio_ed25519"
    sce_sym_offload: bool = True            # True = SCE AES-GCM + SHA-256, False = SW ChaCha20 + SHA-256
    resume_rate: float = 0.30               # 0.0, 0.30, 0.60 (TLS 1.3 session ticket resumption)
    psk_mode: str = "psk_dhe_ke"            # "psk_dhe_ke" (browsers, keeps X25519) | "psk_ke" (skips X25519)
    hs_queue_limit: int = 32                # Q = 16, 32, 64
    adaptive_keepalive: bool = True         # True = adaptive KA + Slowloris eviction; False = static KA
    static_keepalive_s: float = 5.0         # Used when adaptive_keepalive=False
    ka_low_util_s: float = 5.0
    ka_mid_util_s: float = 1.0
    slowloris_evict_s: float = 1.0          # Header/handshake stall timeout when adaptive_keepalive=True
    max_stalled_frac: float = 0.15          # Cap on stalled slots under adaptive defense

    def usable_conn_sram_kb(self, hw: HardwareParams) -> float:
        pool_kb = (self.ephemeral_pool_size * 64.0) / 1024.0 if self.keygen_mode != "online_x25519" else 0.0
        fixed = (
            hw.sram_os_runtime_kb
            + hw.sram_static_tls_acme_kb
            + hw.sram_net_dma_rings_kb
            + hw.sram_headroom_kb
            + hw.sram_hs_scratch_kb
            + pool_kb
        )
        return max(0.0, hw.sram_total_kb - fixed)

    def conn_ram_kb(self, hw: HardwareParams) -> float:
        return hw.conn_ram_rustls_kb if self.tls_stack == "rustls" else hw.conn_ram_tls_slim_kb

    def max_conns(self, hw: HardwareParams) -> int:
        return max(1, int(self.usable_conn_sram_kb(hw) // self.conn_ram_kb(hw)))

    def rram_used_kb(self, hw: HardwareParams, page_bytes: int = 10240) -> float:
        fw = hw.rram_firmware_rustls_kb if self.tls_stack == "rustls" else hw.rram_firmware_tls_slim_kb
        return fw + hw.rram_bio_blobs_kb + (page_bytes / 1024.0) + 16.0


@dataclass
class TrafficProfile:
    id: str
    label: str
    page_views_rps: float              # Legitimate page views per second
    requests_per_page: int             # 1 for inlined Brotli; 6 for heavy-asset anti-pattern
    total_page_bytes: int              # 10_240 for inlined Brotli; 122_880 for heavy-asset
    new_tls_frac: float                # Fraction of page views requiring new TLS handshake(s)
    parallel_conns_on_new: int = 1     # Browser parallel TLS conns opened on a new page view
    slowloris_tabs: int = 0            # Concurrent stuck mobile/attacker tabs
    slowloris_hold_s: float = 30.0     # Hold duration if un-evicted
    burst_duration_s: float = 20.0     # Simulation duration (seconds)

    @property
    def total_http_rps(self) -> float:
        return self.page_views_rps * self.requests_per_page

    @property
    def bytes_per_request(self) -> int:
        return self.total_page_bytes // self.requests_per_page


def default_profiles() -> Dict[str, TrafficProfile]:
    return {
        "normal_hn": TrafficProfile(
            id="normal_hn",
            label="Normal HN #1 (100 RPS, 40% new TLS, 10 KB Brotli)",
            page_views_rps=100.0,
            requests_per_page=1,
            total_page_bytes=10 * 1024,
            new_tls_frac=0.40,
            parallel_conns_on_new=1,
            slowloris_tabs=0,
            burst_duration_s=20.0,
        ),
        "severe_burst": TrafficProfile(
            id="severe_burst",
            label="Severe HN + Twitter Burst (300 RPS, 60% new TLS, 10 KB)",
            page_views_rps=300.0,
            requests_per_page=1,
            total_page_bytes=10 * 1024,
            new_tls_frac=0.60,
            parallel_conns_on_new=1,
            slowloris_tabs=0,
            burst_duration_s=20.0,
        ),
        "heavy_assets": TrafficProfile(
            id="heavy_assets",
            label="Heavy-Asset Anti-Pattern (100 views/s x 6 reqs, 120 KB)",
            page_views_rps=100.0,
            requests_per_page=6,
            total_page_bytes=120 * 1024,
            new_tls_frac=0.40,
            # HTTP/1.1 browser opens 4 parallel TLS connections for HTML+CSS+JS+img+font
            parallel_conns_on_new=4,
            slowloris_tabs=0,
            burst_duration_s=15.0,
        ),
        "slowloris_hn": TrafficProfile(
            id="slowloris_hn",
            label="Slowloris + HN Flood (100 stuck tabs + 150 RPS legit)",
            page_views_rps=150.0,
            requests_per_page=1,
            total_page_bytes=10 * 1024,
            new_tls_frac=0.40,
            parallel_conns_on_new=1,
            slowloris_tabs=100,
            slowloris_hold_s=30.0,
            burst_duration_s=20.0,
        ),
    }


# ---------------------------------------------------------------------------
# Per-Event Cost Calculator (shared by Analytical Model & DES)
# ---------------------------------------------------------------------------

@dataclass
class OpCosts:
    hs_full_bio_ms: float
    hs_full_bio_refill_ms: float
    hs_full_sce_pke_ms: float
    hs_full_cpu_ms: float
    hs_full_link_ms: float
    hs_full_wire_bytes: int

    hs_resume_bio_ms: float
    hs_resume_bio_refill_ms: float
    hs_resume_sce_pke_ms: float
    hs_resume_cpu_ms: float
    hs_resume_link_ms: float
    hs_resume_wire_bytes: int

    req_cpu_ms: float
    req_link_ms: float
    req_wire_bytes: int
    req_tx_rtts: int


def compute_op_costs(hw: HardwareParams, cfg: DesignConfig, prof: TrafficProfile) -> OpCosts:
    eff_mbps, drv_cpu_pkt_ms, _ = hw.link_spec(cfg.transport)
    bytes_per_ms = (eff_mbps * 1e6 / 8.0) / 1000.0
    cpu_per_pkt = hw.cpu_smoltcp_per_pkt_ms + drv_cpu_pkt_ms

    # X25519 ECDHE cost on BIO
    x25519_ms = hw.x25519_4bio_ms if cfg.x25519_mode == "x25519_4bio" else hw.x25519_1bio_ms

    # Ephemeral keygen refill cost on BIO
    if cfg.keygen_mode == "online_x25519":
        keygen_online_ms = x25519_ms
        keygen_refill_ms = 0.0
        keygen_cpu_ms = hw.bio_fifo_dispatch_cpu_ms
    elif cfg.keygen_mode == "pool_x25519":
        keygen_online_ms = 0.0
        keygen_refill_ms = x25519_ms
        keygen_cpu_ms = 0.0
    elif cfg.keygen_mode == "pool_ed25519_fb":
        # Fixed-base Ed25519 R=k*B (0.774 ms) + birational u=(1+y)/(1-y) (~0.04 ms CPU)
        # Batched in groups of 32 => IMEM reload amortizes to 0.06/32 = 0.002 ms/key
        keygen_online_ms = 0.0
        keygen_refill_ms = hw.ed25519_4bio_phase_a_ms + (hw.bio_imem_reload_ms / 32.0)
        keygen_cpu_ms = 0.040
    else:
        raise ValueError(f"Unknown keygen_mode: {cfg.keygen_mode}")

    # Signing backend costs (full HS only)
    sign_bio_ms = 0.0
    sign_sce_ms = 0.0
    sign_cpu_ms = 0.0
    imem_switch_ms = 0.0

    if cfg.sign_backend == "sce_pke":
        sign_sce_ms = hw.sce_pke_p256_sign_ms
        sign_cpu_ms = hw.sce_pke_dispatch_cpu_ms
    elif cfg.sign_backend == "bio_p256":
        sign_bio_ms = hw.bio_p256_4core_sign_ms
        imem_switch_ms = 2.0 * hw.bio_imem_reload_ms
        sign_cpu_ms = hw.bio_fifo_dispatch_cpu_ms + imem_switch_ms
    elif cfg.sign_backend == "bio_ed25519":
        sign_bio_ms = hw.ed25519_4bio_ms
        imem_switch_ms = 2.0 * hw.bio_imem_reload_ms
        sign_cpu_ms = hw.bio_fifo_dispatch_cpu_ms + imem_switch_ms
    elif cfg.sign_backend == "sw_p256":
        sign_cpu_ms = hw.sw_vexriscv_p256_sign_ms
    else:
        raise ValueError(f"Unknown sign_backend: {cfg.sign_backend}")

    tls_parse_full = hw.cpu_tls_hs_parse_rustls_ms if cfg.tls_stack == "rustls" else hw.cpu_tls_hs_parse_slim_ms
    tls_parse_res = tls_parse_full * hw.cpu_tls_hs_resume_ratio
    hkdf_ms = hw.cpu_hkdf_sha256_sce_ms if cfg.sce_sym_offload else hw.cpu_hkdf_sha256_sw_ms

    full_hs_pkts = 8
    full_hs_wire = hw.tls_full_hs_server_bytes + hw.tls_hs_client_bytes + full_hs_pkts * hw.pkt_framing_bytes
    res_hs_pkts = 6
    res_hs_wire = hw.tls_resume_hs_server_bytes + hw.tls_hs_client_bytes + res_hs_pkts * hw.pkt_framing_bytes

    hs_full_bio_ms = x25519_ms + keygen_online_ms + sign_bio_ms + imem_switch_ms
    hs_full_cpu_ms = (
        tls_parse_full
        + hkdf_ms
        + hw.bio_fifo_dispatch_cpu_ms
        + keygen_cpu_ms
        + sign_cpu_ms
        + full_hs_pkts * cpu_per_pkt
    )
    hs_full_link_ms = full_hs_wire / bytes_per_ms

    if cfg.psk_mode == "psk_dhe_ke":
        hs_res_bio_ms = x25519_ms + keygen_online_ms
        hs_res_refill_ms = keygen_refill_ms
        hs_res_bio_cpu = hw.bio_fifo_dispatch_cpu_ms + keygen_cpu_ms
    else:
        hs_res_bio_ms = 0.0
        hs_res_refill_ms = 0.0
        hs_res_bio_cpu = 0.0

    hs_res_cpu_ms = tls_parse_res + hkdf_ms + hs_res_bio_cpu + res_hs_pkts * cpu_per_pkt
    hs_res_link_ms = res_hs_wire / bytes_per_ms

    resp_plain = prof.bytes_per_request + hw.http_resp_hdr_bytes
    tls_records = max(1, math.ceil(resp_plain / 16384.0))
    resp_tls = resp_plain + tls_records * 22
    tx_segs = max(1, math.ceil(resp_tls / hw.mss_bytes))
    rx_acks = max(1, math.ceil(tx_segs / 2.0))
    req_pkts = 1 + tx_segs + rx_acks
    req_wire = resp_tls + hw.http_req_bytes + req_pkts * hw.pkt_framing_bytes

    aead_per_kb = hw.cpu_aead_per_kb_sce_ms if cfg.sce_sym_offload else hw.cpu_aead_per_kb_sw_ms
    req_cpu_ms = hw.cpu_http_req_parse_ms + (resp_plain / 1024.0) * aead_per_kb + req_pkts * cpu_per_pkt
    req_link_ms = req_wire / bytes_per_ms
    req_tx_rtts = max(1, math.ceil(math.log2(1.0 + resp_tls / (10.0 * hw.mss_bytes))))

    return OpCosts(
        hs_full_bio_ms=hs_full_bio_ms,
        hs_full_bio_refill_ms=keygen_refill_ms,
        hs_full_sce_pke_ms=sign_sce_ms,
        hs_full_cpu_ms=hs_full_cpu_ms,
        hs_full_link_ms=hs_full_link_ms,
        hs_full_wire_bytes=full_hs_wire,
        hs_resume_bio_ms=hs_res_bio_ms,
        hs_resume_bio_refill_ms=hs_res_refill_ms,
        hs_resume_sce_pke_ms=0.0,
        hs_resume_cpu_ms=hs_res_cpu_ms,
        hs_resume_link_ms=hs_res_link_ms,
        hs_resume_wire_bytes=res_hs_wire,
        req_cpu_ms=req_cpu_ms,
        req_link_ms=req_link_ms,
        req_wire_bytes=req_wire,
        req_tx_rtts=req_tx_rtts,
    )


# ---------------------------------------------------------------------------
# 1. Analytical Bottleneck & Queueing Model
# ---------------------------------------------------------------------------

@dataclass
class AnalyticalResult:
    config_name: str
    profile_id: str
    max_conns: int
    usable_sram_kb: float
    rram_used_kb: float
    offered_page_rps: float
    offered_http_rps: float
    offered_hs_rps: float

    util_cpu: float
    util_bio_burst: float
    util_bio_sustained: float
    util_sce_pke: float
    util_link: float
    util_sram_conns: float

    cap_cpu_rps: float
    cap_bio_burst_rps: float
    cap_bio_sustained_rps: float
    cap_sce_pke_rps: float
    cap_link_rps: float
    cap_sram_conns_rps: float

    max_sustainable_page_rps: float
    bottleneck: str
    wire_mbps_offered: float


def analyze(hw: HardwareParams, cfg: DesignConfig, prof: TrafficProfile) -> AnalyticalResult:
    c = compute_op_costs(hw, cfg, prof)
    max_conns = cfg.max_conns(hw)

    hs_per_view = prof.new_tls_frac * prof.parallel_conns_on_new
    hs_rps = prof.page_views_rps * hs_per_view
    full_frac = 1.0 - cfg.resume_rate
    res_frac = cfg.resume_rate

    hs_bio_burst = full_frac * c.hs_full_bio_ms + res_frac * c.hs_resume_bio_ms
    hs_bio_sust = full_frac * (c.hs_full_bio_ms + c.hs_full_bio_refill_ms) + res_frac * (c.hs_resume_bio_ms + c.hs_resume_bio_refill_ms)
    hs_sce = full_frac * c.hs_full_sce_pke_ms + res_frac * c.hs_resume_sce_pke_ms
    hs_cpu = full_frac * c.hs_full_cpu_ms + res_frac * c.hs_resume_cpu_ms
    hs_link = full_frac * c.hs_full_link_ms + res_frac * c.hs_resume_link_ms
    hs_wire = full_frac * c.hs_full_wire_bytes + res_frac * c.hs_resume_wire_bytes

    cpu_per_view_ms = hs_per_view * hs_cpu + prof.requests_per_page * c.req_cpu_ms
    bio_burst_per_view_ms = hs_per_view * hs_bio_burst
    bio_sust_per_view_ms = hs_per_view * hs_bio_sust
    sce_per_view_ms = hs_per_view * hs_sce
    link_per_view_ms = hs_per_view * hs_link + prof.requests_per_page * c.req_link_ms
    wire_bytes_per_view = hs_per_view * hs_wire + prof.requests_per_page * c.req_wire_bytes

    util_cpu = (prof.page_views_rps * cpu_per_view_ms) / 1000.0
    util_bio_burst = (prof.page_views_rps * bio_burst_per_view_ms) / 1000.0
    util_bio_sust = (prof.page_views_rps * bio_sust_per_view_ms) / 1000.0
    util_sce = (prof.page_views_rps * sce_per_view_ms) / 1000.0
    util_link = (prof.page_views_rps * link_per_view_ms) / 1000.0

    _, _, bridge_rtt = hw.link_spec(cfg.transport)
    rtt_s = (hw.wan_rtt_ms + bridge_rtt) / 1000.0
    reqs_per_conn = prof.requests_per_page / max(1, prof.parallel_conns_on_new)
    active_hold_s = (2.0 * rtt_s) + reqs_per_conn * (c.req_tx_rtts * rtt_s) + 0.015
    if cfg.adaptive_keepalive:
        eff_ka_s = 0.05
        slowloris_slots = min(prof.slowloris_tabs, int(max_conns * cfg.max_stalled_frac)) if prof.slowloris_tabs > 0 else 0
    else:
        eff_ka_s = cfg.static_keepalive_s
        slowloris_slots = min(prof.slowloris_tabs, max_conns)

    conn_arrival_rps = prof.page_views_rps * max(hs_per_view, 0.25)
    legit_slots_needed = conn_arrival_rps * (active_hold_s + eff_ka_s)
    avail_for_legit = max(0.0, max_conns - slowloris_slots)
    util_sram = (legit_slots_needed + slowloris_slots) / max_conns if max_conns > 0 else 999.0

    def cap(ms_per_view: float) -> float:
        return 1000.0 / ms_per_view if ms_per_view > 1e-9 else 1e9

    cap_cpu = cap(cpu_per_view_ms)
    cap_bio_burst = cap(bio_burst_per_view_ms)
    cap_bio_sust = cap(bio_sust_per_view_ms)
    cap_sce = cap(sce_per_view_ms)
    cap_link = cap(link_per_view_ms)
    slots_per_view_s = max(hs_per_view, 0.25) * (active_hold_s + eff_ka_s)
    cap_sram = avail_for_legit / slots_per_view_s if slots_per_view_s > 1e-9 else 1e9

    caps = {
        "VexRiscv_CPU": cap_cpu,
        "BIO_Crypto": cap_bio_sust,
        "SCE_PKE": cap_sce,
        "Network_Link": cap_link,
        "SRAM_Conns": cap_sram,
    }
    bottleneck = min(caps, key=caps.get)
    max_sust_rps = caps[bottleneck]
    wire_mbps = (prof.page_views_rps * wire_bytes_per_view * 8.0) / 1e6

    return AnalyticalResult(
        config_name=cfg.name,
        profile_id=prof.id,
        max_conns=max_conns,
        usable_sram_kb=cfg.usable_conn_sram_kb(hw),
        rram_used_kb=cfg.rram_used_kb(hw, prof.total_page_bytes),
        offered_page_rps=prof.page_views_rps,
        offered_http_rps=prof.total_http_rps,
        offered_hs_rps=hs_rps,
        util_cpu=util_cpu,
        util_bio_burst=util_bio_burst,
        util_bio_sustained=util_bio_sust,
        util_sce_pke=util_sce,
        util_link=util_link,
        util_sram_conns=util_sram,
        cap_cpu_rps=cap_cpu,
        cap_bio_burst_rps=cap_bio_burst,
        cap_bio_sustained_rps=cap_bio_sust,
        cap_sce_pke_rps=cap_sce,
        cap_link_rps=cap_link,
        cap_sram_conns_rps=cap_sram,
        max_sustainable_page_rps=max_sust_rps,
        bottleneck=bottleneck,
        wire_mbps_offered=wire_mbps,
    )


# ---------------------------------------------------------------------------
# 2. Causally-Faithful Multi-Resource Discrete-Event Simulator (DES)
# ---------------------------------------------------------------------------

@dataclass
class SimResult:
    config_name: str
    profile_id: str
    sim_seconds: float
    max_conns: int
    offered_views: int
    completed_views: int
    dropped_sram_full: int
    dropped_hs_queue: int
    goodput_page_rps: float
    goodput_http_rps: float
    drop_rate_pct: float
    srv_p50_ms: float
    srv_p95_ms: float
    srv_p99_ms: float
    cli_p50_ms: float
    cli_p95_ms: float
    cli_p99_ms: float
    util_cpu: float
    util_bio: float
    util_sce_pke: float
    util_link: float
    peak_conns: int
    mean_conns: float
    peak_sram_kb: float
    ephemeral_pool_hit_pct: float
    slowloris_evictions: int
    ka_evictions: int


def _percentile(sorted_vals: List[float], p: float) -> float:
    if not sorted_vals:
        return 0.0
    idx = (len(sorted_vals) - 1) * (p / 100.0)
    lo = int(math.floor(idx))
    hi = int(math.ceil(idx))
    if lo == hi:
        return sorted_vals[lo]
    return sorted_vals[lo] + (sorted_vals[hi] - sorted_vals[lo]) * (idx - lo)


class ResourceServer:
    """Single-server FIFO hardware resource (CPU, BIO, SCE PKE, or Network Link)."""

    __slots__ = ("name", "busy", "queue", "busy_ms", "warmup_ms", "t_end")

    def __init__(self, name: str, warmup_ms: float, t_end: float) -> None:
        self.name = name
        self.busy = False
        self.queue: Deque[Tuple[float, Callable[[float], None]]] = deque()
        self.busy_ms = 0.0
        self.warmup_ms = warmup_ms
        self.t_end = t_end

    def submit(
        self,
        now: float,
        dur: float,
        on_done: Callable[[float], None],
        schedule_fn: Callable[[float, Callable[[float], None]], None],
    ) -> None:
        if dur <= 0.0:
            on_done(now)
            return
        if not self.busy:
            self._start(now, dur, on_done, schedule_fn)
        else:
            self.queue.append((dur, on_done))

    def _start(
        self,
        now: float,
        dur: float,
        on_done: Callable[[float], None],
        schedule_fn: Callable[[float, Callable[[float], None]], None],
    ) -> None:
        self.busy = True
        end = now + dur
        if end > self.warmup_ms and now < self.t_end:
            self.busy_ms += max(0.0, min(end, self.t_end) - max(now, self.warmup_ms))

        def finish(t: float) -> None:
            self.busy = False
            if self.queue:
                next_dur, next_cb = self.queue.popleft()
                self._start(t, next_dur, next_cb, schedule_fn)
            on_done(t)

        schedule_fn(end, finish)


def simulate(
    hw: HardwareParams,
    cfg: DesignConfig,
    prof: TrafficProfile,
    sim_seconds: Optional[float] = None,
    seed: int = 42,
) -> SimResult:
    """
    Causally-faithful event-driven simulator with independent FIFO queues for:
      - VexRiscv 350 MHz CPU
      - 4-core 700 MHz BIO Coprocessor (shared 4-FIFO fabric => 1 op at a time)
      - SCE PKE Hardware ECC Accelerator (runs concurrently with BIO & CPU!)
      - Network Link (USB-HS NCM/ECM/ACM or SPI W5500 MACRAW)
    """
    rng = random.Random(seed)
    T_end = (sim_seconds if sim_seconds is not None else prof.burst_duration_s) * 1000.0
    warmup_ms = min(2000.0, T_end * 0.15)
    c = compute_op_costs(hw, cfg, prof)
    max_conns = cfg.max_conns(hw)
    _, _, bridge_rtt = hw.link_spec(cfg.transport)

    cpu = ResourceServer("cpu", warmup_ms, T_end)
    bio = ResourceServer("bio", warmup_ms, T_end)
    sce = ResourceServer("sce", warmup_ms, T_end)
    link = ResourceServer("link", warmup_ms, T_end)

    evq: List[Tuple[float, int, Callable[[float], None]]] = []
    seq = 0

    def schedule(t: float, cb: Callable[[float], None]) -> None:
        nonlocal seq
        seq += 1
        heapq.heappush(evq, (t, seq, cb))

    # Connection table: cid -> [state, created_ms, state_since_ms, gen, ka_uses_left]
    # state in {"active", "ka_idle", "slowloris"}
    conns: Dict[int, List] = {}
    next_conn_id = 1
    hs_in_flight = 0
    active_slowloris = 0

    use_pool = cfg.keygen_mode != "online_x25519"
    pool_count = cfg.ephemeral_pool_size if use_pool else 0
    pool_refilling = False
    pool_hits = 0
    pool_misses = 0

    # Metrics (measurement window [warmup_ms, T_end])
    offered_views = 0
    completed_views = 0
    dropped_sram = 0
    dropped_hs_q = 0
    srv_latencies: List[float] = []
    cli_latencies: List[float] = []
    slowloris_evictions = 0
    ka_evictions = 0
    peak_conns = 0
    conn_area = 0.0
    last_area_t = warmup_ms

    def update_conn_area(now: float) -> None:
        nonlocal conn_area, last_area_t, peak_conns
        n = len(conns)
        if now >= warmup_ms:
            if n > peak_conns:
                peak_conns = n
            dt = max(0.0, min(now, T_end) - max(last_area_t, warmup_ms))
            conn_area += n * dt
            last_area_t = now

    def maybe_bg_refill(now: float) -> None:
        nonlocal pool_count, pool_refilling
        if not use_pool or pool_refilling or pool_count >= cfg.ephemeral_pool_size:
            return
        if bio.busy or bio.queue:
            return
        refill_dur = c.hs_full_bio_refill_ms
        if refill_dur <= 0.0:
            return
        pool_refilling = True

        def refill_done(t: float) -> None:
            nonlocal pool_count, pool_refilling
            pool_refilling = False
            pool_count = min(cfg.ephemeral_pool_size, pool_count + 1)
            if cfg.keygen_mode == "pool_ed25519_fb":
                cpu.submit(t, 0.040, lambda _t: None, schedule)
            # Continue refilling if BIO is still idle and pool not full
            maybe_bg_refill(t)

        bio.submit(now, refill_dur, refill_done, schedule)

    def current_ka_ms() -> float:
        if not cfg.adaptive_keepalive:
            return cfg.static_keepalive_s * 1000.0
        util = len(conns) / max_conns
        if util < 0.50:
            return cfg.ka_low_util_s * 1000.0
        elif util < 0.75:
            return cfg.ka_mid_util_s * 1000.0
        else:
            return 0.0

    def try_free_slot(now: float, for_slowloris: bool = False) -> bool:
        nonlocal slowloris_evictions, ka_evictions, active_slowloris
        if len(conns) < max_conns:
            return True
        if not cfg.adaptive_keepalive:
            return False
        if not for_slowloris:
            oldest_sl = None
            oldest_sl_t = 1e18
            for cid, info in conns.items():
                if info[0] == "slowloris" and info[1] < oldest_sl_t:
                    oldest_sl_t = info[1]
                    oldest_sl = cid
            if oldest_sl is not None:
                del conns[oldest_sl]
                active_slowloris -= 1
                slowloris_evictions += 1
                schedule(now + rng.uniform(50.0, 250.0), on_slowloris_arrival)
                return True
        oldest_ka = None
        oldest_ka_t = 1e18
        for cid, info in conns.items():
            if info[0] == "ka_idle" and info[2] < oldest_ka_t:
                oldest_ka_t = info[2]
                oldest_ka = cid
        if oldest_ka is not None:
            del conns[oldest_ka]
            ka_evictions += 1
            return True
        return False

    def sample_wan_rtt() -> float:
        return max(8.0, hw.wan_rtt_ms * math.exp(rng.gauss(0.0, 0.35))) + bridge_rtt

    def close_conn(cid: int, expected_gen: int, t: float) -> None:
        nonlocal active_slowloris, slowloris_evictions
        info = conns.get(cid)
        if info is not None and info[3] == expected_gen:
            if info[0] == "slowloris":
                active_slowloris -= 1
                if cfg.adaptive_keepalive:
                    slowloris_evictions += 1
                schedule(t + rng.uniform(40.0, 200.0), on_slowloris_arrival)
            del conns[cid]

    def move_to_ka(cid: int, expected_gen: int, t: float) -> None:
        info = conns.get(cid)
        if info is not None and info[3] == expected_gen:
            if info[4] <= 0:
                del conns[cid]
                return
            ka_ms = current_ka_ms()
            if ka_ms <= 0.0:
                del conns[cid]
            else:
                info[0] = "ka_idle"
                info[2] = t
                schedule(t + ka_ms, lambda tt, _c=cid, _g=expected_gen: close_conn(_c, _g, tt))

    def on_slowloris_arrival(now: float) -> None:
        nonlocal next_conn_id, active_slowloris
        if active_slowloris >= prof.slowloris_tabs:
            return
        max_stalled = int(max_conns * cfg.max_stalled_frac) if cfg.adaptive_keepalive else max_conns
        if cfg.adaptive_keepalive and active_slowloris >= max_stalled:
            schedule(now + rng.uniform(200.0, 600.0), on_slowloris_arrival)
            return
        if not try_free_slot(now, for_slowloris=True):
            schedule(now + rng.uniform(100.0, 400.0), on_slowloris_arrival)
            return
        cid = next_conn_id
        next_conn_id += 1
        conns[cid] = ["slowloris", now, now, 0, 0]
        active_slowloris += 1
        cpu.submit(now, 0.05, lambda _t: None, schedule)
        link.submit(now, 0.02, lambda _t: None, schedule)
        hold_ms = (cfg.slowloris_evict_s * 1000.0) if cfg.adaptive_keepalive else (prof.slowloris_hold_s * 1000.0)
        schedule(now + hold_ms, lambda tt, _c=cid: close_conn(_c, 0, tt))

    def run_http_chain(
        now: float,
        reqs_count: int,
        on_all_done: Callable[[float], None],
    ) -> None:
        """Executes `reqs_count` sequential HTTP requests (CPU -> Link) on a connection."""
        def step(t: float, rem: int) -> None:
            if rem <= 0:
                on_all_done(t)
                return
            cpu.submit(
                t,
                c.req_cpu_ms,
                lambda t_c, _rem=rem: link.submit(
                    t_c,
                    c.req_link_ms,
                    lambda t_l, __rem=_rem - 1: step(t_l, __rem),
                    schedule,
                ),
                schedule,
            )

        step(now, reqs_count)

    mean_interarrival_ms = 1000.0 / prof.page_views_rps

    def on_legit_arrival(now: float) -> None:
        nonlocal offered_views, completed_views, dropped_sram, dropped_hs_q
        nonlocal next_conn_id, hs_in_flight, pool_count, pool_hits, pool_misses

        schedule(now + rng.expovariate(1.0 / mean_interarrival_ms), on_legit_arrival)
        in_window = now >= warmup_ms
        if in_window:
            offered_views += 1

        wan_rtt = sample_wan_rtt()
        is_new_visit = rng.random() < prof.new_tls_frac
        reused_cid = None
        force_resumed = False

        if not is_new_visit:
            for cid, info in conns.items():
                if info[0] == "ka_idle" and info[4] > 0:
                    reused_cid = cid
                    break
            if reused_cid is None:
                is_new_visit = True
                force_resumed = True

        # --- Fast path: keep-alive reuse ---
        if not is_new_visit and reused_cid is not None:
            info = conns[reused_cid]
            info[0] = "active"
            info[2] = now
            info[3] += 1
            info[4] -= 1
            gen = info[3]

            def ka_done(t_srv: float) -> None:
                nonlocal completed_views
                srv_lat = t_srv - now
                cli_lat = srv_lat + wan_rtt * (prof.requests_per_page if prof.requests_per_page > 1 else c.req_tx_rtts)
                schedule(t_srv + wan_rtt * max(1, c.req_tx_rtts), lambda tt: move_to_ka(reused_cid, gen, tt))
                if in_window:
                    completed_views += 1
                    srv_latencies.append(srv_lat)
                    cli_latencies.append(cli_lat)

            run_http_chain(now, prof.requests_per_page, ka_done)
            return

        # --- New TLS connection(s) path ---
        n_conns_needed = prof.parallel_conns_on_new
        allocated_cids: List[int] = []
        sram_ok = True
        for _ in range(n_conns_needed):
            if not try_free_slot(now, for_slowloris=False):
                sram_ok = False
                break
            cid = next_conn_id
            next_conn_id += 1
            # Realistic browser reuses a keep-alive slot at most 3 subsequent views
            conns[cid] = ["active", now, now, 0, 3]
            allocated_cids.append(cid)

        if not sram_ok:
            for cid in allocated_cids:
                del conns[cid]
            if in_window:
                dropped_sram += 1
            return

        if hs_in_flight + n_conns_needed > cfg.hs_queue_limit:
            for cid in allocated_cids:
                del conns[cid]
            if in_window:
                dropped_hs_q += 1
            return

        hs_in_flight += n_conns_needed
        view_state = {
            "remaining": n_conns_needed,
            "max_srv_done": now,
            "max_cli_done": now,
        }
        reqs_left = prof.requests_per_page

        for idx_c, cid in enumerate(allocated_cids):
            is_resumed = force_resumed or (rng.random() < cfg.resume_rate)
            reqs_here = math.ceil(reqs_left / (n_conns_needed - idx_c))
            reqs_left -= reqs_here

            if is_resumed:
                base_bio = c.hs_resume_bio_ms
                refill_bio = c.hs_resume_bio_refill_ms
                sce_dur = c.hs_resume_sce_pke_ms
                cpu_hs = c.hs_resume_cpu_ms
                link_hs = c.hs_resume_link_ms
            else:
                base_bio = c.hs_full_bio_ms
                refill_bio = c.hs_full_bio_refill_ms
                sce_dur = c.hs_full_sce_pke_ms
                cpu_hs = c.hs_full_cpu_ms
                link_hs = c.hs_full_link_ms

            need_ecdhe = (not is_resumed) or (cfg.psk_mode == "psk_dhe_ke")
            extra_bio = 0.0
            if need_ecdhe and use_pool:
                if pool_count > 0:
                    pool_count -= 1
                    if in_window:
                        pool_hits += 1
                else:
                    extra_bio = refill_bio
                    if in_window:
                        pool_misses += 1

            bio_dur = base_bio + extra_bio

            def launch_conn(
                _cid: int = cid,
                _reqs_here: int = reqs_here,
                _bio_dur: float = bio_dur,
                _sce_dur: float = sce_dur,
                _cpu_hs: float = cpu_hs,
                _link_hs: float = link_hs,
            ) -> None:
                # Stage 1: Parse ClientHello on VexRiscv CPU
                def after_parse(t_p: float) -> None:
                    # Stage 2: Run BIO and SCE PKE IN PARALLEL!
                    pending = {"n": (1 if _bio_dur > 0 else 0) + (1 if _sce_dur > 0 else 0)}

                    def crypto_join(t_j: float) -> None:
                        # Stage 3: HKDF + Finished on VexRiscv CPU -> Link TX
                        def after_fin_cpu(t_fc: float) -> None:
                            def after_hs_link(t_hl: float) -> None:
                                nonlocal hs_in_flight
                                hs_in_flight = max(0, hs_in_flight - 1)
                                maybe_bg_refill(t_hl)

                                # Stage 4: HTTP Request(s)
                                def after_http(t_req_done: float) -> None:
                                    nonlocal completed_views
                                    cli_done = t_req_done + wan_rtt * (2.0 + _reqs_here * c.req_tx_rtts)
                                    if t_req_done > view_state["max_srv_done"]:
                                        view_state["max_srv_done"] = t_req_done
                                    if cli_done > view_state["max_cli_done"]:
                                        view_state["max_cli_done"] = cli_done
                                    schedule(
                                        t_req_done + wan_rtt * (1.5 + _reqs_here * c.req_tx_rtts),
                                        lambda tt, __c=_cid: move_to_ka(__c, 0, tt),
                                    )
                                    view_state["remaining"] -= 1
                                    if view_state["remaining"] == 0 and in_window:
                                        completed_views += 1
                                        srv_latencies.append(view_state["max_srv_done"] - now)
                                        cli_latencies.append(view_state["max_cli_done"] - now)

                                run_http_chain(t_hl, _reqs_here, after_http)

                            link.submit(t_fc, _link_hs, after_hs_link, schedule)

                        cpu.submit(t_j, _cpu_hs * 0.55, after_fin_cpu, schedule)

                    if pending["n"] == 0:
                        crypto_join(t_p)
                        return

                    def one_crypto_done(t_d: float) -> None:
                        pending["n"] -= 1
                        if pending["n"] == 0:
                            crypto_join(t_d)

                    if _bio_dur > 0:
                        bio.submit(t_p, _bio_dur, one_crypto_done, schedule)
                    if _sce_dur > 0:
                        sce.submit(t_p, _sce_dur, one_crypto_done, schedule)

                cpu.submit(now, _cpu_hs * 0.45, after_parse, schedule)

            launch_conn()

    # Seed Slowloris attackers early (during warmup 0..400ms so attack is active!)
    if prof.slowloris_tabs > 0:
        for _ in range(prof.slowloris_tabs):
            schedule(rng.uniform(1.0, 400.0), on_slowloris_arrival)

    # Seed legitimate traffic
    schedule(rng.expovariate(1.0 / mean_interarrival_ms), on_legit_arrival)

    # Periodic idle pool refill check every 10 ms
    if use_pool:
        def refill_poll(t: float) -> None:
            maybe_bg_refill(t)
            schedule(t + 10.0, refill_poll)
        schedule(10.0, refill_poll)

    # Main DES event loop
    while evq:
        now, _, cb = heapq.heappop(evq)
        if now > T_end:
            break
        update_conn_area(now)
        cb(now)

    update_conn_area(T_end)
    meas_s = max(1e-6, (T_end - warmup_ms) / 1000.0)
    meas_ms = meas_s * 1000.0
    srv_latencies.sort()
    cli_latencies.sort()

    dropped_total = dropped_sram + dropped_hs_q
    drop_pct = (100.0 * dropped_total / offered_views) if offered_views > 0 else 0.0
    pool_total = pool_hits + pool_misses
    pool_hit_pct = (100.0 * pool_hits / pool_total) if pool_total > 0 else (0.0 if not use_pool else 100.0)
    fixed_sram = hw.sram_total_kb - cfg.usable_conn_sram_kb(hw)
    peak_sram_kb = fixed_sram + peak_conns * cfg.conn_ram_kb(hw)

    return SimResult(
        config_name=cfg.name,
        profile_id=prof.id,
        sim_seconds=meas_s,
        max_conns=max_conns,
        offered_views=offered_views,
        completed_views=completed_views,
        dropped_sram_full=dropped_sram,
        dropped_hs_queue=dropped_hs_q,
        goodput_page_rps=completed_views / meas_s,
        goodput_http_rps=(completed_views * prof.requests_per_page) / meas_s,
        drop_rate_pct=drop_pct,
        srv_p50_ms=_percentile(srv_latencies, 50),
        srv_p95_ms=_percentile(srv_latencies, 95),
        srv_p99_ms=_percentile(srv_latencies, 99),
        cli_p50_ms=_percentile(cli_latencies, 50),
        cli_p95_ms=_percentile(cli_latencies, 95),
        cli_p99_ms=_percentile(cli_latencies, 99),
        util_cpu=min(1.0, cpu.busy_ms / meas_ms),
        util_bio=min(1.0, bio.busy_ms / meas_ms),
        util_sce_pke=min(1.0, sce.busy_ms / meas_ms),
        util_link=min(1.0, link.busy_ms / meas_ms),
        peak_conns=peak_conns,
        mean_conns=conn_area / meas_ms,
        peak_sram_kb=peak_sram_kb,
        ephemeral_pool_hit_pct=pool_hit_pct,
        slowloris_evictions=slowloris_evictions,
        ka_evictions=ka_evictions,
    )


# ---------------------------------------------------------------------------
# Design Lever Sweeps & Pareto Frontier
# ---------------------------------------------------------------------------

def build_design_matrix() -> List[DesignConfig]:
    """Curated matrix sweeping every required architectural lever."""
    return [
        # --- Baseline / Naive Designs (exposing failure modes) ---
        DesignConfig(
            name="naive_rustls_swp256_w5500_25",
            tls_stack="rustls", transport="w5500_25", x25519_mode="x25519_1bio",
            keygen_mode="online_x25519", sign_backend="sw_p256",
            resume_rate=0.0, hs_queue_limit=64, adaptive_keepalive=False, static_keepalive_s=5.0,
        ),
        DesignConfig(
            name="rustls_staticKA5s_usbNCM_sce",
            tls_stack="rustls", transport="usb_ncm", x25519_mode="x25519_4bio",
            keygen_mode="pool_ed25519_fb", sign_backend="sce_pke",
            resume_rate=0.30, hs_queue_limit=32, adaptive_keepalive=False, static_keepalive_s=5.0,
        ),
        DesignConfig(
            name="rustls_adaptKA_usbNCM_sce",
            tls_stack="rustls", transport="usb_ncm", x25519_mode="x25519_4bio",
            keygen_mode="pool_ed25519_fb", sign_backend="sce_pke",
            resume_rate=0.30, hs_queue_limit=32, adaptive_keepalive=True,
        ),
        # --- Transport sweep (holding tls-slim + BIO 4core + SCE PKE + adaptKA fixed) ---
        DesignConfig(
            name="slim_w5500_25_sce_pool",
            tls_stack="tls_slim", transport="w5500_25", x25519_mode="x25519_4bio",
            keygen_mode="pool_ed25519_fb", sign_backend="sce_pke",
            resume_rate=0.30, hs_queue_limit=32, adaptive_keepalive=True,
        ),
        DesignConfig(
            name="slim_w5500_36_sce_pool",
            tls_stack="tls_slim", transport="w5500_36", x25519_mode="x25519_4bio",
            keygen_mode="pool_ed25519_fb", sign_backend="sce_pke",
            resume_rate=0.30, hs_queue_limit=32, adaptive_keepalive=True,
        ),
        DesignConfig(
            name="slim_usbACM_sce_pool",
            tls_stack="tls_slim", transport="usb_acm", x25519_mode="x25519_4bio",
            keygen_mode="pool_ed25519_fb", sign_backend="sce_pke",
            resume_rate=0.30, hs_queue_limit=32, adaptive_keepalive=True,
        ),
        DesignConfig(
            name="slim_usbECM_sce_pool",
            tls_stack="tls_slim", transport="usb_ecm", x25519_mode="x25519_4bio",
            keygen_mode="pool_ed25519_fb", sign_backend="sce_pke",
            resume_rate=0.30, hs_queue_limit=32, adaptive_keepalive=True,
        ),
        # --- Signing backend sweep ---
        DesignConfig(
            name="slim_usbNCM_swP256_pool",
            tls_stack="tls_slim", transport="usb_ncm", x25519_mode="x25519_4bio",
            keygen_mode="pool_ed25519_fb", sign_backend="sw_p256",
            resume_rate=0.30, hs_queue_limit=32, adaptive_keepalive=True,
        ),
        DesignConfig(
            name="slim_usbNCM_bioP256_pool",
            tls_stack="tls_slim", transport="usb_ncm", x25519_mode="x25519_4bio",
            keygen_mode="pool_ed25519_fb", sign_backend="bio_p256",
            resume_rate=0.30, hs_queue_limit=32, adaptive_keepalive=True,
        ),
        DesignConfig(
            name="slim_usbNCM_bioEd25519_pool",
            tls_stack="tls_slim", transport="usb_ncm", x25519_mode="x25519_4bio",
            keygen_mode="pool_ed25519_fb", sign_backend="bio_ed25519",
            resume_rate=0.30, hs_queue_limit=32, adaptive_keepalive=True,
        ),
        # --- Ephemeral X25519 keygen sweep ---
        DesignConfig(
            name="slim_usbNCM_sce_1bio_online",
            tls_stack="tls_slim", transport="usb_ncm", x25519_mode="x25519_1bio",
            keygen_mode="online_x25519", sign_backend="sce_pke",
            resume_rate=0.30, hs_queue_limit=32, adaptive_keepalive=True,
        ),
        DesignConfig(
            name="slim_usbNCM_sce_4bio_online",
            tls_stack="tls_slim", transport="usb_ncm", x25519_mode="x25519_4bio",
            keygen_mode="online_x25519", sign_backend="sce_pke",
            resume_rate=0.30, hs_queue_limit=32, adaptive_keepalive=True,
        ),
        DesignConfig(
            name="slim_usbNCM_sce_4bio_poolX25519",
            tls_stack="tls_slim", transport="usb_ncm", x25519_mode="x25519_4bio",
            keygen_mode="pool_x25519", sign_backend="sce_pke",
            resume_rate=0.30, hs_queue_limit=32, adaptive_keepalive=True,
        ),
        # --- Recommended Production Candidate + Resumption & Queue Q sweeps ---
        DesignConfig(
            name="RECOMMENDED_slim_usbNCM_sce_res0_Q32",
            tls_stack="tls_slim", transport="usb_ncm", x25519_mode="x25519_4bio",
            keygen_mode="pool_ed25519_fb", sign_backend="sce_pke",
            resume_rate=0.00, hs_queue_limit=32, adaptive_keepalive=True,
        ),
        DesignConfig(
            name="RECOMMENDED_slim_usbNCM_sce_res30_Q16",
            tls_stack="tls_slim", transport="usb_ncm", x25519_mode="x25519_4bio",
            keygen_mode="pool_ed25519_fb", sign_backend="sce_pke",
            resume_rate=0.30, hs_queue_limit=16, adaptive_keepalive=True,
        ),
        DesignConfig(
            name="RECOMMENDED_slim_usbNCM_sce_res30_Q32",
            tls_stack="tls_slim", transport="usb_ncm", x25519_mode="x25519_4bio",
            keygen_mode="pool_ed25519_fb", sign_backend="sce_pke",
            resume_rate=0.30, hs_queue_limit=32, adaptive_keepalive=True,
        ),
        DesignConfig(
            name="RECOMMENDED_slim_usbNCM_sce_res30_Q64",
            tls_stack="tls_slim", transport="usb_ncm", x25519_mode="x25519_4bio",
            keygen_mode="pool_ed25519_fb", sign_backend="sce_pke",
            resume_rate=0.30, hs_queue_limit=64, adaptive_keepalive=True,
        ),
        DesignConfig(
            name="RECOMMENDED_slim_usbNCM_sce_res60_Q32",
            tls_stack="tls_slim", transport="usb_ncm", x25519_mode="x25519_4bio",
            keygen_mode="pool_ed25519_fb", sign_backend="sce_pke",
            resume_rate=0.60, hs_queue_limit=32, adaptive_keepalive=True,
        ),
        DesignConfig(
            name="RECOMMENDED_slim_usbNCM_sce_pskKE_res60",
            tls_stack="tls_slim", transport="usb_ncm", x25519_mode="x25519_4bio",
            keygen_mode="pool_ed25519_fb", sign_backend="sce_pke",
            resume_rate=0.60, psk_mode="psk_ke", hs_queue_limit=32, adaptive_keepalive=True,
        ),
        DesignConfig(
            name="slim_usbNCM_sce_SWsym_res30",
            tls_stack="tls_slim", transport="usb_ncm", x25519_mode="x25519_4bio",
            keygen_mode="pool_ed25519_fb", sign_backend="sce_pke",
            sce_sym_offload=False, resume_rate=0.30, hs_queue_limit=32, adaptive_keepalive=True,
        ),
        DesignConfig(
            name="slim_staticKA5s_usbNCM_sce_res30",
            tls_stack="tls_slim", transport="usb_ncm", x25519_mode="x25519_4bio",
            keygen_mode="pool_ed25519_fb", sign_backend="sce_pke",
            resume_rate=0.30, hs_queue_limit=32, adaptive_keepalive=False, static_keepalive_s=5.0,
        ),
    ]


def run_resumption_and_q_sensitivity(hw: HardwareParams, sim_s: float) -> Dict[str, List[Dict]]:
    profs = default_profiles()
    severe = profs["severe_burst"]
    slowloris = profs["slowloris_hn"]
    # Also test a 450 RPS overload spike to expose Q=16 vs 32 vs 64 admission-control behavior clearly
    overload = TrafficProfile(
        id="overload_450",
        label="Extreme Overload Spike (450 RPS, 60% new TLS, 10 KB)",
        page_views_rps=450.0, requests_per_page=1, total_page_bytes=10 * 1024,
        new_tls_frac=0.60, parallel_conns_on_new=1, burst_duration_s=sim_s,
    )

    res_sweep = []
    for backend in ["sce_pke", "bio_p256", "sw_p256"]:
        for r in [0.0, 0.30, 0.60]:
            cfg = DesignConfig(
                name=f"{backend}_res{int(r*100)}",
                tls_stack="tls_slim", transport="usb_ncm",
                x25519_mode="x25519_4bio", keygen_mode="pool_ed25519_fb",
                sign_backend=backend, resume_rate=r, hs_queue_limit=32,
                adaptive_keepalive=True,
            )
            ana = analyze(hw, cfg, severe)
            sim = simulate(hw, cfg, severe, sim_seconds=sim_s)
            res_sweep.append({
                "backend": backend, "resume_pct": int(r * 100),
                "max_sust_rps": round(ana.max_sustainable_page_rps, 1),
                "bottleneck": ana.bottleneck,
                "goodput_rps": round(sim.goodput_page_rps, 1),
                "drop_pct": round(sim.drop_rate_pct, 2),
                "srv_p50_ms": round(sim.srv_p50_ms, 1),
                "srv_p99_ms": round(sim.srv_p99_ms, 1),
                "util_cpu_pct": round(sim.util_cpu * 100, 1),
                "util_bio_pct": round(sim.util_bio * 100, 1),
                "util_sce_pct": round(sim.util_sce_pke * 100, 1),
            })

    q_sweep = []
    for stack in ["rustls", "tls_slim"]:
        for keygen in ["online_x25519", "pool_ed25519_fb"]:
            for q in [16, 32, 64]:
                cfg = DesignConfig(
                    name=f"{stack}_{keygen}_Q{q}",
                    tls_stack=stack, transport="usb_ncm",
                    x25519_mode="x25519_4bio", keygen_mode=keygen,
                    sign_backend="sce_pke", resume_rate=0.30,
                    hs_queue_limit=q, adaptive_keepalive=True,
                )
                sim = simulate(hw, cfg, severe, sim_seconds=sim_s)
                sim_ov = simulate(hw, cfg, overload, sim_seconds=sim_s)
                sim_sl = simulate(hw, cfg, slowloris, sim_seconds=sim_s)
                q_sweep.append({
                    "stack": stack, "keygen": keygen, "Q": q,
                    "max_conns": sim.max_conns,
                    "severe_goodput_rps": round(sim.goodput_page_rps, 1),
                    "severe_drop_pct": round(sim.drop_rate_pct, 2),
                    "severe_srv_p99_ms": round(sim.srv_p99_ms, 1),
                    "overload_goodput_rps": round(sim_ov.goodput_page_rps, 1),
                    "overload_drop_pct": round(sim_ov.drop_rate_pct, 2),
                    "overload_srv_p99_ms": round(sim_ov.srv_p99_ms, 1),
                    "overload_peak_conns": sim_ov.peak_conns,
                    "slowloris_drop_pct": round(sim_sl.drop_rate_pct, 2),
                })

    return {"resumption_x_backend": res_sweep, "queue_q_x_stack": q_sweep}


def format_markdown_table(headers: List[str], rows: List[List[str]]) -> str:
    lines = [
        "| " + " | ".join(headers) + " |",
        "| " + " | ".join(["---"] * len(headers)) + " |",
    ]
    for r in rows:
        lines.append("| " + " | ".join(r) + " |")
    return "\n".join(lines)


def main() -> int:
    parser = argparse.ArgumentParser(
        description="Baochip-1x (bao-httpd) End-to-End Capacity, Bottleneck & Latency Simulator"
    )
    parser.add_argument(
        "--measured-json", type=str, default=None,
        help="Path to JSON file overriding hardware/measured parameters (Wave 2 SA-2A/2B/4/5/7 outputs)."
    )
    parser.add_argument(
        "--dump-schema", action="store_true",
        help="Print default measured-parameters JSON schema and exit."
    )
    parser.add_argument(
        "--profile", type=str, default="all",
        choices=["all", "normal_hn", "severe_burst", "heavy_assets", "slowloris_hn"],
        help="Traffic profile to simulate."
    )
    parser.add_argument(
        "--sim-seconds", type=float, default=20.0,
        help="Simulated duration per scenario (seconds, default: 20.0)."
    )
    parser.add_argument(
        "--json-out", type=str, default=None,
        help="Optional path to export full analytical + DES sweep results as JSON."
    )
    parser.add_argument(
        "--quiet", action="store_true",
        help="Suppress stdout tables (useful with --json-out)."
    )
    args = parser.parse_args()

    if args.dump_schema:
        print(json.dumps(asdict(HardwareParams()), indent=2))
        return 0

    hw = HardwareParams.from_json(args.measured_json) if args.measured_json else HardwareParams()
    all_profs = default_profiles()
    selected_profs = list(all_profs.values()) if args.profile == "all" else [all_profs[args.profile]]
    configs = build_design_matrix()

    all_results: Dict[str, List[Dict]] = {}

    if not args.quiet:
        print("=" * 108)
        print("Baochip-1x (bao-httpd) End-to-End Capacity & Latency Model")
        print(
            f"HW: VexRiscv={hw.vexriscv_mhz:.0f}MHz | BIO=4x{hw.bio_mhz:.0f}MHz "
            f"(X25519: 1c={hw.x25519_1bio_ms:.2f}ms, 4c={hw.x25519_4bio_ms:.2f}ms; "
            f"Ed25519: 1c={hw.ed25519_1bio_ms:.2f}ms, 4c={hw.ed25519_4bio_ms:.2f}ms) | "
            f"SRAM={hw.sram_total_kb:.0f}KiB | RRAM={hw.rram_total_kb:.0f}KiB"
        )
        if args.measured_json:
            print(f"Loaded measured overrides from: {args.measured_json}")
        print("=" * 108)

    for prof in selected_profs:
        prof_rows = []
        table_rows = []
        for cfg in configs:
            ana = analyze(hw, cfg, prof)
            sim = simulate(hw, cfg, prof, sim_seconds=args.sim_seconds)
            rec = {
                "config": asdict(cfg),
                "analytical": asdict(ana),
                "sim": asdict(sim),
            }
            prof_rows.append(rec)
            table_rows.append([
                cfg.name,
                str(sim.max_conns),
                f"{ana.max_sustainable_page_rps:.0f}",
                ana.bottleneck,
                f"{sim.goodput_page_rps:.1f}",
                f"{sim.drop_rate_pct:.1f}%",
                f"{sim.srv_p50_ms:.1f}/{sim.srv_p99_ms:.1f}",
                f"{sim.cli_p99_ms:.0f}",
                f"{sim.util_cpu*100:.0f}/{sim.util_bio*100:.0f}/{sim.util_sce_pke*100:.0f}/{sim.util_link*100:.0f}",
                f"{sim.peak_conns}/{sim.max_conns}",
            ])
        all_results[prof.id] = prof_rows

        if not args.quiet:
            print(f"\n### Profile: {prof.label}")
            print(format_markdown_table(
                [
                    "Config", "MaxConn", "MaxRPS", "Bottleneck",
                    "Goodput", "Drop%", "Srv p50/p99(ms)", "Cli p99(ms)",
                    "CPU/BIO/SCE/Link%", "PeakConn",
                ],
                table_rows,
            ))

    sens = run_resumption_and_q_sensitivity(hw, args.sim_seconds)
    if not args.quiet:
        print("\n### Sensitivity 1: TLS 1.3 Session Resumption (psk_dhe_ke) x Signing Backend @ Severe Burst (300 RPS)")
        print(format_markdown_table(
            ["Backend", "Resume%", "MaxRPS", "Bottleneck", "Goodput", "Drop%", "Srv p50/p99(ms)", "CPU%", "BIO%", "SCE%"],
            [
                [
                    r["backend"], f"{r['resume_pct']}%", f"{r['max_sust_rps']:.0f}", r["bottleneck"],
                    f"{r['goodput_rps']:.1f}", f"{r['drop_pct']:.1f}%",
                    f"{r['srv_p50_ms']:.1f}/{r['srv_p99_ms']:.1f}",
                    f"{r['util_cpu_pct']:.0f}%", f"{r['util_bio_pct']:.0f}%", f"{r['util_sce_pct']:.0f}%",
                ]
                for r in sens["resumption_x_backend"]
            ],
        ))

        print("\n### Sensitivity 2: Handshake Queue Limit Q (16, 32, 64) x Stack x Keygen @ Severe (300 RPS) & Overload (450 RPS)")
        print(format_markdown_table(
            ["Stack", "Keygen", "Q", "MaxConn", "300RPS Drop%", "300RPS p99", "450RPS Goodput", "450RPS Drop%", "450RPS p99", "450 PeakConn", "Slowloris Drop%"],
            [
                [
                    r["stack"], r["keygen"], str(r["Q"]), str(r["max_conns"]),
                    f"{r['severe_drop_pct']:.1f}%", f"{r['severe_srv_p99_ms']:.1f}ms",
                    f"{r['overload_goodput_rps']:.1f}", f"{r['overload_drop_pct']:.1f}%",
                    f"{r['overload_srv_p99_ms']:.1f}ms", f"{r['overload_peak_conns']}/{r['max_conns']}",
                    f"{r['slowloris_drop_pct']:.1f}%",
                ]
                for r in sens["queue_q_x_stack"]
            ],
        ))

    if args.json_out:
        out_obj = {
            "hardware_params": asdict(hw),
            "profiles": all_results,
            "sensitivity": sens,
        }
        with open(args.json_out, "w", encoding="utf-8") as f:
            json.dump(out_obj, f, indent=2)
        if not args.quiet:
            print(f"\nExported JSON results to: {args.json_out}")

    return 0


if __name__ == "__main__":
    raise SystemExit(main())
