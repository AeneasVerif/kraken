#!/usr/bin/env bash
# Reproducible Yosys 0.65 gate-level synthesis for the open-source Baochip-1x BIO bus.
#
# Synthesizes public open-source RTL from `github.com/baochip/baochip-1x` (`oss-sim` branch,
# commit `40a7b05be7688a2217251cc82cfd505146ad7788`, with submodules `deps/verilog-axi`
# `cef527cca`, `deps/migen` `991c796f8`, and `deps/litex` `ed2b52efc`) into gate-level
# Verilog netlists targeting `Cec.Netlist.Cells.genericCellLib`.
#
# Usage:
#   OSS_SIM_REPO=/path/to/baochip-1x OUT_DIR=/path/to/out ./synth_oss_bus.sh [OPTIONS]
#   ./synth_oss_bus.sh --repo /path/to/baochip-1x --out /path/to/out [OPTIONS]
#
# Options:
#   --repo <DIR>        Path to baochip-1x (`oss-sim`) checkout (or set OSS_SIM_REPO)
#   --out <DIR>         Output directory for synthesized `*_gl.v` files (or set OUT_DIR)
#   --channels-only     Synthesize only the Path 1 channel netlists
#                       (ahb2apb_bio_sfr, axil_cdc, axi2ahb, oss_bio_chan + 8 per-port channels)
#   --port-channels-only Synthesize only the 8 additional per-port Path 1 channels
#                       (oss_bio_chan_imem{0..3}, oss_bio_chan_fifo{0..3})
#   --with-flat-bus     Also synthesize the 25,397-FF flat `oss_bio_bus_1x9_gl.v`
#   --yosys <BIN>       Yosys binary (default: yosys)
#   --python <BIN>      Python 3 binary for Migen generation (default: python3)
#   -h, --help          Show this help message
#
# Never commit synthesized `*_gl.v` outputs into git; point `BAOCHIP_OSS_BUS_NETLIST_DIR`
# at `$OUT_DIR` when building opt-in Tier-1 live CEC targets.

set -euo pipefail

OSS_SIM_REPO="${OSS_SIM_REPO:-}"
OUT_DIR="${OUT_DIR:-}"
YOSYS_BIN="${YOSYS_BIN:-yosys}"
PYTHON_BIN="${PYTHON_BIN:-python3}"
CHANNELS_ONLY=0
PORT_CHANNELS_ONLY=0
WITH_FLAT_BUS=0

usage() {
  sed -n '2,25p' "$0" | sed 's/^# \{0,1\}//'
}

while [ $# -gt 0 ]; do
  case "$1" in
    --repo)
      [ $# -ge 2 ] || { echo "error: --repo requires a path" >&2; exit 2; }
      OSS_SIM_REPO="$2"; shift 2 ;;
    --out)
      [ $# -ge 2 ] || { echo "error: --out requires a path" >&2; exit 2; }
      OUT_DIR="$2"; shift 2 ;;
    --channels-only)
      CHANNELS_ONLY=1; shift ;;
    --port-channels-only)
      PORT_CHANNELS_ONLY=1; CHANNELS_ONLY=1; shift ;;
    --with-flat-bus)
      WITH_FLAT_BUS=1; shift ;;
    --yosys)
      [ $# -ge 2 ] || { echo "error: --yosys requires a binary path" >&2; exit 2; }
      YOSYS_BIN="$2"; shift 2 ;;
    --python)
      [ $# -ge 2 ] || { echo "error: --python requires a binary path" >&2; exit 2; }
      PYTHON_BIN="$2"; shift 2 ;;
    -h|--help)
      usage; exit 0 ;;
    *)
      echo "error: unknown option: $1" >&2; usage >&2; exit 2 ;;
  esac
done

if [ -z "$OSS_SIM_REPO" ] || [ -z "$OUT_DIR" ]; then
  echo "error: both OSS_SIM_REPO (--repo) and OUT_DIR (--out) must be set" >&2
  usage >&2
  exit 2
fi

if [ ! -d "$OSS_SIM_REPO/deps/axi2ahb" ] || [ ! -d "$OSS_SIM_REPO/deps/verilog-axi/rtl" ]; then
  echo "error: $OSS_SIM_REPO does not look like a baochip-1x checkout with initialized submodules" >&2
  exit 1
fi

command -v "$YOSYS_BIN" >/dev/null 2>&1 || { echo "error: yosys not found: $YOSYS_BIN" >&2; exit 1; }
command -v "$PYTHON_BIN" >/dev/null 2>&1 || { echo "error: python3 not found: $PYTHON_BIN" >&2; exit 1; }

OSS_SIM_REPO="$(cd "$OSS_SIM_REPO" && pwd)"
mkdir -p "$OUT_DIR"
OUT_DIR="$(cd "$OUT_DIR" && pwd)"

WORK_DIR="$(mktemp -d "${TMPDIR:-/tmp}/oss_bus_synth.XXXXXX")"
trap 'rm -rf "$WORK_DIR"' EXIT
GEN_DIR="$WORK_DIR/gen_rtl"
LIB_FILE="$WORK_DIR/generic_cec.lib"
mkdir -p "$GEN_DIR"

echo "[synth_oss_bus] repo=$OSS_SIM_REPO"
echo "[synth_oss_bus] out=$OUT_DIR"
echo "[synth_oss_bus] yosys=$("$YOSYS_BIN" -V)"

# 1. Emit Liberty library matching `LeanQbe.T.Examples.Cec.Netlist.Cells.genericCellLib` 1:1.
cat > "$LIB_FILE" <<'LIBEOF'
library(generic_cec) {
  cell(BUF) {
    area: 1;
    pin(A) { direction: input; }
    pin(Y) { direction: output; function: "A"; }
  }
  cell(INV) {
    area: 1;
    pin(A) { direction: input; }
    pin(Y) { direction: output; function: "!A"; }
  }
  cell(AND2) {
    area: 2;
    pin(A) { direction: input; }
    pin(B) { direction: input; }
    pin(Y) { direction: output; function: "(A * B)"; }
  }
  cell(OR2) {
    area: 2;
    pin(A) { direction: input; }
    pin(B) { direction: input; }
    pin(Y) { direction: output; function: "(A + B)"; }
  }
  cell(NAND2) {
    area: 2;
    pin(A) { direction: input; }
    pin(B) { direction: input; }
    pin(Y) { direction: output; function: "!(A * B)"; }
  }
  cell(NOR2) {
    area: 2;
    pin(A) { direction: input; }
    pin(B) { direction: input; }
    pin(Y) { direction: output; function: "!(A + B)"; }
  }
  cell(XOR2) {
    area: 3;
    pin(A) { direction: input; }
    pin(B) { direction: input; }
    pin(Y) { direction: output; function: "(A ^ B)"; }
  }
  cell(XNOR2) {
    area: 3;
    pin(A) { direction: input; }
    pin(B) { direction: input; }
    pin(Y) { direction: output; function: "!(A ^ B)"; }
  }
  cell(MUX2) {
    area: 4;
    pin(A) { direction: input; }
    pin(B) { direction: input; }
    pin(S) { direction: input; }
    pin(Y) { direction: output; function: "((!S * A) + (S * B))"; }
  }
  cell(AOI21) {
    area: 3;
    pin(A1) { direction: input; }
    pin(A2) { direction: input; }
    pin(B)  { direction: input; }
    pin(Y)  { direction: output; function: "!((A1 * A2) + B)"; }
  }
  cell(OAI21) {
    area: 3;
    pin(A1) { direction: input; }
    pin(A2) { direction: input; }
    pin(B)  { direction: input; }
    pin(Y)  { direction: output; function: "!((A1 + A2) * B)"; }
  }
  cell(AOI22) {
    area: 4;
    pin(A1) { direction: input; }
    pin(A2) { direction: input; }
    pin(B1) { direction: input; }
    pin(B2) { direction: input; }
    pin(Y)  { direction: output; function: "!((A1 * A2) + (B1 * B2))"; }
  }
  cell(OAI22) {
    area: 4;
    pin(A1) { direction: input; }
    pin(A2) { direction: input; }
    pin(B1) { direction: input; }
    pin(B2) { direction: input; }
    pin(Y)  { direction: output; function: "!((A1 + A2) * (B1 + B2))"; }
  }
  cell(TIE0) {
    area: 1;
    pin(Y) { direction: output; function: "0"; }
  }
  cell(TIE1) {
    area: 1;
    pin(Y) { direction: output; function: "1"; }
  }
  cell(DFF) {
    area: 6;
    ff(IQ, IQN) { clocked_on: "CLK"; next_state: "D"; }
    pin(CLK) { direction: input; clock: true; }
    pin(D)   { direction: input; }
    pin(Q)   { direction: output; function: "IQ"; }
  }
  cell(DFF_ARST) {
    area: 7;
    ff(IQ, IQN) { clocked_on: "CLK"; next_state: "D"; clear: "RST"; }
    pin(CLK) { direction: input; clock: true; }
    pin(RST) { direction: input; }
    pin(D)   { direction: input; }
    pin(Q)   { direction: output; function: "IQ"; }
  }
  cell(DFF_ARST_N) {
    area: 7;
    ff(IQ, IQN) { clocked_on: "CLK"; next_state: "D"; clear: "!RST_N"; }
    pin(CLK)   { direction: input; clock: true; }
    pin(RST_N) { direction: input; }
    pin(D)     { direction: input; }
    pin(Q)     { direction: output; function: "IQ"; }
  }
  cell(DFF_ASET) {
    area: 7;
    ff(IQ, IQN) { clocked_on: "CLK"; next_state: "D"; preset: "SET"; }
    pin(CLK) { direction: input; clock: true; }
    pin(SET) { direction: input; }
    pin(D)   { direction: input; }
    pin(Q)   { direction: output; function: "IQ"; }
  }
  cell(DFF_ASET_N) {
    area: 7;
    ff(IQ, IQN) { clocked_on: "CLK"; next_state: "D"; preset: "!SET_N"; }
    pin(CLK)   { direction: input; clock: true; }
    pin(SET_N) { direction: input; }
    pin(D)     { direction: input; }
    pin(Q)     { direction: output; function: "IQ"; }
  }
}
LIBEOF

# 2. Generate verbatim Migen wrappers using the repo's pinned migen / litex / soc_oss.
PYTHONPATH="$OSS_SIM_REPO/deps/migen:$OSS_SIM_REPO/deps/litex:$OSS_SIM_REPO/deps:${PYTHONPATH:-}" \
  "$PYTHON_BIN" - "$GEN_DIR" "$CHANNELS_ONLY" "$WITH_FLAT_BUS" "$PORT_CHANNELS_ONLY" <<'PY'
import os, sys
from migen import *
from migen.fhdl import verilog
from litex.soc.interconnect import ahb
from litex.soc.interconnect.axi import AXILiteInterface
from soc_oss.apb import AHB2APB, APBInterface
from soc_oss.axil_cdc import AXILiteCDC
from soc_oss.axil_ahb_adapter import AXILite2AHBAdapter
from soc_oss.axil_crossbar import AXILiteCrossbar

gen_dir = sys.argv[1]
channels_only = (sys.argv[2] == "1")
with_flat_bus = (sys.argv[3] == "1")
port_channels_only = (sys.argv[4] == "1")

def axil_ios(x):
    s = set()
    for ch in (x.aw, x.w, x.b, x.ar, x.r):
        s |= set(ch.flatten())
    return s

class DummyPlatform:
    def __init__(self):
        self.sources = []
    def add_source(self, s):
        self.sources.append(s)

# 1. Standalone AHB2APB (base=0x124000, matching bao_common.py bio_bdma SFR port)
class StandaloneAhb2Apb(Module):
    def __init__(self, base=0x124000):
        self.s_ahb = ahb.AHBInterface(data_width=32, address_width=32)
        self.m_apb = APBInterface(data_width=32, address_width=12)
        self.submodules.bridge = AHB2APB(self.s_ahb, self.m_apb, base=base)
        self.comb += [
            self.m_apb.presetn.eq(~ResetSignal()),
            self.m_apb.pprot.eq(0),
            self.m_apb.pnse.eq(0),
        ]

m1 = StandaloneAhb2Apb(0x124000)
ios1 = {
    m1.s_ahb.addr, m1.s_ahb.burst, m1.s_ahb.mastlock, m1.s_ahb.prot,
    m1.s_ahb.size, m1.s_ahb.trans, m1.s_ahb.wdata, m1.s_ahb.write,
    m1.s_ahb.sel, m1.s_ahb.rdata, m1.s_ahb.readyout, m1.s_ahb.resp,
    m1.m_apb.paddr, m1.m_apb.psel, m1.m_apb.penable, m1.m_apb.pwdata,
    m1.m_apb.pwrite, m1.m_apb.pstrb, m1.m_apb.pprot, m1.m_apb.pactive,
    m1.m_apb.prdata, m1.m_apb.pready, m1.m_apb.pslverr,
}
with open(os.path.join(gen_dir, "ahb2apb_bio_sfr.v"), "w") as f:
    f.write(str(verilog.convert(m1, ios=ios1, name="ahb2apb_bio_sfr")))

# 2. Composed 1-channel Path 1 slice: axil_cdc (sys->p) -> axi2ahb (p) -> AHB2APB (p)
class OssBioChannel(Module):
    def __init__(self, base=0x124000):
        plat = DummyPlatform()
        self.clock_domains.cd_sys = ClockDomain("sys")
        self.clock_domains.cd_p   = ClockDomain("p")
        self.s_axil = AXILiteInterface(clock_domain="sys", name="s_axil")
        slower_axil = AXILiteInterface(clock_domain="p", name="slower_axil")
        self.submodules.cdc = AXILiteCDC(plat, self.s_axil, slower_axil)
        s_ahb = ahb.AHBInterface(data_width=32, address_width=32)
        self.submodules.a2h = ClockDomainsRenamer({"sys": "p"})(
            AXILite2AHBAdapter(plat, slower_axil, s_ahb))
        self.m_apb = APBInterface(data_width=32, address_width=12)
        self.submodules.h2p = ClockDomainsRenamer({"sys": "p"})(
            AHB2APB(s_ahb, self.m_apb, base=base))

if not port_channels_only:
    m2 = OssBioChannel(0x124000)
    ios2 = (
        axil_ios(m2.s_axil)
        | {m2.m_apb.paddr, m2.m_apb.psel, m2.m_apb.penable, m2.m_apb.pwdata,
           m2.m_apb.pwrite, m2.m_apb.pstrb, m2.m_apb.pactive,
           m2.m_apb.prdata, m2.m_apb.pready, m2.m_apb.pslverr}
        | {m2.cd_sys.clk, m2.cd_sys.rst, m2.cd_p.clk, m2.cd_p.rst}
    )
    with open(os.path.join(gen_dir, "oss_bio_chan.v"), "w") as f:
        f.write(str(verilog.convert(m2, ios=ios2, name="oss_bio_chan")))

# 2b. Remaining 8 per-port Path 1 channels (imem0..3 = 0x125000..0x128000, fifo0..3 = 0x129000..0x12C000)
port_chan_specs = [
    ("oss_bio_chan_imem0", 0x125000),
    ("oss_bio_chan_imem1", 0x126000),
    ("oss_bio_chan_imem2", 0x127000),
    ("oss_bio_chan_imem3", 0x128000),
    ("oss_bio_chan_fifo0", 0x129000),
    ("oss_bio_chan_fifo1", 0x12A000),
    ("oss_bio_chan_fifo2", 0x12B000),
    ("oss_bio_chan_fifo3", 0x12C000),
]
for nm, base_addr in port_chan_specs:
    mc = OssBioChannel(base_addr)
    iosc = (
        axil_ios(mc.s_axil)
        | {mc.m_apb.paddr, mc.m_apb.psel, mc.m_apb.penable, mc.m_apb.pwdata,
           mc.m_apb.pwrite, mc.m_apb.pstrb, mc.m_apb.pactive,
           mc.m_apb.prdata, mc.m_apb.pready, mc.m_apb.pslverr}
        | {mc.cd_sys.clk, mc.cd_sys.rst, mc.cd_p.clk, mc.cd_p.rst}
    )
    with open(os.path.join(gen_dir, f"{nm}.v"), "w") as f:
        f.write(str(verilog.convert(mc, ios=iosc, name=nm)))

if not channels_only:
    # 3. 1x9 and 2x9 BIO pxbar slices
    class OssPxbarBioSlice(Module):
        def __init__(self, s_count=1):
            plat = DummyPlatform()
            self.clock_domains.cd_sys = ClockDomain("sys")
            self.submodules.pxbar = AXILiteCrossbar(plat)
            self.s_axils = []
            for s in range(s_count):
                sx = AXILiteInterface(clock_domain="sys", name=f"s{s}_axil")
                self.pxbar.add_slave(name=f"s{s}", s_axil=sx)
                self.s_axils.append(sx)
            self.m_axils = []
            names = ["bio_bdma"] + [f"bio_imem{i}" for i in range(4)] + [f"bio_fifo{i}" for i in range(4)]
            for idx, nm in enumerate(names):
                mx = AXILiteInterface(clock_domain="sys", name=nm)
                self.pxbar.add_master(name=nm, m_axil=mx, origin=0x5012_4000 + idx * 0x1000, size=0x1000)
                self.m_axils.append(mx)

    for sc in (1, 2):
        mp = OssPxbarBioSlice(s_count=sc)
        iosp = {mp.cd_sys.clk, mp.cd_sys.rst}
        for x in mp.s_axils + mp.m_axils:
            iosp |= axil_ios(x)
        with open(os.path.join(gen_dir, f"oss_pxbar_{sc}x9_bio.v"), "w") as f:
            f.write(str(verilog.convert(mp, ios=iosp, name=f"oss_pxbar_{sc}x9_bio")))

    # 4. Full 2x15 pxbar matching bao_common.py
    class OssPxbarFull2x15(Module):
        def __init__(self):
            plat = DummyPlatform()
            self.clock_domains.cd_sys = ClockDomain("sys")
            self.submodules.pxbar = AXILiteCrossbar(plat)
            self.s_p = AXILiteInterface(clock_domain="sys", name="p_axil")
            self.s_d = AXILiteInterface(clock_domain="sys", name="dma_axil")
            self.pxbar.add_slave(name="p_axil", s_axil=self.s_p)
            self.pxbar.add_slave(name="dma_axil", s_axil=self.s_d)
            self.m_axils = []
            axi_peri_map = [
                ("testbench", 0x4008_0000, 0x1_0000),
                ("duart",     0x4004_2000, 0x0_1000),
                ("bio_bdma",  0x5012_4000, 0x0_1000),
                ("bio_imem0", 0x5012_5000, 0x0_1000),
                ("bio_imem1", 0x5012_6000, 0x0_1000),
                ("bio_imem2", 0x5012_7000, 0x0_1000),
                ("bio_imem3", 0x5012_8000, 0x0_1000),
                ("bio_fifo0", 0x5012_9000, 0x0_1000),
                ("bio_fifo1", 0x5012_A000, 0x0_1000),
                ("bio_fifo2", 0x5012_B000, 0x0_1000),
                ("bio_fifo3", 0x5012_C000, 0x0_1000),
                ("mbox_apb",  0x4001_3000, 0x0_1000),
                ("iox",       0x5012_F000, 0x0_1000),
                ("ifram0",    0x5000_0000, 128*1024),
                ("ifram1",    0x5002_0000, 128*1024),
            ]
            for nm, orig, sz in axi_peri_map:
                mx = AXILiteInterface(clock_domain="sys", name=nm)
                self.pxbar.add_master(name=nm, m_axil=mx, origin=orig, size=sz)
                self.m_axils.append(mx)

    mfull = OssPxbarFull2x15()
    iosf = {mfull.cd_sys.clk, mfull.cd_sys.rst} | axil_ios(mfull.s_p) | axil_ios(mfull.s_d)
    for x in mfull.m_axils:
        iosf |= axil_ios(x)
    with open(os.path.join(gen_dir, "oss_pxbar_2x15_full.v"), "w") as f:
        f.write(str(verilog.convert(mfull, ios=iosf, name="oss_pxbar_2x15_full")))

    if with_flat_bus:
        class OssBioBus1x9(Module):
            def __init__(self):
                plat = DummyPlatform()
                self.clock_domains.cd_sys = ClockDomain("sys")
                self.clock_domains.cd_p   = ClockDomain("p")
                self.submodules.pxbar = AXILiteCrossbar(plat)
                self.p_axil = AXILiteInterface(clock_domain="sys", name="p_axil")
                self.pxbar.add_slave(name="p_axil", s_axil=self.p_axil)
                self.apbs = []
                names = ["bio_bdma"] + [f"bio_imem{i}" for i in range(4)] + [f"bio_fifo{i}" for i in range(4)]
                for idx, nm in enumerate(names):
                    orig = 0x5012_4000 + idx * 0x1000
                    mx = AXILiteInterface(clock_domain="sys", name=nm + "_axil")
                    self.pxbar.add_master(name=nm, m_axil=mx, origin=orig, size=0x1000)
                    slower = AXILiteInterface(clock_domain="p", name=nm + "_slower")
                    self.submodules += AXILiteCDC(plat, mx, slower)
                    ahb_if = ahb.AHBInterface(data_width=32, address_width=32)
                    self.submodules += ClockDomainsRenamer({"sys": "p"})(
                        AXILite2AHBAdapter(plat, slower, ahb_if))
                    apb_if = APBInterface(data_width=32, address_width=12)
                    self.submodules += ClockDomainsRenamer({"sys": "p"})(
                        AHB2APB(ahb_if, apb_if, base=(orig & 0xFF_FFFF)))
                    self.apbs.append((nm, apb_if))

        mbus = OssBioBus1x9()
        iosb = {mbus.cd_sys.clk, mbus.cd_sys.rst, mbus.cd_p.clk, mbus.cd_p.rst} | axil_ios(mbus.p_axil)
        for _, a in mbus.apbs:
            iosb |= {a.paddr, a.psel, a.penable, a.pwdata, a.pwrite, a.pstrb, a.pactive,
                     a.prdata, a.pready, a.pslverr}
        with open(os.path.join(gen_dir, "oss_bio_bus_1x9.v"), "w") as f:
            f.write(str(verilog.convert(mbus, ios=iosb, name="oss_bio_bus_1x9")))
PY

# 3. Emit Path 2 wrapper combining `oss_ahb_to_apb` + 16-way `apb_mux` (matching `amba_components.sv`).
if [ "$CHANNELS_ONLY" -eq 0 ]; then
cat > "$GEN_DIR/oss_ahb_to_apb_bio_mux.sv" <<'SVEOF'
module oss_ahb_to_apb_bio_mux (
    input  logic        HCLK,
    input  logic        HRESETn,
    input  logic        PCLKEN,
    input  logic        HSEL,
    input  logic [15:0] HADDR,
    input  logic [1:0]  HTRANS,
    input  logic [2:0]  HSIZE,
    input  logic [3:0]  HPROT,
    input  logic        HWRITE,
    input  logic        HREADY,
    input  logic [31:0] HWDATA,
    output logic        HREADYOUT,
    output logic [31:0] HRDATA,
    output logic        HRESP,
    output logic [15:0] PSEL_VEC,
    output logic [11:0] PADDR,
    output logic        PENABLE,
    output logic        PWRITE,
    output logic [3:0]  PSTRB,
    output logic [2:0]  PPROT,
    output logic [31:0] PWDATA,
    output logic        APBACTIVE,
    input  logic [16*32-1:0] PRDATA_VEC,
    input  logic [15:0] PREADY_VEC,
    input  logic [15:0] PSLVERR_VEC
);
    logic [15:0] raw_paddr;
    logic        raw_psel, raw_pready, raw_pslverr;
    logic [31:0] raw_prdata;

    oss_ahb_to_apb #(.ADDRWIDTH(16), .REGISTER_RDATA(1), .REGISTER_WDATA(0)) uapbbdg (
        .HCLK(HCLK), .HRESETn(HRESETn), .PCLKEN(PCLKEN),
        .HSEL(HSEL), .HADDR(HADDR), .HTRANS(HTRANS), .HSIZE(HSIZE),
        .HPROT(HPROT), .HWRITE(HWRITE), .HREADY(HREADY), .HWDATA(HWDATA),
        .HREADYOUT(HREADYOUT), .HRDATA(HRDATA), .HRESP(HRESP),
        .PADDR(raw_paddr), .PENABLE(PENABLE), .PWRITE(PWRITE), .PSTRB(PSTRB),
        .PPROT(PPROT), .PWDATA(PWDATA), .PSEL(raw_psel), .APBACTIVE(APBACTIVE),
        .PRDATA(raw_prdata), .PREADY(raw_pready), .PSLVERR(raw_pslverr)
    );

    assign PADDR = raw_paddr[11:0];
    logic [3:0] paddrdec;
    assign paddrdec = raw_paddr[15:12];
    logic [15:0] preadyall, pslverrall;
    genvar i;
    generate
        for (i = 0; i < 16; i = i + 1) begin : GenRnd
            assign PSEL_VEC[i]   = raw_psel & (paddrdec == i[3:0]);
            assign preadyall[i]  = PREADY_VEC[i]  & PSEL_VEC[i];
            assign pslverrall[i] = PSLVERR_VEC[i] & PSEL_VEC[i];
        end
    endgenerate
    assign raw_pready  = |preadyall;
    assign raw_pslverr = |pslverrall;
    always_comb begin
        raw_prdata = 32'h0;
        for (int k = 0; k < 16; k = k + 1) begin
            raw_prdata = raw_prdata | (PSEL_VEC[k] ? PRDATA_VEC[k*32 +: 32] : 32'h0);
        end
    end
endmodule
SVEOF
fi

VAXI="$OSS_SIM_REPO/deps/verilog-axi/rtl"
A2H="$OSS_SIM_REPO/deps/axi2ahb"
AMBA="$OSS_SIM_REPO/rtl/modules/amba/rtl"

CDC_SRCS="$VAXI/axil_cdc_wr.v $VAXI/axil_cdc_rd.v $VAXI/axil_cdc.v"
A2H_SRCS="$A2H/prgen_fifo.v $A2H/axi2ahb_cmd.v $A2H/axi2ahb_ctrl.v $A2H/axi2ahb_wr_fifo.v $A2H/axi2ahb_rd_fifo.v $A2H/axi2ahb.v"
XBAR_SRCS="$VAXI/arbiter.v $VAXI/priority_encoder.v $VAXI/axil_register_wr.v $VAXI/axil_register_rd.v $VAXI/axil_crossbar_addr.v $VAXI/axil_crossbar_wr.v $VAXI/axil_crossbar_rd.v $VAXI/axil_crossbar.v"

run_yosys() {
  local out_name="$1"
  local top="$2"
  local read_cmd="$3"
  local extra_pre="$4"
  local extra_post_abc="$5"
  local out_file="$OUT_DIR/${out_name}_gl.v"
  local log_file="$OUT_DIR/${out_name}.log"
  echo "[synth_oss_bus] synthesizing ${out_name}_gl.v (top=${top})..."
  "$YOSYS_BIN" -l "$log_file" -p "
    read_liberty -lib $LIB_FILE
    $read_cmd
    $extra_pre
    hierarchy -check -top $top
    proc
    flatten
    $( [ "$extra_pre" = "DELETE_PRINT" ] && echo "delete t:\$print" || true )
    opt -full
    memory -nomap
    opt -full
    memory_map
    opt -full
    techmap
    opt -full
    dfflegalize -cell \$_DFF_P_ 01 -cell \$_DFF_PP0_ 0 -cell \$_DFF_PN0_ 0 -cell \$_DFF_PP1_ 1 -cell \$_DFF_PN1_ 1
    dfflibmap -liberty $LIB_FILE
    abc -liberty $LIB_FILE
    $extra_post_abc
    opt_clean -purge
    hilomap -hicell TIE1 Y -locell TIE0 Y
    opt_clean -purge
    check -assert
    stat -liberty $LIB_FILE
    write_verilog -noattr -noexpr -nohex -simple-lhs $out_file
  " >/dev/null
}

run_yosys_xbar() {
  local out_name="$1"
  local top="$2"
  local srcs="$3"
  local out_file="$OUT_DIR/${out_name}_gl.v"
  local log_file="$OUT_DIR/${out_name}.log"
  echo "[synth_oss_bus] synthesizing ${out_name}_gl.v (top=${top})..."
  "$YOSYS_BIN" -l "$log_file" -p "
    read_liberty -lib $LIB_FILE
    read_verilog $srcs
    hierarchy -check -top $top
    proc
    flatten
    delete t:\$print
    opt -full
    memory -nomap
    opt -full
    memory_map
    opt -full
    techmap
    opt -full
    dfflegalize -cell \$_DFF_P_ 01 -cell \$_DFF_PP0_ 0 -cell \$_DFF_PN0_ 0 -cell \$_DFF_PP1_ 1 -cell \$_DFF_PN1_ 1
    dfflibmap -liberty $LIB_FILE
    abc -liberty $LIB_FILE
    opt_clean -purge
    hilomap -hicell TIE1 Y -locell TIE0 Y
    opt_clean -purge
    check -assert
    stat -liberty $LIB_FILE
    write_verilog -noattr -noexpr -nohex -simple-lhs $out_file
  " >/dev/null
}

# 4. Synthesize the Path 1 channel netlists
if [ "$PORT_CHANNELS_ONLY" -eq 0 ]; then
  run_yosys "ahb2apb_bio_sfr" "ahb2apb_bio_sfr" "read_verilog $GEN_DIR/ahb2apb_bio_sfr.v" "" ""
  run_yosys "axil_cdc" "axil_cdc" "read_verilog $CDC_SRCS" "" ""
  run_yosys "axi2ahb" "axi2ahb" "read_verilog $A2H_SRCS" "" ""
  run_yosys "oss_bio_chan" "oss_bio_chan" "read_verilog $CDC_SRCS $A2H_SRCS $GEN_DIR/oss_bio_chan.v" "" "setundef -zero"
fi
for pnm in oss_bio_chan_imem0 oss_bio_chan_imem1 oss_bio_chan_imem2 oss_bio_chan_imem3 \
           oss_bio_chan_fifo0 oss_bio_chan_fifo1 oss_bio_chan_fifo2 oss_bio_chan_fifo3; do
  run_yosys "$pnm" "$pnm" "read_verilog $CDC_SRCS $A2H_SRCS $GEN_DIR/${pnm}.v" "" "setundef -zero"
done

# 5. Synthesize Path 1 crossbars and Path 2 Daric OSS bridges
if [ "$CHANNELS_ONLY" -eq 0 ]; then
  run_yosys_xbar "oss_pxbar_1x9_bio" "oss_pxbar_1x9_bio" "$XBAR_SRCS $GEN_DIR/oss_pxbar_1x9_bio.v"
  run_yosys_xbar "oss_pxbar_2x9_bio" "oss_pxbar_2x9_bio" "$XBAR_SRCS $GEN_DIR/oss_pxbar_2x9_bio.v"
  run_yosys_xbar "oss_pxbar_2x15_full" "oss_pxbar_2x15_full" "$XBAR_SRCS $GEN_DIR/oss_pxbar_2x15_full.v"
  if [ "$WITH_FLAT_BUS" -eq 1 ]; then
    run_yosys_xbar "oss_bio_bus_1x9" "oss_bio_bus_1x9" "$XBAR_SRCS $CDC_SRCS $A2H_SRCS $GEN_DIR/oss_bio_bus_1x9.v"
  fi
  run_yosys "oss_ahb_to_apb" "oss_ahb_to_apb" "read_verilog -sv $AMBA/oss_ahb_to_apb.sv" "" ""
  run_yosys "oss_ahb_to_apb_bio_mux" "oss_ahb_to_apb_bio_mux" \
    "read_verilog -sv $AMBA/oss_ahb_to_apb.sv $GEN_DIR/oss_ahb_to_apb_bio_mux.sv" "" ""
  run_yosys "oss_ahb_to_ahb_sync_b0" "oss_ahb_to_ahb_sync" \
    "read_verilog -sv $AMBA/oss_ahb_to_ahb_sync_err_canc.sv $AMBA/oss_ahb_to_ahb_sync.sv" \
    "chparam -set BURST 0 oss_ahb_to_ahb_sync" "setundef -zero"
  run_yosys "oss_ahb_to_ahb_sync_b1" "oss_ahb_to_ahb_sync" \
    "read_verilog -sv $AMBA/oss_ahb_to_ahb_sync_err_canc.sv $AMBA/oss_ahb_to_ahb_sync.sv" \
    "chparam -set BURST 1 oss_ahb_to_ahb_sync" ""
fi

echo "[synth_oss_bus] done. SHA-256 digests:"
(cd "$OUT_DIR" && sha256sum ./*_gl.v)
