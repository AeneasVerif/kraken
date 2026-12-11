/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Prelude
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.FastWf
meta import LeanQbe.T.Examples.Quartz.Bao1x.Arch.FastWf
meta import LeanQbe.T.Examples.Quartz.Elab.QuartzTermElab
meta import LeanQbe.T.Examples.Quartz.Elab.StructElab

/-!
# Baochip-1x BIO AXI4-Lite DMA Address Filter (`axil_filter`)

Silicon-configuration Quartz model of `axil_filter` (`$BIO_EXT/bio_bdma.sv:2470-2583`,
parameter `RANGES = 4`), instantiated twice in `bio_bdma`:
- `mem_filter` (`axil_filter_RANGES41`, `0` FF, `1,129` combinational cells): filters the
  memory-space (`axim`) AXI4-Lite path using `filter_base[0..3]`, `filter_bounds[0..3]`,
  `mem_gutter`, and `disable_filter_mem` (`SFR_CONFIG[7]`).
- `peri_filter` (`axil_filter_RANGES40`, `0` FF, `970` combinational cells): filters the
  peripheral-space (`peri_cdc_axil` → `CM7AAB_DW_640` AHB bridge) path using the **same**
  `filter_base[0..3]`, `filter_bounds[0..3]`, `peri_gutter`, and — due to a top-level RTL wiring
  bug at `bio_bdma.sv:1478` confirmed in the silicon netlist — `disable_filter_mem`
  (`SFR_CONFIG[7]`) rather than `disable_filter_peri` (`SFR_CONFIG[6]`). In addition, synthesis constant-folded
  `peri_filter`'s unused `s_axi_awprot`/`s_axi_arprot` (tied to `3'b000` at the netlist port) to
  `m_axi_awprot = m_axi_arprot = 3'b000`.

### Exact RTL Behaviour (Purely Combinational, 0 FF)
`axil_filter` declares `input clk, resetn` ports that are unused (disconnected / tied to `0` by
synthesis); it contains **0 flip-flops**. Its exact combinational semantics are:
1. **Page-granularity matching (4 KiB pages, `addr[31:12]`):** for each range `k ∈ {0, 1, 2, 3}`,
   - `bounds_unchecked[k] = zeroExtend21(base[k]) + zeroExtend21(length[k])` (21-bit sum),
   - `bounds[k] = if bounds_unchecked[k] > 21'h0FFFFF then 20'hFFFFF else bounds_unchecked[k][19:0]`
     (20-bit saturated upper page bound),
   - `match[k](addr) := (addr[31:12] ≥ base[k]) ∧ (addr[31:12] < bounds[k])` (half-open page
     interval `[base[k], min(base[k] + length[k], 0xFFFFF))`).
2. **No per-range enable bit & unmatchable top page `0xFFFFF`:** a range is empty iff
   `length[k] = 0` or `base[k] = 0xFFFFF`. Because `bounds[k]` saturates at `0xFFFFF` and the
   upper check is strict `<`, the top 4 KiB page (`0xFFFF_F000 .. 0xFFFF_FFFF`) can **never**
   match any range while `disable_filter = 0`.
3. **Gutter redirection, NOT transaction dropping or AXI error synthesis:**
   - `allow_write := (∃ k, match[k](s_axi_awaddr)) ∨ disable_filter`,
   - `allow_read  := (∃ k, match[k](s_axi_araddr)) ∨ disable_filter`,
   - `m_axi_awaddr := if allow_write then s_axi_awaddr else gutter`,
   - `m_axi_araddr := if allow_read  then s_axi_araddr else gutter`.
   All other signals (`awvalid`, `awready`, `awprot`, `w*`, `b*`, `arvalid`, `arready`, `arprot`,
   `r*`) pass **straight through unchanged**. Thus disallowed requests are **still forwarded
   downstream** with their address replaced by `gutter`, and `s_axi_bresp`/`s_axi_rresp` are
   simply whatever the downstream slave at `gutter` returns (not a filter-generated error).
4. **Mid-transaction reprogramming hazard:** because `axil_filter` is purely combinational and
   `filter_base`/`filter_bounds`/`*_gutter`/`disable_filter_mem` come directly from `pclk`-domain
   SFRs without synchronization, updating any filter register while `awvalid`/`arvalid` is high
   immediately changes `m_axi_awaddr`/`m_axi_araddr` combinationally (violating AXI4-Lite payload
   stability, as warned at `bio_bdma.sv:2528-2529`).

Note: local AXI-Lite channel structs (`AxilAddrCh`, `AxilWCh`, `AxilBCh`, `AxilRCh`) will be
replaced by `Bio.Arch.Axil.Types` once sibling S6a's interface commit lands.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Filter

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Backend
open LeanQbe.T.Examples.Quartz.Elab
open LeanQbe.T.Examples.Quartz.Bao1x.Arch
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.FastWf

public section

/-! ## 1. Silicon Parameter Constants & Schemas (`quartz_struct!`) -/

/-- Number of whitelist address ranges in Baochip-1x BIO (`FILTER_RANGES = 4`). -/
@[expose] def filterRanges : Nat := 4

-- Local AXI4-Lite address channel (36 bits; temporary until S6a's `Bio.Arch.Axil.Types` merges).
quartz_struct! AxilAddrCh where
  addr  : BitVec 32
  prot  : BitVec 3
  valid : BitVec 1

-- Local AXI4-Lite W channel (37 bits; temporary until S6a's `Bio.Arch.Axil.Types` merges).
quartz_struct! AxilWCh where
  data  : BitVec 32
  strb  : BitVec 4
  valid : BitVec 1

-- Local AXI4-Lite B channel (3 bits; temporary until S6a's `Bio.Arch.Axil.Types` merges).
quartz_struct! AxilBCh where
  resp  : BitVec 2
  valid : BitVec 1

-- Local AXI4-Lite R channel (35 bits; temporary until S6a's `Bio.Arch.Axil.Types` merges).
quartz_struct! AxilRCh where
  data  : BitVec 32
  resp  : BitVec 2
  valid : BitVec 1

-- Host-programmed filter configuration mirroring `axil_filter` ports (`193` bits).
-- `base[k]` and `length[k]` are 20-bit page numbers (`4096`-byte pages); `gutter` is a full
-- 32-bit redirect address; `disable_filter = 1` bypasses all range checks.
quartz_struct! AxilFilterCfg where
  base           : QVec (BitVec 20) 4
  length         : QVec (BitVec 20) 4
  gutter         : BitVec 32
  disable_filter : BitVec 1

-- Full combinational input bundle for `axil_filter` (mirroring RTL ports; unused `clk`/`resetn`
-- are omitted as `axil_filter` has 0 flip-flops).
quartz_struct! AxilFilterIn where
  s_aw      : AxilAddrCh
  s_w       : AxilWCh
  s_bready  : BitVec 1
  s_ar      : AxilAddrCh
  s_rready  : BitVec 1
  m_awready : BitVec 1
  m_wready  : BitVec 1
  m_b       : AxilBCh
  m_arready : BitVec 1
  m_r       : AxilRCh
  cfg       : AxilFilterCfg

-- Full combinational output bundle for `axil_filter`.
quartz_struct! AxilFilterOut where
  m_aw      : AxilAddrCh
  m_w       : AxilWCh
  m_bready  : BitVec 1
  m_ar      : AxilAddrCh
  m_rready  : BitVec 1
  s_awready : BitVec 1
  s_wready  : BitVec 1
  s_b       : AxilBCh
  s_arready : BitVec 1
  s_r       : AxilRCh

/-- Zero-bit state type recording that `axil_filter` is purely combinational (`0` FF). -/
abbrev AxilFilterState : QType := .bits 0

/-! ## 2. Exact State-Size & Padding-Freedom Lemmas -/

theorem axilFilterState_size : AxilFilterState.size = 0 := rfl

theorem axilFilter_schemas_wf_noPadding :
    AxilFilterState.size = 0 ∧
    AxilFilterCfg.qtype.size = 193 ∧
    AxilFilterCfg.qtype.wf = true ∧ AxilFilterCfg.qtype.hasNoPadding = true ∧
    AxilFilterIn.qtype.wf = true ∧ AxilFilterIn.qtype.hasNoPadding = true ∧
    AxilFilterOut.qtype.wf = true ∧ AxilFilterOut.qtype.hasNoPadding = true := by
  decide

/-! ## 3. Range-Matching & Combinational Module `qAxilFilter` -/

/-- Single-range saturated upper bound and half-open page check matching `bio_bdma.sv:2547-2551`:
`bounds_unchecked = base + length` (21-bit), `bounds = min(bounds_unchecked, 20'hFFFFF)`,
`match = (page >= base) && (page < bounds)`. -/
@[expose] def rangeMatchExpr {var fn}
    (page baseK lenK : QExpr var fn (.bits 20)) : QEExpr var fn .bool :=
  (quartz|
    let bu : .bits 21 := (0#1 ++ $baseK) + (0#1 ++ $lenK)
    let bnd : .bits 20 := if bu > 0x0FFFFF#21 then 0xFFFFF#20 else bu[19:0]
    ($page >= $baseK) && ($page < bnd))

/-- Four-range whitelist + bypass predicate `allow(addr, cfg)` matching `bio_bdma.sv:2543-2558`. -/
@[expose] def axilFilterAllowExpr {var fn}
    (addr : QExpr var fn (.bits 32))
    (cfg : QExpr var fn AxilFilterCfg.qtype) : QEExpr var fn .bool :=
  (quartz|
    let page := ($addr)[31:12]
    let c := $cfg
    let m0 := $(rangeMatchExpr (quartz| page) (quartz| c.base[0#2]) (quartz| c.length[0#2]))
    let m1 := $(rangeMatchExpr (quartz| page) (quartz| c.base[1#2]) (quartz| c.length[1#2]))
    let m2 := $(rangeMatchExpr (quartz| page) (quartz| c.base[2#2]) (quartz| c.length[2#2]))
    let m3 := $(rangeMatchExpr (quartz| page) (quartz| c.base[3#2]) (quartz| c.length[3#2]))
    m0 || m1 || m2 || m3 || c.disable_filter)

/-- Combinational body of `axil_filter` (`bio_bdma.sv:2543-2582`). -/
@[expose] def axilFilterBody {var fn}
    (inp : QExpr var fn AxilFilterIn.qtype) : QEExpr var fn AxilFilterOut.qtype :=
  (quartz|
    let inp := $inp
    let allowWrite := $(axilFilterAllowExpr (quartz| inp.s_aw.addr) (quartz| inp.cfg))
    let allowRead  := $(axilFilterAllowExpr (quartz| inp.s_ar.addr) (quartz| inp.cfg))
    let mAwAddr := if allowWrite then inp.s_aw.addr else inp.cfg.gutter
    let mArAddr := if allowRead  then inp.s_ar.addr else inp.cfg.gutter
    { m_aw      := { addr := mAwAddr, prot := inp.s_aw.prot, valid := inp.s_aw.valid },
      m_w       := inp.s_w,
      m_bready  := inp.s_bready,
      m_ar      := { addr := mArAddr, prot := inp.s_ar.prot, valid := inp.s_ar.valid },
      m_rready  := inp.s_rready,
      s_awready := inp.m_awready,
      s_wready  := inp.m_wready,
      s_b       := inp.m_b,
      s_arready := inp.m_arready,
      s_r       := inp.m_r : AxilFilterOut })

/-- Canonical Quartz combinational module for `axil_filter` (`RANGES = 4`, `0` FF). -/
@[expose] def qAxilFilter : QCombModule AxilFilterIn.qtype AxilFilterOut.qtype :=
  mkCombE "axil_filter" fun inp => axilFilterBody (.var inp)

/-- Well-formedness certificate for `qAxilFilter` (`<= std3`). -/
theorem qAxilFilter_wf : qAxilFilter.Wf := by
  intro var1 var2 fn1 fn2
  dsimp only [qAxilFilter, mkCombE]
  fast_quartz_wf

/-! ## 4. `bio_bdma` Instance Configuration Wiring Helpers -/

/-- Configuration wiring for `mem_filter` (`bio_bdma.sv:1339-1342`):
uses `filter_base`, `filter_bounds`, `mem_gutter`, and `disable_filter_mem` (`SFR_CONFIG[7]`). -/
@[expose] def mkMemFilterCfg {var fn}
    (filterBase filterBounds : QExpr var fn (.array (.bits 20) 4))
    (memGutter : QExpr var fn (.bits 32))
    (disableFilterMem : QExpr var fn .bool) : QEExpr var fn AxilFilterCfg.qtype :=
  (quartz|
    { base           := $filterBase,
      length         := $filterBounds,
      gutter         := $memGutter,
      disable_filter := $disableFilterMem : AxilFilterCfg })

/-- Configuration wiring for `peri_filter` (`bio_bdma.sv:1475-1478`):
uses `filter_base`, `filter_bounds`, `peri_gutter`, and (matching the silicon RTL bug)
`disable_filter_mem` (`SFR_CONFIG[7]`), **not** `disable_filter_peri` (`SFR_CONFIG[6]`). -/
@[expose] def mkPeriFilterCfg {var fn}
    (filterBase filterBounds : QExpr var fn (.array (.bits 20) 4))
    (periGutter : QExpr var fn (.bits 32))
    (disableFilterMem : QExpr var fn .bool) : QEExpr var fn AxilFilterCfg.qtype :=
  (quartz|
    { base           := $filterBase,
      length         := $filterBounds,
      gutter         := $periGutter,
      disable_filter := $disableFilterMem : AxilFilterCfg })

end

end LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Filter
