/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.State

/-!
# Baochip-1x BIO Memory Map, BDMA Address Filter, and Load/Store Semantics (`BioIsa.Memory`)

Specifies the exact address routing implemented by `bio_bdma.sv`, `axil_crossbar`,
`axil_filter`, and `picorv32` (`CATCH_MISALIGN = 0`):

- **`0x0000_0000 .. 0x0FFF_FFFF`** (`addr[31:28] == 0`):
  Core-private 4 KiB RAM (`bioram1kx32`), aliased modulo 4 KiB via `addr[11:2]`
  (`bio_bdma.sv:1755,1770`).
- **`0x4000_0000 .. 0x5FFF_FFFF`** (`addr[31:29] == 0b010`):
  BDMA peripheral (AHB) master `m0` (`bio_bdma.sv:1198-1199`), subject to `peri_filter`.
  If allowed, accesses `addr`; if filtered out, **redirects to `periGutter`** (does not
  trap or drop; `bio_bdma.sv:2562,2576`, `ERRATA.md` E11).
- **`0x6000_0000 .. 0x7FFF_FFFF`** (`addr[31:29] == 0b011`):
  BDMA memory (AXI) master `m1` (`bio_bdma.sv:1198-1199`), subject to `mem_filter`.
  If allowed, accesses `addr`; if filtered out, **redirects to `memGutter`**.
- **`0x1000_0000 .. 0x3FFF_FFFF` and `0x8000_0000 .. 0xFFFF_FFFF`**:
  Unmapped in `axil_crossbar`: crossbar responds with `DECERR` (reads return `0#32`,
  writes are dropped; `picorv32_axi_adapter` ignores `rresp`/`bresp`, no trap; E11).
- **Silicon erratum E11 (`bio_bdma.sv:1478`):** `disableFilterMem` disables **both**
  `mem_filter` and `peri_filter`; `disableFilterPeri` has no effect in silicon.
- **Misaligned accesses (`CATCH_MISALIGN = 0`, E6):** `LW`/`SW` truncate `addr[1:0]`;
  `LH`/`LHU`/`SH` truncate `addr[0]`; no alignment traps occur.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa

/-! ## 1. Address Filter & Routing -/

/-- Check whether 4 KiB page `page = addr[31:12]` matches a single whitelist window `r`.
Follows `axil_filter` (`bio_bdma.sv:2547-2551`) verbatim: 21-bit saturating upper bound
`min(base + length, 0xFFFFF)` with strict `<`, so page `0xFFFFF` never matches (E11). -/
@[expose] def filterRangeMatches (r : FilterRange) (page : BitVec 20) : Bool :=
  let sum21 : BitVec 21 := r.base.zeroExtend 21 + r.length.zeroExtend 21
  let bound : BitVec 20 :=
    if (0x0FFFFF#21).ult sum21 then 0xFFFFF#20 else sum21.truncate 20
  !(page.ult r.base) && page.ult bound

/-- Whether `axil_filter` allows external address `addr` through without gutter redirection.
Matches `bio_bdma.sv:1342,1478,2556-2557`: uses `cfg.disableFilterMem` for BOTH memory
and peripheral filters (E11). -/
@[expose] def filterAllows (cfg : FilterConfig) (addr : BitVec 32) : Bool :=
  let page := addr.extractLsb' 12 20
  cfg.disableFilterMem ||
  filterRangeMatches cfg.r0 page ||
  filterRangeMatches cfg.r1 page ||
  filterRangeMatches cfg.r2 page ||
  filterRangeMatches cfg.r3 page

/-- Decoded destination of a 32-bit BIO address (word-aligned bus view). -/
inductive AddrRegion where
  /-- Core-private 4 KiB RAM (`addr[31:28] == 0`), indexed by `addr[11:2]`. -/
  | localRam (wordIdx : BitVec 10)
  /-- BDMA peripheral AHB window (`0x4000_0000..0x5FFF_FFFF`); `filtered = true` means
  `busAddr` was redirected to `periGutter`. -/
  | bdmaPeri (busAddr : BitVec 32) (filtered : Bool)
  /-- BDMA memory AXI window (`0x6000_0000..0x7FFF_FFFF`); `filtered = true` means
  `busAddr` was redirected to `memGutter`. -/
  | bdmaMem (busAddr : BitVec 32) (filtered : Bool)
  /-- Unmapped BDMA address (`0x1000_0000..0x3FFF_FFFF` or `0x8000_0000..0xFFFF_FFFF`):
  `axil_crossbar` returns `DECERR` (reads `0`, writes dropped). -/
  | bdmaUnmapped
  deriving Repr, BEq, DecidableEq

/-- Route any 32-bit address according to `bio_bdma.sv:1198-1199,1770,2562,2576`.
`picorv32` issues word-aligned addresses (`addr &&& ~~~3#32`) on `mem_addr` (`picorv32.v:433`).
Note on gutter alignment: `memGutter`/`periGutter` are 32-bit host-configured physical
addresses; `bioReadWord32`/`bioWriteMasked` word-index via `busAddr.extractLsb' 2 30`
(matching standard 4-byte-aligned gutter addresses). -/
@[expose] def routeAddr (cfg : FilterConfig) (addr : BitVec 32) : AddrRegion :=
  let aligned := addr &&& ~~~3#32
  if aligned.extractLsb' 28 4 == 0#4 then
    .localRam (aligned.extractLsb' 2 10)
  else
    let top3 := aligned.extractLsb' 29 3
    if top3 == 0b010#3 then
      if filterAllows cfg aligned then .bdmaPeri aligned false
      else .bdmaPeri cfg.periGutter true
    else if top3 == 0b011#3 then
      if filterAllows cfg aligned then .bdmaMem aligned false
      else .bdmaMem cfg.memGutter true
    else
      .bdmaUnmapped

/-! ## 2. Word, Halfword, Byte Read/Write Operations -/

/-- Read a 32-bit word from the core's view of memory at `addr` (ignoring `addr[1:0]`, E6). -/
@[expose] def bioReadWord32 (cid : CoreId) (shared : BioSharedState) (addr : BitVec 32) :
    BitVec 32 :=
  match routeAddr shared.filter addr with
  | .localRam widx       => (shared.imems.get cid).readWord widx
  | .bdmaPeri busAddr _  => shared.extMem.readWord (busAddr.extractLsb' 2 30)
  | .bdmaMem  busAddr _  => shared.extMem.readWord (busAddr.extractLsb' 2 30)
  | .bdmaUnmapped        => 0#32

/-- Read a byte at `addr` (`LB`/`LBU`, `picorv32.v:476-481`). -/
@[expose] def bioReadByte (cid : CoreId) (shared : BioSharedState) (addr : BitVec 32) :
    BitVec 8 :=
  let w := bioReadWord32 cid shared addr
  match (addr.extractLsb' 0 2).toNat with
  | 0 => w.extractLsb' 0 8
  | 1 => w.extractLsb' 8 8
  | 2 => w.extractLsb' 16 8
  | _ => w.extractLsb' 24 8

/-- Read a halfword at `addr` (ignoring `addr[0]`, `LH`/`LHU`, `picorv32.v:468-471`). -/
@[expose] def bioReadHalf (cid : CoreId) (shared : BioSharedState) (addr : BitVec 32) :
    BitVec 16 :=
  let w := bioReadWord32 cid shared addr
  if addr.getLsbD 1 then w.extractLsb' 16 16 else w.extractLsb' 0 16

/-- Write a 32-bit word with byte strobe `wstrb` at `addr` (word-aligned, `picorv32.v:459-483`). -/
@[expose] def bioWriteMasked (cid : CoreId) (shared : BioSharedState) (addr : BitVec 32)
    (wdata : BitVec 32) (wstrb : BitVec 4) : BioSharedState :=
  match routeAddr shared.filter addr with
  | .localRam widx =>
    let imem' := (shared.imems.get cid).writeMasked widx wdata wstrb
    { shared with imems := shared.imems.set cid imem' }
  | .bdmaPeri busAddr _ =>
    let ext' := shared.extMem.writeMasked (busAddr.extractLsb' 2 30) wdata wstrb
    { shared with extMem := ext' }
  | .bdmaMem busAddr _ =>
    let ext' := shared.extMem.writeMasked (busAddr.extractLsb' 2 30) wdata wstrb
    { shared with extMem := ext' }
  | .bdmaUnmapped =>
    shared

/-- Store a byte at `addr` (`SB`, `picorv32.v:473-475`). -/
@[expose] def bioWriteByte (cid : CoreId) (shared : BioSharedState) (addr : BitVec 32)
    (v : BitVec 8) : BioSharedState :=
  let lane := (addr.extractLsb' 0 2).toNat
  let wdata : BitVec 32 := v ++ (v ++ (v ++ v))
  let wstrb : BitVec 4 := 1#4 <<< lane
  bioWriteMasked cid shared addr wdata wstrb

/-- Store a halfword at `addr` (ignoring `addr[0]`, `SH`, `picorv32.v:465-467`). -/
@[expose] def bioWriteHalf (cid : CoreId) (shared : BioSharedState) (addr : BitVec 32)
    (v : BitVec 16) : BioSharedState :=
  let wdata : BitVec 32 := v ++ v
  let wstrb : BitVec 4 := if addr.getLsbD 1 then 0b1100#4 else 0b0011#4
  bioWriteMasked cid shared addr wdata wstrb

/-- Store a word at `addr` (ignoring `addr[1:0]`, `SW`, `picorv32.v:460-462`). -/
@[expose] def bioWriteWord32 (cid : CoreId) (shared : BioSharedState) (addr : BitVec 32)
    (v : BitVec 32) : BioSharedState :=
  bioWriteMasked cid shared addr v 0b1111#4

/-! ## 3. Instruction Fetch Helpers (`COMPRESSED_ISA = 1`, `picorv32.v:433-440`) -/

/-- Fetch the 16-bit low halfword at even address `pc`. -/
@[expose] def bioFetchHalf (cid : CoreId) (shared : BioSharedState) (pc : BitVec 32) :
    BitVec 16 :=
  bioReadHalf cid shared pc

/-- Fetch a 32-bit instruction starting at even address `pc` (handling halfword-aligned
instructions spanning two 32-bit memory words, `picorv32.v:437-439`). -/
@[expose] def bioFetchWord32 (cid : CoreId) (shared : BioSharedState) (pc : BitVec 32) :
    BitVec 32 :=
  let lo16 := bioReadHalf cid shared pc
  let hi16 := bioReadHalf cid shared (pc + 2#32)
  hi16 ++ lo16

/-! ## 4. Non-Aliasing Writable Address Predicates (`isFlatRamBioAddr`, `isFlatBioAddr`) -/

/-- Non-aliasing, non-filtered, plain-RAM BIO address predicate: either canonical local 4 KiB
RAM `[0, 0x1000)` or an allowed (unfiltered) BDMA memory-aperture (`0x6000_0000/29`) address.
Excludes the BDMA peripheral MMIO window (`0x4000_0000/29`, `bdmaPeri`), where real hardware
registers may have side effects and are NOT plain RAM. -/
@[expose] def isFlatRamBioAddr (cfg : FilterConfig) (a : BitVec 32) : Prop :=
  a.toNat < 0x1000 ∨ routeAddr cfg a = .bdmaMem (a &&& ~~~3#32) false

/-- Backwards-compatible non-aliasing writable BIO address predicate over `BioSharedState`'s
flat `extMem` model (includes `bdmaPeri` modeled as plain `extMem`; prefer `isFlatRamBioAddr`
when lifting pure-RAM `Kraken.RISCV` proofs so MMIO peripheral accesses are excluded). -/
@[expose] def isFlatBioAddr (cfg : FilterConfig) (a : BitVec 32) : Prop :=
  a.toNat < 0x1000 ∨
  routeAddr cfg a = .bdmaPeri (a &&& ~~~3#32) false ∨
  routeAddr cfg a = .bdmaMem  (a &&& ~~~3#32) false

/-- Every plain-RAM BIO address (`isFlatRamBioAddr`) satisfies `isFlatBioAddr`. -/
theorem isFlatBioAddr_of_isFlatRamBioAddr {cfg : FilterConfig} {a : BitVec 32}
    (h : isFlatRamBioAddr cfg a) : isFlatBioAddr cfg a := by
  rcases h with hloc | hmem
  · exact Or.inl hloc
  · exact Or.inr (Or.inr hmem)

end LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
