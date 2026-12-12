/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Prelude
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.FastWf
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Types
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
  (`SFR_CONFIG[7]`) rather than `disable_filter_peri` (`SFR_CONFIG[6]`). In addition, synthesis
  constant-folded `peri_filter`'s unused `s_axi_awprot`/`s_axi_arprot` (tied to `3'b000` at the
  netlist port) to `m_axi_awprot = m_axi_arprot = 3'b000`.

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
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Filter

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Backend
open LeanQbe.T.Examples.Quartz.Elab
open LeanQbe.T.Examples.Quartz.Bao1x.Arch
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.FastWf
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Types

public section

/-! ## 1. Silicon Parameter Constants & Schemas (`quartz_struct!`) -/

/-- Number of whitelist address ranges in Baochip-1x BIO (`FILTER_RANGES = 4`). -/
@[expose] def filterRanges : Nat := 4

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
  s   : AxilReq
  m   : AxilRsp
  cfg : AxilFilterCfg

-- Full combinational output bundle for `axil_filter`.
quartz_struct! AxilFilterOut where
  m : AxilReq
  s : AxilRsp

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
    let allowWrite := $(axilFilterAllowExpr (quartz| inp.s.aw.addr) (quartz| inp.cfg))
    let allowRead  := $(axilFilterAllowExpr (quartz| inp.s.ar.addr) (quartz| inp.cfg))
    let mAwAddr := if allowWrite then inp.s.aw.addr else inp.cfg.gutter
    let mArAddr := if allowRead  then inp.s.ar.addr else inp.cfg.gutter
    { m := { aw     := { addr := mAwAddr, prot := inp.s.aw.prot, valid := inp.s.aw.valid },
             w      := inp.s.w,
             bready := inp.s.bready,
             ar     := { addr := mArAddr, prot := inp.s.ar.prot, valid := inp.s.ar.valid },
             rready := inp.s.rready },
      s := inp.m : AxilFilterOut })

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

/-! ## 5. Exact Mathematical Specification & Isolation / Gutter-Redirect Theorems (`<= std3`) -/

/-- Typed wrapper around `qAxilFilter.eval` returning the structured `AxilFilterOut` record. -/
@[expose] def evalFilter (inp : AxilFilterIn) : AxilFilterOut :=
  AxilFilterOut.ofQ (qAxilFilter.eval inp.toQ)

/-- 4 KiB page index `addr[31:12]` used by `axil_filter`. -/
@[expose] def pageOf (addr : BitVec 32) : BitVec 20 :=
  addr.extractLsb' 12 20

/-- Exact 20-bit saturated upper page bound `min(base + length, 0xFFFFF)` from
`bio_bdma.sv:2547-2549`. -/
@[expose] def satBoundNat (base len : BitVec 20) : Nat :=
  min (base.toNat + len.toNat) 0xFFFFF

/-- Exact single-range membership predicate implemented by `axil_filter`:
half-open 4 KiB page interval `base ≤ addr[31:12] < min(base + length, 0xFFFFF)`. -/
@[expose] def InRange (addr : BitVec 32) (base len : BitVec 20) : Prop :=
  base.toNat ≤ (pageOf addr).toNat ∧ (pageOf addr).toNat < satBoundNat base len

/-- Decidable Boolean form of `InRange`. -/
@[expose] def inRangeBool (addr : BitVec 32) (base len : BitVec 20) : Bool :=
  decide (base.toNat ≤ (pageOf addr).toNat) &&
  decide ((pageOf addr).toNat < satBoundNat base len)

/-- Read `base[k]` from an `AxilFilterCfg`. -/
@[expose] def cfgBase (cfg : AxilFilterCfg) (k : Fin 4) : BitVec 20 :=
  cfg.base.getD 0#20 k.val

/-- Read `length[k]` from an `AxilFilterCfg`. -/
@[expose] def cfgLength (cfg : AxilFilterCfg) (k : Fin 4) : BitVec 20 :=
  cfg.length.getD 0#20 k.val

/-- An address lies in at least one of the 4 configured ranges (`k ∈ {0, 1, 2, 3}`). -/
@[expose] def InAnyRange (addr : BitVec 32) (cfg : AxilFilterCfg) : Prop :=
  ∃ k : Fin 4, InRange addr (cfgBase cfg k) (cfgLength cfg k)

/-- Decidable Boolean form of `InAnyRange`. -/
@[expose] def inAnyRangeBool (addr : BitVec 32) (cfg : AxilFilterCfg) : Bool :=
  inRangeBool addr (cfgBase cfg 0) (cfgLength cfg 0) ||
  inRangeBool addr (cfgBase cfg 1) (cfgLength cfg 1) ||
  inRangeBool addr (cfgBase cfg 2) (cfgLength cfg 2) ||
  inRangeBool addr (cfgBase cfg 3) (cfgLength cfg 3)

/-- Exact allowance predicate implemented by `axil_filter`: either `InAnyRange` or
`disable_filter = 1`. -/
@[expose] def FilterAllowed (addr : BitVec 32) (cfg : AxilFilterCfg) : Prop :=
  InAnyRange addr cfg ∨ cfg.disable_filter = 1#1

/-- Decidable Boolean form of `FilterAllowed`. -/
@[expose] def filterAllowedBool (addr : BitVec 32) (cfg : AxilFilterCfg) : Bool :=
  inAnyRangeBool addr cfg || (cfg.disable_filter == 1#1)

/-- Closed-form address filtering function: pass through when `filterAllowedBool`, else `gutter`. -/
@[expose] def filterAddr (addr : BitVec 32) (cfg : AxilFilterCfg) : BitVec 32 :=
  if filterAllowedBool addr cfg then addr else cfg.gutter

private theorem bv1_or_eq_ofBool (a b : Bool) :
    (BitVec.ofBool a ||| BitVec.ofBool b) = BitVec.ofBool (a || b) := by
  cases a <;> cases b <;> rfl

private theorem bv1_and_eq_ofBool (a b : Bool) :
    (BitVec.ofBool a &&& BitVec.ofBool b) = BitVec.ofBool (a && b) := by
  cases a <;> cases b <;> rfl

private theorem bv1_eq_ofBool_eq1 (x : BitVec 1) :
    x = BitVec.ofBool (x == 1#1) := by
  have hlt := x.isLt
  have : x.toNat = 0 ∨ x.toNat = 1 := by omega
  rcases this with h0 | h1
  · have hx : x = 0#1 := BitVec.eq_of_toNat_eq h0
    subst hx; rfl
  · have hx : x = 1#1 := BitVec.eq_of_toNat_eq h1
    subst hx; rfl

private theorem bv1_ne_zero_iff_ofBool (b : Bool) :
    (BitVec.ofBool b != 0#1) = b := by
  cases b <;> rfl

private theorem zext21_toNat (x : BitVec 20) :
    ((0#1 ++ x).cast (Nat.add_comm 1 20) : BitVec 21).toNat = x.toNat := by
  rw [BitVec.toNat_cast, BitVec.toNat_append]
  simp

private theorem zext21_add_toNat (b l : BitVec 20) :
    (((0#1 ++ b).cast (Nat.add_comm 1 20) : BitVec 21) +
      ((0#1 ++ l).cast (Nat.add_comm 1 20) : BitVec 21)).toNat = b.toNat + l.toNat := by
  rw [BitVec.toNat_add, zext21_toNat, zext21_toNat]
  have hb := b.isLt
  have hl := l.isLt
  exact Nat.mod_eq_of_lt (by omega)

private theorem extractLsb'_toNat_eq {n : Nat} (x : BitVec n) (s l : Nat) :
    (x.extractLsb' s l).toNat = (x.toNat >>> s) % 2 ^ l := by
  simp [BitVec.extractLsb']

private theorem satBound_eq (b l : BitVec 20) :
    let bu : BitVec 21 :=
      ((0#1 ++ b).cast (Nat.add_comm 1 20)) + ((0#1 ++ l).cast (Nat.add_comm 1 20))
    let bnd : BitVec 20 :=
      if BitVec.ofBool ((0x0FFFFF#21).ult bu) != 0#1 then 0xFFFFF#20
      else bu.extractLsb' 0 20
    bnd.toNat = satBoundNat b l := by
  dsimp only [satBoundNat]
  have hbu :
      (((0#1 ++ b).cast (Nat.add_comm 1 20) : BitVec 21) +
        ((0#1 ++ l).cast (Nat.add_comm 1 20) : BitVec 21)).toNat = b.toNat + l.toNat :=
    zext21_add_toNat b l
  rw [bv1_ne_zero_iff_ofBool, BitVec.ult_eq_decide]
  have h0f : (0x0FFFFF#21).toNat = 0xFFFFF := rfl
  rw [h0f, hbu]
  by_cases hgt : 0xFFFFF < b.toNat + l.toNat
  · simp [hgt, Nat.min_eq_right (Nat.le_of_lt hgt)]
  · simp only [hgt, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [extractLsb'_toNat_eq, Nat.shiftRight_zero, hbu]
    have hle : b.toNat + l.toNat ≤ 0xFFFFF := Nat.le_of_not_lt hgt
    have hlt : b.toNat + l.toNat < 2 ^ 20 := by omega
    rw [Nat.mod_eq_of_lt hlt, Nat.min_eq_left hle]

/-- Exact arithmetic interpretation of `rangeMatchExpr`: equals
`BitVec.ofBool (inRangeBool ...)`. -/
theorem rangeMatchExpr_interp_eq (addr : BitVec 32)
    (eB eL : QExpr QType.interp QType.interpFn (.bits 20)) :
    (rangeMatchExpr (var := QType.interp) (fn := QType.interpFn)
      (.var (BitVec.extractLsb' 12 20 addr)) eB eL).interp =
      BitVec.ofBool (inRangeBool addr eB.interp eL.interp) := by
  dsimp only [rangeMatchExpr, QEExpr.interp, QExpr.interp, QBinop.interp, QUnop.interp]
  rw [bv1_and_eq_ofBool]
  congr 1
  dsimp only [inRangeBool, pageOf]
  rw [BitVec.ule_eq_decide, BitVec.ult_eq_decide]
  have hbnd := satBound_eq eB.interp eL.interp
  dsimp only at hbnd
  exact congrArg (fun x => decide (eB.interp.toNat ≤ (BitVec.extractLsb' 12 20 addr).toNat) &&
    decide ((BitVec.extractLsb' 12 20 addr).toNat < x)) hbnd

theorem inRangeBool_eq_true_iff (addr : BitVec 32) (base len : BitVec 20) :
    inRangeBool addr base len = true ↔ InRange addr base len := by
  simp [inRangeBool, InRange]

theorem inAnyRangeBool_eq_true_iff (addr : BitVec 32) (cfg : AxilFilterCfg) :
    inAnyRangeBool addr cfg = true ↔ InAnyRange addr cfg := by
  constructor
  · intro h
    simp only [inAnyRangeBool, Bool.or_eq_true, inRangeBool_eq_true_iff] at h
    rcases h with ((h0 | h1) | h2) | h3
    · exact ⟨0, h0⟩
    · exact ⟨1, h1⟩
    · exact ⟨2, h2⟩
    · exact ⟨3, h3⟩
  · rintro ⟨⟨k, hk⟩, hmem⟩
    simp only [inAnyRangeBool, Bool.or_eq_true, inRangeBool_eq_true_iff]
    match k, hk, hmem with
    | 0, _, h => exact Or.inl (Or.inl (Or.inl h))
    | 1, _, h => exact Or.inl (Or.inl (Or.inr h))
    | 2, _, h => exact Or.inl (Or.inr h)
    | 3, _, h => exact Or.inr h

theorem filterAllowedBool_eq_true_iff (addr : BitVec 32) (cfg : AxilFilterCfg) :
    filterAllowedBool addr cfg = true ↔ FilterAllowed addr cfg := by
  simp [filterAllowedBool, FilterAllowed, inAnyRangeBool_eq_true_iff]

/-- Exact interpretation of `axilFilterAllowExpr`: equals
`BitVec.ofBool (filterAllowedBool ...)`. -/
theorem axilFilterAllowExpr_interp_eq (addr : BitVec 32) (cfg : AxilFilterCfg) :
    (axilFilterAllowExpr (var := QType.interp) (fn := QType.interpFn)
      (.var addr) (.var cfg.toQ)).interp =
      BitVec.ofBool (filterAllowedBool addr cfg) := by
  rcases cfg with ⟨b, l, g, d⟩
  dsimp only [axilFilterAllowExpr, QEExpr.interp, QExpr.interp, QBinop.interp, QUnop.interp]
  rw [rangeMatchExpr_interp_eq, rangeMatchExpr_interp_eq,
      rangeMatchExpr_interp_eq, rangeMatchExpr_interp_eq]
  dsimp only [QExpr.interp, QBinop.interp, QPath.get, QType.structGetAt, QPath.plug,
    QType.default, AxilFilterCfg.toQ]
  rw [bv1_eq_ofBool_eq1 d]
  rw [bv1_or_eq_ofBool, bv1_or_eq_ofBool, bv1_or_eq_ofBool, bv1_or_eq_ofBool]
  congr 1
  dsimp only [filterAllowedBool, inAnyRangeBool, cfgBase, cfgLength]
  simp only [Bool.or_assoc]
  cases (d == 1#1) <;> rfl

/-- Exact closed-form specification of `evalFilter`:
replaces `aw.addr` / `ar.addr` with `filterAddr` (`addr` if allowed, else `gutter`) and passes
all other AXI4-Lite request and response signals (`valid`, `ready`, `prot`, `w`, `b`, `r`)
straight through unchanged. -/
theorem evalFilter_spec (inp : AxilFilterIn) :
    evalFilter inp =
      { m := { aw     := { addr  := filterAddr inp.s.aw.addr inp.cfg,
                           prot  := inp.s.aw.prot,
                           valid := inp.s.aw.valid },
               w      := inp.s.w,
               bready := inp.s.bready,
               ar     := { addr  := filterAddr inp.s.ar.addr inp.cfg,
                           prot  := inp.s.ar.prot,
                           valid := inp.s.ar.valid },
               rready := inp.s.rready },
        s := inp.m } := by
  dsimp only [evalFilter, QCombModule.eval, qAxilFilter, mkCombE, QFns.interp,
    axilFilterBody, QEExpr.interp, QExpr.interp, QBinop.interp, QUnop.interp,
    QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct,
    AxilFilterOut.qtype, AxilReq.qtype, AxilAddr.qtype, AxilW.qtype, AxilRsp.qtype,
    AxilB.qtype, AxilR.qtype,
    AxilFilterIn.toQ, AxilReq.toQ, AxilAddr.toQ, AxilW.toQ, AxilRsp.toQ, AxilB.toQ, AxilR.toQ,
    AxilFilterOut.ofQ, AxilReq.ofQ, AxilAddr.ofQ, AxilW.ofQ, AxilRsp.ofQ, AxilB.ofQ, AxilR.ofQ]
  change
    ({ m :=
         { aw :=
             { addr :=
                 if (axilFilterAllowExpr (var := QType.interp) (fn := QType.interpFn)
                       (.var inp.s.aw.addr) (.var inp.cfg.toQ)).interp != 0#1
                 then inp.s.aw.addr else inp.cfg.gutter,
               prot := inp.s.aw.prot,
               valid := inp.s.aw.valid },
           w := inp.s.w,
           bready := inp.s.bready,
           ar :=
             { addr :=
                 if (axilFilterAllowExpr (var := QType.interp) (fn := QType.interpFn)
                       (.var inp.s.ar.addr) (.var inp.cfg.toQ)).interp != 0#1
                 then inp.s.ar.addr else inp.cfg.gutter,
               prot := inp.s.ar.prot,
               valid := inp.s.ar.valid },
           rready := inp.s.rready },
       s := inp.m } : AxilFilterOut) = _
  rw [axilFilterAllowExpr_interp_eq, axilFilterAllowExpr_interp_eq]
  rw [bv1_ne_zero_iff_ofBool, bv1_ne_zero_iff_ofBool]
  rfl

/-- **Disallowed write isolation (gutter redirect, NOT drop/error):**
when `disable_filter = 0` and `s.aw.addr` lies outside all 4 ranges, `axil_filter` replaces
`m.aw.addr` with `cfg.gutter` while forwarding `aw.valid`, `aw.prot`, `w`, `bready`, and passing
the downstream slave's `awready`, `wready`, and `b` response straight through unchanged. -/
theorem evalFilter_disallowed_write (inp : AxilFilterIn)
    (hEn : inp.cfg.disable_filter = 0#1)
    (hOut : ¬ InAnyRange inp.s.aw.addr inp.cfg) :
    (evalFilter inp).m.aw.addr = inp.cfg.gutter ∧
    (evalFilter inp).m.aw.valid = inp.s.aw.valid ∧
    (evalFilter inp).m.aw.prot = inp.s.aw.prot ∧
    (evalFilter inp).m.w = inp.s.w ∧
    (evalFilter inp).m.bready = inp.s.bready ∧
    (evalFilter inp).s.awready = inp.m.awready ∧
    (evalFilter inp).s.wready = inp.m.wready ∧
    (evalFilter inp).s.b = inp.m.b := by
  have hAllow : filterAllowedBool inp.s.aw.addr inp.cfg = false := by
    cases h : filterAllowedBool inp.s.aw.addr inp.cfg with
    | false => rfl
    | true =>
      have hf := (filterAllowedBool_eq_true_iff _ _).mp h
      rcases hf with hIn | hDis
      · exact absurd hIn hOut
      · rw [hEn] at hDis; exact absurd hDis (by decide)
  rw [evalFilter_spec]
  simp [filterAddr, hAllow]

/-- **Disallowed read isolation (gutter redirect, NOT drop/error):**
when `disable_filter = 0` and `s.ar.addr` lies outside all 4 ranges, `axil_filter` replaces
`m.ar.addr` with `cfg.gutter` while forwarding `ar.valid`, `ar.prot`, `rready`, and passing the
downstream slave's `arready` and `r` response straight through unchanged. -/
theorem evalFilter_disallowed_read (inp : AxilFilterIn)
    (hEn : inp.cfg.disable_filter = 0#1)
    (hOut : ¬ InAnyRange inp.s.ar.addr inp.cfg) :
    (evalFilter inp).m.ar.addr = inp.cfg.gutter ∧
    (evalFilter inp).m.ar.valid = inp.s.ar.valid ∧
    (evalFilter inp).m.ar.prot = inp.s.ar.prot ∧
    (evalFilter inp).m.rready = inp.s.rready ∧
    (evalFilter inp).s.arready = inp.m.arready ∧
    (evalFilter inp).s.r = inp.m.r := by
  have hAllow : filterAllowedBool inp.s.ar.addr inp.cfg = false := by
    cases h : filterAllowedBool inp.s.ar.addr inp.cfg with
    | false => rfl
    | true =>
      have hf := (filterAllowedBool_eq_true_iff _ _).mp h
      rcases hf with hIn | hDis
      · exact absurd hIn hOut
      · rw [hEn] at hDis; exact absurd hDis (by decide)
  rw [evalFilter_spec]
  simp [filterAddr, hAllow]

/-- **Allowed write forwarding:** when `s.aw.addr` is in an enabled range
(or `disable_filter = 1`), the write request and response channels pass through unchanged. -/
theorem evalFilter_allowed_write (inp : AxilFilterIn)
    (hIn : FilterAllowed inp.s.aw.addr inp.cfg) :
    (evalFilter inp).m.aw = inp.s.aw ∧
    (evalFilter inp).m.w = inp.s.w ∧
    (evalFilter inp).m.bready = inp.s.bready ∧
    (evalFilter inp).s.awready = inp.m.awready ∧
    (evalFilter inp).s.wready = inp.m.wready ∧
    (evalFilter inp).s.b = inp.m.b := by
  have hAllow : filterAllowedBool inp.s.aw.addr inp.cfg = true :=
    (filterAllowedBool_eq_true_iff _ _).mpr hIn
  rw [evalFilter_spec]
  simp [filterAddr, hAllow]

/-- **Allowed read forwarding:** when `s.ar.addr` is in an enabled range (or `disable_filter = 1`),
the read request and response channels pass through completely unchanged. -/
theorem evalFilter_allowed_read (inp : AxilFilterIn)
    (hIn : FilterAllowed inp.s.ar.addr inp.cfg) :
    (evalFilter inp).m.ar = inp.s.ar ∧
    (evalFilter inp).m.rready = inp.s.rready ∧
    (evalFilter inp).s.arready = inp.m.arready ∧
    (evalFilter inp).s.r = inp.m.r := by
  have hAllow : filterAllowedBool inp.s.ar.addr inp.cfg = true :=
    (filterAllowedBool_eq_true_iff _ _).mpr hIn
  rw [evalFilter_spec]
  simp [filterAddr, hAllow]

/-- **Trace-level BDMA isolation over arbitrary input sequences `tr : Nat → AxilFilterIn`:**
at every cycle `t`, if `disable_filter = 0`:
1. Every downstream write address `out.m.aw.addr` either lies in an enabled range of `(tr t).cfg`
   (and equals `(tr t).s.aw.addr`) or equals `(tr t).cfg.gutter` (when `(tr t).s.aw.addr` is
   outside all 4 ranges).
2. Every downstream read address `out.m.ar.addr` likewise either lies in an enabled range or
   equals `(tr t).cfg.gutter`.
3. Consequently, for any protected address set `Protected : BitVec 32 → Prop` disjoint from all
   4 configured ranges and not containing `gutter`, **no cycle `t` ever emits a downstream read or
   write address in `Protected`**. -/
theorem evalFilter_trace_isolation (tr : Nat → AxilFilterIn) (t : Nat)
    (hEn : (tr t).cfg.disable_filter = 0#1) :
    (InAnyRange (evalFilter (tr t)).m.aw.addr (tr t).cfg ∨
      (evalFilter (tr t)).m.aw.addr = (tr t).cfg.gutter) ∧
    (InAnyRange (evalFilter (tr t)).m.ar.addr (tr t).cfg ∨
      (evalFilter (tr t)).m.ar.addr = (tr t).cfg.gutter) := by
  constructor
  · by_cases hw : InAnyRange (tr t).s.aw.addr (tr t).cfg
    · have h := (evalFilter_allowed_write (tr t) (Or.inl hw)).1
      exact Or.inl (by rw [h]; exact hw)
    · exact Or.inr (evalFilter_disallowed_write (tr t) hEn hw).1
  · by_cases hr : InAnyRange (tr t).s.ar.addr (tr t).cfg
    · have h := (evalFilter_allowed_read (tr t) (Or.inl hr)).1
      exact Or.inl (by rw [h]; exact hr)
    · exact Or.inr (evalFilter_disallowed_read (tr t) hEn hr).1

/-- **Protected-region exclusion over arbitrary traces:**
if `Protected` contains neither any whitelisted address nor `gutter` at cycle `t` (with
`disable_filter = 0`), then neither `m.aw.addr` nor `m.ar.addr` can lie in `Protected`. -/
theorem evalFilter_trace_excludes_protected
    (tr : Nat → AxilFilterIn) (Protected : BitVec 32 → Prop) (t : Nat)
    (hEn : (tr t).cfg.disable_filter = 0#1)
    (hDisj : ∀ a, InAnyRange a (tr t).cfg → ¬ Protected a)
    (hGutter : ¬ Protected (tr t).cfg.gutter) :
    ¬ Protected (evalFilter (tr t)).m.aw.addr ∧
    ¬ Protected (evalFilter (tr t)).m.ar.addr := by
  have ⟨hw, hr⟩ := evalFilter_trace_isolation tr t hEn
  constructor
  · rcases hw with hIn | hG
    · exact hDisj _ hIn
    · rw [hG]; exact hGutter
  · rcases hr with hIn | hG
    · exact hDisj _ hIn
    · rw [hG]; exact hGutter

/-! ## 6. Exact Alignment, Empty-Range, Top-Page Saturation & Reprogramming Theorems (`<= std3`) -/

/-- **4 KiB page alignment:** `InRange` depends solely on `addr[31:12]`, ignoring the 12-bit
in-page byte offset `addr[11:0]`. -/
theorem inRange_page_aligned (a1 a2 : BitVec 32) (b l : BitVec 20)
    (hSamePage : pageOf a1 = pageOf a2) :
    InRange a1 b l ↔ InRange a2 b l := by
  simp [InRange, hSamePage]

/-- **Exact empty-range characterization:** a `(base, length)` range matches no address iff
`length = 0` or `base = 0xFFFFF`. -/
theorem inRange_empty_iff (b l : BitVec 20) :
    (∀ addr : BitVec 32, ¬ InRange addr b l) ↔ l = 0#20 ∨ b = 0xFFFFF#20 := by
  constructor
  · intro hAll
    by_cases hl : l = 0#20
    · exact Or.inl hl
    · by_cases hb : b = 0xFFFFF#20
      · exact Or.inr hb
      · exfalso
        have h0n : (0#20 : BitVec 20).toNat = 0 := rfl
        have hfn : (0xFFFFF#20 : BitVec 20).toNat = 0xFFFFF := rfl
        have hlPos : 0 < l.toNat :=
          Classical.byContradiction fun h0 =>
            hl (BitVec.eq_of_toNat_eq (by omega))
        have hbLt : b.toNat < 0xFFFFF := by
          have := b.isLt
          exact Classical.byContradiction fun hge =>
            hb (BitVec.eq_of_toNat_eq (by omega))
        let addr : BitVec 32 := b ++ 0#12
        have hpg : pageOf addr = b := by
          apply BitVec.eq_of_toNat_eq
          dsimp only [pageOf, addr]
          rw [extractLsb'_toNat_eq, BitVec.toNat_append]
          simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.or_zero, Nat.shiftRight_eq_div_pow,
            Nat.shiftLeft_eq]
          have hpow : b.toNat * 2 ^ 12 / 2 ^ 12 = b.toNat :=
            Nat.mul_div_cancel b.toNat (by decide)
          rw [hpow]
          exact Nat.mod_eq_of_lt b.isLt
        apply hAll addr
        refine ⟨by rw [hpg]; exact Nat.le_refl _, ?_⟩
        rw [hpg]
        dsimp only [satBoundNat]
        omega
  · intro hEmpty addr hIn
    rcases hIn with ⟨hlo, hhi⟩
    dsimp only [satBoundNat] at hhi
    rcases hEmpty with rfl | rfl
    · simp at hhi; omega
    · have : (0xFFFFF#20 : BitVec 20).toNat = 0xFFFFF := rfl
      rw [this] at hlo hhi
      omega

/-- **Top-page unmatchability (RTL saturation quirk):** because `bounds[k]` saturates at
`20'hFFFFF` and the upper check is strict `<`, no address in the top 4 KiB page
(`0xFFFF_F000 .. 0xFFFF_FFFF`) can ever satisfy `InRange`, regardless of `base` and `length`. -/
theorem inRange_top_page_unmatchable (addr : BitVec 32) (b l : BitVec 20)
    (hTop : pageOf addr = 0xFFFFF#20) : ¬ InRange addr b l := by
  intro ⟨_, hhi⟩
  rw [hTop] at hhi
  dsimp only [satBoundNat] at hhi
  have : (0xFFFFF#20 : BitVec 20).toNat = 0xFFFFF := rfl
  rw [this] at hhi
  omega

/-- **Top-page always redirects to gutter when filter is enabled:** for any configuration with
`disable_filter = 0`, any address with `addr[31:12] = 0xFFFFF` is redirected to `cfg.gutter`. -/
theorem evalFilter_top_page_always_gutter (inp : AxilFilterIn)
    (hEn : inp.cfg.disable_filter = 0#1)
    (hTop : pageOf inp.s.aw.addr = 0xFFFFF#20) :
    (evalFilter inp).m.aw.addr = inp.cfg.gutter := by
  refine (evalFilter_disallowed_write inp hEn ?_).1
  rintro ⟨k, hk⟩
  exact inRange_top_page_unmatchable _ _ _ hTop hk

/-- **Post-reset default configuration (`base = 0`, `length = 0`, `disable_filter = 0`):**
blocks all addresses and redirects every read and write to `gutter` (which resets to `0x0000_0000`
in `bio_bdma`). -/
theorem evalFilter_all_zero_blocks_all (inp : AxilFilterIn)
    (hBase : ∀ k : Fin 4, cfgBase inp.cfg k = 0#20)
    (hLen : ∀ k : Fin 4, cfgLength inp.cfg k = 0#20)
    (hEn : inp.cfg.disable_filter = 0#1) :
    (evalFilter inp).m.aw.addr = inp.cfg.gutter ∧
    (evalFilter inp).m.ar.addr = inp.cfg.gutter := by
  have hNone : ∀ a, ¬ InAnyRange a inp.cfg := by
    intro a ⟨k, hk⟩
    rw [hBase k, hLen k] at hk
    exact (inRange_empty_iff 0#20 0#20).mpr (Or.inl rfl) a hk
  exact ⟨(evalFilter_disallowed_write inp hEn (hNone _)).1,
         (evalFilter_disallowed_read inp hEn (hNone _)).1⟩

/-- **Mid-transaction reprogramming instability witness (`bio_bdma.sv:2528-2529`):**
because `axil_filter` is purely combinational, holding `s.aw.valid = 1` (with `m.awready = 0`)
while reprogramming `cfg` from allowing `addr` to disallowing `addr` (with `gutter ≠ addr`)
immediately mutates `m.aw.addr` from `addr` to `gutter` while `m.aw.valid` stays `1`, violating
AXI4-Lite payload stability. -/
theorem evalFilter_reprogram_mid_transaction
    (req : AxilReq) (rsp : AxilRsp) (cfg1 cfg2 : AxilFilterCfg)
    (hValid : req.aw.valid = 1#1)
    (hAllow1 : FilterAllowed req.aw.addr cfg1)
    (hEn2 : cfg2.disable_filter = 0#1)
    (hDeny2 : ¬ InAnyRange req.aw.addr cfg2)
    (hNeq : cfg2.gutter ≠ req.aw.addr) :
    (evalFilter { s := req, m := rsp, cfg := cfg1 }).m.aw.valid = 1#1 ∧
    (evalFilter { s := req, m := rsp, cfg := cfg2 }).m.aw.valid = 1#1 ∧
    (evalFilter { s := req, m := rsp, cfg := cfg1 }).m.aw.addr = req.aw.addr ∧
    (evalFilter { s := req, m := rsp, cfg := cfg2 }).m.aw.addr = cfg2.gutter ∧
    (evalFilter { s := req, m := rsp, cfg := cfg1 }).m.aw.addr ≠
      (evalFilter { s := req, m := rsp, cfg := cfg2 }).m.aw.addr := by
  have h1 := evalFilter_allowed_write { s := req, m := rsp, cfg := cfg1 } hAllow1
  have h2 := evalFilter_disallowed_write { s := req, m := rsp, cfg := cfg2 } hEn2 hDeny2
  refine ⟨by rw [h1.1, hValid], by rw [h2.2.1, hValid], by rw [h1.1], h2.1, ?_⟩
  rw [h1.1, h2.1]
  exact hNeq.symm

/-- Non-vacuity witness showing both allowed forwarding and disallowed gutter-redirect occur on
concrete Baochip-1x memory addresses (`0x6000_0000` range vs `0x6001_0000` redirected to gutter
`0x7FFF_FFFC`). -/
theorem evalFilter_nonvacuous_witness :
    let base : QVec (BitVec 20) 4 := .cons 0x60000#20 (.cons 0#20 (.cons 0#20 (.cons 0#20 .nil)))
    let len  : QVec (BitVec 20) 4 := .cons 0x00010#20 (.cons 0#20 (.cons 0#20 (.cons 0#20 .nil)))
    let cfg  : AxilFilterCfg :=
      { base := base, length := len, gutter := 0x7FFFFFFC#32, disable_filter := 0#1 }
    filterAddr 0x60000004#32 cfg = 0x60000004#32 ∧
    filterAddr 0x60010000#32 cfg = 0x7FFFFFFC#32 ∧
    filterAddr 0xFFFFF000#32 cfg = 0x7FFFFFFC#32 := by
  decide

end

end LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Filter
