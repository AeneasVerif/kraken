/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Std.Data.HashMap.Basic
import Std.Data.HashSet.Basic
public import LeanQbe.T.Examples.Cec.Netlist.Syntax
public import LeanQbe.T.Examples.Cec.Netlist.ClockTrace
public import LeanQbe.T.Examples.Cec.Netlist.Lower
public import LeanQbe.T.Examples.Cec.Netlist.RMapBuilder
public import LeanQbe.T.Examples.Cec.Netlist.SiliconAlign
public import LeanQbe.T.Examples.Quartz.Syntax
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Prelude
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.FastWf
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Prims
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Types
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Filter
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.CdcWr
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.CdcRd
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Cdc
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Adapter
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Arbiter
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Register
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.CrossbarAddr
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.CrossbarRd
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.CrossbarWr
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Crossbar
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.ApbSfr
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRegsBio
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoFastMul
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.Types
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.Core
meta import LeanQbe.T.Examples.Quartz.Elab.QuartzTermElab
meta import LeanQbe.T.Examples.Quartz.Elab.StructElab
meta import LeanQbe.T.Examples.Quartz.Bao1x.Arch.FastWf

/-!
# Baochip-1x BIO Batch-2 Per-Module Alignment Specifications (`BioAlignBatch2`)

Lightweight, pure Tier-0 (`<= std3`, zero Kissat/Bitblast proof imports, public RTL module/port/
register names and structural patterns only — ZERO external netlist excerpts) alignment
specifications and reusable helpers for Batch 2 of Layer L2 module-level verified CEC:

1. **Combinational Lifting & Shared Multi-Bit Bank Unpacking:**
   - `combToSeqMod`: lifts any `QCombModule In Out` to a 0-FF `QSeqModule In (.bits 0) Out`.
   - `disambiguateRegKeys` (shared by `BioAlign`, `BioAlignBatch2`, and `BioWholeBlockAlign`) and
     `disambiguateReportRegKeysWithTriple`: unpacks Synopsys DC `___`-merged multi-bit banks
     (e.g. `fifo_wr_ptr_reg_reg_5___..._2_` in `axil_crossbar_{rd,wr}`) AND disambiguates
     non-contiguous MB2/MB4 banks against claimed `(base, bit)` siblings.
2. **S8 Primitives (`200` FF):**
   - `scc_ff` ×3 (`24` + `32` + `32` = `88` FF) ↔ `Prims.{qSccFf24,qSccFf32}`
   - `cdc_level_to_pulse` ×28 (`28 × 4 = 112` FF, dual-clock `clk_a`/`clk_faster`) ↔
     `Prims.qCdcLevelToPulse`
3. **S6b AXI-Lite Host Side (`660` FF + `2 × 0`-FF filters):**
   - `axil_filter_RANGES4{1,0}` (`mem_filter`, `peri_filter`) ↔ `Axil.Filter.qAxilFilter`
   - `axil_cdc_wr_...{0,1}` (`2 × 170` FF), `axil_cdc_rd_...{0,1}` (`2 × 160` FF), and composed
     `axil_cdc_...{0,1}` (`2 × 330` FF) ↔ `Axil.{CdcWr,CdcRd,Cdc}`
4. **S6a AXI-Lite Core Side (`624` FF):**
   - `/prv_axil` (`picorv32_axi_adapter_PIPELINE_AXI_MEM_READY1`, `5` FF) ↔ `Axil.Adapter`
   - `arbiter` ×4 (`12` FF), `axil_crossbar_addr` ×2 (`6`/`7` FF), `axil_register_{rd,wr}` ×6
     (`373` FF, incl. ECO 13 `71`-FF `axil_register_rd_32_32_4_0_2`), `axil_crossbar_rd` (`263` FF),
     `axil_crossbar_wr` (`356` FF), and full `/axil_demux` (`619` FF) ↔ `Axil.*`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Bio.Netlist.BioAlignBatch2

open LeanQbe.T.Examples.Cec.Netlist
open LeanQbe.T.Examples.Cec.Netlist.RMapBuilder
open LeanQbe.T.Examples.Cec.Netlist.SiliconAlign
open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Backend
open LeanQbe.T.Examples.Quartz.Elab
open LeanQbe.T.Examples.Quartz.Bao1x.Arch
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.FastWf
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRegsBio
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoFastMul
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32

public section

/-! ## 1. Self-Contained Alignment Types, Combinational Lifting & Bank Unpacking -/

/-- Specification of one clock-domain tick mapping `(rootClockPortName, polarity, goldPath)`. -/
structure Batch2TickRule where
  clockPort : String
  polarity  : ClockPolarity := .posedge
  goldPath  : List String
  deriving Repr, Inhabited, DecidableEq

/-- Specification of one constant-tied Gold input bit `(goldPath, bitIdx, constVal)`. -/
structure Batch2PiConstRule where
  goldPath : List String
  bitIdx   : Nat := 0
  val      : Bool
  deriving Repr, Inhabited, DecidableEq

/-- Lightweight declarative alignment specification for Batch-2 BIO modules. -/
structure Batch2AlignSpec where
  label : String
  tickRules : List Batch2TickRule := []
  clockPorts : List String := []
  piMapOverride : String → Nat → Option (List String × Nat) := fun _ _ => none
  poMapOverride : List String → Nat → Option (String × Nat) := fun _ _ => none
  flopMap : String → Except String (List String × Nat)
  goldPiConsts : List Batch2PiConstRule := []
  ignoredGoldPoPaths : List (List String) := []
  ignoreGoldPoBit : List String → Nat → Bool := fun _ _ => false
  /-- Netlist PO port names explicitly allowed to remain unmapped (whole port). Any other
  unmapped Impl PO bit fails closed unless matched by `allowUnmappedImplPo`. -/
  allowedUnmappedImplPoPorts : List String := []
  /-- Bit-level predicate `(portName, bitIdx) → Bool` for Impl PO bits explicitly allowed to remain
  unmapped (e.g. unconnected single boundary bits or cut-blackbox clock/scan inputs). -/
  allowUnmappedImplPo : String → Nat → Bool := fun _ _ => false
  /-- Netlist non-clock PI port names explicitly allowed to remain unmapped (whole port). Any
  other unrecognized non-clock Impl PI bit fails closed unless matched by `allowUnmappedImplPi`. -/
  allowedUnmappedImplPiPorts : List String := []
  /-- Bit-level predicate `(portName, bitIdx) → Bool` for non-clock Impl PI bits explicitly
  allowed to remain unmapped (e.g. cut-blackbox scan outputs). -/
  allowUnmappedImplPi : String → Nat → Bool := fun _ _ => false

/-- Output of pure alignment between a Quartz `QSeqModule` and a lowered netlist module. -/
structure Batch2Alignment where
  implPiToGoldPi : Array (Option Nat)
  goldPoToImplPo : Array (Option Nat)
  keepPoIdxs     : Array Nat
  flopPerm       : Array Nat
  goldPiConsts   : List (Nat × Bool)
  deriving Repr

/-- Lift any combinational `QCombModule In Out` into a 0-FF `QSeqModule In (.bits 0) Out`. -/
@[expose] def combToSeqMod {In Out : QType} (c : QCombModule In Out) :
    QSeqModule In (.bits 0) Out :=
  mkSeq c.name fun {var fn} =>
    bindQFns (c.body var fn) fun combFn =>
      (quartz|
        fn step_comb (arg : .pair (.bits 0) In) : .pair (.bits 0) Out :=
          (arg.1, combFn(arg.2)))

/-- Total kernel-reducible decimal parser on `List Char`. -/
@[expose] def parseNatChars? (cs : List Char) : Option Nat :=
  if cs.isEmpty || !cs.all Char.isDigit then none
  else some (cs.foldl (fun acc c => acc * 10 + (c.toNat - '0'.toNat)) 0)

/-- Extract the final `'/'`-delimited segment of a hierarchical instance path. -/
@[expose] def lastPathSeg (s : String) : String :=
  String.ofList (s.toList.reverse.takeWhile (· != '/')).reverse

/-- Split a canonical `regKey` (`"base[bit]"` or `"base"`) into `(base, bit?)`. -/
@[expose] def parseRegKeyBit (rk : String) : String × Option Nat :=
  let rev := rk.toList.reverse
  match rev with
  | ']' :: rest =>
    let digsRev := rest.takeWhile (· != '[')
    let after := rest.dropWhile (· != '[')
    match after with
    | '[' :: baseRev =>
      match parseNatChars? digsRev.reverse with
      | some b => (String.ofList baseRev.reverse, some b)
      | none => (rk, none)
    | _ => (rk, none)
  | _ => (rk, none)

/-- Strip trailing `'_'` characters from a string (leaving non-empty string if all `'_'`). -/
@[expose] def stripTrailingUs (s : String) : String :=
  let trimmed := (s.toList.reverse.dropWhile (· == '_')).reverse
  if trimmed.isEmpty then s else String.ofList trimmed

/-- Strip one trailing `"_reg"` suffix (after trimming trailing `'_'`). -/
@[expose] def stripOneReg (s : String) : String :=
  let s0 := stripTrailingUs s
  match s0.toList.reverse with
  | 'g' :: 'e' :: 'r' :: '_' :: rest =>
    if rest.isEmpty then s0 else stripTrailingUs (String.ofList rest.reverse)
  | _ => s0

/-- Default 1D leaf flop resolver (`foo/bar_reg[3]` → `(["bar"], 3)`). -/
@[expose] def defaultLeafFlopMap (rk : String) : Except String (List String × Nat) := do
  let leaf := lastPathSeg rk
  let (rawBase, bit?) := parseRegKeyBit leaf
  let base := stripOneReg rawBase
  if base.isEmpty then .error s!"defaultLeafFlopMap: empty base from `{rk}`"
  .ok ([base], bit?.getD 0)

/-- Kernel-reducible `List Char` prefix strip (`stripPrefix?` replacement for `rfl` theorems). -/
@[expose] def stripPfx? (s pfx : String) : Option String :=
  let scs := s.toList
  let pcs := pfx.toList
  if scs.take pcs.length == pcs then some (String.ofList (scs.drop pcs.length)) else none

/-- Kernel-reducible `List Char` prefix check. -/
@[expose] def hasPfx (s pfx : String) : Bool :=
  (stripPfx? s pfx).isSome

/-- Strip a leading prefix `pfx` from `s`, returning `s` unchanged if absent. -/
@[expose] def dropPrefixOrSelf (pfx s : String) : String :=
  (stripPfx? s pfx).getD s

/-- Enumerate all valid Synopsys DC multi-bit index decompositions of trailing numeric tokens
`nums` into `n` lanes (deduplicated). -/
@[expose] def decompBitsAll : Nat → List Nat → Nat → List (List Nat)
  | 0, _, _ => []
  | _ + 1, [], n => if n == 0 then [[]] else []
  | fuel + 1, a :: rest, n =>
    let ranged : List (List Nat) :=
      match rest with
      | b :: rest2 =>
        if a > b && a - b + 1 ≤ n then
          let cnt := a - b + 1
          (decompBitsAll fuel rest2 (n - cnt)).map fun tl =>
            ((List.range cnt).map (a - ·)) ++ tl
        else if a < b && b - a + 1 ≤ n then
          let cnt := b - a + 1
          (decompBitsAll fuel rest2 (n - cnt)).map fun tl =>
            ((List.range cnt).map (a + ·)) ++ tl
        else []
      | [] => []
    let single : List (List Nat) :=
      if n ≥ 1 then (decompBitsAll fuel rest (n - 1)).map (a :: ·) else []
    (ranged ++ single).eraseDups

/-- Split a Synopsys DC `___`-merged multi-bit flop instance name (e.g.
`a_reg_5___a_reg_4___a_reg_3___a_reg_2_`) into its individual lane tokens when the number of
`___`-delimited parts equals `nLanes` (`nLanes > 1`). -/
@[expose] def splitTripleLane? (orig : String) (ln nLanes : Nat) : Option String :=
  if nLanes ≤ 1 then none
  else
    let parts := orig.splitOn "___"
    if parts.length == nLanes then
      let raw := parts.getD ln orig
      let pfx :=
        match orig.splitOn "/" with
        | [] | [_] => ""
        | segs => "/".intercalate segs.dropLast ++ "/"
      let tok0 := if ln == 0 || raw.contains '/' then raw else pfx ++ raw
      let tok := if tok0.endsWith "_" then tok0 else tok0 ++ "_"
      let (base, nums) := trailingNums tok
      match nums with
      | [b] => some s!"{base}[{b}]"
      | _   => some tok
    else none

/-- Shared disambiguated `SiliconAlign.reportRegKeys` implementation resolving ambiguous
Synopsys DC descending/ascending multi-bit bank names (and optionally `___`-merged multi-bit
banks when `splitTriple = true`) by eliminating candidates that collide with already-claimed
`(base, bit)` pairs across sibling instances. -/
def disambiguateRegKeys (report : ClockTraceReport) (splitTriple : Bool := false) :
    Array String := Id.run do
  let unwrapped := report.flops.toArray.map fun tf => unwrapHarnessFlopInst tf.instName
  let laneCount : Std.HashMap String Nat := unwrapped.foldl (fun acc (orig, ln) =>
    acc.insert orig (max (acc.getD orig 0) (ln + 1))) {}
  let mut uniqOrigs : Array String := #[]
  let mut seenOrig : Std.HashSet String := {}
  for (orig, _) in unwrapped do
    if !seenOrig.contains orig then
      seenOrig := seenOrig.insert orig
      uniqOrigs := uniqOrigs.push orig
  let mut candsByOrig : Std.HashMap String (String × List (List Nat)) := {}
  let mut resolved : Std.HashMap String (List Nat) := {}
  let mut claimed : Std.HashSet (String × Nat) := {}
  for orig in uniqOrigs do
    let nL := laneCount.getD orig 1
    if splitTriple && (splitTripleLane? orig 0 nL).isSome then continue
    let (base, nums) := trailingNums orig
    let cands :=
      if nums.isEmpty then (if nL == 1 then [[]] else [])
      else decompBitsAll (nums.length + 2) nums nL
    candsByOrig := candsByOrig.insert orig (base, cands)
    if cands.length == 1 then
      let bits := cands.head!
      resolved := resolved.insert orig bits
      for b in bits do claimed := claimed.insert (base, b)
  for _ in [0:8] do
    let mut changed := false
    for orig in uniqOrigs do
      if resolved.contains orig ||
          (splitTriple && (splitTripleLane? orig 0 (laneCount.getD orig 1)).isSome) then
        continue
      let (base, cands) := candsByOrig.getD orig ("", [])
      let valid := cands.filter fun bits => bits.all fun b => !claimed.contains (base, b)
      if valid.length == 1 then
        let bits := valid.head!
        resolved := resolved.insert orig bits
        for b in bits do claimed := claimed.insert (base, b)
        changed := true
    if !changed then break
  return unwrapped.map fun (orig, ln) =>
    let nL := laneCount.getD orig 1
    match if splitTriple then splitTripleLane? orig ln nL else none with
    | some k => k
    | none =>
      let (base, _) := trailingNums orig
      match resolved.get? orig with
      | some [] => orig
      | some bits => s!"{base}[{bits.getD ln 0}]"
      | none => regKey orig ln nL

/-- Disambiguated `reportRegKeys` handling BOTH Synopsys DC `___`-merged multi-bit banks AND
non-contiguous `__` MB2/MB4 banks. -/
def disambiguateReportRegKeysWithTriple (report : ClockTraceReport) : Array String :=
  disambiguateRegKeys report true

/-- Resolve `(domainRootClock, domainPolarity)` labels from `elabBase` + `piBitKeysMsb`. -/
@[expose] def resolveBatch2DomainLabels (elabBase : ElabNetlist)
    (piBitKeysMsb : Array (String × Nat)) (domains : Array ClockDomain) :
    Array (String × ClockPolarity) := Id.run do
  let mut idToPort : Std.HashMap NetId String := {}
  for i in [0:min elabBase.piIds.size piBitKeysMsb.size] do
    idToPort := idToPort.insert elabBase.piIds[i]! piBitKeysMsb[i]!.1
  return domains.map fun d =>
    let nm := match d.rootClock with
      | .net id => idToPort.getD id s!"<net:{id}>"
      | .const b => s!"<const:{b}>"
    (nm, d.clkPol)

/-- Format a Quartz leaf path + bit index for diagnostics. -/
@[expose] def fmtBatch2Leaf (path : List String) (bit : Nat) : String :=
  s!"{".".intercalate path}[{bit}]"

/-- Align PIs, POs (with bit-level masking), and Flops (with 1-to-1 bijectivity check) for any
Batch-2 module. -/
def alignBatch2Module (In State Out : QType) (spec : Batch2AlignSpec)
    (elabBase : ElabNetlist) (domains : Array ClockDomain) (multiClock : Bool)
    (piBitKeysMsb poBitKeysMsb : Array (String × Nat)) (flopRegKeys : Array String) :
    Except String Batch2Alignment := do
  let inMap := buildPathBitIndexMap In
  let outPaths := flattenLeafBitPathsArr Out
  let numTicks := if multiClock then domains.size else 0
  let domLabels := resolveBatch2DomainLabels elabBase piBitKeysMsb domains
  let mut refNets : Std.HashSet NetId := {}
  for drv in elabBase.drivers do
    for nid in drv.expr.deps do refNets := refNets.insert nid
  for f in elabBase.flops do
    for nid in f.dSig.deps do refNets := refNets.insert nid
    for en in f.enConds do
      for nid in en.deps do refNets := refNets.insert nid
    for nid in f.rst.deps do refNets := refNets.insert nid
    for nid in f.rootClock.deps do refNets := refNets.insert nid
  for s in elabBase.poSigs do
    for nid in s.deps do refNets := refNets.insert nid
  let mut implPiToGold : Array (Option Nat) := Array.mkEmpty (numTicks + piBitKeysMsb.size)
  let mut liveGoldPis : Std.HashSet Nat := {}
  if multiClock then
    for dIdx in [0:domains.size] do
      let (clkNm, pol) := domLabels[dIdx]!
      match spec.tickRules.find? (fun r => r.clockPort == clkNm && r.polarity == pol) with
      | some rule =>
        let some gp := inMap.get? (rule.goldPath, 0)
          | .error s!"[{spec.label}] tickRule `{clkNm}` -> unknown Gold In path {rule.goldPath}"
        implPiToGold := implPiToGold.push (some gp)
        liveGoldPis := liveGoldPis.insert gp
      | none =>
        .error s!"[{spec.label}] unmapped clock domain #{dIdx} (`{clkNm}`/{pol.describe})"
  for i in [0:piBitKeysMsb.size] do
    let (pName, bitIdx) := piBitKeysMsb[i]!
    let isLivePi : Bool :=
      match elabBase.piIds[i]? with
      | some nid => refNets.contains nid
      | none => true
    if spec.clockPorts.contains pName then
      implPiToGold := implPiToGold.push none
    else
      match spec.piMapOverride pName bitIdx with
      | some (gPath, gBit) =>
        let some gp := inMap.get? (gPath, gBit)
          | .error s!"[{spec.label}] piMapOverride `{pName}[{bitIdx}]` -> unknown ({gPath},{gBit})"
        implPiToGold := implPiToGold.push (some gp)
        if isLivePi then liveGoldPis := liveGoldPis.insert gp
      | none =>
        match inMap.get? ([pName], bitIdx) with
        | some gp =>
          implPiToGold := implPiToGold.push (some gp)
          if isLivePi then liveGoldPis := liveGoldPis.insert gp
        | none =>
          if spec.allowedUnmappedImplPiPorts.contains pName ||
              spec.allowUnmappedImplPi pName bitIdx then
            implPiToGold := implPiToGold.push none
          else
            .error s!"[{spec.label}] unmapped non-clock netlist PI bit `{pName}[{bitIdx}]` \
(add to allowedUnmappedImplPiPorts / allowUnmappedImplPi if intentionally unused)"
  let mut constMap : Std.HashMap Nat Bool := {}
  for rule in spec.goldPiConsts do
    let some gp := inMap.get? (rule.goldPath, rule.bitIdx)
      | .error s!"[{spec.label}] goldPiConsts unknown ({rule.goldPath}, {rule.bitIdx})"
    if liveGoldPis.contains gp then
      .error s!"[{spec.label}] goldPiConsts ({rule.goldPath}, {rule.bitIdx}) overlaps \
live Gold PI #{gp}"
    if let some prev := constMap.get? gp then
      if prev != rule.val then
        .error s!"[{spec.label}] conflicting goldPiConsts for Gold PI #{gp}"
    constMap := constMap.insert gp rule.val
  let goldPiConsts := (constMap.toList.toArray.qsort (fun a b => a.1 < b.1)).toList
  let mut poKeyToIdx : Std.HashMap (String × Nat) Nat := {}
  for j in [0:poBitKeysMsb.size] do
    let key := poBitKeysMsb[j]!
    if poKeyToIdx.contains key then
      .error s!"[{spec.label}] duplicate netlist PO bit key `{key.1}[{key.2}]`"
    poKeyToIdx := poKeyToIdx.insert key j
  let mut goldPoToImpl : Array (Option Nat) := Array.mkEmpty Out.size
  let mut mappedImplPos : Std.HashSet Nat := {}
  let mut keepPos : Array Nat := Array.mkEmpty Out.size
  for j in [0:outPaths.size] do
    let (gPath, gBit) := outPaths[j]!
    if spec.ignoredGoldPoPaths.contains gPath || spec.ignoreGoldPoBit gPath gBit then
      goldPoToImpl := goldPoToImpl.push none
    else
      let targetKey : Option (String × Nat) :=
        match spec.poMapOverride gPath gBit with
        | some k => some k
        | none => match gPath with | [nm] => some (nm, gBit) | _ => none
      match targetKey.bind (poKeyToIdx.get? ·) with
      | some implIdx =>
        goldPoToImpl := goldPoToImpl.push (some implIdx)
        mappedImplPos := mappedImplPos.insert implIdx
        keepPos := keepPos.push j
      | none =>
        .error s!"[{spec.label}] Gold PO {fmtBatch2Leaf gPath gBit} unmapped \
(tried {repr targetKey})"
  for j in [0:poBitKeysMsb.size] do
    if !mappedImplPos.contains j then
      let (pNm, pBit) := poBitKeysMsb[j]!
      if !spec.allowedUnmappedImplPoPorts.contains pNm &&
          !spec.allowUnmappedImplPo pNm pBit then
        .error s!"[{spec.label}] unmapped netlist PO bit `{pNm}[{pBit}]` \
(add to allowedUnmappedImplPoPorts / allowUnmappedImplPo if intentionally excluded)"
  let (perm, _) ← buildPermFromNetlistFlops State flopRegKeys (fun rk => do
    let (gPath, gBit) ← spec.flopMap rk
    .ok (gPath, gBit, false)) true
  .ok
    { implPiToGoldPi := implPiToGold
    , goldPoToImplPo := goldPoToImpl
    , keepPoIdxs := keepPos
    , flopPerm := perm
    , goldPiConsts := goldPiConsts }

/-- Helper parsing `<prefix><elemIdx>_[<bit>]` where `<elemIdx>` is decimal. -/
@[expose] def parseIndexedReg? (pfx rk : String) : Option (String × Nat) :=
  let leaf := lastPathSeg rk
  let (rawBase, bit?) := parseRegKeyBit leaf
  let baseCs := (stripTrailingUs rawBase).toList
  let pfxCs := pfx.toList
  if baseCs.take pfxCs.length == pfxCs then
    let idxCs := baseCs.drop pfxCs.length
    match parseNatChars? idxCs with
    | some _ =>
      let canonCs := match idxCs.dropWhile (· == '0') with | [] => ['0'] | cs => cs
      some (String.ofList canonCs, bit?.getD 0)
    | none => none
  else none

/-! ## 2. Priority 1: S8 Primitives (`scc_ff` ×3, `cdc_level_to_pulse` ×28) -/

/-- Alignment specification for `scc_ff_RESET0_WIDTH{24,320,321}` (`24`/`32` FF, `aclk↑`).
In fabricated `bio_bdma`, all three `scc_ff` instances tie `.clobber('0)` and `.value('0)` at the
parent boundary, so synthesis constant-folded `clobber = 0` inside each module. -/
@[expose] def sccFfAlignSpec (modName : String) (w : Nat) : Batch2AlignSpec where
  label := modName
  clockPorts := ["clk"]
  flopMap := defaultLeafFlopMap
  goldPiConsts :=
    ((List.range w).map fun b => { goldPath := ["clobber"], bitIdx := b, val := false }) ++
    ((List.range w).map fun b => { goldPath := ["value"],   bitIdx := b, val := false })

/-- Alignment specification for `cdc_level_to_pulse{0..27}` (`4` FF, dual-clock `clk_a↑` +
`clk_faster↑`). -/
@[expose] def cdcL2pAlignSpec (idx : Nat) : Batch2AlignSpec where
  label := s!"cdc_level_to_pulse{idx}"
  tickRules :=
    [ { clockPort := "clk_a",      polarity := .posedge, goldPath := ["tick_a"] }
    , { clockPort := "clk_faster", polarity := .posedge, goldPath := ["tick_faster"] } ]
  clockPorts := ["clk_a", "clk_faster"]
  flopMap := fun rk => do
    let (p, b) ← defaultLeafFlopMap rk
    match p with
    | ["in_a_d"] => .ok (["slow", "in_a_d"], b)
    | ["pulse"]  => .ok (["fast", "pulse"], b)
    | other => .error s!"cdcL2pAlignSpec: unexpected flop `{rk}` -> {other}"

/-! ## 3. Shared AXI4-Lite Port-Name Mapping Helpers (S6b + S6a) -/

@[expose] def axilReqSubPath? (pfx pName : String) : Option (List String) :=
  match stripPrefix? pName pfx with
  | none => none
  | some rest =>
    match rest with
    | "awaddr"  => some ["aw", "addr"]
    | "awprot"  => some ["aw", "prot"]
    | "awvalid" => some ["aw", "valid"]
    | "wdata"   => some ["w", "data"]
    | "wstrb"   => some ["w", "strb"]
    | "wvalid"  => some ["w", "valid"]
    | "bready"  => some ["bready"]
    | "araddr"  => some ["ar", "addr"]
    | "arprot"  => some ["ar", "prot"]
    | "arvalid" => some ["ar", "valid"]
    | "rready"  => some ["rready"]
    | _ => none

@[expose] def axilRspSubPath? (pfx pName : String) : Option (List String) :=
  match stripPrefix? pName pfx with
  | none => none
  | some rest =>
    match rest with
    | "awready" => some ["awready"]
    | "wready"  => some ["wready"]
    | "bresp"   => some ["b", "resp"]
    | "bvalid"  => some ["b", "valid"]
    | "arready" => some ["arready"]
    | "rdata"   => some ["r", "data"]
    | "rresp"   => some ["r", "resp"]
    | "rvalid"  => some ["r", "valid"]
    | _ => none

@[expose] def axilReqPortOfPath? (pfx : String) : List String → Option String
  | ["aw", "addr"]  => some s!"{pfx}awaddr"
  | ["aw", "prot"]  => some s!"{pfx}awprot"
  | ["aw", "valid"] => some s!"{pfx}awvalid"
  | ["w", "data"]   => some s!"{pfx}wdata"
  | ["w", "strb"]   => some s!"{pfx}wstrb"
  | ["w", "valid"]  => some s!"{pfx}wvalid"
  | ["bready"]      => some s!"{pfx}bready"
  | ["ar", "addr"]  => some s!"{pfx}araddr"
  | ["ar", "prot"]  => some s!"{pfx}arprot"
  | ["ar", "valid"] => some s!"{pfx}arvalid"
  | ["rready"]      => some s!"{pfx}rready"
  | _ => none

@[expose] def axilRspPortOfPath? (pfx : String) : List String → Option String
  | ["awready"]    => some s!"{pfx}awready"
  | ["wready"]     => some s!"{pfx}wready"
  | ["b", "resp"]  => some s!"{pfx}bresp"
  | ["b", "valid"] => some s!"{pfx}bvalid"
  | ["arready"]    => some s!"{pfx}arready"
  | ["r", "data"]  => some s!"{pfx}rdata"
  | ["r", "resp"]  => some s!"{pfx}rresp"
  | ["r", "valid"] => some s!"{pfx}rvalid"
  | _ => none

@[expose] def axilSigWidth : List String → Nat
  | ["aw", "addr"] | ["ar", "addr"] | ["w", "data"] | ["r", "data"] => 32
  | ["w", "strb"] => 4
  | ["aw", "prot"] | ["ar", "prot"] => 3
  | ["b", "resp"]  | ["r", "resp"]  => 2
  | _ => 1

/-! ## 4. Priority 2: S6b AXI-Lite Host Side (`axil_filter`, `axil_cdc_{wr,rd}`, `axil_cdc`) -/

/-- Alignment specification for `axil_filter_RANGES4{1,0}` (`0` FF combinational) vs
`Bio.Arch.Axil.Filter.qAxilFilter`. -/
@[expose] def axilFilterAlignSpec (modName : String) (tieProtZero : Bool := false) :
    Batch2AlignSpec where
  label := modName
  clockPorts := ["clk", "resetn"]
  piMapOverride := fun pName bitIdx =>
    if pName == "base" then some (["cfg", "base", toString (bitIdx / 20)], bitIdx % 20)
    else if pName == "length" then some (["cfg", "length", toString (bitIdx / 20)], bitIdx % 20)
    else if pName == "gutter" then some (["cfg", "gutter"], bitIdx)
    else if pName == "disable_filter" then some (["cfg", "disable_filter"], bitIdx)
    else match axilReqSubPath? "s_axi_" pName with
      | some sub => some ("s" :: sub, bitIdx)
      | none => (axilRspSubPath? "m_axi_" pName).map fun sub => ("m" :: sub, bitIdx)
  poMapOverride := fun gPath gBit =>
    match gPath with
    | "m" :: sub => (axilReqPortOfPath? "m_axi_" sub).map (·, gBit)
    | "s" :: sub => (axilRspPortOfPath? "s_axi_" sub).map (·, gBit)
    | _ => none
  flopMap := fun rk => .error s!"axilFilterAlignSpec: unexpected flop `{rk}` in 0-FF filter"
  goldPiConsts :=
    if tieProtZero then
      [ { goldPath := ["s", "aw", "prot"], bitIdx := 0, val := false }
      , { goldPath := ["s", "aw", "prot"], bitIdx := 1, val := false }
      , { goldPath := ["s", "aw", "prot"], bitIdx := 2, val := false }
      , { goldPath := ["s", "ar", "prot"], bitIdx := 0, val := false }
      , { goldPath := ["s", "ar", "prot"], bitIdx := 1, val := false }
      , { goldPath := ["s", "ar", "prot"], bitIdx := 2, val := false } ]
    else []

/-- Resolve a flop `regKey` inside `axil_cdc_wr` or `axil_cdc_rd` into `([dom, field], bit)`. -/
@[expose] def axilCdcChanFlopMap (rk : String) : Except String (List String × Nat) := do
  let leaf := lastPathSeg rk
  if let some (idx, b) := parseIndexedReg? "m_clkmode_reg_" leaf then
    return (["sDom", s!"m_clkmode_{idx}"], b)
  if let some (idx, b) := parseIndexedReg? "s_clkmode_reg_" leaf then
    return (["mDom", s!"s_clkmode_{idx}"], b)
  let (rawBase, bit?) := parseRegKeyBit leaf
  let b := bit?.getD 0
  let s1 := stripOneReg rawBase
  if s1 == "m_flag_sync_reg_1" || s1 == "m_flag_sync_reg_2" then
    return (["sDom", s1], b)
  if s1 == "s_flag_sync_reg_1" || s1 == "s_flag_sync_reg_2" then
    return (["mDom", s1], b)
  match s1.toList with
  | 's' :: '_' :: _ => return (["sDom", s1], b)
  | 'm' :: '_' :: _ => return (["mDom", s1], b)
  | _ => .error s!"axilCdcChanFlopMap: unrecognized flop `{rk}` (s1=`{s1}`)"

@[expose] def axilCdcPiMap (pName : String) (bitIdx : Nat) : Option (List String × Nat) :=
  if pName == "s_rst" then some (["s", "s_rst"], 0)
  else if pName == "m_rst" then some (["m", "m_rst"], 0)
  else if pName == "clkmode" then some (["clkmode"], bitIdx)
  else match axilReqSubPath? "s_axil_" pName with
    | some sub => some ("s" :: "s" :: sub, bitIdx)
    | none => (axilRspSubPath? "m_axil_" pName).map fun sub => ("m" :: "m" :: sub, bitIdx)

@[expose] def axilCdcPoMap (gPath : List String) (gBit : Nat) : Option (String × Nat) :=
  match gPath with
  | "s" :: sub => (axilRspPortOfPath? "s_axil_" sub).map (·, gBit)
  | "m" :: sub => (axilReqPortOfPath? "m_axil_" sub).map (·, gBit)
  | _ => none

@[expose] def axilCdcWrAlignSpec (copyIdx : Nat) : Batch2AlignSpec where
  label := s!"axil_cdc_wr_DATA_WIDTH32_ADDR_WIDTH32_STRB_WIDTH4{copyIdx}"
  tickRules :=
    [ { clockPort := "s_clk", polarity := .posedge, goldPath := ["ticks", "tick_s_clk"] }
    , { clockPort := "m_clk", polarity := .posedge, goldPath := ["ticks", "tick_m_clk"] } ]
  clockPorts := ["s_clk", "m_clk"]
  piMapOverride := axilCdcPiMap
  poMapOverride := axilCdcPoMap
  flopMap := axilCdcChanFlopMap
  -- On `peri_cdc` (copy 0), `m_axil_awprot[2]` is unconnected at the silicon boundary (unused by
  -- `peri_filter`); all 170 flops (incl. `m_axil_awprot_reg[2]`) and all `mem_cdc` POs are live.
  ignoreGoldPoBit := fun p b => copyIdx == 0 && p == ["m", "aw", "prot"] && b == 2
  allowUnmappedImplPo := fun p b => copyIdx == 0 && p == "m_axil_awprot" && b == 2

@[expose] def axilCdcRdAlignSpec (copyIdx : Nat) : Batch2AlignSpec where
  label := s!"axil_cdc_rd_DATA_WIDTH32_ADDR_WIDTH32_STRB_WIDTH4{copyIdx}"
  tickRules :=
    [ { clockPort := "s_clk", polarity := .posedge, goldPath := ["ticks", "tick_s_clk"] }
    , { clockPort := "m_clk", polarity := .posedge, goldPath := ["ticks", "tick_m_clk"] } ]
  clockPorts := ["s_clk", "m_clk"]
  piMapOverride := axilCdcPiMap
  poMapOverride := axilCdcPoMap
  flopMap := axilCdcChanFlopMap
  ignoreGoldPoBit := fun p b => copyIdx == 0 && p == ["m", "ar", "prot"] && b == 2
  allowUnmappedImplPo := fun p b => copyIdx == 0 && p == "m_axil_arprot" && b == 2

@[expose] def axilCdcAlignSpec (copyIdx : Nat) : Batch2AlignSpec where
  label := s!"axil_cdc_DATA_WIDTH32_ADDR_WIDTH32{copyIdx}"
  tickRules :=
    [ { clockPort := "s_clk", polarity := .posedge, goldPath := ["ticks", "tick_s_clk"] }
    , { clockPort := "m_clk", polarity := .posedge, goldPath := ["ticks", "tick_m_clk"] } ]
  clockPorts := ["s_clk", "m_clk"]
  piMapOverride := axilCdcPiMap
  poMapOverride := axilCdcPoMap
  flopMap := fun rk => do
    let (subP, b) ← axilCdcChanFlopMap rk
    if rk.startsWith "axil_cdc_wr_inst/" then .ok ("wr" :: subP, b)
    else if rk.startsWith "axil_cdc_rd_inst/" then .ok ("rd" :: subP, b)
    else .error s!"axilCdcAlignSpec: unexpected hierarchy `{rk}`"
  -- In `axil_cdc_DATA_WIDTH32_ADDR_WIDTH320` (`peri_cdc`), `m_axil_arprot[0]` is live while
  -- `m_axil_arprot[2:1]` and `m_axil_awprot[2:0]` are unconnected at the wrapper boundary.
  ignoreGoldPoBit := fun p b =>
    copyIdx == 0 && (p == ["m", "aw", "prot"] || (p == ["m", "ar", "prot"] && b ≥ 1))
  allowUnmappedImplPo := fun p b =>
    copyIdx == 0 && (p == "m_axil_awprot" || (p == "m_axil_arprot" && b ≥ 1))

/-! ## 5. Priority 3: S6a AXI-Lite Core Side (`/prv_axil` + `/axil_demux` & Sub-Modules) -/

@[expose] def picoAxilAdapterAlignSpec : Batch2AlignSpec where
  label := "picorv32_axi_adapter_PIPELINE_AXI_MEM_READY1"
  clockPorts := ["clk"]
  piMapOverride := fun pName bitIdx =>
    if pName == "mem_valid" || pName == "mem_instr" || pName == "mem_addr" ||
       pName == "mem_wdata" || pName == "mem_wstrb" then
      some (["mem", pName], bitIdx)
    else none
  poMapOverride := fun gPath gBit =>
    match gPath with
    | "axi" :: sub => (axilReqPortOfPath? "mem_axi_" sub).map (·, gBit)
    | ["mem", fld] => some (fld, gBit)
    | _ => none
  flopMap := fun rk => do
    let leaf := lastPathSeg rk
    let (rawBase, bit?) := parseRegKeyBit leaf
    let b := bit?.getD 0
    if rawBase == "genblk1_mem_ready_reg_reg" then .ok (["mem_ready_reg"], b)
    else .ok ([stripOneReg rawBase], b)

@[expose] def arbiter1AlignSpec (copyIdx : Nat) : Batch2AlignSpec where
  label :=
    "arbiter_PORTS1_ARB_TYPE_ROUND_ROBIN1_ARB_BLOCK1_" ++
    s!"ARB_BLOCK_ACK1_ARB_LSB_HIGH_PRIORITY1{copyIdx}"
  clockPorts := ["clk"]
  flopMap := fun rk => do
    let leaf := lastPathSeg rk
    let (rawBase, bit?) := parseRegKeyBit leaf
    .ok ([stripOneReg rawBase], bit?.getD 0)

@[expose] def crossbarAddrAlignSpec (wcOut : Nat) : Batch2AlignSpec where
  label :=
    s!"axil_crossbar_addr_0_1_2_32_1_6000000040000000_0000001d0000001d_3_0_{wcOut}"
  clockPorts := ["clk"]
  piMapOverride := fun pName bitIdx =>
    match pName with
    | "s_axil_aaddr"  => some (["s_axil_a", "addr"], bitIdx)
    | "s_axil_aprot"  => some (["s_axil_a", "prot"], bitIdx)
    | "s_axil_avalid" => some (["s_axil_a", "valid"], bitIdx)
    | _ => none
  flopMap := fun rk => do
    let leaf := lastPathSeg rk
    let (rawBase, bit?) := parseRegKeyBit leaf
    .ok ([stripOneReg rawBase], bit?.getD 0)
  ignoredGoldPoPaths :=
    if wcOut == 0 then [["m_wc_select"], ["m_wc_decerr"]] else []
  allowedUnmappedImplPoPorts :=
    if wcOut == 0 then ["m_wc_select", "m_wc_decerr"] else []

@[expose] def axilRegFlopMap (isWrM : Bool) (rk : String) : Except String (List String × Nat) := do
  let leaf := lastPathSeg rk
  let (rawBase, bit?) := parseRegKeyBit leaf
  let b := bit?.getD 0
  let s1 := stripOneReg rawBase
  let noGen :=
    dropPrefixOrSelf "genblk3_" (dropPrefixOrSelf "genblk2_" (dropPrefixOrSelf "genblk1_" s1))
  let normAddr :=
    match noGen with
    | "s_axil_arready_reg" | "s_axil_awready_reg" => "s_axil_aready_reg"
    | "m_axil_araddr_reg"  | "m_axil_awaddr_reg"  => "m_axil_aaddr_reg"
    | "m_axil_arprot_reg"  | "m_axil_awprot_reg"  => "m_axil_aprot_reg"
    | "m_axil_arvalid_reg" | "m_axil_awvalid_reg" => "m_axil_avalid_reg"
    | other => other
  if isWrM then
    if hasPfx s1 "genblk1_" then .ok (["aw", normAddr], b)
    else if hasPfx s1 "genblk2_" then .ok (["w", normAddr], b)
    else .error s!"axilRegFlopMap(wrM): unexpected flop `{rk}`"
  else
    .ok ([normAddr], b)

@[expose] def axilRegRdAlignSpec (modName : String) (ignoreSResp : Bool := false) :
    Batch2AlignSpec where
  label := modName
  clockPorts := ["clk"]
  piMapOverride := fun pName bitIdx =>
    match axilReqSubPath? "s_axil_" pName with
    | some sub => some ("s" :: sub, bitIdx)
    | none => (axilRspSubPath? "m_axil_" pName).map fun sub => ("m" :: sub, bitIdx)
  poMapOverride := fun gPath gBit =>
    match gPath with
    | "s" :: sub => (axilRspPortOfPath? "s_axil_" sub).map (·, gBit)
    | "m" :: sub => (axilReqPortOfPath? "m_axil_" sub).map (·, gBit)
    | _ => none
  flopMap := axilRegFlopMap false
  ignoredGoldPoPaths := if ignoreSResp then [["s", "r", "resp"]] else []
  allowedUnmappedImplPoPorts := if ignoreSResp then ["s_axil_rresp"] else []

@[expose] def axilRegWrAlignSpec (modName : String) (isWrM : Bool) : Batch2AlignSpec where
  label := modName
  clockPorts := ["clk"]
  piMapOverride := fun pName bitIdx =>
    match axilReqSubPath? "s_axil_" pName with
    | some sub => some ("s" :: sub, bitIdx)
    | none => (axilRspSubPath? "m_axil_" pName).map fun sub => ("m" :: sub, bitIdx)
  poMapOverride := fun gPath gBit =>
    match gPath with
    | "s" :: sub => (axilRspPortOfPath? "s_axil_" sub).map (·, gBit)
    | "m" :: sub => (axilReqPortOfPath? "m_axil_" sub).map (·, gBit)
    | _ => none
  flopMap := axilRegFlopMap isWrM
  ignoreGoldPoBit := fun p b => !isWrM && p == ["s", "b", "resp"] && b == 1
  allowUnmappedImplPo := fun p b => !isWrM && p == "s_axil_bresp" && b == 1

@[expose] def crossbarChanFlopMap (isWr : Bool) (rk : String) :
    Except String (List String × Nat) := do
  if let some rest := stripPfx? rk "s_ifaces_0__addr_inst/" then
    let (rawBase, bit?) := parseRegKeyBit rest
    return (["sAddr", stripOneReg rawBase], bit?.getD 0)
  if let some rest := stripPfx? rk "s_ifaces_0__reg_inst/" then
    let (p, b) ← axilRegFlopMap false rest
    return ("sReg" :: p, b)
  for mIdx in ["0", "1"] do
    let mDom := s!"m{mIdx}"
    if let some rest := stripPfx? rk s!"m_ifaces_{mIdx}__a_arb_inst/" then
      let (rawBase, bit?) := parseRegKeyBit rest
      return ([mDom, "arb", stripOneReg rawBase], bit?.getD 0)
    if let some rest := stripPfx? rk s!"m_ifaces_{mIdx}__reg_inst/" then
      let (p, b) ← axilRegFlopMap isWr rest
      return (mDom :: "reg" :: p, b)
  if let some rest := stripPfx? rk "s_ifaces_0__" then
    if let some (idx, _) := parseIndexedReg? "fifo_select_reg_" rest then
      return (["sFifo", "fifo_select", idx], 0)
    let (rawBase, bit?) := parseRegKeyBit rest
    let b := bit?.getD 0
    if stripTrailingUs rawBase == "fifo_decerr_reg" then
      return (["sFifo", "fifo_decerr", toString b], 0)
    let s1 := stripOneReg rawBase
    if hasPfx s1 "w_" then
      return (["sWCtl", s1], b)
    if hasPfx s1 "fifo_" then
      return (["sFifo", s1], b)
    return ← .error s!"crossbarChanFlopMap: unknown s_ifaces_0 flop `{rk}` (s1=`{s1}`)"
  for mIdx in ["0", "1"] do
    let mDom := s!"m{mIdx}"
    if let some rest := stripPfx? rk s!"m_ifaces_{mIdx}__" then
      let (rawBase, bit?) := parseRegKeyBit rest
      let b := bit?.getD 0
      let s1 := stripOneReg rawBase
      if hasPfx s1 "w_" then
        return ([mDom, "wCtl", s1], b)
      if hasPfx s1 "fifo_" then
        return ([mDom, "fifo", s1], b)
      return ← .error s!"crossbarChanFlopMap: unknown m_ifaces_{mIdx} flop `{rk}` (s1=`{s1}`)"
  .error s!"crossbarChanFlopMap: unrecognized flop `{rk}`"

@[expose] def crossbarPiMap (pName : String) (bitIdx : Nat) : Option (List String × Nat) :=
  match axilReqSubPath? "s_axil_" pName with
  | some sub => some ("s" :: sub, bitIdx)
  | none =>
    (axilRspSubPath? "m_axil_" pName).map fun sub =>
      let w := axilSigWidth sub
      let mIdx := bitIdx / w
      let b := bitIdx % w
      (s!"m{mIdx}" :: sub, b)

@[expose] def crossbarPoMap (gPath : List String) (gBit : Nat) : Option (String × Nat) :=
  match gPath with
  | "s" :: sub => (axilRspPortOfPath? "s_axil_" sub).map (·, gBit)
  | "m0" :: sub => (axilReqPortOfPath? "m_axil_" sub).map (·, gBit)
  | "m1" :: sub =>
    let w := axilSigWidth sub
    (axilReqPortOfPath? "m_axil_" sub).map (·, w + gBit)
  | _ => none

@[expose] def crossbarRdAlignSpec : Batch2AlignSpec where
  label :=
    "axil_crossbar_rd_1_2_32_32_4_00000010_1_6000000040000000_" ++
    "0000001d0000001d_3_0000001000000010_0_0_2"
  clockPorts := ["clk"]
  piMapOverride := crossbarPiMap
  poMapOverride := crossbarPoMap
  flopMap := crossbarChanFlopMap false
  ignoredGoldPoPaths := [["s", "r", "resp"]]
  allowedUnmappedImplPoPorts := ["s_axil_rresp"]

@[expose] def crossbarWrAlignSpec : Batch2AlignSpec where
  label :=
    "axil_crossbar_wr_1_2_32_32_4_00000010_1_6000000040000000_" ++
    "0000001d0000001d_3_0000001000000010_0_0_0_1"
  clockPorts := ["clk"]
  piMapOverride := crossbarPiMap
  poMapOverride := crossbarPoMap
  flopMap := crossbarChanFlopMap true
  ignoreGoldPoBit := fun p b => p == ["s", "b", "resp"] && b == 1
  allowUnmappedImplPo := fun p b => p == "s_axil_bresp" && b == 1

@[expose] def crossbarFullAlignSpec : Batch2AlignSpec where
  label := "axil_crossbar_1_2_6000000040000000_0000001d0000001d"
  clockPorts := ["clk"]
  piMapOverride := crossbarPiMap
  poMapOverride := crossbarPoMap
  flopMap := fun rk => do
    if let some rest := stripPrefix? rk "axil_crossbar_wr_inst/" then
      let (p, b) ← crossbarChanFlopMap true rest
      .ok ("wr" :: p, b)
    else if let some rest := stripPrefix? rk "axil_crossbar_rd_inst/" then
      let (p, b) ← crossbarChanFlopMap false rest
      .ok ("rd" :: p, b)
    else
      .error s!"crossbarFullAlignSpec: unexpected hierarchy `{rk}`"
  ignoredGoldPoPaths := [["s", "r", "resp"]]
  ignoreGoldPoBit := fun p b => p == ["s", "b", "resp"] && b == 1
  allowedUnmappedImplPoPorts := ["s_axil_rresp"]
  allowUnmappedImplPo := fun p b => p == "s_axil_bresp" && b == 1

/-! ## 6. Priority 4: S5 APB SFR (`apb_sfr2`, 74 instances, `2,242` FF) -/

/-- Total kernel-reducible hexadecimal parser on `List Char`. -/
@[expose] def parseHexChars? (cs : List Char) : Option Nat :=
  if cs.isEmpty then none
  else
    cs.foldlM (fun acc c =>
      if '0' ≤ c && c ≤ '9' then some (acc * 16 + (c.toNat - '0'.toNat))
      else if 'a' ≤ c && c ≤ 'f' then some (acc * 16 + 10 + (c.toNat - 'a'.toNat))
      else if 'A' ≤ c && c ≤ 'F' then some (acc * 16 + 10 + (c.toNat - 'A'.toNat))
      else none) 0

/-- Total kernel-reducible character splitter on `List Char`. -/
@[expose] def splitCharsOn (sep : Char) (cs : List Char) : List (List Char) :=
  let rec go : List Char → List Char → List (List Char) → List (List Char)
    | [], cur, acc => (cur.reverse :: acc).reverse
    | c :: rest, cur, acc =>
      if c == sep then go rest [] (cur.reverse :: acc)
      else go rest (c :: cur) acc
  go cs [] []

/-- Kernel-reducible decimal formatter for small word indices (`< 100`). -/
@[expose] def smallNatStr (n : Nat) : String :=
  if n < 10 then String.ofList [Char.ofNat ('0'.toNat + n)]
  else if n < 100 then
    String.ofList [Char.ofNat ('0'.toNat + n / 10), Char.ofNat ('0'.toNat + n % 10)]
  else toString n

/-- Parsed structural parameters from a fabricated `apb_sfr2_12_<DW>_<IV>_<CNT>_<RM>_<FM>_<SM>_...`
module name. -/
structure ApbSfr2NameParams where
  aw     : Nat
  dw     : Nat
  iv     : Nat
  sfrcnt : Nat
  rmask  : Nat
  frmask : Nat
  srmask : Nat
  deriving Repr, DecidableEq, Inhabited

/-- Parse `apb_sfr2_<AW>_<DW>_<IV>_<SFRCNT>_<RMASK>_<FRMASK>_<SRMASK>_...` into its exact RTL
parameter values. -/
@[expose] def parseApbSfr2ModName? (modName : String) : Option ApbSfr2NameParams :=
  match splitCharsOn '_' modName.toList with
  | ['a', 'p', 'b'] :: ['s', 'f', 'r', '2'] :: awC :: dwC :: ivC :: cntC ::
      rmC :: fmC :: smC :: _ =>
    do
    let aw     ← parseNatChars? awC
    let dw     ← parseNatChars? dwC
    let iv     ← parseHexChars? ivC
    let sfrcnt ← parseNatChars? cntC
    let rmask  ← parseHexChars? rmC
    let frmask ← parseHexChars? fmC
    let srmask ← parseHexChars? smC
    some { aw, dw, iv, sfrcnt, rmask, frmask, srmask }
  | _ => none

/-- Map an `apb_sfr2` netlist input port `(pName, bitIdx)` to `ApbSfr2WordIn` / `ApbSfr2MultiIn`.
Note that `SFRCNT > 1` uses SystemVerilog big-endian packed array order `logic [0:SFRCNT-1][DW-1:0]`
so word `w` occupies bits `((sfrcnt - 1) - w) * dw + b`. -/
@[expose] def apbSfr2PiMap (dw sfrcnt : Nat) (pName : String) (bitIdx : Nat) :
    Option (List String × Nat) :=
  match pName with
  | "resetn"           => some (["resetn"], 0)
  | "apbslave_psel"    => some (["apbslave", "psel"], 0)
  | "apbslave_paddr"   => some (["apbslave", "paddr"], bitIdx)
  | "apbslave_penable" => some (["apbslave", "penable"], 0)
  | "apbslave_pwrite"  => some (["apbslave", "pwrite"], 0)
  | "apbslave_pwdata"  => some (["apbslave", "pwdata"], bitIdx)
  | "sfrlock"          => some (["sfrlock"], 0)
  | "sfrpaddr"         => some (["sfrpaddr"], bitIdx)
  | "sfrsr" =>
    if sfrcnt ≤ 1 then some (["sfrsr"], bitIdx)
    else
      let w := (sfrcnt - 1) - (bitIdx / dw)
      some (["sfrsr", smallNatStr w], bitIdx % dw)
  | "sfrfr" =>
    if sfrcnt ≤ 1 then some (["sfrfr"], bitIdx)
    else
      let w := (sfrcnt - 1) - (bitIdx / dw)
      some (["sfrfr", smallNatStr w], bitIdx % dw)
  | _ => none

/-- Map an `ApbSfr2WordOut` / `ApbSfr2MultiOut` Gold PO path `(gPath, gBit)` to its netlist output
port `(portName, bitIdx)` (using big-endian word packing for `sfrcnt > 1`). -/
@[expose] def apbSfr2PoMap (dw sfrcnt : Nat) (gPath : List String) (gBit : Nat) :
    Option (String × Nat) :=
  match gPath with
  | ["sfrprdata"] => some ("sfrprdata", gBit)
  | ["sfrdata"]   => some ("sfrdata", gBit)
  | ["sfrdata", wStr] =>
    match parseNatChars? wStr.toList with
    | some w =>
      if w < sfrcnt then some ("sfrdata", (sfrcnt - 1 - w) * dw + gBit) else none
    | none => none
  | _ => none

/-- Alignment specification for any fabricated `apb_sfr2` instance (`sfrcnt = 1` or `sfrcnt > 1`).
- `paddrConst`: 12-bit byte offset constant-folded from the parent instantiation's `.sfrpaddr(...)`.
- `tieSfrsrZero`: `true` when the parent instantiation ties `.sfrsr` to constant `0` (e.g.
  `apb_sr_00000084_32`, `apb_sr_00000088_32`).
- `isOutputDriven`: predicate returning `true` iff `(portName, bitIdx)` is driven inside the raw
  `apb_sfr2` netlist module (automatically masking only genuinely undriven pruned boundary pins). -/
@[expose] def apbSfr2AlignSpec (modName : String) (dw sfrcnt paddrConst : Nat)
    (tieSfrsrZero : Bool := false)
    (isOutputDriven : String → Nat → Bool := fun _ _ => true) : Batch2AlignSpec :=
  let paConsts : List Batch2PiConstRule :=
    (List.range 12).map fun b =>
      { goldPath := ["sfrpaddr"], bitIdx := b, val := paddrConst.testBit b }
  let srConsts : List Batch2PiConstRule :=
    if !tieSfrsrZero then []
    else if sfrcnt ≤ 1 then
      (List.range dw).map fun b => { goldPath := ["sfrsr"], bitIdx := b, val := false }
    else
      (List.range sfrcnt).flatMap fun w =>
        (List.range dw).map fun b =>
          { goldPath := ["sfrsr", toString w], bitIdx := b, val := false }
  { label := modName
  , clockPorts := ["pclk"]
  , piMapOverride := apbSfr2PiMap dw sfrcnt
  , poMapOverride := apbSfr2PoMap dw sfrcnt
  , flopMap := fun rk => do
      let leaf := lastPathSeg rk
      match parseIndexedReg? "sfrdatarr_reg_" leaf with
      | some (wStr, b) =>
        if sfrcnt ≤ 1 then
          if wStr == "0" then .ok (["sfrdatarr"], b)
          else .error s!"apbSfr2AlignSpec({modName}): word `{wStr}` != 0 in 1-word `{rk}`"
        else
          .ok (["sfrdatarr", wStr], b)
      | none => .error s!"apbSfr2AlignSpec({modName}): unrecognized flop `{rk}`"
  , goldPiConsts :=
      ({ goldPath := ["sfrlock"], bitIdx := 0, val := false } :: paConsts) ++ srConsts
  , ignoreGoldPoBit := fun gPath gBit =>
      match apbSfr2PoMap dw sfrcnt gPath gBit with
      | some (pName, pBit) => !(isOutputDriven pName pBit)
      | none => false
  , allowUnmappedImplPo := fun pName pBit => !(isOutputDriven pName pBit)
  , allowedUnmappedImplPiPorts :=
      [ "apbslave_pstrb", "apbslave_pprot", "apbslave_apbactive"
      , "apbslave_prdata", "apbslave_pready", "apbslave_pslverr" ] }

/-! ## 7. Priority 5: S4 PicoRV32 Core Shells (`mach_0..3__core`, `4 × 525` local FF, cutting
verified `cpuregs` + `genblk1_pcpi_mul`) -/

-- Input bundle for `qPicoRv32Shell` (`core` 258b + cut `cpuregs` outputs 289b + cut `pcpi_mul`
-- outputs 35b = 582b).
quartz_struct! PicoShellIn where
  core     : PicoRv32In
  regs_out : PicoRegsBioOut
  mul_out  : PicoFastMulOut

-- Output bundle for `qPicoRv32Shell` (`core` 377b + cut `cpuregs` inputs 278b + cut `pcpi_mul`
-- inputs 98b = 753b).
quartz_struct! PicoShellOut where
  core    : PicoRv32Out
  regs_in : PicoRegsBioIn
  mul_in  : PicoFastMulIn

/-- Closed `QFns` step function for the `525`-FF `picorv32` core shell with both `cpuregs`
(`picorv32_regs_bio0..3`, independently verified 4/4 in Batch 1) and `genblk1_pcpi_mul` cut at
their exact RTL boundaries. Directly composes S4's verified `QFns` components with zero
assumptions (`piConst = 0`). -/
@[expose] def picoRv32ShellStepFn (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn (.pair PicoLocalState.qtype PicoShellIn.qtype)
                (.pair PicoLocalState.qtype PicoShellOut.qtype) :=
  (quartz|
    use wbFn      := Fsm.wbCombFn
    use memCombFn := MemIf.memCombFn
    use trapFn    := Decode.instrTrapFn
    use aluFn     := Alu.picoAluFn
    use fsmFn     := Fsm.stepCpuFsmFn
    use decFn     := Decode.stepDecodeFn
    use memStepFn := MemIf.stepMemIfFn
    fn step_picorv32_shell (arg : .pair PicoLocalState.qtype PicoShellIn.qtype) :
        .pair PicoLocalState.qtype PicoShellOut.qtype :=
      let (core, fullIn) := arg
      let inp := fullIn.core
      let regsOut := fullIn.regs_out
      let mulOut := fullIn.mul_out
      let m := core.mem; let d := core.dec; let ex := core.exec
      let wb := wbFn({ resetn := inp.resetn, exec := ex, dec := d : Fsm.WbCombIn })
      let mc := memCombFn({
        resetn := inp.resetn, mem := m, next_pc_hi := wb.next_pc_hi,
        reg_op1 := ex.reg_op1, reg_op2 := ex.reg_op2,
        latched_branch := ex.latched_branch,
        mem_ready := inp.mem_ready, mem_rdata := inp.mem_rdata : MemIf.MemCombIn })
      let iTrap := trapFn(d)
      let alu := aluFn({ dec := d, reg_op1 := ex.reg_op1, reg_op2 := ex.reg_op2 : Alu.PicoAluIn })
      let regsIn : PicoRegsBioIn :=
        { reset_n           := inp.resetn
        , wen               := wb.cpuregs_wen
        , ren1              := wb.cpuregs_ren1
        , ren2              := wb.cpuregs_ren2
        , waddr             := wb.cpuregs_waddr
        , raddr1            := wb.cpuregs_raddr1
        , raddr2            := wb.cpuregs_raddr2
        , wdata             := wb.cpuregs_wdata
        , regfifo_rdata_0   := inp.regfifo_rdata_0
        , regfifo_rdata_1   := inp.regfifo_rdata_1
        , regfifo_rdata_2   := inp.regfifo_rdata_2
        , regfifo_rdata_3   := inp.regfifo_rdata_3
        , gpio_pins         := inp.gpio_pins
        , aggregated_events := inp.aggregated_events
        , core_id           := inp.core_id
        , clk_count         := inp.clk_count }
      let mulIn : PicoFastMulIn :=
        { resetn     := inp.resetn
        , pcpi_valid := ex.pcpi_valid
        , pcpi_insn  := ex.pcpi_insn
        , pcpi_rs1   := ex.reg_op1
        , pcpi_rs2   := ex.reg_op2 }
      let fsmOut := fsmFn({
        resetn := inp.resetn, exec := ex, dec := d, mem := m,
        instr_trap := iTrap, alu_out := alu.alu_out, alu_out_0 := alu.alu_out_0,
        mem_done := mc.mem_done, mem_rdata_word := mc.mem_rdata_word,
        cpuregs_rdata1 := regsOut.rdata1, cpuregs_rdata2 := regsOut.rdata2,
        pcpi_mul_wr := mulOut.pcpi_wr, pcpi_mul_rd := mulOut.pcpi_rd,
        pcpi_mul_wait := mulOut.pcpi_wait, pcpi_mul_ready := mulOut.pcpi_ready : Fsm.StepFsmIn })
      let decOut := decFn({
        resetn := inp.resetn, dec := d, pcpi_insn := ex.pcpi_insn,
        mem_rdata_q := m.mem_rdata_q, mem_rdata_latched := mc.mem_rdata_latched,
        mem_do_rinst_done := m.mem_do_rinst && mc.mem_done,
        next_decoder_trigger := fsmOut.next_decoder_trigger,
        next_decoder_pseudo := fsmOut.next_decoder_pseudo : Decode.StepDecodeIn })
      let memNext := memStepFn({
        resetn := inp.resetn, trap := ex.trap,
        mem_ready := inp.mem_ready, mem_rdata := inp.mem_rdata,
        mem := m, mc := mc,
        next_mem_wordsize := fsmOut.next_mem_wordsize,
        next_mem_do_prefetch := fsmOut.next_mem_do_prefetch,
        next_mem_do_rinst := fsmOut.next_mem_do_rinst,
        next_mem_do_rdata := fsmOut.next_mem_do_rdata,
        next_mem_do_wdata := fsmOut.next_mem_do_wdata : MemIf.StepMemIfIn })
      let execNext : PicoExecState := { fsmOut.exec with pcpi_insn := decOut.pcpi_insn }
      let stNext : PicoLocalState := { mem := memNext, dec := decOut.dec, exec := execNext }
      let coreOut : PicoRv32Out :=
        { trap               := ex.trap
        , mem_valid          := m.mem_valid
        , mem_instr          := m.mem_instr
        , mem_addr           := m.mem_addr_hi ++ 0#2
        , mem_wdata          := m.mem_wdata
        , mem_wstrb          := m.mem_wstrb
        , mem_la_read        := mc.mem_la_read
        , mem_la_write       := mc.mem_la_write
        , mem_la_addr        := mc.mem_la_addr
        , mem_la_wdata       := mc.mem_la_wdata
        , mem_la_wstrb       := mc.mem_la_wstrb
        , regfifo_rd         := regsOut.regfifo_rd
        , regfifo_wdata      := regsOut.regfifo_wdata
        , regfifo_wr         := regsOut.regfifo_wr
        , quanta_halt        := regsOut.quanta_halt
        , gpio_set           := regsOut.gpio_set
        , gpio_clr           := regsOut.gpio_clr
        , gpdir_set          := regsOut.gpdir_set
        , gpdir_clr          := regsOut.gpdir_clr
        , gpio_set_valid     := regsOut.gpio_set_valid
        , gpio_clr_valid     := regsOut.gpio_clr_valid
        , gpdir_set_valid    := regsOut.gpdir_set_valid
        , gpdir_clr_valid    := regsOut.gpdir_clr_valid
        , stalling_for_event := regsOut.stalling_for_event
        , event_set          := regsOut.event_set
        , event_set_valid    := regsOut.event_set_valid
        , event_clr          := regsOut.event_clr
        , event_clr_valid    := regsOut.event_clr_valid
        , dbg_pc             := ex.dbg_pc_hi ++ 0#1 }
      (stNext, { core := coreOut, regs_in := regsIn, mul_in := mulIn : PicoShellOut }))

/-- Standalone sequential Quartz module for the `525`-FF `picorv32` core shell (cutting `cpuregs`
and `genblk1_pcpi_mul`). -/
@[expose] def qPicoRv32Shell :
    QSeqModule PicoShellIn.qtype PicoLocalState.qtype PicoShellOut.qtype :=
  mkSeq "picorv32_shell" (picoRv32ShellStepFn _ _)

theorem picoRv32ShellStepFn_wf : QFns.Wf picoRv32ShellStepFn := by
  intro var1 var2 fn1 fn2
  unfold picoRv32ShellStepFn
  refine FastWf.QFnsRel.bindClosed5
    Fsm.wbCombFn_wf MemIf.memCombFn_wf Decode.instrTrapFn_wf Alu.picoAluFn_wf
    Fsm.stepCpuFsmFn_wf
    fun _ _ _ _ _ _ _ _ _ _ =>
  QFnsRel.bindClosed Decode.stepDecodeFn_wf fun _ _ =>
  QFnsRel.bindClosed MemIf.stepMemIfFn_wf fun _ _ => ?_
  fast_quartz_wf

theorem qPicoRv32Shell_wf : qPicoRv32Shell.Wf :=
  ⟨picoRv32ShellStepFn_wf, QSeqModule.wf_bads_nil⟩

/-- Canonical `picorv32` silicon netlist module name for copy `copyIdx ∈ {0..3}`
(`0 = mach_3__core` `core_id=3`, `3 = mach_0__core` `core_id=0`). -/
@[expose] def picoRv32ModName (copyIdx : Nat) : String :=
  "picorv32_0_0_1_1_0_1_1_0_0_1_0_1_0_0_1_0_0_0_0_0_0_" ++
  s!"00000000_ffffffff_0_00000010_00000fff_12{copyIdx}"

/-- Canonical `cpuregs` cut prefix inside harnessed `picorv32`. -/
@[expose] def picoRegsCutPrefix : String := "u_cpuregs"

/-- Canonical `genblk1_pcpi_mul` cut prefix inside harnessed `picorv32`. -/
@[expose] def picoMulCutPrefix : String := "u_genblk1_pcpi_mul"

/-- Resolve a `picorv32` local flop `regKey` (`525` FF) into its exact `PicoLocalState` path and
bit index. -/
@[expose] def picoRv32ShellFlopMap (rk : String) : Except String (List String × Nat) := do
  let leaf := lastPathSeg rk
  let (rawBase, bit?) := parseRegKeyBit leaf
  let b := bit?.getD 0
  let s := stripOneReg rawBase
  match s with
  | "cpu_state" =>
    match b with
    | 0 => return (["exec", "cpu_state"], 0)
    | 1 => return (["exec", "cpu_state"], 1)
    | 3 => return (["exec", "cpu_state"], 2)
    | 5 => return (["exec", "cpu_state"], 3)
    | 6 => return (["exec", "cpu_state"], 4)
    | 7 => return (["exec", "cpu_state"], 5)
    | _ => return ← .error s!"picoRv32ShellFlopMap: invalid cpu_state bit {b} in `{rk}`"
  | "mem_addr" =>
    if b ≥ 2 then return (["mem", "mem_addr_hi"], b - 2)
    else return ← .error s!"picoRv32ShellFlopMap: mem_addr bit {b} < 2 in `{rk}`"
  | "reg_pc" =>
    if b ≥ 1 then return (["exec", "reg_pc_hi"], b - 1)
    else return ← .error s!"picoRv32ShellFlopMap: reg_pc bit {b} < 1 in `{rk}`"
  | "reg_next_pc" =>
    if b ≥ 1 then return (["exec", "reg_next_pc_hi"], b - 1)
    else return ← .error s!"picoRv32ShellFlopMap: reg_next_pc bit {b} < 1 in `{rk}`"
  | "dbg_pc" =>
    if b ≥ 1 then return (["exec", "dbg_pc_hi"], b - 1)
    else return ← .error s!"picoRv32ShellFlopMap: dbg_pc bit {b} < 1 in `{rk}`"
  | "decoded_imm_j" =>
    if b ≥ 1 then return (["dec", "decoded_imm_j_hi"], b - 1)
    else return ← .error s!"picoRv32ShellFlopMap: decoded_imm_j bit {b} < 1 in `{rk}`"
  | _ => pure ()
  let memFields : List String :=
    [ "mem_valid", "mem_instr", "mem_wdata", "mem_wstrb", "mem_state", "mem_wordsize"
    , "mem_rdata_q", "mem_do_prefetch", "mem_do_rinst", "mem_do_rdata", "mem_do_wdata"
    , "mem_la_secondword", "mem_la_firstword_reg", "last_mem_valid", "prefetched_high_word"
    , "clear_prefetched_high_word_q", "mem_16bit_buffer" ]
  if memFields.contains s then return (["mem", s], b)
  let decDirect : List String :=
    [ "decoded_rd", "decoded_rs1", "decoded_rs2", "decoded_imm"
    , "decoder_trigger", "decoder_pseudo_trigger", "compressed_instr" ]
  if decDirect.contains s then return (["dec", s], b)
  let decFlow : List String :=
    [ "instr_lui", "instr_auipc", "instr_jal", "instr_jalr", "instr_beq", "instr_bne"
    , "instr_blt", "instr_bge", "instr_bltu", "instr_bgeu", "instr_ecall_ebreak", "instr_fence" ]
  if decFlow.contains s then return (["dec", "flow", s], b)
  let decMem : List String :=
    [ "instr_lb", "instr_lh", "instr_lw", "instr_lbu", "instr_lhu"
    , "instr_sb", "instr_sh", "instr_sw" ]
  if decMem.contains s then return (["dec", "mem", s], b)
  let decAluImm : List String :=
    [ "instr_addi", "instr_slti", "instr_sltiu", "instr_xori", "instr_ori", "instr_andi"
    , "instr_slli", "instr_srli", "instr_srai" ]
  if decAluImm.contains s then return (["dec", "aluImm", s], b)
  let decAluReg : List String :=
    [ "instr_add", "instr_sub", "instr_sll", "instr_slt", "instr_sltu", "instr_xor"
    , "instr_srl", "instr_sra", "instr_or", "instr_and" ]
  if decAluReg.contains s then return (["dec", "aluReg", s], b)
  if hasPfx s "is_" then return (["dec", "cls", s], b)
  let execFields : List String :=
    [ "reg_op1", "reg_op2", "reg_out", "reg_sh", "alu_out_q", "pcpi_insn", "pcpi_valid"
    , "pcpi_timeout_counter", "pcpi_timeout", "trap", "latched_store", "latched_stalu"
    , "latched_branch", "latched_compr", "latched_is_lu", "latched_is_lh", "latched_is_lb"
    , "latched_rd" ]
  if execFields.contains s then return (["exec", s], b)
  .error s!"picoRv32ShellFlopMap: unrecognized flop `{rk}` (stem=`{s}`)"

/-- Alignment specification for `picorv32_0_..._12{copyIdx}` (`525` local FFs, cutting verified
`cpuregs` and `genblk1_pcpi_mul`) vs `qPicoRv32Shell` (`piConst = 0`).
Masks only genuinely unconnected boundary outputs (`mem_la_*` unconnected in `bio_bdma.sv`, and
`genblk1_pcpi_mul.pcpi_insn[24:15],[11:7]` tied `0` at the multiplier boundary). -/
@[expose] def picoRv32ShellAlignSpec (copyIdx : Nat) : Batch2AlignSpec :=
  let regsOutPfx := s!"bb_out__{picoRegsCutPrefix}__"
  let regsInPfx  := s!"bb_in__{picoRegsCutPrefix}__"
  let mulOutPfx  := s!"bb_out__{picoMulCutPrefix}__"
  let mulInPfx   := s!"bb_in__{picoMulCutPrefix}__"
  let coreInPorts : List String :=
    [ "resetn", "mem_ready", "mem_rdata", "regfifo_rdata_0", "regfifo_rdata_1"
    , "regfifo_rdata_2", "regfifo_rdata_3", "gpio_pins", "aggregated_events"
    , "core_id", "clk_count" ]
  let regsOutPins : List String :=
    [ "rdata1", "rdata2", "regfifo_rd", "regfifo_wdata", "regfifo_wr", "quanta_halt"
    , "gpio_set", "gpio_clr", "gpdir_set", "gpdir_clr", "gpio_set_valid", "gpio_clr_valid"
    , "gpdir_set_valid", "gpdir_clr_valid", "stalling_for_event"
    , "event_set", "event_set_valid", "event_clr", "event_clr_valid" ]
  let mulOutPins : List String := ["pcpi_wr", "pcpi_rd", "pcpi_wait", "pcpi_ready"]
  { label := picoRv32ModName copyIdx
  , clockPorts := ["clk"]
  , piMapOverride := fun pName bitIdx =>
      if coreInPorts.contains pName then some (["core", pName], bitIdx)
      else match stripPfx? pName regsOutPfx with
        | some pin => if regsOutPins.contains pin then some (["regs_out", pin], bitIdx) else none
        | none => match stripPfx? pName mulOutPfx with
          | some pin => if mulOutPins.contains pin then some (["mul_out", pin], bitIdx) else none
          | none => none
  , poMapOverride := fun gPath gBit =>
      match gPath with
      | ["core", pin]    => some (pin, gBit)
      | ["regs_in", pin] => some (s!"{regsInPfx}{pin}", gBit)
      | ["mul_in", pin]  => some (s!"{mulInPfx}{pin}", gBit)
      | _ => none
  , flopMap := picoRv32ShellFlopMap
  , ignoredGoldPoPaths :=
      [ ["core", "mem_la_read"], ["core", "mem_la_write"], ["core", "mem_la_addr"]
      , ["core", "mem_la_wdata"], ["core", "mem_la_wstrb"] ]
  , ignoreGoldPoBit := fun gPath gBit =>
      gPath == ["mul_in", "pcpi_insn"] && ((15 ≤ gBit && gBit ≤ 24) || (7 ≤ gBit && gBit ≤ 11))
  , allowedUnmappedImplPoPorts :=
      [ "eoi", "trace_valid", "trace_data", "pcpi_valid", "pcpi_insn", "pcpi_rs1", "pcpi_rs2"
      , "mem_la_read", "mem_la_write", "mem_la_addr", "mem_la_wdata", "mem_la_wstrb" ]
  , allowUnmappedImplPo := fun pName pBit =>
      (pName == s!"{mulInPfx}pcpi_insn" &&
        ((15 ≤ pBit && pBit ≤ 24) || (7 ≤ pBit && pBit ≤ 11))) ||
      (match stripPfx? pName regsInPfx |>.orElse (fun _ => stripPfx? pName mulInPfx) with
       | some pin =>
         pin == "clk" || hasPfx pin "clock_opt_cts_func1_" ||
         pin == "test_se" || hasPfx pin "test_si" ||
         pin == "Internal_scan_in" || pin == "ScanCompression_mode_in"
       | none => false)
  , allowedUnmappedImplPiPorts :=
      ["irq", "pcpi_wr", "pcpi_rd", "pcpi_wait", "pcpi_ready"]
  , allowUnmappedImplPi := fun pName _ =>
      match stripPfx? pName regsOutPfx |>.orElse (fun _ => stripPfx? pName mulOutPfx) with
      | some pin => hasPfx pin "test_so"
      | none => false }

/-! ## 8. Tier-0 Pure Sanity Theorems (`<= std3`) -/

theorem decompBitsAll_ambig_b2_ok :
    decompBitsAll 5 [23, 21, 19] 4 = [[23, 22, 21, 19], [23, 21, 20, 19]] := rfl

theorem decompBitsAll_asc_b2_ok :
    decompBitsAll 4 [0, 3] 4 = [[0, 1, 2, 3]] := rfl

theorem axilCdcChanFlopMap_sdom_sync_ok :
    axilCdcChanFlopMap "m_flag_sync_reg_2_reg" = .ok (["sDom", "m_flag_sync_reg_2"], 0) := rfl

theorem axilCdcChanFlopMap_mdom_clkmode_ok :
    axilCdcChanFlopMap "s_clkmode_reg_1_[1]" = .ok (["mDom", "s_clkmode_1"], 1) := rfl

theorem crossbarChanFlopMap_saddr_ok :
    crossbarChanFlopMap false "s_ifaces_0__addr_inst/state_reg_reg[0]" =
      .ok (["sAddr", "state_reg"], 0) := rfl

theorem crossbarChanFlopMap_wrm_ok :
    crossbarChanFlopMap true "m_ifaces_1__reg_inst/genblk2_temp_m_axil_wdata_reg_reg[17]" =
      .ok (["m1", "reg", "w", "temp_m_axil_wdata_reg"], 17) := rfl

theorem parseApbSfr2ModName_word_ok :
    parseApbSfr2ModName?
      "apb_sfr2_12_12_00000000_1_00000fff_00000000_00000000_I_apbslave_apbif_slavein_PAW_12" =
      some { aw := 12, dw := 12, iv := 0, sfrcnt := 1, rmask := 0xfff, frmask := 0, srmask := 0 } :=
  rfl

theorem parseApbSfr2ModName_multi6_ok :
    parseApbSfr2ModName?
      "apb_sfr2_12_32_0_6_ffffffff_00000000_ffffffff_I_apbslave_apbif_slavein_PAW_12" =
      some { aw := 12, dw := 32, iv := 0, sfrcnt := 6
           , rmask := 0xffffffff, frmask := 0, srmask := 0xffffffff } :=
  rfl

theorem apbSfr2_multi6_bigEndian_ok :
    apbSfr2PoMap 32 6 ["sfrdata", "0"] 3 = some ("sfrdata", 163) ∧
    apbSfr2PoMap 32 6 ["sfrdata", "5"] 0 = some ("sfrdata", 0) ∧
    apbSfr2PiMap 32 6 "sfrsr" 191 = some (["sfrsr", "0"], 31) ∧
    apbSfr2PiMap 32 6 "sfrsr" 0   = some (["sfrsr", "5"], 0) := by
  decide

theorem picoShell_layout_ok :
    PicoLocalState.qtype.size = 525 ∧ PicoLocalState.qtype.hasNoPadding = true ∧
    PicoShellIn.qtype.size = 581 ∧ PicoShellIn.qtype.hasNoPadding = true ∧
    PicoShellOut.qtype.size = 753 ∧ PicoShellOut.qtype.hasNoPadding = true := by
  decide

theorem picoRv32ShellFlopMap_samples_ok :
    picoRv32ShellFlopMap "cpu_state_reg[7]" = .ok (["exec", "cpu_state"], 5) ∧
    picoRv32ShellFlopMap "mem_addr_reg[31]" = .ok (["mem", "mem_addr_hi"], 29) ∧
    picoRv32ShellFlopMap "mem_la_firstword_reg_reg" =
      .ok (["mem", "mem_la_firstword_reg"], 0) ∧
    picoRv32ShellFlopMap "reg_pc_reg[31]" = .ok (["exec", "reg_pc_hi"], 30) :=
  ⟨rfl, rfl, rfl, rfl⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Bio.Netlist.BioAlignBatch2
