/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Bao1xNetlist.Sha256Attest
public import Bao1xNetlist.WrapperAudit
public import Bao1xNetlist.WholeAttest
public import LeanQbe.T.Examples.Quartz.Bao1x.Netlist.CellLibAudit
public import LeanQbe.T.Examples.Quartz.Bao1x.Netlist.QuartzWordCerts
public import LeanQbe.T.Examples.Quartz.Bao1x.Netlist.ZeroGapCore
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.SiliconDatasheetTheorems
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.Bao1xEndToEnd
public import LeanQbe.T.Examples.Cec.Netlist.RMapBijectivity
public import LeanQbe.T.Examples.Cec.Netlist.SiliconMiterBridge
public import LeanQbe.T.Examples.Cec.ElabAigNative.Cert
public import LeanQbe.T.Examples.Cec.VerilogSpanNative.Cert
public import LeanQbe.T.Examples.Cec.ShardCoverNative.Cert
public import LeanQbe.T.Examples.Cec.MulCutNative.Cert
public import LeanQbe.T.Examples.Quartz.Backend.WordAigNative.Cert
public import LeanQbe.T.Examples.Quartz.Backend.WordAigNative.ModSound
public import LeanQbe.T.Examples.Native.CecProc
import Tier1.Host.CecX64
import Tier1.Host.AriscaWasmX64
import Tier1.Host.X64
import LeanQbe.T.Amd64.Examples.NativeVerilogSpan
meta import Lean
meta import LeanQbeAttest
meta import Bao1xNetlist.JitCecCore
meta import Bao1xNetlist.AriscaMulBridge
meta import Bao1xNetlist.Sha256Attest
meta import Bao1xNetlist.WrapperAudit
meta import Bao1xNetlist.WholeAttest
meta import Bao1xNetlist.ZeroGapBridge
meta import LeanQbe.T.Examples.Quartz.Bao1x.Netlist.WholeChipAlign
meta import LeanQbe.T.Examples.Quartz.Bao1x.Netlist.StdCellsSeq
meta import LeanQbe.T.Examples.Quartz.Bao1x.Netlist.CellLibAudit
meta import LeanQbe.T.Examples.Quartz.Bao1x.Netlist.QuartzWordCerts
meta import LeanQbe.T.Examples.Quartz.Bao1x.Netlist.ZeroGapCore
meta import LeanQbe.T.Examples.Quartz.Bao1x.Verify.SiliconDatasheetTheorems
meta import LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.Bao1xEndToEnd
meta import Tier1.Host.CecX64
meta import Tier1.Host.AriscaWasmX64
meta import Tier1.Host.X64
meta import LeanQbe.T.Amd64.Examples.NativeVerilogSpan
meta import LeanQbe.T.Examples.Cec.ElabAigNative.Cert
meta import LeanQbe.T.Examples.Cec.ElabAigNative.Emit
meta import LeanQbe.T.Examples.Cec.VerilogSpanNative.Cert
meta import LeanQbe.T.Examples.Cec.VerilogSpanNative.SiliconEmit
meta import LeanQbe.T.Examples.Cec.ShardCoverNative.Cert
meta import LeanQbe.T.Examples.Cec.MulCutNative.Cert
meta import LeanQbe.T.Examples.Quartz.Backend.WordAigNative.Cert
meta import LeanQbe.T.Examples.Quartz.Backend.WordAigNative.ModSound
meta import LeanQbe.T.Examples.Quartz.Backend.WordAigNative.ModEmit
meta import LeanQbe.T.Examples.Native.CecProc
meta import LeanQbe.T.Examples.Cec.Netlist.Parser
meta import LeanQbe.T.Examples.Cec.Netlist.Lower
meta import LeanQbe.T.Examples.Cec.Netlist.SeqBridge
meta import LeanQbe.T.Examples.Cec.Netlist.RMapBuilder
meta import LeanQbe.T.Examples.Cec.Netlist.SiliconAlign
meta import LeanQbe.T.Examples.Cec.Netlist.RMapBijectivity
meta import LeanQbe.T.Examples.Cec.Netlist.NativeWitnessEmit

/-!
# Live-Silicon Zero-Gap Whole-Chip Baochip-1x (`11,548` FF + `2,319` PO) Ground Theorem Builder
(`LiveWholeChip`)

Opt-in live-silicon whole-chip theorem module (kept separate from `@[default_target]` in
`tier1/lakefile.toml` so CI builds arch-free / netlist-free targets without external silicon files).

When built with `BAOCHIP_NETLIST_DIR` pointing at taped-out `vex-redacted-clean.v` (fallback
`/tmp/bao1x_netlist`), executes ALL **`8` verified x86-64 JIT images** in-process with **zero
external CLI binaries** and **ZERO `FrontEndLowering` / `NativeLayer4Lowering` hypotheses**:
1. **`NativeHmacHkdf` (`sha256HashProc` × `1`):** fail-closed SHA-256 verification of
   `vex-redacted-clean.v` (`Cells/tsmc_seq_wrappers.v` is already attested by `Sha256Attest`).
2. **Kernel `BijectiveRMap 11548` (`RMapBijectivity.PackedPerm16k`):** proves
   `Live.bijective_rmap_11548 : BijectiveRMap 11548 Live.rmap` directly in Lean's kernel
   (`<= std3`, `0` `_native_obs`).
3. **`NativeWordAig` (`modWordToMiterCheckProc` × `1`):** verifies the `62`-module `98,160`-op
   `QuartzWordCerts.baochip1xModWordPkg` (`100` frames, `MWW1` `21.7 MB`) against the left half
   of `origCec2BA` (`135,203`-gate strashed folded Gold AIG, `13,867` outputs in exact
   `projSiliconOut` / `siliconOutSrcBit` PO order).
4. **`NativeElabAig` (`elabAigCheckProc` × `1` + `elabToMiterCheckProc` × `1`):** verifies the
   `11,548`-FF `ELAG` v1 lowering and `EMAP` right-half linkage into `origCec2BA`.
5. **`NativeVerilogSpan` (`verilogSpanCheckProc` × `1`):** certifies `VSP1` (`9.3 MB`) raw
   Verilog byte-span satisfaction directly over SHA-256-pinned `vex-redacted-clean.v`.
6. **`NativeShardCover` (`trimWitnessProc` × `48` + `maskCoverProc` × `1`):** certifies every
   COI-trimmed `CEC2` shard and 100% coverage of all `13,867` outputs.
7. **`NativeMulCut` (`aigCutSubstCheckProc` × `2` + `mulCutLinkCheckProc` × `1`):** certifies
   Gold/Impl `MulStage1` structural cut/substitution and `MCL1` linkage to `mul1Sub`, `mul1Shell`,
   and the `4` `16×16` `BVP1` lanes.
8. **`Tier1.Host.CecX64` (`cecProc` × `48` pos + `6` mut) +
   `Tier1.Host.AriscaWasmX64` (`shippedAriscaProc` × `4`):**
   discharges all `47` non-`MulStage1` shards, the `MulStage1` shell, all `4` `BVP1` multiplier
   lanes, and `6` negative-control mutants.
9. Invokes **`ZeroGapBridge.declareLiveWholeChipCertZeroGap`** to declare the **100% CLOSED,
   ZERO-HYPOTHESIS GROUND THEOREM** **`Live.baochip1x_silicon_verified`** (and alias
   `Live.silicon_correctness`), audited strictly **`<= std3` + `110` `_native_obs` ONLY**
   (`8` JIT images, `0` custom axioms, `0` `FrontEndLowering`).
-/

set_option autoImplicit false
set_option maxRecDepth 2048
set_option leanqbe.exec.policy "auto"
set_option leanqbe.exec.interpFuel 200000000

namespace LiveWholeChip

open Lean Lean.Meta Lean.Elab Lean.Elab.Command
open LeanQbe.T.Native
open LeanQbe.T.Examples.Crypto.HmacHkdf
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.ElabAigNative
open LeanQbe.T.Examples.Cec.VerilogSpanNative
open LeanQbe.T.Examples.Cec.ShardCoverNative
open LeanQbe.T.Examples.Cec.MulCutNative
open LeanQbe.T.Examples.Cec.Netlist.SiliconMiterBridge
open LeanQbe.T.Examples.Native.CecProc
open LeanQbe.T.Examples.Cec.Netlist
open LeanQbe.T.Examples.Cec.Netlist.SeqBridge
open LeanQbe.T.Examples.Cec.Netlist.RMapBuilder
open LeanQbe.T.Examples.Cec.Netlist.SiliconAlign
open LeanQbe.T.Examples.Cec.Netlist.RMapBijectivity
open LeanQbe.T.Examples.Cec.Netlist.NativeWitnessEmit
open LeanQbe.T.Examples.Native.AriscaWasm
open LeanQbe.T.Examples.Native.AriscaWasmShipped
open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Backend
open LeanQbe.T.Examples.Quartz.Backend.TraceEquiv
open LeanQbe.T.Examples.Quartz.Backend.WordAigNative
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Baochip1x
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.SiliconDatasheetTheorems
open QuartzWordCerts
open StdCellsSeq
open CellLibAudit
open JitCecCore
open AriscaBridge
open AriscaMulBridge
open Sha256Attest
open WholeAttest
open Layer4Core
open ZeroGapCore
open ZeroGapBridge
open WholeChipAlign

/-! ## 1. Fail-Closed Netlist Loader, `11,548`-FF Elaborator & Kernel `PackedPerm16k` Builder -/

meta section

private def cecWorkCapWholeChip : Nat := 0x8000000
private def maskCoverCapWholeChip : Nat := 16384

private def locateNetlistPath : IO String := do
  if let some dir ← IO.getEnv "BAOCHIP_NETLIST_DIR" then
    let p := s!"{dir}/vex-redacted-clean.v"
    if ← System.FilePath.pathExists p then return p
    throw <| IO.userError s!"BAOCHIP_NETLIST_DIR is set to `{dir}` but `{p}` does not exist"
  let fallback := "/tmp/bao1x_netlist/vex-redacted-clean.v"
  if ← System.FilePath.pathExists fallback then return fallback
  throw <| IO.userError "LiveWholeChip: vex-redacted-clean.v not found; set BAOCHIP_NETLIST_DIR"

private def tsmcCellMap : Std.HashMap String CellKind :=
  StdCellsSeq.tsmcEntries.foldl (fun m (nm, k) => m.insert nm k) {}

private def classifyDesignMods (mods : List NetlistModule) :
    Except String (Array Hier.NetModule) := do
  let cmap := tsmcCellMap
  let mut modNames : Std.HashSet String := {}
  for m in mods do modNames := modNames.insert m.name
  let mut out : Array Hier.NetModule := Array.mkEmpty mods.length
  for hm in mods do
    let mut leaves : Array CellInst := #[]; let mut subs : Array CellInst := #[]
    let mut classified : Array Hier.HierInst := #[]
    for inst in hm.insts do
      match cmap.get? inst.cellType with
      | some k => leaves := leaves.push inst; classified := classified.push (.leaf inst k)
      | none =>
        if modNames.contains inst.cellType then
          subs := subs.push inst; classified := classified.push (.submod inst)
        else .error s!"unknown cell/submodule `{inst.cellType}` in `{hm.name}`"
    out := out.push { raw := hm, leafInsts := leaves.toList, subInsts := subs.toList
                    , classifiedInsts := classified.toList }
  .ok out

private partial def collectExprNetBits (dt : NetDeclTable)
    (e : LeanQbe.T.Examples.Cec.Netlist.Expr) (acc : Std.HashSet NetBit) : Std.HashSet NetBit :=
  match e with
  | .const _ => acc
  | .bitSelect nm idx => acc.insert { name := nm, bit := idx }
  | .ident nm =>
    match dt.get? nm with
    | some d => d.indices.foldl (fun s b => s.insert { name := nm, bit := b }) acc
    | none => acc.insert { name := nm, bit := 0 }
  | .partSelect nm msb lsb =>
    let lo := min msb lsb; let hi := max msb lsb
    (List.range (hi - lo + 1)).foldl (fun s k => s.insert { name := nm, bit := lo + k }) acc
  | .concat es => es.foldl (fun s sub => collectExprNetBits dt sub s) acc

private def tieUndrivenModOutputs (mods : List NetlistModule) : List NetlistModule := Id.run do
  let mut outPinsByCell : Std.HashMap String (List String) := {}
  for (nm, k) in StdCellsSeq.tsmcEntries do
    let pins := match k with
      | .comb c => c.outputs.map Prod.fst
      | .dff d => d.lanes.foldl (fun ps ln =>
          match ln.qnPin with | some qn => ln.qPin :: qn :: ps | none => ln.qPin :: ps) []
      | .icg g => [g.gclkPin]
      | .latch l => match l.qnPin with | some qn => [l.qPin, qn] | none => [l.qPin]
      | .blackbox bb => bb.ports.filter (fun p => p.dir == .output) |>.map (·.name)
    outPinsByCell := outPinsByCell.insert nm pins
  let mut outPortsByMod : Std.HashMap String (Std.HashSet String) := {}
  for m in mods do
    let dt := buildDeclTable m; let mut s : Std.HashSet String := {}
    for p in m.ports do if (dt.get? p).bind (·.dir) == some .output then s := s.insert p
    outPortsByMod := outPortsByMod.insert m.name s
  let mut res : Array NetlistModule := Array.mkEmpty mods.length
  for m in mods do
    if m.isBlackbox then res := res.push m; continue
    let dt := buildDeclTable m; let mut driven : Std.HashSet NetBit := {}
    for a in m.assigns do driven := collectExprNetBits dt a.lhs driven
    for inst in m.insts do
      match outPinsByCell.get? inst.cellType with
      | some pins =>
        for cn in inst.conns do
          if pins.contains cn.port then
            if let some e := cn.expr then driven := collectExprNetBits dt e driven
      | none =>
        let subOuts := outPortsByMod.getD inst.cellType {}
        for cn in inst.conns do
          if subOuts.contains cn.port then
            if let some e := cn.expr then driven := collectExprNetBits dt e driven
    let mut extraAssigns : Array AssignStmt := #[]
    for p in m.ports do
      if let some d := dt.get? p then
        if d.dir == some .output then
          for b in d.indices do
            if !driven.contains { name := d.name, bit := b } then
              let lhs : LeanQbe.T.Examples.Cec.Netlist.Expr :=
                if d.range.isSome then .bitSelect d.name b else .ident d.name
              extraAssigns := extraAssigns.push { lhs := lhs, rhs := .const [false] }
    res := res.push { m with assigns := m.assigns ++ extraAssigns.toList }
  return res.toList

private def injectIcgProbes (cutMod : NetlistModule) (icgs : List IcgConn) :
    NetlistModule × Nat := Id.run do
  let sigToExpr : Signal → LeanQbe.T.Examples.Cec.Netlist.Expr
    | .const b => .const [b]
    | .net nb => .bitSelect nb.name nb.bit
  let mut probePorts : Array String := Array.mkEmpty (4 * icgs.length)
  let mut probeDecls : Array NetDecl := Array.mkEmpty (4 * icgs.length)
  let mut probeAssigns : Array AssignStmt := Array.mkEmpty (4 * icgs.length)
  let mut idx := 0
  for icg in icgs do
    for (tag, s) in [("cp", icg.CP), ("e", icg.E), ("te", icg.TE), ("q", icg.Q)] do
      let pname := s!"__chip_icg_probe_{idx}_{tag}"
      probePorts := probePorts.push pname
      probeDecls := probeDecls.push { name := pname, dir := some .output, range := none }
      probeAssigns := probeAssigns.push { lhs := .ident pname, rhs := sigToExpr s }
    idx := idx + 1
  let probeMod : NetlistModule :=
    { cutMod with ports := cutMod.ports ++ probePorts.toList
                , decls := cutMod.decls ++ probeDecls.toList
                , assigns := cutMod.assigns ++ probeAssigns.toList }
  return (probeMod, probePorts.size)

private def rebuildIcgDrivers (nlProbe : ElabNetlist) (icgs : List IcgConn)
    (nProbePorts : Nat) : IO ElabNetlist := do
  let numRealPo := nlProbe.poSigs.size - nProbePorts
  let realPoSigs := nlProbe.poSigs.extract 0 numRealPo
  let probeSigs := nlProbe.poSigs.extract numRealPo nlProbe.poSigs.size
  let mut probeOutIds : Std.HashSet NetId := {}
  for s in probeSigs do for d in s.deps do probeOutIds := probeOutIds.insert d
  let drvByOut : Std.HashMap NetId CombNetDriver :=
    nlProbe.drivers.foldl (fun m d => m.insert d.outId d) {}
  let resolveProbe (pIdx : Nat) : Except String NetSig := do
    match probeSigs[pIdx]? with
    | some (.const b) => .ok (.const b)
    | some (.net id) =>
      match drvByOut.get? id with
      | some d => match d.expr with
        | .const b => .ok (.const b)
        | .net x => .ok (.net x)
        | e => .error s!"probe {repr e}"
      | none => .error s!"missing probe drv {id}"
    | none => .error s!"missing probe sig {pIdx}"
  let mut icgQIds : Std.HashSet NetId := {}
  for k in [:icgs.length] do
    if let .net qId ← IO.ofExcept (resolveProbe (4 * k + 3)) then
      icgQIds := icgQIds.insert qId
  let keptDrvs := nlProbe.drivers.filter fun d =>
    !probeOutIds.contains d.outId && !icgQIds.contains d.outId
  let mut existingOutIds : Std.HashSet NetId := keptDrvs.foldl (fun s d => s.insert d.outId) {}
  let mut extraDrvs : Array CombNetDriver := Array.mkEmpty (2 * icgs.length)
  let mut nextNetId := nlProbe.numNets
  for k in [:icgs.length] do
    let cpNs ← IO.ofExcept (resolveProbe (4 * k + 0))
    let eNs  ← IO.ofExcept (resolveProbe (4 * k + 1))
    let teNs ← IO.ofExcept (resolveProbe (4 * k + 2))
    let qNs  ← IO.ofExcept (resolveProbe (4 * k + 3))
    match qNs with
    | .net qId =>
      if !existingOutIds.contains qId then
        existingOutIds := existingOutIds.insert qId
        let orId := nextNetId; nextNetId := nextNetId + 1
        let orExpr := CombNetExpr.or (SiliconAlign.netSigToCombExpr eNs)
          (SiliconAlign.netSigToCombExpr teNs)
        let qExpr  := CombNetExpr.and (SiliconAlign.netSigToCombExpr cpNs) (.net orId)
        extraDrvs := extraDrvs.push { outId := orId, expr := orExpr }
        extraDrvs := extraDrvs.push { outId := qId, expr := qExpr }
    | _ => pure ()
  let sortedDrvs ← IO.ofExcept (SiliconAlign.topoSortDrivers (keptDrvs ++ extraDrvs.toList))
  return { nlProbe with numNets := nextNetId, poSigs := realPoSigs, drivers := sortedDrvs }

private def buildDomainAudit (cutMod : NetlistModule) (nlBase : ElabNetlist)
    (domains : Array ClockDomain) : Array PortBitKey × Array PortBitKey ×
      Array ClockDomainAuditEntry := Id.run do
  let (piKeys, poKeys) := collectPortBitKeysMsb cutMod
  let mut piNameById : Std.HashMap NetId String := {}
  for i in [0:min piKeys.size nlBase.piIds.size] do
    piNameById := piNameById.insert nlBase.piIds[i]! (piKeys[i]!).1
  let mut domAudit : Array ClockDomainAuditEntry := #[]
  for i in [0:domains.size] do
    let d := domains[i]!
    let clkNm := match d.rootClock with
      | .net nid => piNameById.getD nid s!"net#{nid}" | .const b => s!"<const:{b}>"
    let polStr := match d.clkPol with | .posedge => "posedge" | .negedge => "negedge"
    domAudit := domAudit.push
      { domainIdx := i, clockRoot := clkNm, polarity := polStr, elabCount := 0 }
  return (piKeys, poKeys, domAudit)

/-- Elaborate the full `11,548`-FF, `5`-clock-domain `cram_axi` top netlist directly from
already SHA-256-verified `(nlBytes, cwBytes)`. -/
private def elabFullCramAxiFromBytes (nlBytes cwBytes : ByteArray) : IO FullChipIcgElab := do
  let rawDesign ← IO.ofExcept (parseDesign (String.fromUTF8! nlBytes))
  let cwParsed  ← IO.ofExcept (parseDesign (String.fromUTF8! cwBytes))
  let rawMods := tieUndrivenModOutputs (rawDesign.modules ++ cwParsed.modules)
  let canonDesign ← IO.ofExcept (classifyDesignMods rawMods)
  let harness ← IO.ofExcept (WholeChipAlign.buildCramAxiTopHarness rawDesign "H_cram_axi_11548")
  let designH ← IO.ofExcept (appendHarnessToDesign canonDesign tsmcLib harness.harnessVerilog)
  let (flatMod0, flatLib) ← IO.ofExcept (Hier.flattenDesign designH harness.harnessName tsmcLib {})
  let (cutMod, cutPorts) ← IO.ofExcept (cutBlackboxes flatMod0 flatLib)
  let icgs ← IO.ofExcept (extractIcgConns cutMod)
  let (probeMod, nProbePorts) := injectIcgProbes cutMod icgs
  let (nlProbe, report) ← IO.ofExcept (elaborateModuleMultiClock probeMod flatLib false)
  if nlProbe.flops.size != 11548 then
    throw <| IO.userError s!"expected 11548 elaborated flops, got {nlProbe.flops.size}"
  if !nlProbe.blackboxes.isEmpty then
    throw <| IO.userError s!"expected 0 uncut blackboxes, got {nlProbe.blackboxes.length}"
  let nlBase ← rebuildIcgDrivers nlProbe icgs nProbePorts
  unless SiliconAlign.fastCheckElabWf nlBase do
    throw <| IO.userError "fastCheckElabWf failed on nlBase"
  let domains := nlBase.clockDomains
  if domains.size != 5 then
    throw <| IO.userError s!"expected 5 clock domains, got {domains.size}"
  let nlTicks := ticksToEnables nlBase domains
  unless SiliconAlign.fastCheckElabWf nlTicks do
    throw <| IO.userError "fastCheckElabWf failed on nlTicks"
  let (piKeys, poKeys, domAudit) := buildDomainAudit cutMod nlBase domains
  return { nlTicks := nlTicks, report := report, domains := domains, cutSramPorts := cutPorts
         , piBitKeysMsb := piKeys, poBitKeysMsb := poKeys, domainAudit := domAudit }

private def mkPackedPermExpr (p : PackedPerm16k) : Lean.Expr :=
  mkAppN (mkConst ``PackedPerm16k.mk)
    #[mkNatLit p.c0, mkNatLit p.c1, mkNatLit p.c2, mkNatLit p.c3,
      mkNatLit p.c4, mkNatLit p.c5, mkNatLit p.c6, mkNatLit p.c7]

/-- Declare kernel-checked `BijectiveRMap 11548` directly from a live `fullRMap` using
`PackedPerm16k.bijectiveRMap_of_checkedPerm` (`<= std3`, `0` `_native_obs`). Returns
`(rmapC, bijC, fwdC, invC, chkC)`. -/
private def declareKernelBijectiveRMap (ns : Name) (fullRMap : RMap) :
    MetaM (Lean.Expr × Lean.Expr × Lean.Expr × Lean.Expr × Lean.Expr) := do
  let (fwd, inv) ← IO.ofExcept <| PackedPerm16k.rmapToCheckedPerm fullRMap 11548
  let fwdNm := ns ++ `rmapFwd; let invNm := ns ++ `rmapInv
  let chkNm := ns ++ `rmap_checked; let rmapNm := ns ++ `rmap
  let bijNm := ns ++ `bijective_rmap_11548
  let permTy := mkConst ``PackedPerm16k
  addDecl <| .defnDecl
    { name := fwdNm, levelParams := [], type := permTy, value := mkPackedPermExpr fwd
    , hints := .regular 0, safety := .safe }
  addDecl <| .defnDecl
    { name := invNm, levelParams := [], type := permTy, value := mkPackedPermExpr inv
    , hints := .regular 0, safety := .safe }
  let nE := mkNatLit 11548
  let chkApp := mkApp3 (mkConst ``PackedPerm16k.checkPermBijective)
    nE (mkConst fwdNm) (mkConst invNm)
  addDecl <| .thmDecl
    { name := chkNm, levelParams := [], type := ← mkEq chkApp (mkConst ``Bool.true)
    , value := ← mkEqRefl (mkConst ``Bool.true) }
  let rmapVal := mkAppN (mkConst ``PackedPerm16k.permFn)
    #[nE, mkConst fwdNm, mkConst invNm, mkConst chkNm]
  let stateSzE := mkApp (mkConst ``QType.size) (mkConst ``Baochip1xState)
  let finN := mkApp (mkConst ``Fin) stateSzE
  addDecl <| .defnDecl
    { name := rmapNm, levelParams := [], type := ← mkArrow finN finN, value := rmapVal
    , hints := .abbrev, safety := .safe }
  let bijVal := mkAppN (mkConst ``PackedPerm16k.bijectiveRMap_of_checkedPerm)
    #[nE, mkConst fwdNm, mkConst invNm, mkConst chkNm]
  let bijTy := mkApp2 (mkConst ``BijectiveRMap) stateSzE (mkConst rmapNm)
  addDecl <| .defnDecl
    { name := bijNm, levelParams := [], type := bijTy, value := bijVal
    , hints := .regular 0, safety := .safe }
  return (mkConst rmapNm, mkConst bijNm, mkConst fwdNm, mkConst invNm, mkConst chkNm)

private def declareLiveSha256Thm (bytesNm thmNm : Name) (bytes : ByteArray)
    (expectedConstNm : Name) (expectedHex : String) : MetaM Unit := do
  let (msgSb, prf) ← attestSha256File thmNm bytes expectedHex
  addDecl <| .defnDecl
    { name := bytesNm, levelParams := [], type := mkConst ``SizedBytes, value := msgSb
    , hints := .regular 0, safety := .safe }
  let thmTy ← mkEq
    (mkApp (mkConst ``sha256Digest) (mkApp (mkConst ``SizedBytes.toList) (mkConst bytesNm)))
    (mkApp (mkConst ``hexToBytes32) (mkConst expectedConstNm))
  addDecl <| .thmDecl { name := thmNm, levelParams := [], type := thmTy, value := prf }

private def declareLiveElabAigThm (bytesNm thmNm : Name) (wireBA : ByteArray) :
    MetaM Lean.Expr := do
  let (res, hPost) ← LeanQbe.Attest.runExec (mkConst ``elabAigCheckProc) #[wireBA] {}
  unless res.rc == 1 do
    throwError "LiveWholeChip: elabAigCheckProc returned rc={res.rc} (expected 1)"
  let (sbs, outsE) ← destructNativePost hPost 1
  let wireSb := sbs[0]!
  addDecl <| .defnDecl
    { name := bytesNm, levelParams := [], type := mkConst ``SizedBytes, value := wireSb
    , hints := .regular 0, safety := .safe }
  let thmTy ← mkEq
    (mkApp (mkConst ``checkElabAigWire) (mkApp (mkConst ``SizedBytes.toList) (mkConst bytesNm)))
    (mkConst ``Bool.true)
  let prf := mkApp3 (mkConst ``checkElabAigWire_of_runExecPost) wireSb outsE hPost
  addDecl <| .thmDecl { name := thmNm, levelParams := [], type := thmTy, value := prf }
  return hPost

private def packInvBitMask (rm : RMap) : Nat := Id.run do
  let mut mask : Nat := 0
  for u in [0:rm.entries.size] do
    match rm.entries.getD u .free with
    | .goldBit _ true => mask := mask ||| (1 <<< u)
    | _ => pure ()
  return mask

/-- Project `(gGold, gImpl)` onto the exact `projSiliconOut` PO ordering `keepPos`
(`(Array.range 2319).map siliconOutSrcBit`) and remap every PO shard's indices accordingly. -/
private def projectConnectedPoShardsByOrder (gGold gImpl : AigerSeq) (poNames : Array String)
    (keepPos : Array Nat) (poShards : Array CecShard) :
    Except String (AigerSeq × AigerSeq × Array CecShard) := do
  if gGold.O != poNames.size || gImpl.O != poNames.size then
    .error s!"projectConnectedPoShardsByOrder: O mismatch ({gGold.O}, {gImpl.O}) vs {poNames.size}"
  let mut oldToNew : Array (Option Nat) := Array.replicate poNames.size none
  for slot in [0:keepPos.size] do
    let j := keepPos[slot]!
    if j ≥ poNames.size || poNames[j]! == "__unconnected__" then
      .error s!"projectConnectedPoShardsByOrder: slot {slot} targets unconnected PO {j}"
    if (oldToNew[j]!).isSome then
      .error s!"projectConnectedPoShardsByOrder: duplicate PO {j}"
    oldToNew := oldToNew.set! j (some slot)
  let mut remapped : Array CecShard := Array.mkEmpty poShards.size
  for sh in poShards do
    let mut newIdxs : Array Nat := Array.mkEmpty sh.poIdxs.size
    for j in sh.poIdxs do
      match oldToNew.getD j none with
      | some slot => newIdxs := newIdxs.push slot
      | none => .error s!"projectConnectedPoShardsByOrder: shard `{sh.name}` has unmapped PO {j}"
    remapped := remapped.push { sh with poIdxs := newIdxs }
  let projOuts (g : AigerSeq) : AigerSeq :=
    { g with O := keepPos.size, outs := keepPos.map fun j => g.outs.getD j 0 }
  .ok (projOuts gGold, projOuts gImpl, remapped)

/-! ## 2. Bit-Parallel Mutant `CEX_PI` Finder & `CEC2` Mutant Builder -/

/-- Fast 64-way bit-parallel simulator over a trimmed mutant `CecProb` finding a concrete
`CEX_PI` hint (`CEH2`) so `cecProc` certifies `rc = 10#64` (`MiterNonEquiv`). -/
private def findMutantCexHints (p : CecProb) : Option ByteArray := Id.run do
  let nPi := p.orig.A
  let nG := p.orig.nodes.size
  let total := nPi + 1 + nG
  let mut vals : Array UInt64 := Array.replicate total 0
  let mut rng : UInt64 := 0x9E3779B97F4A7C15
  let nextRand (s : UInt64) : UInt64 := s * 6364136223846793005 + 1442695040888963407
  for round in [0:64] do
    vals := vals.set! 0 0
    for k in [0:nPi] do
      rng := nextRand rng
      let w : UInt64 :=
        if round == 0 then rng ||| nextRand rng
        else if round == 1 then rng &&& nextRand rng
        else rng
      vals := vals.set! (k + 1) w
    for i in [0:nG] do
      let (la, lb) := p.orig.nodes[i]!
      let va := vals[(la >>> 1).toNat]!
      let vb := vals[(lb >>> 1).toNat]!
      let ea := if (la &&& 1) == 1 then ~~~va else va
      let eb := if (lb &&& 1) == 1 then ~~~vb else vb
      vals := vals.set! (nPi + 1 + i) (ea &&& eb)
    let mut diff : UInt64 := 0
    for (l1, l2) in p.outs do
      let v1 := vals[(l1 >>> 1).toNat]!
      let v2 := vals[(l2 >>> 1).toNat]!
      let e1 := if (l1 &&& 1) == 1 then ~~~v1 else v1
      let e2 := if (l2 &&& 1) == 1 then ~~~v2 else v2
      diff := diff ||| (e1 ^^^ e2)
    if diff != 0 then
      let mut lane : Nat := 0
      for b in [0:64] do
        if ((diff >>> b.toUInt64) &&& 1) == 1 then
          lane := b; break
      let nWords := (nPi + 31) / 32
      let mut piWords : Array UInt32 := Array.replicate nWords 0
      for k in [0:nPi] do
        let w := vals[k + 1]!
        if ((w >>> lane.toUInt64) &&& 1) == 1 then
          let wi := k / 32
          let bit := (1 : UInt32) <<< (k % 32).toUInt32
          piWords := piWords.set! wi (piWords[wi]! ||| bit)
      return some (ByteArray.mk (encodeCecHints [.cexPi piWords]).toArray)
  return none

private def lowerChipAig (lbl : String)
    (m : QSeqModule Baochip1xSiliconWrapIn Baochip1xState Baochip1xOut) : IO AigerSeq := do
  let some g := fastCompileQSeqToAigSeq m
    | throw <| IO.userError s!"fastCompileQSeqToAigSeq {lbl} failed"
  if g.L != 11548 then throw <| IO.userError s!"{lbl} L={g.L} != 11548"
  pure g

private def buildSixMutantCec2s (gImpl : AigerSeq) (fullRMap : RMap)
    (goldPiAlias : Std.HashMap Nat Nat) (poNamesForShards : Array String) :
    IO (Array (Lean.Name × ByteArray × ByteArray × UInt64)) := do
  let implIdxsFor (path : List String) : IO (Array Nat) := do
    let gIdxs ← IO.ofExcept <| selectPathRangeIndices Baochip1xState path
    IO.ofExcept <| goldLatchesToImplLatches fullRMap 11548 gIdxs
  let tM1 ← IO.asTask (lowerChipAig "mut1" qChipMutVexToXbar) Task.Priority.dedicated
  let tM2 ← IO.asTask (lowerChipAig "mut2" qChipMutSocToVexIrq) Task.Priority.dedicated
  let tM3 ← IO.asTask (lowerChipAig "mut3" qChipMutVexToCacheSram) Task.Priority.dedicated
  let tM4 ← IO.asTask (lowerChipAig "mut4" qChipMutWfiToSleepReq) Task.Priority.dedicated
  let tM5 ← IO.asTask (lowerChipAig "mut5" qChipMutDbgRstSync) Task.Priority.dedicated
  let tM6 ← IO.asTask (lowerChipAig "mut6" qChipMutPoIbus) Task.Priority.dedicated
  let xbarIdxs    ← implIdxsFor ["soc", "crossbar"]
  let csrIdxs     ← implIdxsFor ["vexCore", "cpuAclk", "csrTrap"]
  let icSramIdxs  ← implIdxsFor ["cacheSrams", "icacheBanks"]
  let dbgSyncIdxs ← implIdxsFor ["soc", "csrSubsys", "debugResetSync"]
  let poSleepIdxs :=
    (Array.range poNamesForShards.size).filter fun j => poNamesForShards[j]! == "sleep_req"
  let poIbusIdxs :=
    (Array.range poNamesForShards.size).filter fun j => poNamesForShards[j]!.startsWith "ibus_axi_"
  let mkMut (nm : Lean.Name) (tM : Task (Except IO.Error AigerSeq)) (lIdxs pIdxs : Array Nat) := do
    let gM := applyGoldPiAliases (← IO.ofExcept tM.get) goldPiAlias
    let (mProb, mOutsArr, mLatchOut) ←
      IO.ofExcept <| NativeWitnessEmit.fastBuildStepMiterProb gM gImpl fullRMap
    let mut outIdxs := pIdxs
    for u in lIdxs do
      if let some oi := mLatchOut.getD u none then outIdxs := outIdxs.push oi
    let tw ← IO.ofExcept <| trimCecProbShard nm.toString mProb mOutsArr outIdxs
    match findMutantCexHints tw.subProb with
    | some hintsBA => pure (nm, tw.subCec2BA, hintsBA, 10)
    | none => pure (nm, tw.subCec2BA, ByteArray.empty, 0)
  pure #[
    ← mkMut `mut1_vex_to_xbar_sat_post    tM1 xbarIdxs    #[],
    ← mkMut `mut2_soc_to_vex_irq_sat_post tM2 csrIdxs     #[],
    ← mkMut `mut3_vex_to_sram_sat_post    tM3 icSramIdxs  #[],
    ← mkMut `mut4_wfi_to_sleep_sat_post   tM4 #[]         poSleepIdxs,
    ← mkMut `mut5_dbg_rst_sync_sat_post   tM5 dbgSyncIdxs #[],
    ← mkMut `mut6_po_ibus_sat_post        tM6 #[]         poIbusIdxs ]

/-! ## 3. Phased Zero-Gap Whole-Chip Attestation Helpers -/

private def liveNs : Name := `LiveWholeChip.Live

private structure Phase1State where
  t0      : Nat
  tSha    : Nat
  nlBytes : ByteArray
  cwBytes : ByteArray

private structure Phase2State where
  t0               : Nat
  tSha             : Nat
  e                : FullChipIcgElab
  fullRMap         : RMap
  implPiToGoldPi   : Std.HashMap Nat Nat
  goldPiAlias      : Std.HashMap Nat Nat
  goldPoToImplPo   : Array (Option Nat)
  poNamesForShards : Array String
  connPoCount      : Nat
  rmapC            : Lean.Expr
  bijC             : Lean.Expr
  rmapFwdC         : Lean.Expr
  rmapInvC         : Lean.Expr
  rmapChkC         : Lean.Expr
  elabWireBA       : ByteArray
  elagWire         : ElabAigWire
  gImplRaw         : AigerSeq
  hElabPost        : Lean.Expr
  hVspPost         : Lean.Expr
  tElabAig         : Nat

private structure Phase3State where
  tSha         : Nat
  tElabAig     : Nat
  connPoCount  : Nat
  rmapC        : Lean.Expr
  bijC         : Lean.Expr
  rmapFwdC     : Lean.Expr
  rmapInvC     : Lean.Expr
  rmapChkC     : Lean.Expr
  invBitMask   : Nat
  elabWireBA   : ByteArray
  hElabPost    : Lean.Expr
  hVspPost     : Lean.Expr
  gGoldA       : Nat
  pkgBA        : ByteArray
  mwwBA        : ByteArray
  emapBA       : ByteArray
  bundle       : FullMiterTrimBundle
  hSh48        : bundle.shards.size = 48
  shellTw      : TrimShardWitness
  goldCutBA    : ByteArray
  implCutBA    : ByteArray
  cutsAndSubBA : ByteArray
  bvpLanesBA   : ByteArray
  linkWitBA    : ByteArray
  ariscaBatch  : Array ByteArray
  mutData      : Array (Lean.Name × ByteArray × ByteArray × UInt64)
  tGoldMs      : Nat
  tPrep        : Nat

private structure Phase4State where
  tSha              : Nat
  tElabAig          : Nat
  tGoldMs           : Nat
  tPrep             : Nat
  connPoCount       : Nat
  gGoldA            : Nat
  rmapC             : Lean.Expr
  bijC              : Lean.Expr
  rmapFwdC          : Lean.Expr
  rmapInvC          : Lean.Expr
  rmapChkC          : Lean.Expr
  invBitMask        : Nat
  hElabPost         : Lean.Expr
  hVspPost          : Lean.Expr
  origCec2BA        : ByteArray
  nOrigOuts         : Nat
  totalCoverEntries : Nat
  mwwBA             : ByteArray
  emapBA            : ByteArray
  hModWordPost      : Lean.Expr
  hEmapPost         : Lean.Expr
  nonMul1Splits     : Array LiveShardSplitData
  mul1Split         : LiveShardSplitData
  nonMul1CecPrfs    : Array Lean.Expr
  hCoverPost        : Lean.Expr
  hGoldCutPost      : Lean.Expr
  hImplCutPost      : Lean.Expr
  hMulLinkPost      : Lean.Expr
  hMul1ShellCecPost : Lean.Expr
  mutPosts          : Array (Lean.Name × Lean.Expr)
  arSbs             : Array Lean.Expr
  arPrfs            : Array Lean.Expr
  tBound            : Nat
  tCover            : Nat
  tCut              : Nat
  tCec              : Nat
  tAr               : Nat

private initialize p1StateRef : IO.Ref (Option Phase1State) ← IO.mkRef none
private initialize p2StateRef : IO.Ref (Option Phase2State) ← IO.mkRef none
private initialize p3StateRef : IO.Ref (Option Phase3State) ← IO.mkRef none
private initialize p4StateRef : IO.Ref (Option Phase4State) ← IO.mkRef none

private def takeState {α : Type} (lbl : String) (ref : IO.Ref (Option α)) : IO α := do
  let some st ← ref.swap none
    | throw <| IO.userError s!"LiveWholeChip: missing state for {lbl}"
  return st

private def buildAlignedPoMap (goldPoToImplPo : Array (Option Nat)) (poIdxs : Array Nat) :
    MetaM (Array Nat) := do
  let mut poMap : Array Nat := Array.mkEmpty 2319
  for j in [0:2319] do
    let srcJ := poIdxs[j]!
    let some implPo := goldPoToImplPo.getD srcJ none
      | throwError "LiveWholeChip: projSiliconOut bit {j} (src {srcJ}) missing impl PO index"
    poMap := poMap.push implPo
  return poMap

private def prepareMul1CutWitnesses (e : FullChipIcgElab) (gGold gImpl : AigerSeq)
    (implPiToGoldPi : Std.HashMap Nat Nat) (goldPoToImplPo : Array (Option Nat))
    (fullRMap : RMap) (mul1Shard : TrimShardWitness) :
    MetaM (TrimShardWitness × ByteArray × ByteArray × ByteArray × ByteArray × ByteArray ×
      Array ByteArray) := do
  let mul1Path := ["vexCore", "cpuAclk", "mulDiv", "mulStage1"]
  let mul1GoldIdxs ← IO.ofExcept <| selectPathRangeIndices Baochip1xState mul1Path
  let mul1ImplIdxs ← IO.ofExcept <| goldLatchesToImplLatches fullRMap 11548 mul1GoldIdxs
  let (gGoldShell, gGoldLanes) ← IO.ofExcept <| buildGoldMul1ShellAndLanes gGold mul1GoldIdxs
  let (gImplShell, gImplLanes) ← IO.ofExcept <| buildImplMul1ShellAndLanes e gGold.I gGold.O
    implPiToGoldPi goldPoToImplPo mul1ImplIdxs fullRMap
  let (pG, goldCutBA, pI, implCutBA) ← IO.ofExcept <|
    NativeWitnessEmit.buildMulCutWitnessOnSubProb gGold gImpl gGoldShell gGoldLanes
      gImplShell gImplLanes fullRMap mul1ImplIdxs mul1Shard.subProb
  let (shellOrigProb, shellOutsArr, shellLatchOutIdx) ←
    IO.ofExcept <| NativeWitnessEmit.fastBuildStepMiterProb gGoldShell gImplShell fullRMap
  let shellOutIdxs := mul1ImplIdxs.filterMap fun u => shellLatchOutIdx.getD u none
  let shellTw ← IO.ofExcept <| trimCecProbShard "mul1_shell" shellOrigProb shellOutsArr shellOutIdxs
  let laneRanges : Array (String × Nat × Nat) :=
    #[("ll_32", 100, 32), ("lh_34", 66, 34), ("hl_34", 32, 34), ("hh_32", 0, 32)]
  let laneSlices : Array (Nat × Nat) := laneRanges.map fun (_, lo, len) => (lo, len)
  let mut ariscaBatch : Array ByteArray := Array.mkEmpty 4
  for (lbl, lo, len) in laneRanges do
    let lanePoIdxs := (Array.range len).map (· + lo)
    let lSp ← IO.ofExcept <| slicePairCoiComb gGoldLanes gImplLanes fullRMap #[] lanePoIdxs
    let some ws := encodeAigPairToBvp1 lSp.gGold lSp.gImpl
      | throwError "LiveWholeChip: encodeAigPairToBvp1 failed on lane `{lbl}`"
    ariscaBatch := ariscaBatch.push (wordsToByteArrayLE ws)
  let (cutsAndSubBA, bvpLanesBA, linkWitBA) ← IO.ofExcept <|
    NativeWitnessEmit.buildMulCutLinkWitness gGold gImpl gGoldLanes gImplLanes fullRMap
      mul1Shard shellTw pG pI goldCutBA implCutBA laneSlices ariscaBatch
  return (shellTw, goldCutBA, implCutBA, cutsAndSubBA, bvpLanesBA, linkWitBA, ariscaBatch)

/-- Phase 1: Verified native x86-64 SHA-256 attestation (`NativeHmacHkdf`). -/
private def phase1AttestNetlistSha256 : MetaM Unit := do
  let t0 ← IO.monoMsNow
  let nlBytes ← IO.FS.readBinFile (← locateNetlistPath)
  let cwBytes ← IO.FS.readBinFile (← Sha256Attest.locateNetlistAsset "Cells/tsmc_seq_wrappers.v")
  declareLiveSha256Thm (liveNs ++ `vexRedactedClean_bytes)
    (liveNs ++ `vexRedactedClean_sha256_verified)
    nlBytes ``sha256_vexRedactedClean sha256_vexRedactedClean
  let tSha := (← IO.monoMsNow) - t0
  p1StateRef.set (some { t0, tSha, nlBytes, cwBytes })

/-- Phase 2: Elaborate `11,548`-FF netlist + kernel `BijectiveRMap 11548` + `ELAG` + `VSP1`. -/
private def phase2ElabAndAttestFrontend : MetaM Unit := do
  let st1 ← takeState "phase2" p1StateRef
  let e ← elabFullCramAxiFromBytes st1.nlBytes st1.cwBytes
  let (_, rmBase) ← IO.ofExcept <| buildFull11548RMap e
  let (implPiToGoldPi, goldPiAlias, piConsts) ← IO.ofExcept <| buildFullPiAlignment e
  let (goldPoToImplPo, poNamesForShards, connPoCount) ← IO.ofExcept <| buildFullPoAlignment e
  if connPoCount != 2319 then
    throwError "LiveWholeChip: expected 2319 connected POs, got {connPoCount}"
  let fullRMap : RMap := { rmBase with piConsts := piConsts }
  unless checkBijectivePermRMap fullRMap 11548 do
    throwError "LiveWholeChip: checkBijectivePermRMap(11548) FAILED!"
  let (rmapC, bijC, rmapFwdC, rmapInvC, rmapChkC) ← declareKernelBijectiveRMap liveNs fullRMap
  let tElab0 ← IO.monoMsNow
  let (gImplRaw, elagWire) ← IO.ofExcept <| emitElabAigWitness e.nlTicks
  let elabWireBA := fastEncodeElabAigWireBA elagWire
  let hElabPost ← declareLiveElabAigThm
    (liveNs ++ `elabAigWire_bytes) (liveNs ++ `elab_aig_11548_verified) elabWireBA
  let vspBA ← IO.ofExcept <|
    emitElabVerilogSpanWitnessBA st1.nlBytes e.nlTicks elagWire elabWireBA
  let (vspRes, hVspPost) ← LeanQbe.Attest.runExec
    (mkConst ``verilogSpanCheckProc) #[st1.nlBytes, elabWireBA, vspBA] {}
  unless vspRes.rc == 1 do
    throwError "LiveWholeChip: verilogSpanCheckProc returned rc={vspRes.rc} (expected 1)"
  let tElabAig := (← IO.monoMsNow) - tElab0
  p2StateRef.set (some {
    t0 := st1.t0, tSha := st1.tSha,
    e, fullRMap, implPiToGoldPi, goldPiAlias, goldPoToImplPo, poNamesForShards, connPoCount,
    rmapC, bijC, rmapFwdC, rmapInvC, rmapChkC, elabWireBA, elagWire, gImplRaw, hElabPost,
    hVspPost, tElabAig
  })

/-- Phase 3: Compile folded Gold AIG + `MWW1` + `origCec2BA` + `EMAP` + `48` shards +
`MulCut` v2 + `6` mutants. -/
private def phase3PrepareWitnesses : MetaM Unit := do
  let st2 ← takeState "phase3.p2" p2StateRef
  let poIdxs : Array Nat := (Array.range 2319).map siliconOutSrcBit
  let poMap ← buildAlignedPoMap st2.goldPoToImplPo poIdxs
  let pkgBA := encodeModWordPkgBA baochip1xModWordPkg
  let tGold0 ← IO.monoMsNow
  let (gGold, mwwBA) ← IO.ofExcept <| buildBaochipModWordToMiterWitnessBA baochip1xModWordPkg
    Baochip1xSiliconWrapIn.size Baochip1xState.size Baochip1xOut.size st2.goldPiAlias
    st2.fullRMap poIdxs
  let tGoldMs := (← IO.monoMsNow) - tGold0
  let gImpl ← IO.ofExcept <| remapImplAigerToGoldIo st2.gImplRaw gGold.I gGold.O
    st2.implPiToGoldPi st2.goldPoToImplPo st2.e.piBitKeysMsb st2.e.domains.size
  let ffShards ← build31NonMul1FfShards st2.fullRMap
  if ffShards.size != 31 then throwError "LiveWholeChip: expected 31 non-Mul1 FF shards"
  let poGroupsNonEmpty := cramAxiCanonicalPoShardGroups.filter fun grp =>
    let (_, pred, _) := grp
    st2.poNamesForShards.any fun nm => nm != "__unconnected__" && pred nm
  let (poShards, uncoveredPosRaw) ←
    IO.ofExcept <| buildNamedPoShards st2.poNamesForShards poGroupsNonEmpty .cecFd
  let uncoveredConn := uncoveredPosRaw.filter fun j =>
    st2.poNamesForShards[j]! != "__unconnected__"
  if !uncoveredConn.isEmpty then
    throwError "LiveWholeChip: {uncoveredConn.size} connected POs uncovered"
  if poShards.size != 16 then throwError "LiveWholeChip: expected 16 PO shards"
  let (gGoldConn, gImplConn, poShardsConn) ← IO.ofExcept <|
    projectConnectedPoShardsByOrder gGold gImpl st2.poNamesForShards poIdxs poShards
  let mul1GoldIdxs ← IO.ofExcept <|
    selectPathRangeIndices Baochip1xState ["vexCore", "cpuAclk", "mulDiv", "mulStage1"]
  let mul1ImplIdxs ← IO.ofExcept <| goldLatchesToImplLatches st2.fullRMap 11548 mul1GoldIdxs
  let mul1ShardSpec : CecShard :=
    { name := "mul1_ff", poIdxs := #[], latchIdxs := mul1ImplIdxs, mode := .cecFd }
  let all48Specs := ffShards ++ poShardsConn ++ #[mul1ShardSpec]
  let bundle ← IO.ofExcept <|
    buildFullMiterAndTrimShards gGoldConn gImplConn st2.fullRMap all48Specs
  if hSh : bundle.shards.size != 48 then
    throwError "LiveWholeChip: expected 48 trimmed shards"
  else
  have hSh48 : bundle.shards.size = 48 := by simpa using hSh
  let (_, emapBA) ← IO.ofExcept <| emitElabToMiterWitnessFromRemapBA
    st2.elagWire gImpl bundle.origProb gGold.I st2.implPiToGoldPi st2.fullRMap poMap gGold.A
  let mul1Shard := bundle.shards[47]'(by rw [hSh48]; decide)
  let (shellTw, goldCutBA, implCutBA, cutsAndSubBA, bvpLanesBA, linkWitBA, ariscaBatch) ←
    prepareMul1CutWitnesses st2.e gGold gImpl st2.implPiToGoldPi st2.goldPoToImplPo
      st2.fullRMap mul1Shard
  let mutData ← buildSixMutantCec2s gImpl st2.fullRMap st2.goldPiAlias st2.poNamesForShards
  let tPrep := (← IO.monoMsNow) - st2.t0
  p3StateRef.set (some {
    tSha := st2.tSha, tElabAig := st2.tElabAig, connPoCount := st2.connPoCount,
    rmapC := st2.rmapC, bijC := st2.bijC, rmapFwdC := st2.rmapFwdC,
    rmapInvC := st2.rmapInvC, rmapChkC := st2.rmapChkC,
    invBitMask := packInvBitMask st2.fullRMap, elabWireBA := st2.elabWireBA,
    hElabPost := st2.hElabPost, hVspPost := st2.hVspPost, gGoldA := gGold.A,
    pkgBA, mwwBA, emapBA, bundle, hSh48, shellTw, goldCutBA, implCutBA,
    cutsAndSubBA, bvpLanesBA, linkWitBA, ariscaBatch, mutData, tGoldMs, tPrep
  })

/-- Phase 4: Dispatch all remaining verified x86-64 JIT images (`MWW1`, `EMAP`, `ShardCover`,
`MulCut` v2, `CEC`, `Arisca`). -/
private def phase4RunJitChecks : MetaM Unit := do
  let st3 ← takeState "phase4.p3" p3StateRef
  let tBound0 ← IO.monoMsNow
  let (mwRes, hModWordPost) ← LeanQbe.Attest.runExec
    (mkConst ``modWordToMiterCheckProc) #[st3.pkgBA, st3.bundle.origCec2BA, st3.mwwBA] {}
  unless mwRes.rc == 1 do
    throwError "LiveWholeChip: modWordToMiterCheckProc returned rc={mwRes.rc} (expected 1)"
  let (emapRes, hEmapPost) ← LeanQbe.Attest.runExec
    (mkConst ``elabToMiterCheckProc) #[st3.elabWireBA, st3.bundle.origCec2BA, st3.emapBA] {}
  unless emapRes.rc == 1 do
    throwError "LiveWholeChip: elabToMiterCheckProc returned rc={emapRes.rc} (expected 1)"
  let tBound := (← IO.monoMsNow) - tBound0

  let tTrim0 ← IO.monoMsNow
  let trimBatch := st3.bundle.shards.map fun tw =>
    #[st3.bundle.origCec2BA, tw.subCec2BA, tw.witBA]
  let trimResults ← LeanQbe.Attest.runExecBatch (mkConst ``trimWitnessProc) trimBatch {}
  for i in [0:48] do
    unless (trimResults[i]!).1.rc == 1 do
      throwError "LiveWholeChip: trimWitnessProc shard {i} returned rc={(trimResults[i]!).1.rc}"
  let (covRes, hCoverPost) ← LeanQbe.Attest.runExec
    (mkApp (mkConst ``maskCoverProc) (mkNatLit maskCoverCapWholeChip))
    #[st3.bundle.coverBA] {}
  unless covRes.rc == 1 do
    throwError "LiveWholeChip: maskCoverProc returned rc={covRes.rc} (expected 1)"
  let tCover := (← IO.monoMsNow) - tTrim0

  let tCut0 ← IO.monoMsNow
  let cutResults ← LeanQbe.Attest.runExecBatch (mkConst ``aigCutSubstCheckProc)
    #[#[st3.goldCutBA], #[st3.implCutBA]] {}
  for i in [0:2] do
    unless (cutResults[i]!).1.rc == 1 do
      throwError "LiveWholeChip: aigCutSubstCheckProc {i} returned rc={(cutResults[i]!).1.rc}"
  let (linkRes, hMulLinkPost) ← LeanQbe.Attest.runExec
    (mkConst ``mulCutLinkCheckProc) #[st3.cutsAndSubBA, st3.bvpLanesBA, st3.linkWitBA] {}
  unless linkRes.rc == 1 do
    throwError "LiveWholeChip: mulCutLinkCheckProc returned rc={linkRes.rc} (expected 1)"
  let tCut := (← IO.monoMsNow) - tCut0

  let tCec0 ← IO.monoMsNow
  let mut cecBatch : Array (Array ByteArray) := Array.mkEmpty 54
  let mut cecWant : Array UInt64 := Array.mkEmpty 54
  for i in [0:47] do
    if hlt : i < st3.bundle.shards.size then
      cecBatch := cecBatch.push #[(st3.bundle.shards[i]'hlt).subCec2BA, ByteArray.empty]
      cecWant := cecWant.push 20
  cecBatch := cecBatch.push #[st3.shellTw.subCec2BA, ByteArray.empty]
  cecWant := cecWant.push 20
  for (_, mCec2, mHints, mWant) in st3.mutData do
    cecBatch := cecBatch.push #[mCec2, mHints]
    cecWant := cecWant.push mWant
  let cecProcE := mkApp (mkConst ``cecProc) (mkNatLit cecWorkCapWholeChip)
  let cecResults ← LeanQbe.Attest.runExecBatch cecProcE cecBatch {}
  for i in [0:54] do
    let got := (cecResults[i]!).1.rc; let want := cecWant[i]!
    unless got == want do
      throwError "LiveWholeChip: cecProc item {i} returned rc={got} (expected {want})"
  let tCec := (← IO.monoMsNow) - tCec0

  let tAr0 ← IO.monoMsNow
  let arResults ← runExecBatchArisca tier1WmemCap tier1WorkCap st3.ariscaBatch
    (Array.replicate 4 20)
  let tAr := (← IO.monoMsNow) - tAr0
  let mut arSbs : Array Lean.Expr := Array.mkEmpty 4
  let mut arPrfs : Array Lean.Expr := Array.mkEmpty 4
  for i in [0:4] do
    let (_, hPost) := arResults[i]!
    let (sb, outsE) ← destructAriscaWasmPost hPost
    arSbs := arSbs.push sb
    arPrfs := arPrfs.push (mkAppN (mkConst ``attestedBvp1PairPack_of_ariscaWasmPost)
      #[sb, outsE, hPost])
  let mkSplitData (i : Nat) (hi : i < 48) : LiveShardSplitData :=
    let tw := st3.bundle.shards[i]'(Nat.lt_of_lt_of_eq hi st3.hSh48.symm)
    { subCec2BA := tw.subCec2BA
    , origIdxBA := encodeU32ArrayBA tw.origIdx
    , outIdxsBA := encodeU32ArrayBA tw.outIdx
    , hTrimPost := (trimResults[i]!).2 }
  let nonMul1Splits := Array.ofFn (n := 47) fun i =>
    mkSplitData i.val (Nat.lt_trans i.isLt (by decide))
  let mul1Split := mkSplitData 47 (by decide)
  let nonMul1CecPrfs := (Array.range 47).map fun i => (cecResults[i]!).2
  let mut mutPosts : Array (Lean.Name × Lean.Expr) := Array.mkEmpty 6
  for i in [0:6] do
    let (mutNm, _, _, _) := st3.mutData[i]!
    mutPosts := mutPosts.push (mutNm, (cecResults[48 + i]!).2)
  p4StateRef.set (some {
    tSha := st3.tSha, tElabAig := st3.tElabAig, tGoldMs := st3.tGoldMs, tPrep := st3.tPrep,
    connPoCount := st3.connPoCount, gGoldA := st3.gGoldA,
    rmapC := st3.rmapC, bijC := st3.bijC, rmapFwdC := st3.rmapFwdC,
    rmapInvC := st3.rmapInvC, rmapChkC := st3.rmapChkC, invBitMask := st3.invBitMask,
    hElabPost := st3.hElabPost, hVspPost := st3.hVspPost,
    origCec2BA := st3.bundle.origCec2BA, nOrigOuts := st3.bundle.nOrigOuts,
    totalCoverEntries := st3.bundle.totalCoverEntries,
    mwwBA := st3.mwwBA, emapBA := st3.emapBA,
    hModWordPost, hEmapPost, nonMul1Splits, mul1Split, nonMul1CecPrfs, hCoverPost,
    hGoldCutPost := (cutResults[0]!).2, hImplCutPost := (cutResults[1]!).2, hMulLinkPost,
    hMul1ShellCecPost := (cecResults[47]!).2, mutPosts, arSbs, arPrfs,
    tBound, tCover, tCut, tCec, tAr
  })

/-- Phase 5: Declare `Live.baochip1x_silicon_verified` (zero-gap), `6` mutant theorems, and
`3` turnkey corollaries. -/
private def phase5DeclareZeroGapCerts : MetaM Unit := do
  let st4 ← takeState "phase5.p4" p4StateRef
  let vexSbC := mkConst (liveNs ++ `vexRedactedClean_bytes)
  let vexBytesListE := mkApp (mkConst ``SizedBytes.toList) vexSbC
  let hVexShaRawC := mkConst (liveNs ++ `vexRedactedClean_sha256_verified)
  let hArtifactsE := mkApp2 (mkConst ``WholeAttest.mkSiliconArtifactRoot)
    vexBytesListE hVexShaRawC
  let hVexShaSpecE := mkApp2 (mkConst ``WholeAttest.vexNetlist_sha256_to_spec)
    vexBytesListE hVexShaRawC
  let elabSbC := mkConst (liveNs ++ `elabAigWire_bytes)
  declareLiveWholeChipCertZeroGap liveNs
    { covCap := maskCoverCapWholeChip
    , cecWorkCap := cecWorkCapWholeChip
    , hArtifactsExpr := hArtifactsE
    , nlSbExpr := vexSbC
    , hVexShaExpr := hVexShaSpecE
    , elabSbExpr := elabSbC
    , rmapExpr := st4.rmapC
    , bijPrfExpr := st4.bijC
    , rmapFwdExpr := st4.rmapFwdC
    , rmapInvExpr := st4.rmapInvC
    , rmapChkExpr := st4.rmapChkC
    , invBitMask := st4.invBitMask
    , origCec2BA := st4.origCec2BA
    , origOutCount := st4.nOrigOuts
    , totalEnt := st4.totalCoverEntries
    , nonMul1Shards := st4.nonMul1Splits
    , mul1Shard := st4.mul1Split
    , nonMul1CecPrfs := st4.nonMul1CecPrfs
    , hCoverPost := st4.hCoverPost
    , hGoldCutPost := st4.hGoldCutPost
    , hImplCutPost := st4.hImplCutPost
    , hMulLinkPost := st4.hMulLinkPost
    , hMul1ShellCecPost := st4.hMul1ShellCecPost
    , ariscaSbs := st4.arSbs
    , ariscaPrfs := st4.arPrfs
    , hModWordPost := st4.hModWordPost
    , hElabPost := st4.hElabPost
    , hEmapPost := st4.hEmapPost
    , hVspPost := st4.hVspPost
    , mwwBA := st4.mwwBA
    , emapBA := st4.emapBA }
  for (mutNm, hMutPost) in st4.mutPosts do
    addDecl <| .thmDecl { name := liveNs ++ mutNm, levelParams := []
                        , type := ← inferType hMutPost, value := hMutPost }
  let mainC := mkConst (liveNs ++ `baochip1x_silicon_verified)
  let mainTyW ← whnf (← inferType mainC)
  let certLeft := mkApp3 (mkConst ``And.left) (mainTyW.getArg! 0) (mainTyW.getArg! 1) mainC
  for (corNm, fnNm) in [
    (`atpg_two_trace_noninterference, ``silicon_two_trace_atpg_noninterference),
    (`silicon_runs_addMul32,
      ``LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.bao1xSilicon_runs_addMul32_of_cert),
    (`silicon_runs_sumArray32,
      ``LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.bao1xSilicon_runs_sumArray32_of_cert) ] do
    let corVal := mkApp5 (mkConst fnNm) (mkConst ``Baochip1xTcbRoot)
      (mkConst (liveNs ++ `siliconStep)) st4.rmapC (mkConst (liveNs ++ `invBit)) certLeft
    addDecl <| .thmDecl
      { name := liveNs ++ corNm, levelParams := [], type := ← inferType corVal, value := corVal }
  let imgs ← LeanQbe.Attest.loadedImages; let fms ← LeanQbe.Attest.loadedFlatModules
  IO.println <| s!"LiveWholeChip ZERO-GAP OK: 11,548/11,548 FF + {st4.connPoCount} POs " ++
    s!"(1 sha256 + kernel BijectiveRMap + VSP1 + ELAG + EMAP + MWW1(goldA={st4.gGoldA}) + " ++
    s!"48 trim + 1 cover + 2 mulCut + 1 MCL1 + 48 cecProc rc=20 + 4 arisca rc=20 + 6 mut), " ++
    s!"imgs={imgs}, flat={fms}, sha={st4.tSha}ms, gold={st4.tGoldMs}ms, " ++
    s!"elabVsp={st4.tElabAig}ms, prep={st4.tPrep}ms, bound={st4.tBound}ms, " ++
    s!"cover={st4.tCover}ms, mulCut={st4.tCut}ms, cec={st4.tCec}ms, arisca={st4.tAr}ms"
  p1StateRef.set none
  p2StateRef.set none
  p3StateRef.set none
  p4StateRef.set none

end

/-! ## 4. Live Zero-Gap Ground Attestation, Turnkey Corollaries & Axiom Audit -/

public section
run_meta phase1AttestNetlistSha256
run_meta phase2ElabAndAttestFrontend
run_meta phase3PrepareWitnesses
run_meta phase4RunJitChecks
set_option maxHeartbeats 400000 in
run_meta phase5DeclareZeroGapCerts
end

#print axioms Live.bijective_rmap_11548
#print axioms Live.vexRedactedClean_sha256_verified
#print axioms Live.elab_aig_11548_verified
#print axioms Live.baochip1x_silicon_verified
#print axioms Live.silicon_correctness
#print axioms Live.atpg_two_trace_noninterference
#print axioms Live.silicon_runs_addMul32
#print axioms Live.silicon_runs_sumArray32
#print axioms Live.mut1_vex_to_xbar_sat_post
#print axioms Live.mut2_soc_to_vex_irq_sat_post
#print axioms Live.mut3_vex_to_sram_sat_post
#print axioms Live.mut4_wfi_to_sleep_sat_post
#print axioms Live.mut5_dbg_rst_sync_sat_post
#print axioms Live.mut6_po_ibus_sat_post

run_meta do
  let imgs ← LeanQbe.Attest.loadedImages; let fms ← LeanQbe.Attest.loadedFlatModules
  unless imgs == 8 || (imgs == 0 && fms == 8) do
    let msg := s!"LiveWholeChip: expected 8 loaded images " ++
      s!"(sha256+vsp+elabAig+wordAig+shardCover+mulCut+cec+arisca), got ({imgs},{fms})"
    throwError "{msg}"
  let bijAxs ← collectAxioms ``Live.bijective_rmap_11548
  for ax in bijAxs do
    unless LeanQbe.T.Native.Std3Guard.allowedStd3Axioms.contains ax do
      throwError "LiveWholeChip: Live.bijective_rmap_11548 has non-std3 axiom {ax}"
  auditStd3PlusNativeObs
    [``Live.baochip1x_silicon_verified, ``Live.silicon_correctness,
     ``Live.atpg_two_trace_noninterference,
     ``Live.silicon_runs_addMul32, ``Live.silicon_runs_sumArray32] 110
  auditStd3PlusNativeObs
    [ ``Live.vexRedactedClean_sha256_verified
    , ``Live.elab_aig_11548_verified ] 1
  auditStd3PlusNativeObs
    [ ``Live.mut1_vex_to_xbar_sat_post, ``Live.mut2_soc_to_vex_irq_sat_post
    , ``Live.mut3_vex_to_sram_sat_post, ``Live.mut4_wfi_to_sleep_sat_post
    , ``Live.mut5_dbg_rst_sync_sat_post, ``Live.mut6_po_ibus_sat_post ] 1
  IO.println <| s!"LiveWholeChip ZERO-GAP AXIOM AUDIT OK: imgs={imgs}, flat={fms}, " ++
    "kernel_bijective_rmap=std3, 110_obs_ground_thm, 0_FrontEndLowering, std3_plus_obs=true"

end LiveWholeChip
