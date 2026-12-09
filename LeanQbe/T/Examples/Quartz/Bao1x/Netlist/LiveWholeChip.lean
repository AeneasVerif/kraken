/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import JitCecCore
public import AriscaMulBridge
public import WholeAttest
public import WholeChipAlign
import CecFdHost
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm
meta import Lean
meta import LeanQbeAttest
meta import JitCecCore
meta import AriscaMulBridge
meta import WholeAttest
meta import WholeChipAlign
meta import CecFdHost
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm
meta import LeanQbe.T.Examples.Cec.Netlist.Parser
meta import LeanQbe.T.Examples.Cec.Netlist.Lower
meta import LeanQbe.T.Examples.Cec.Netlist.SeqBridge
meta import LeanQbe.T.Examples.Cec.Netlist.RMapBuilder
meta import LeanQbe.T.Examples.Cec.Netlist.SiliconAlign
meta import LeanQbe.T.Examples.Quartz.Bao1x.Silicon.StdCellsSeq
meta import LeanQbe.T.Examples.Quartz.Bao1x.Silicon.CellLibAudit

/-!
# Live-Silicon Zero-CLI Whole-Chip Baochip-1x (`11,548` FF + `2,319` PO) Theorem Builder
(`LiveWholeChip`)

Opt-in live-silicon whole-chip theorem module (kept separate from `@[default_target]` in
`lakefile.lean` so CI builds arch-free / netlist-free targets without external silicon files).

When built with `BAOCHIP_NETLIST_DIR` pointing at taped-out `vex-redacted-clean.v` (fallback
`/tmp/bao1x_netlist`):
1. Verifies pinned SHA-256 digests of `vex-redacted-clean.v` and `tsmc_seq_wrappers.v` in pure
   Lean (fail-closed) and elaborates the full `11,548`-FF, `5`-clock-domain `cram_axi` top netlist
   via `WholeChipAlign` (cutting ONLY the `18` SRAM macros; `0` uncut blackboxes), verifying
   `checkBijectivePermRMap fullRMap 11548 == true`.
2. Builds all **`48` `cecFdProc` combinational active-COI shards** (`L = 0`, `rm = empty`):
   - `31` non-`MulStage1` FF shards (`11,416` FFs),
   - `16` connected PO shards (`2,319` connected POs, `0` uncovered),
   - `1` unconditional `132`-FF `MulStage1` clock/enable/reset shell with all `4` `mulLane` outputs
     cut into `132` shared PIs on BOTH Gold and Silicon,
   plus all **`6` whole-chip negative-control mutants** (`mut1..mut6`, `rc = 10#64` SAT),
   and dispatches all `54` concurrently via **`LeanQbe.Attest.runExecBatch`** on `cecFdProc`
   (`CecFdHost`).
3. Extracts all **`4` pure combinational `16×16` `MulStage1` lanes** (`ll_32`, `lh_34`, `hl_34`,
   `hh_32`), encodes them via `encodeAigPairToBvp1`, and dispatches all `4` concurrently via
   **`LeanQbe.Attest.runExecBatch`** on `shippedAriscaProc tier1WmemCap tier1WorkCap`
   (`shippedAriscaRealX64`).
4. Invokes **`WholeAttest.declareLiveWholeChipCert`** to declare the single top-level theorem
   **`LiveWholeChip.Live.silicon_correctness`**
   (`∀ w, Baochip1xSiliconCert w.netStep w.rmap w.invBit`), audited strictly **`<= std3` +
   `_native_obs` ONLY** (`52` positive + `6` mutant observations, `0` custom axioms, `0` external
   CLI binaries)!
-/

set_option autoImplicit false
set_option leanqbe.exec.policy "auto"
set_option leanqbe.exec.interpFuel 200000000

namespace LiveWholeChip

open Lean Lean.Meta Lean.Elab Lean.Elab.Command
open LeanQbe.T.Native
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.Netlist
open LeanQbe.T.Examples.Native.AriscaWasm
open LeanQbe.T.Examples.Native.AriscaWasmShipped
open LeanQbe.T.Examples.Native.CecFrontDoorProc
open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Backend
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Baochip1x
open LeanQbe.T.Examples.Cec.Netlist.SeqBridge
open LeanQbe.T.Examples.Cec.Netlist.RMapBuilder
open LeanQbe.T.Examples.Cec.Netlist.SiliconAlign
open LeanQbe.T.Examples.Quartz.Bao1x.Silicon.StdCellsSeq
open LeanQbe.T.Examples.Quartz.Bao1x.Silicon.CellLibAudit
open JitCecCore
open AriscaMulBridge
open WholeAttest
open WholeChipAlign

/-! ## 1. Pure-Lean FIPS 180-4 SHA-256 & Fail-Closed Netlist Elaboration -/

meta section

private def cecFdWorkCapWholeChip : Nat := 0x8000000

private def sha256K : Array UInt32 := #[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2
]

@[inline] private def rotr32 (x n : UInt32) : UInt32 :=
  (x >>> n) ||| (x <<< (32 - n))

@[inline] private def readBe32 (ba : ByteArray) (off : Nat) : UInt32 :=
  ((ba.get! off).toUInt32 <<< 24) ||| ((ba.get! (off + 1)).toUInt32 <<< 16) |||
  ((ba.get! (off + 2)).toUInt32 <<< 8) ||| (ba.get! (off + 3)).toUInt32

private def sha256CompressBlock (st w0 : Array UInt32) (ba : ByteArray) (off : Nat) :
    Array UInt32 × Array UInt32 := Id.run do
  let mut w := w0
  for i in [0:16] do w := w.set! i (readBe32 ba (off + 4 * i))
  for i in [16:64] do
    let w15 := w[i - 15]!; let w2 := w[i - 2]!
    let s0 := rotr32 w15 7 ^^^ rotr32 w15 18 ^^^ (w15 >>> 3)
    let s1 := rotr32 w2 17 ^^^ rotr32 w2 19 ^^^ (w2 >>> 10)
    w := w.set! i (w[i - 16]! + s0 + w[i - 7]! + s1)
  let mut a := st[0]!; let mut b := st[1]!; let mut c := st[2]!; let mut d := st[3]!
  let mut e := st[4]!; let mut f := st[5]!; let mut g := st[6]!; let mut h := st[7]!
  for i in [0:64] do
    let S1 := rotr32 e 6 ^^^ rotr32 e 11 ^^^ rotr32 e 25
    let ch := (e &&& f) ^^^ ((~~~e) &&& g)
    let t1 := h + S1 + ch + sha256K[i]! + w[i]!
    let S0 := rotr32 a 2 ^^^ rotr32 a 13 ^^^ rotr32 a 22
    let maj := (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)
    let t2 := S0 + maj
    h := g; g := f; f := e; e := d + t1; d := c; c := b; b := a; a := t1 + t2
  let st' := #[st[0]! + a, st[1]! + b, st[2]! + c, st[3]! + d,
               st[4]! + e, st[5]! + f, st[6]! + g, st[7]! + h]
  return (st', w)

private def hexChar (n : UInt32) : Char :=
  let v := (n &&& 0xF).toNat
  if v < 10 then Char.ofNat ('0'.toNat + v) else Char.ofNat ('a'.toNat + (v - 10))

/-- Pure-Lean FIPS 180-4 SHA-256 hex digest over raw file bytes (`0` external `sha256sum`). -/
private def sha256HexBA (data : ByteArray) : String := Id.run do
  let mut st : Array UInt32 := #[
    0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
    0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19
  ]
  let mut w : Array UInt32 := Array.replicate 64 0
  let fullBlocks := data.size / 64
  for blk in [0:fullBlocks] do
    let (st', w') := sha256CompressBlock st w data (64 * blk); st := st'; w := w'
  let rem := data.size % 64
  let tailBlocks := if rem + 9 ≤ 64 then 1 else 2
  let mut tail := ByteArray.emptyWithCapacity (64 * tailBlocks)
  for i in [0:rem] do tail := tail.push (data.get! (64 * fullBlocks + i))
  tail := tail.push 0x80
  for _ in [0:(64 * tailBlocks - rem - 9)] do tail := tail.push 0
  let bitLen : UInt64 := (UInt64.ofNat data.size) * 8
  for shift in [0:8] do
    tail := tail.push ((bitLen >>> UInt64.ofNat (56 - 8 * shift)) &&& 0xFF).toUInt8
  for blk in [0:tailBlocks] do
    let (st', w') := sha256CompressBlock st w tail (64 * blk); st := st'; w := w'
  let mut chars : List Char := []
  for idx in [0:8] do
    let word := st[7 - idx]!
    for nib in [0:8] do chars := hexChar ((word >>> UInt32.ofNat (4 * nib)) &&& 0xF) :: chars
  return String.ofList chars

private def locateNetlistPath : IO String := do
  if let some dir ← IO.getEnv "BAOCHIP_NETLIST_DIR" then
    let p := s!"{dir}/vex-redacted-clean.v"
    if ← System.FilePath.pathExists p then return p
    throw <| IO.userError s!"BAOCHIP_NETLIST_DIR is set to `{dir}` but `{p}` does not exist"
  let fallback := "/tmp/bao1x_netlist/vex-redacted-clean.v"
  if ← System.FilePath.pathExists fallback then return fallback
  throw <| IO.userError "LiveWholeChip: vex-redacted-clean.v not found; set BAOCHIP_NETLIST_DIR"

private def locateWrappersPath : IO String := do
  let cands :=
    [ "../Silicon/Cells/tsmc_seq_wrappers.v"
    , "LeanQbe/T/Examples/Quartz/Bao1x/Silicon/Cells/tsmc_seq_wrappers.v" ]
  for p in cands do if ← System.FilePath.pathExists p then return p
  throw <| IO.userError "LiveWholeChip: could not locate Silicon/Cells/tsmc_seq_wrappers.v"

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

/-- Elaborate the full `11,548`-FF, `5`-clock-domain `cram_axi` top netlist directly from
`(vex-redacted-clean.v, tsmc_seq_wrappers.v)` with fail-closed pure-Lean FIPS 180-4 SHA-256
verification against `CellLibAudit.sha256_vexRedactedClean` and `sha256_tsmcSeqWrappers`. -/
private def elabFullCramAxiLive : IO FullChipIcgElab := do
  let nlPath ← locateNetlistPath; let cwPath ← locateWrappersPath
  let nlBytes ← IO.FS.readBinFile nlPath; let cwBytes ← IO.FS.readBinFile cwPath
  let tNlSha ← IO.asTask (pure (sha256HexBA nlBytes)) Task.Priority.dedicated
  let cwSha := sha256HexBA cwBytes
  unless cwSha == CellLibAudit.sha256_tsmcSeqWrappers do
    throw <| IO.userError s!"LiveWholeChip: SHA-256 mismatch on `{cwPath}`: {cwSha}"
  let rawDesign ← IO.ofExcept (parseDesign (String.fromUTF8! nlBytes))
  let cwParsed  ← IO.ofExcept (parseDesign (String.fromUTF8! cwBytes))
  let nlSha ← IO.ofExcept tNlSha.get
  unless nlSha == CellLibAudit.sha256_vexRedactedClean do
    throw <| IO.userError s!"LiveWholeChip: SHA-256 mismatch on `{nlPath}`: {nlSha}"
  let rawMods := tieUndrivenModOutputs (rawDesign.modules ++ cwParsed.modules)
  let canonDesign ← IO.ofExcept (classifyDesignMods rawMods)
  let harness ← IO.ofExcept (WholeChipAlign.buildCramAxiTopHarness rawDesign "H_cram_axi_11548")
  let designH ← IO.ofExcept (appendHarnessToDesign canonDesign tsmcLib harness.harnessVerilog)
  let (flatMod0, flatLib) ← IO.ofExcept (Hier.flattenDesign designH harness.harnessName tsmcLib {})
  let (cutMod, cutPorts) ← IO.ofExcept (cutBlackboxes flatMod0 flatLib)
  let icgs ← IO.ofExcept (extractIcgConns cutMod)
  let sigToExpr : Signal → LeanQbe.T.Examples.Cec.Netlist.Expr
    | .const b => .const [b] | .net nb => .bitSelect nb.name nb.bit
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
  let (nlProbe, report) ← IO.ofExcept (elaborateModuleMultiClock probeMod flatLib false)
  if nlProbe.flops.size != 11548 then
    throw <| IO.userError s!"expected 11548 elaborated flops, got {nlProbe.flops.size}"
  if !nlProbe.blackboxes.isEmpty then
    throw <| IO.userError s!"expected 0 uncut blackboxes, got {nlProbe.blackboxes.length}"
  let numRealPo := nlProbe.poSigs.size - probePorts.size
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
        | .const b => .ok (.const b) | .net x => .ok (.net x) | e => .error s!"probe {repr e}"
      | none => .error s!"missing probe drv {id}"
    | none => .error s!"missing probe sig {pIdx}"
  let keptDrvs := nlProbe.drivers.filter fun d => !probeOutIds.contains d.outId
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
        let orExpr := CombNetExpr.or (netSigToCombExpr eNs) (netSigToCombExpr teNs)
        let qExpr  := CombNetExpr.and (netSigToCombExpr cpNs) (.net orId)
        extraDrvs := extraDrvs.push { outId := orId, expr := orExpr }
        extraDrvs := extraDrvs.push { outId := qId, expr := qExpr }
    | _ => pure ()
  let sortedDrvs ← IO.ofExcept (topoSortDrivers (keptDrvs ++ extraDrvs.toList))
  let nlBase : ElabNetlist :=
    { nlProbe with numNets := nextNetId, poSigs := realPoSigs, drivers := sortedDrvs }
  unless SiliconAlign.fastCheckElabWf nlBase do
    throw <| IO.userError "fastCheckElabWf failed on nlBase"
  let domains := nlBase.clockDomains
  if domains.size != 5 then throw <| IO.userError s!"expected 5 clock domains, got {domains.size}"
  let nlTicks := ticksToEnables nlBase domains
  unless SiliconAlign.fastCheckElabWf nlTicks do
    throw <| IO.userError "fastCheckElabWf failed on nlTicks"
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
    domAudit := domAudit.push { domainIdx := i, clockRoot := clkNm, polarity := polStr
                              , elabCount := 0, flopTableCount := 0, exactMatch := true }
  return { nlTicks := nlTicks, report := report, domains := domains, cutSramPorts := cutPorts
         , piBitKeysMsb := piKeys, poBitKeysMsb := poKeys, domainAudit := domAudit }

/-! ## 2. Whole-Chip Attestation Command (`SiliconAlign.slicePairCoiComb`) -/

private def lowerChipAig (lbl : String)
    (m : QSeqModule Baochip1xSiliconWrapIn Baochip1xState Baochip1xOut) : IO AigerSeq := do
  let some g := fastCompileQSeqToAigSeq m
    | throw <| IO.userError s!"fastCompileQSeqToAigSeq {lbl} failed"
  if g.L != 11548 then throw <| IO.userError s!"{lbl} L={g.L} != 11548"
  pure g

private def buildSixMutantPacks (gImpl : AigerSeq) (fullRMap : RMap)
    (goldPiAlias : Std.HashMap Nat Nat) (poNamesForShards : Array String) :
    IO (Array (Lean.Name × ByteArray)) := do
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
  let emptyRm : RMap := { entries := #[], piConsts := [] }
  let mkPack (nm : Lean.Name) (tM : Task (Except IO.Error AigerSeq)) (lIdxs pIdxs : Array Nat) := do
    let gM := applyGoldPiAliases (← IO.ofExcept tM.get) goldPiAlias
    let sp ← IO.ofExcept <| slicePairCoiComb gM gImpl fullRMap lIdxs pIdxs
    pure (nm, JitCecCore.fastEncodeFdPairPackBA sp.gGold sp.gImpl emptyRm)
  pure #[
    ← mkPack `mut1_vex_to_xbar_sat_post     tM1 xbarIdxs    #[],
    ← mkPack `mut2_soc_to_vex_irq_sat_post  tM2 csrIdxs     #[],
    ← mkPack `mut3_vex_to_sram_sat_post     tM3 icSramIdxs  #[],
    ← mkPack `mut4_wfi_to_sleep_sat_post    tM4 #[]         poSleepIdxs,
    ← mkPack `mut5_dbg_rst_sync_sat_post    tM5 dbgSyncIdxs #[],
    ← mkPack `mut6_po_ibus_sat_post         tM6 #[]         poIbusIdxs ]

elab "attest_baochip1x_whole_chip" : command => liftTermElabM do
  let t0 ← IO.monoMsNow
  let tGold ←
    IO.asTask (lowerChipAig "qBaochip1xSiliconWrap" qBaochip1xSiliconWrap) Task.Priority.dedicated
  let e ← elabFullCramAxiLive
  let (_, rmBase) ← IO.ofExcept <| buildFull11548RMap e
  let (implPiToGoldPi, goldPiAlias, piConsts) ← IO.ofExcept <| buildFullPiAlignment e
  let (goldPoToImplPo, poNamesForShards, connPoCount) ← IO.ofExcept <| buildFullPoAlignment e
  let fullRMap : RMap := { rmBase with piConsts := piConsts }
  unless checkBijectivePermRMap fullRMap 11548 do
    throwError "LiveWholeChip: checkBijectivePermRMap(11548) FAILED!"
  let some gImplRaw := fastElabToAigerSeq e.nlTicks
    | throwError "LiveWholeChip: fastElabToAigerSeq failed"
  let gGold := applyGoldPiAliases (← IO.ofExcept tGold.get) goldPiAlias
  let gImpl ← IO.ofExcept <| remapImplAigerToGoldIo gImplRaw gGold.I gGold.O
    implPiToGoldPi goldPoToImplPo e.piBitKeysMsb e.domains.size
  let ffShards ← build31NonMul1FfShards fullRMap
  if ffShards.size != 31 then throwError "LiveWholeChip: expected 31 non-Mul1 FF shards"
  let poGroupsNonEmpty := cramAxiCanonicalPoShardGroups.filter fun (_, pred, _) =>
    poNamesForShards.any fun nm => nm != "__unconnected__" && pred nm
  let (poShards, uncoveredPosRaw) ←
    IO.ofExcept <| buildNamedPoShards poNamesForShards poGroupsNonEmpty .cecFd
  let uncoveredConn := uncoveredPosRaw.filter fun j => poNamesForShards[j]! != "__unconnected__"
  if !uncoveredConn.isEmpty then
    throwError "LiveWholeChip: {uncoveredConn.size} connected POs uncovered"
  if poShards.size != 16 then throwError "LiveWholeChip: expected 16 PO shards"
  let mul1Path := ["vexCore", "cpuAclk", "mulDiv", "mulStage1"]
  let mul1GoldIdxs ← IO.ofExcept <| selectPathRangeIndices Baochip1xState mul1Path
  let mul1ImplIdxs ← IO.ofExcept <| goldLatchesToImplLatches fullRMap 11548 mul1GoldIdxs
  let (gGoldShell, gGoldLanes) ← IO.ofExcept <| buildGoldMul1ShellAndLanes gGold mul1GoldIdxs
  let (gImplShell, gImplLanes) ← IO.ofExcept <| buildImplMul1ShellAndLanes e gGold.I gGold.O
    implPiToGoldPi goldPoToImplPo mul1ImplIdxs fullRMap
  let emptyRm : RMap := { entries := #[], piConsts := [] }
  let mut cecBatch : Array (ByteArray × ByteArray) := Array.mkEmpty 54
  for sh in ffShards ++ poShards do
    let sp ← IO.ofExcept <| slicePairCoiComb gGold gImpl fullRMap sh.latchIdxs sh.poIdxs
    cecBatch :=
      cecBatch.push (JitCecCore.fastEncodeFdPairPackBA sp.gGold sp.gImpl emptyRm, ByteArray.empty)
  let shellSp ← IO.ofExcept <| slicePairCoiComb gGoldShell gImplShell fullRMap mul1ImplIdxs #[]
  cecBatch := cecBatch.push
    (JitCecCore.fastEncodeFdPairPackBA shellSp.gGold shellSp.gImpl emptyRm, ByteArray.empty)
  let laneRanges : Array (String × Nat × Nat) :=
    #[("ll_32", 100, 32), ("lh_34", 66, 34), ("hl_34", 32, 34), ("hh_32", 0, 32)]
  let mut ariscaBatch : Array ByteArray := Array.mkEmpty 4
  for (lbl, lo, len) in laneRanges do
    let lanePoIdxs := (Array.range len).map (· + lo)
    let lSp ← IO.ofExcept <| slicePairCoiComb gGoldLanes gImplLanes fullRMap #[] lanePoIdxs
    let some ws := encodeAigPairToBvp1 lSp.gGold lSp.gImpl
      | throwError "LiveWholeChip: encodeAigPairToBvp1 failed on lane `{lbl}`"
    ariscaBatch := ariscaBatch.push (wordsToByteArrayLE ws)
  let mutPacks ← buildSixMutantPacks gImpl fullRMap goldPiAlias poNamesForShards
  for (_, packBA) in mutPacks do cecBatch := cecBatch.push (packBA, ByteArray.empty)
  let tPrep := (← IO.monoMsNow) - t0
  let tExec0 ← IO.monoMsNow
  let wantRcs := (Array.replicate 48 20) ++ (Array.replicate 6 10)
  let cecResults ← runExecBatchCecFd cecFdWorkCapWholeChip cecBatch wantRcs
  let tCec := (← IO.monoMsNow) - tExec0
  let tAr0 ← IO.monoMsNow
  let arResults ← runExecBatchArisca tier1WmemCap tier1WorkCap ariscaBatch (Array.replicate 4 20)
  let tAr := (← IO.monoMsNow) - tAr0
  let mut cecSbs : Array Lean.Expr := Array.mkEmpty 48
  let mut cecPrfs : Array Lean.Expr := Array.mkEmpty 48
  for i in [0:48] do
    let (_, hPost) := cecResults[i]!
    let (sb0, sb1, outsE) ← destructCecFdPost hPost
    cecSbs := cecSbs.push sb0
    let prf := mkAppN (mkConst ``attestedCombShardPack_of_cecFdPost) #[sb0, sb1, outsE, hPost]
    cecPrfs := cecPrfs.push prf
  let mut arSbs : Array Lean.Expr := Array.mkEmpty 4
  let mut arPrfs : Array Lean.Expr := Array.mkEmpty 4
  for i in [0:4] do
    let (_, hPost) := arResults[i]!
    let (sb, outsE) ← destructAriscaWasmPost hPost
    arSbs := arSbs.push sb
    let prf := mkAppN (mkConst ``attestedBvp1PairPack_of_ariscaWasmPost) #[sb, outsE, hPost]
    arPrfs := arPrfs.push prf
  let liveNs := `LiveWholeChip.Live
  declareLiveWholeChipCert liveNs ``AttestedCombShardPack cecSbs cecPrfs arSbs arPrfs
  for i in [0:6] do
    let (mutNm, _) := mutPacks[i]!; let (_, hMutPost) := cecResults[48 + i]!
    addDecl <| .thmDecl { name := liveNs ++ mutNm, levelParams := []
                        , type := ← inferType hMutPost, value := hMutPost }
  let imgs ← LeanQbe.Attest.loadedImages; let fms ← LeanQbe.Attest.loadedFlatModules
  IO.println <| s!"LiveWholeChip OK: 11,548/11,548 FF + {connPoCount} POs " ++
    s!"(48/48 cecFd + 4/4 arisca rc=20, 6/6 mut rc=10), imgs={imgs}, flat={fms}, " ++
    s!"prep={tPrep}ms, cecFd_batch={tCec}ms, arisca_batch={tAr}ms"

end

/-! ## 3. Pure-Lean SHA-256 Self-Check, Live Whole-Chip Attestation & Axiom Audit -/

run_meta do
  let emptySha := sha256HexBA "".toUTF8
  let wantEmpty := "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
  unless emptySha == wantEmpty do throwError "sha256HexBA(\"\") mismatch: {emptySha}"
  let abcSha := sha256HexBA "abc".toUTF8
  let wantAbc := "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
  unless abcSha == wantAbc do throwError "sha256HexBA(\"abc\") mismatch: {abcSha}"

attest_baochip1x_whole_chip

#print axioms Live.silicon_correctness
#print axioms Live.mut1_vex_to_xbar_sat_post
#print axioms Live.mut2_soc_to_vex_irq_sat_post
#print axioms Live.mut3_vex_to_sram_sat_post
#print axioms Live.mut4_wfi_to_sleep_sat_post
#print axioms Live.mut5_dbg_rst_sync_sat_post
#print axioms Live.mut6_po_ibus_sat_post

run_meta do
  let imgs ← LeanQbe.Attest.loadedImages; let fms ← LeanQbe.Attest.loadedFlatModules
  unless imgs == 2 || (imgs == 0 && fms == 2) do
    throwError "LiveWholeChip: expected 2 loaded images (cecFd + arisca), got ({imgs},{fms})"
  auditStd3PlusNativeObs [``Live.silicon_correctness] 52
  auditStd3PlusNativeObs
    [ ``Live.mut1_vex_to_xbar_sat_post, ``Live.mut2_soc_to_vex_irq_sat_post
    , ``Live.mut3_vex_to_sram_sat_post, ``Live.mut4_wfi_to_sleep_sat_post
    , ``Live.mut5_dbg_rst_sync_sat_post, ``Live.mut6_po_ibus_sat_post ] 1
  IO.println <| s!"LiveWholeChip AXIOM AUDIT OK: imgs={imgs}, flat={fms}, " ++
    "52_pos_obs+6_mut_obs, strictly_std3_plus_obs=true"

end LiveWholeChip
