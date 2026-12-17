/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Crypto.HmacHkdf.Cert
public import LeanQbe.T.Examples.Quartz.Bao1x.Netlist.Layer4Core
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Netlist.BioArtifacts
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Netlist.BioWholeBlockShards
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Netlist.BioZeroGapCore
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Netlist.BioZeroGapTransfer
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Top.TopSiliconTransfer
public import LeanQbe.T.Examples.Cec.Netlist.RMapBijectivity
public import LeanQbe.T.Examples.Cec.Netlist.SiliconMiterBridge
public import LeanQbe.T.Examples.Cec.Netlist.ZeroGapSlice
public import LeanQbe.T.Examples.Cec.Netlist.ZeroGapGeneric
public import LeanQbe.T.Examples.Cec.Netlist.MulCutAigBridge
public import LeanQbe.T.Examples.Cec.ElabAigNative.Cert
public import LeanQbe.T.Examples.Cec.VerilogSpanNative.Cert
public import LeanQbe.T.Examples.Cec.ShardCoverNative.Cert
public import LeanQbe.T.Examples.Cec.MulCutNative.Cert
public import LeanQbe.T.Examples.Cec.Seq.AigerEncode
public import LeanQbe.T.Examples.Cec.Seq.AigToBvp1
public import LeanQbe.T.Examples.Quartz.Backend.WordAigNative.Cert
public import LeanQbe.T.Examples.Quartz.Backend.WordAigNative.ModSound
public import LeanQbe.T.Examples.Native.CecProc
public import LeanQbe.T.Examples.Native.AriscaCheck
public import Bao1xNetlist.ZeroGapMeta
import Tier1.Host.CecX64
import Tier1.Host.AriscaCheckX64
import LeanQbe.T.Amd64.Examples.NativeHmacHkdf
import LeanQbe.T.Amd64.Examples.NativeVerilogSpan
import LeanQbe.T.Amd64.Examples.NativeElabAig
import LeanQbe.T.Amd64.Examples.NativeWordAig
import LeanQbe.T.Amd64.Examples.NativeShardCover
import LeanQbe.T.Amd64.Examples.NativeMulCut
meta import Lean
meta import LeanQbeAttest
meta import Tier1.PostKit
meta import Bao1xNetlist.JitCecCore
meta import Bao1xNetlist.ZeroGapMeta
meta import Bao1xBioNetlist.BioNetlistLocate
meta import Bao1xBioNetlist.BioElab
meta import LeanQbe.T.Examples.Quartz.Bao1x.Netlist.Layer4Core
meta import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Netlist.BioArtifacts
meta import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Netlist.BioWholeBlockShards
meta import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Netlist.BioWholeBlockAlign
meta import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Netlist.BioZeroGapCore
meta import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Netlist.BioZeroGapTransfer
meta import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Top.TopSiliconTransfer
meta import Tier1.Host.CecX64
meta import Tier1.Host.AriscaCheckX64
meta import LeanQbe.T.Amd64.Examples.NativeHmacHkdf
meta import LeanQbe.T.Amd64.Examples.NativeVerilogSpan
meta import LeanQbe.T.Amd64.Examples.NativeElabAig
meta import LeanQbe.T.Amd64.Examples.NativeWordAig
meta import LeanQbe.T.Amd64.Examples.NativeShardCover
meta import LeanQbe.T.Amd64.Examples.NativeMulCut
meta import LeanQbe.T.Examples.Cec.ElabAigNative.Cert
meta import LeanQbe.T.Examples.Cec.ElabAigNative.Emit
meta import LeanQbe.T.Examples.Cec.VerilogSpanNative.Cert
meta import LeanQbe.T.Examples.Cec.VerilogSpanNative.SiliconEmit
meta import LeanQbe.T.Examples.Cec.ShardCoverNative.Cert
meta import LeanQbe.T.Examples.Cec.MulCutNative.Cert
meta import LeanQbe.T.Examples.Quartz.Backend.WordAigNative.Cert
meta import LeanQbe.T.Examples.Quartz.Backend.WordAigNative.ModSound
meta import LeanQbe.T.Examples.Quartz.Backend.WordAigNative.ModEmit
meta import LeanQbe.T.Examples.Crypto.HmacHkdf.Cert
meta import LeanQbe.T.Examples.Native.CecProc
meta import LeanQbe.T.Examples.Native.AriscaCheck
meta import LeanQbe.T.Examples.Cec.Seq.Aiger
meta import LeanQbe.T.Examples.Cec.Seq.AigerEncode
meta import LeanQbe.T.Examples.Cec.Seq.AigToBvp1
meta import LeanQbe.T.Examples.Cec.Netlist.Parser
meta import LeanQbe.T.Examples.Cec.Netlist.RMapBuilder
meta import LeanQbe.T.Examples.Cec.Netlist.SeqBridge
meta import LeanQbe.T.Examples.Cec.Netlist.SiliconAlign
meta import LeanQbe.T.Examples.Cec.Netlist.RMapBijectivity
meta import LeanQbe.T.Examples.Cec.Netlist.MulCutAigBridge
meta import LeanQbe.T.Examples.Cec.Netlist.NativeWitnessEmit
meta import LeanQbe.T.Native.Std3Guard

/-!
# Live-Silicon Whole-Block Baochip-1x BIO (`11,849` FF + `1,297` PO) Ground Theorem Builder
(`BioLiveWholeBlock`)

Opt-in live-silicon whole-block theorem module (NOT in `defaultTargets` in `tier1/lakefile.toml`
so CI builds netlist-free placeholder targets without external silicon files).

When built with `BAOCHIP_BIO_NETLIST_DIR` pointing at fabricated `bio_netlist_redacted.v`
(`9,992,158` B, SHA-256 `1e563262…04c7ef`), executes **`8` verified x86-64 JIT images**
in-process (`NativeHmacHkdf`, `NativeVerilogSpan`, `NativeElabAig`, `NativeWordAig`,
`NativeShardCover`, `NativeMulCut`, `Tier1.Host.CecX64`, `Tier1.Host.AriscaCheckX64`):
1. **`NativeHmacHkdf` (`sha256HashProc` × `1`):** fail-closed SHA-256 verification of
   `bio_netlist_redacted.v` against `BioArtifacts.bioNetlistSha256`.
2. **Kernel `BijectiveRMap 11849` (`RMapBijectivity.PackedPerm16k`):** proves
   `Live.bijective_rmap_11849 : BijectiveRMap 11849 Live.rmap` directly in Lean's kernel
   (`<= std3`, `0` `_native_obs`).
3. **`NativeWordAig` (`modWordToMiterCheckProc` × `1`):** verifies the `59`-module
   `BioWholeBlockShards.bioBdmaModWordPkg` against the left half of `origCec2BA` (`13,146`
   outputs = `11,849` FFs + `1,297` POs; `3` DFT/BIST ties `test_se`/`cmatpg`/`cmbist`,
   disconnected `sramtrm[2:0]` unconstrained).
4. **`NativeElabAig` (`elabAigCheckProc` × `1` + `elabToMiterCheckProc` × `1`):** verifies the
   `11,849`-FF `ELAG` v1 lowering and `EMAP` right-half linkage into `origCec2BA`.
5. **`NativeVerilogSpan` (`verilogSpanCheckProc` × `1`):** certifies `VSP1` contiguous byte-span
   partitioning over SHA-256-pinned `bio_netlist_redacted.v` and internal `(w, v)`/`ELAG`
   consistency (does not parse Verilog syntax or bind cell semantics; `BioElab`/`BioCells` remain
   in the TCB per `VerilogSpanNative/Spec.lean`).
6. **`NativeShardCover` (`trimWitnessProc` × `47` + `maskCoverProc` × `1`):** certifies every
   COI-trimmed `CEC2` shard and `13,146 / 13,146` output coverage.
7. **`Tier1.Host.CecX64` (`cecProc` × `46` non-mul shards + `1` `mul_rd_256_shell` + `1` standalone
   `po_bridge_tieoffs_135` `rc = 20` + `1` negative-control mutant `mut_po_irq0` `rc = 10` SAT):**
   discharges all `46` non-mul whole-block shards (`12,890` outs) and the `256`-output multiplier
   enable-chain shell.
8. **`NativeMulCut` (`aigCutSubstCheckProc` × `2` + `mulCutLinkCheckProc` `MCL1` × `1`) +
   `Tier1.Host.AriscaCheckX64` (`ariscaProc` × `8`, `spec = 1`, `64 MiB` workspace):** closes
   Shard 47 (`mul_rd_ff_256`, `4 × 64 = 256` multiplier `rd` flops) unconditionally via
   `BioZeroGapCore.bvp1_unsat_of_ariscaSpec1_fast` and `ZeroGapGeneric.LiveMulCutSbBundle`
   (scratch ART v1.5 certificates generated on demand by an untrusted external `arisca_runner`
   into `$BIO_MUL_CERT_DIR` / `$TMPDIR` and checked in-process by verified `ariscaProc`).
9. Invokes `BioZeroGapCore.bio_zero_gap_live`,
   `BioZeroGapTransfer.bioZeroGapCert_inherits_all_top_props`, and
   `BioZeroGapTransfer.bioZeroGapCert_inherits_top_props` to declare explicit, source-typed,
   unconditional `Live.bio_silicon_verified`,
   `Live.bio_silicon_inherits_all_top_props : BioSiliconAllTopProps BioFunctionalPins
   Live.siliconStep Live.bijective_rmap_11849 Live.invBit` (all 11 lifted `TopDatasheetLift` +
   `TopImemLoadLift` properties), and compatibility alias `Live.bio_silicon_inherits_top_props`
   (`47 / 47` shards = `13,146 / 13,146` outputs, `<= std3` + `111` `_native_obs` ONLY, zero
   `hMulCut` hypothesis).

## Explicit TCB & Standalone Theorem Scope
- See `BioZeroGapCore.lean` for the complete BIO TCB ledger (`VSP1` syntactic span check leaves
  `BioElab`/`BioCells` in the TCB; `D-MB-CDN` async override on `3,348` FFs;
  `tieUndrivenBioModOutputs`; CTS aliasing; `385` non-Quartz harness zero-ties; `CM7AAB_DW_640` cut;
  `4 × bioram1kx32` behavioral RAM models; functional-mode `BioFunctionalPins` with `cmatpg = 0`).
- `Live.po_bridge_tieoffs_135_unsat_post` is a **standalone** verified x86-64 `cecProc`
  postcondition (`rc = 20#64`) over the COI-trimmed 135-output `peri_axi2ahb` functional tie-off
  miter constructed directly from `gImplRaw`; it is not linked via `EMAP` into `BioZeroGapCert`.
-/

set_option autoImplicit false
set_option maxRecDepth 2048
set_option leanqbe.exec.policy "auto"
set_option leanqbe.exec.interpFuel 200000000

namespace Bao1xBioNetlist.BioLiveWholeBlock

open Lean Lean.Meta Lean.Elab Lean.Elab.Command
open LeanQbe.T.Native
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Crypto.HmacHkdf
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.Seq.AigToBvp1
open LeanQbe.T.Examples.Cec.ElabAigNative
open LeanQbe.T.Examples.Cec.VerilogSpanNative
open LeanQbe.T.Examples.Cec.ShardCoverNative
open LeanQbe.T.Examples.Cec.MulCutNative
open LeanQbe.T.Examples.Cec.Netlist.SiliconMiterBridge
open LeanQbe.T.Examples.Cec.Netlist.ZeroGapSlice
open LeanQbe.T.Examples.Cec.Netlist.ZeroGapGeneric
open LeanQbe.T.Examples.Cec.Netlist.MulCutAigBridge
open LeanQbe.T.Examples.Native.CecProc
open LeanQbe.T.Examples.Native.AriscaCheck
open LeanQbe.T.Examples.Cec.Netlist
open LeanQbe.T.Examples.Cec.Netlist.RMapBuilder
open LeanQbe.T.Examples.Cec.Netlist.SeqBridge
open LeanQbe.T.Examples.Cec.Netlist.SiliconAlign
open LeanQbe.T.Examples.Cec.Netlist.RMapBijectivity
open LeanQbe.T.Examples.Cec.Netlist.NativeWitnessEmit
open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Backend
open LeanQbe.T.Examples.Quartz.Backend.TraceEquiv
open LeanQbe.T.Examples.Quartz.Backend.WordAigNative
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdmaTypes
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Netlist.BioArtifacts
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Netlist.BioWholeBlockShards
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Netlist.BioWholeBlockAlign
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Netlist.BioZeroGapCore
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Netlist.BioZeroGapTransfer
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Top
open Layer4Core
open Bao1xNetlist.ZeroGapMeta
open BioNetlistLocate
open Bao1xBioNetlist.BioElab

public section

/-- Lift a verified `sha256HashProc` execution postcondition directly into
`sha256Digest msgSb.toList = expected` (`<= std3`, zero kernel decoding of `msgSb`). -/
theorem bioSha256Digest_eq_of_runExecPost (msgSb outSb : SizedBytes) (rc : BitVec 64)
    (expected : List UInt8)
    (hPost : NativeProc.post sha256HashProc (sizedInputs #[msgSb])
      (NativeObs.mk rc (sizedOutputs #[outSb])))
    (hOut : outSb.toList = expected) :
    sha256Digest msgSb.toList = expected :=
  Bao1xNetlist.ZeroGapMeta.sha256Digest_eq_of_runExecPost msgSb outSb rc expected hPost hOut

end

/-! ## 1. Low-Level `MetaM` & Kernel `PackedPerm16k` Helpers -/

meta section

private def cecWorkCapBio : Nat := 0x8000000
private def ariscaWorkCapBio : Nat := 64 * 1024 * 1024
private def maskCoverCapBio : Nat := 16384
private def liveNs : Name := `Bao1xBioNetlist.BioLiveWholeBlock.Live

private def mkChunkedListExpr (ty : Lean.Expr) (elems : Array Lean.Expr)
    (chunkSz : Nat := 256) : Lean.Expr :=
  let nilE := mkApp (mkConst ``List.nil [.zero]) ty
  let consC := mkApp (mkConst ``List.cons [.zero]) ty
  let appC := mkApp (mkConst ``List.append [.zero]) ty
  let n := elems.size
  let nChunks := (n + chunkSz - 1) / chunkSz
  let rec buildChunks (ci : Nat) : Lean.Expr :=
    if ci ≥ nChunks then nilE
    else
      let lo := ci * chunkSz
      let hi := min n (lo + chunkSz)
      let chunk := Id.run do
        let mut acc := nilE
        for off in [0:(hi - lo)] do
          let idx := hi - 1 - off
          acc := mkApp2 consC elems[idx]! acc
        return acc
      if ci + 1 ≥ nChunks then chunk
      else mkApp2 appC chunk (buildChunks (ci + 1))
  termination_by nChunks - ci
  buildChunks 0

private def mkCombAigerSeqExpr (g : AigerSeq) : MetaM Lean.Expr := do
  let u32Ty := mkConst ``UInt32
  let pairTy ← mkAppM ``Prod #[u32Ty, u32Ty]
  let lrTy := mkConst ``LatchReset
  let mkU32 (v : UInt32) : Lean.Expr := mkApp (mkConst ``UInt32.ofNat) (mkNatLit v.toNat)
  let mkArr (ty : Lean.Expr) (es : Array Lean.Expr) : Lean.Expr :=
    mkApp2 (mkConst ``Array.mk [.zero]) ty (mkChunkedListExpr ty es)
  let emptyU32 := mkArr u32Ty #[]
  let emptyLr := mkArr lrTy #[]
  let outsE := mkArr u32Ty (g.outs.map mkU32)
  let andsE := mkArr pairTy (g.ands.map fun (a, b) =>
    mkApp4 (mkConst ``Prod.mk [.zero, .zero]) u32Ty u32Ty (mkU32 a) (mkU32 b))
  return mkAppN (mkConst ``AigerSeq.mk)
    #[ mkNatLit g.I, mkNatLit g.L, mkNatLit g.O, mkNatLit g.A
     , emptyU32, emptyLr, outsE, andsE ]

private def mkNatArrExpr (ns : Array Nat) : Lean.Expr :=
  let natTy := mkConst ``Nat
  mkApp2 (mkConst ``Array.mk [.zero]) natTy (mkChunkedListExpr natTy (ns.map mkNatLit))

private def mkPackedPermExpr (p : PackedPerm16k) : Lean.Expr :=
  mkAppN (mkConst ``PackedPerm16k.mk)
    #[mkNatLit p.c0, mkNatLit p.c1, mkNatLit p.c2, mkNatLit p.c3,
      mkNatLit p.c4, mkNatLit p.c5, mkNatLit p.c6, mkNatLit p.c7]

private def declareKernelBijectiveRMap11849 (ns : Name) (fullRMap : RMap) :
    MetaM (Lean.Expr × Lean.Expr × Lean.Expr × Lean.Expr × Lean.Expr) := do
  let (fwd, inv) ← IO.ofExcept <| PackedPerm16k.rmapToCheckedPerm fullRMap 11849
  let fwdNm := ns ++ `rmapFwd; let invNm := ns ++ `rmapInv
  let chkNm := ns ++ `rmap_checked; let rmapNm := ns ++ `rmap
  let bijNm := ns ++ `bijective_rmap_11849
  let permTy := mkConst ``PackedPerm16k
  addDeclHB <| .defnDecl
    { name := fwdNm, levelParams := [], type := permTy, value := mkPackedPermExpr fwd
    , hints := .regular 0, safety := .safe }
  addDeclHB <| .defnDecl
    { name := invNm, levelParams := [], type := permTy, value := mkPackedPermExpr inv
    , hints := .regular 0, safety := .safe }
  let nE := mkNatLit 11849
  let chkApp := mkApp3 (mkConst ``PackedPerm16k.checkPermBijective)
    nE (mkConst fwdNm) (mkConst invNm)
  addDeclHB <| .thmDecl
    { name := chkNm, levelParams := [], type := ← mkEq chkApp (mkConst ``Bool.true)
    , value := ← mkEqRefl (mkConst ``Bool.true) }
  let rmapVal := mkAppN (mkConst ``PackedPerm16k.permFn)
    #[nE, mkConst fwdNm, mkConst invNm, mkConst chkNm]
  let stateSzE := mkApp (mkConst ``QType.size) (mkConst ``BioBdmaState.qtype)
  let finN := mkApp (mkConst ``Fin) stateSzE
  addDeclHB <| .defnDecl
    { name := rmapNm, levelParams := [], type := ← mkArrow finN finN, value := rmapVal
    , hints := .abbrev, safety := .safe }
  let bijVal := mkAppN (mkConst ``PackedPerm16k.bijectiveRMap_of_checkedPerm)
    #[nE, mkConst fwdNm, mkConst invNm, mkConst chkNm]
  let bijTy := mkApp2 (mkConst ``BijectiveRMap) stateSzE (mkConst rmapNm)
  addDeclHB <| .defnDecl
    { name := bijNm, levelParams := [], type := bijTy, value := bijVal
    , hints := .regular 0, safety := .safe }
  return (mkConst rmapNm, mkConst bijNm, mkConst fwdNm, mkConst invNm, mkConst chkNm)

/-! ## 2. Phased Live-Silicon Span-Anchored `BioZeroGapCert` Pipeline (Phases 1–5) -/

private structure Phase1State where
  t0      : Nat
  tSha    : Nat
  nlBytes : ByteArray

private structure Phase2State where
  lowered    : LoweredBioModule
  fullRMap   : RMap
  piAl       : BioPiAlignment
  poAl       : BioPoAlignment
  rmapC      : Lean.Expr
  bijC       : Lean.Expr
  rmapFwdC   : Lean.Expr
  rmapInvC   : Lean.Expr
  rmapChkC   : Lean.Expr
  elabWireBA : ByteArray
  elagWire   : ElabAigWire
  gImplRaw   : AigerSeq
  hElabPost  : Lean.Expr
  hVspPost   : Lean.Expr
  tElabAig   : Nat

private structure MulLaneData where
  gGold   : AigerSeq
  gImpl   : AigerSeq
  gGoldP  : AigerSeq
  gImplP  : AigerSeq
  fwdPerm : Array Nat
  invPerm : Array Nat
  gAigBA  : ByteArray
  gArtBA  : ByteArray
  iAigBA  : ByteArray
  iArtBA  : ByteArray
  bvpBA   : ByteArray

private structure Phase3State where
  gGold        : AigerSeq
  pkgBA        : ByteArray
  mwwBA        : ByteArray
  emapBA       : ByteArray
  bundle       : FullMiterTrimBundle
  hSh47        : bundle.shards.size = 47
  shellTw      : TrimShardWitness
  goldCutBA    : ByteArray
  implCutBA    : ByteArray
  cutsAndSubBA : ByteArray
  bvpLanesBA   : ByteArray
  linkWitBA    : ByteArray
  mulLanes     : Array MulLaneData
  brTieTw      : TrimShardWitness
  mutTw        : TrimShardWitness
  mutHintsBA   : ByteArray
  tGoldMs      : Nat
  tPrep        : Nat

private structure Phase4State where
  hModWordPost  : Lean.Expr
  hEmapPost     : Lean.Expr
  trimPrfs      : Array Lean.Expr
  hCoverPost    : Lean.Expr
  hGoldCutPost  : Lean.Expr
  hImplCutPost  : Lean.Expr
  hMulLinkPost  : Lean.Expr
  cecPrfs       : Array Lean.Expr
  hShellCecPost : Lean.Expr
  arPostPrfs    : Array Lean.Expr
  tBound        : Nat
  tCover        : Nat
  tMulCut       : Nat
  tCec          : Nat
  tAr           : Nat

/-- Phase 1: Fail-closed locate + verified x86-64 SHA-256 attestation of `bio_netlist_redacted.v`.
-/
private def phase1AttestNetlistSha256 : MetaM Phase1State := do
  let t0 ← IO.monoMsNow
  let nlPath ← bioNetlistPath
  let nlBytes ← IO.FS.readBinFile nlPath
  if isPlaceholderBytes nlBytes then
    throwError "BioLiveWholeBlock: refusing to run on in-repo placeholder `{nlPath}`"
  unless nlBytes.size == bioNetlistSize do
    throwError "BioLiveWholeBlock: size mismatch {nlBytes.size} != {bioNetlistSize}"
  declareAttestedBioSha256 "BioLiveWholeBlock" liveNs nlBytes ``bioNetlistSha256Bytes
    bioNetlistSha256Bytes ``bioSha256Digest_eq_of_runExecPost
  let tSha := (← IO.monoMsNow) - t0
  IO.println s!"  [Phase 1] SHA-256 attested in {tSha} ms"
  return { t0, tSha, nlBytes }

/-- Phase 2: Elaborate `11,849`-FF `bio_bdma` + kernel `BijectiveRMap 11849` + `ELAG` + `VSP1`. -/
private def phase2ElabAndAttestFrontend (st1 : Phase1State) : MetaM Phase2State := do
  let rawDesign ← IO.ofExcept <| parseDesign (String.fromUTF8! st1.nlBytes)
  let (classified, _, _) ← IO.ofExcept <| classifyBioDesign rawDesign true
  let some rawTop := rawDesign.findModule? bioTopModName
    | throwError "BioLiveWholeBlock: top module `{bioTopModName}` not found"
  let cfg := bioTopHarnessCfg rawTop true true false
  let lowered ← IO.ofExcept <| lowerBioSubmoduleFromDesign rawDesign classified bioTopModName cfg
  let (_, rmBase) ← IO.ofExcept <| buildBio11849RMap lowered.report
  let piAl ← IO.ofExcept <|
    buildBioPiAlignment lowered.elabBase lowered.domains lowered.piBitKeysMsb
  let poAl ← IO.ofExcept <| buildBioPoAlignment lowered.poBitKeysMsb
  if !poAl.unexpectedImplPos.isEmpty || poAl.mappedGoldPoCount != 1297 ||
      poAl.bridgeFuncTieOffs.size != 135 || poAl.excludedBridgeNonFuncCount != 31 then
    throwError "BioLiveWholeBlock: PO/bridge tie-off alignment check failed"
  let funcTies := piAl.goldPiConsts.filter fun (k, _) => k == 1031 || k == 1032 || k == 1038
  unless funcTies.length == 3 do
    throwError "BioLiveWholeBlock: expected 3 DFT/BIST ties, got {funcTies.length}"
  let fullRMap : RMap := { rmBase with piConsts := funcTies }
  unless checkBijectivePermRMap fullRMap 11849 do
    throwError "BioLiveWholeBlock: checkBijectivePermRMap(11849) failed"
  let (rmapC, bijC, rmapFwdC, rmapInvC, rmapChkC) ←
    declareKernelBijectiveRMap11849 liveNs fullRMap
  let tElab0 ← IO.monoMsNow
  let (gImplRaw, elagWire) ← IO.ofExcept <| emitElabAigWitness lowered.elabNet
  let elabWireBA := fastEncodeElabAigWireBA elagWire
  let (elabRes, hElabPost) ← Core.withCurrHeartbeats <|
    LeanQbe.Attest.runExec (mkConst ``elabAigCheckProc) #[elabWireBA] {}
  unless elabRes.rc == 1 do
    throwError "BioLiveWholeBlock: elabAigCheckProc returned rc={elabRes.rc} (expected 1)"
  let (elabSbs, elabOutsE) ← Core.withCurrHeartbeats <| destructNativePost hElabPost 1
  let elabSb := elabSbs[0]!
  let elabBytesNm := liveNs ++ `elabAigWire_bytes
  addDeclHB <| .defnDecl
    { name := elabBytesNm, levelParams := [], type := mkConst ``SizedBytes, value := elabSb
    , hints := .regular 0, safety := .safe }
  let elabThmTy ← mkEq
    (mkApp (mkConst ``checkElabAigWire) (mkApp (mkConst ``SizedBytes.toList) (mkConst elabBytesNm)))
    (mkConst ``Bool.true)
  addDeclHB <| .thmDecl
    { name := liveNs ++ `elab_aig_11849_verified, levelParams := []
    , type := elabThmTy
    , value := mkApp3 (mkConst ``checkElabAigWire_of_runExecPost) elabSb elabOutsE hElabPost }
  let vspBA ← IO.ofExcept <|
    emitElabVerilogSpanWitnessBA st1.nlBytes lowered.elabNet elagWire elabWireBA
  let (vspRes, hVspPost) ← Core.withCurrHeartbeats <| LeanQbe.Attest.runExec
    (mkConst ``verilogSpanCheckProc) #[st1.nlBytes, elabWireBA, vspBA] {}
  unless vspRes.rc == 1 do
    throwError "BioLiveWholeBlock: verilogSpanCheckProc returned rc={vspRes.rc} (expected 1)"
  let tElabAig := (← IO.monoMsNow) - tElab0
  IO.println s!"  [Phase 2] Elab + BijectiveRMap 11849 + ELAG + VSP1 OK in {tElabAig} ms"
  return {
    lowered, fullRMap, piAl, poAl, rmapC, bijC, rmapFwdC, rmapInvC, rmapChkC,
    elabWireBA, elagWire, gImplRaw, hElabPost, hVspPost, tElabAig
  }

/-- Phase 3: Lower Gold `qBioBdmaSiliconWrap` (`59` modular fns) + `MWW1` + `EMAP` + `47` shards +
`po_bridge_tieoffs_135` + live mutant `mut_po_irq0`. -/
private def phase3PrepareWitnesses (st1 : Phase1State) (st2 : Phase2State) : MetaM Phase3State := do
  let poIdxs : Array Nat := Array.range 1297
  let mut poMap : Array Nat := Array.mkEmpty 1297
  for j in [0:1297] do
    let some implPo := st2.poAl.goldPoToImplPo.getD j none
      | throwError "BioLiveWholeBlock: missing impl PO for Gold PO {j}"
    poMap := poMap.push implPo
  let pkgBA := encodeModWordPkgBA bioBdmaModWordPkg
  let tGold0 ← IO.monoMsNow
  let (gGold, mwwBA) ← IO.ofExcept <| buildBaochipModWordToMiterWitnessBA bioBdmaModWordPkg
    BioBdmaSiliconWrapIn.qtype.size BioBdmaState.qtype.size BioBdmaOut.qtype.size
    {} st2.fullRMap poIdxs
  let tGoldMs := (← IO.monoMsNow) - tGold0
  let gImpl ← IO.ofExcept <| remapImplAigerToGoldIo st2.gImplRaw gGold.I gGold.O
    st2.piAl.implPiToGoldPi st2.poAl.goldPoToImplPo st2.lowered.piBitKeysMsb
    st2.lowered.domains.size
  let (nonMulShards, poShards, mulShard) ← IO.ofExcept <| buildBioWave3CecShards st2.fullRMap
  let all47Specs := nonMulShards ++ poShards ++ #[mulShard]
  let bundle ← IO.ofExcept <| buildFullMiterAndTrimShards gGold gImpl st2.fullRMap all47Specs
  if hSh : bundle.shards.size != 47 then
    throwError "BioLiveWholeBlock: expected 47 trimmed shards, got {bundle.shards.size}"
  else
  have hSh47 : bundle.shards.size = 47 := by simpa using hSh
  let (_, emapBA) ← IO.ofExcept <| emitElabToMiterWitnessFromRemapBA
    st2.elagWire gImpl bundle.origProb gGold.I st2.piAl.implPiToGoldPi st2.fullRMap poMap gGold.A
  -- Prepare Shard 47 (`mul_rd_ff_256`, 4 x 64 = 256 FFs): MulCut v2 + shell + 4 ARiSCA lanes
  let mut mulGoldIdxs : Array Nat := Array.mkEmpty 256
  for c in [0:4] do
    let idxs ← IO.ofExcept <|
      selectPathRangeIndices BioBdmaState.qtype ["cores", toString c, "pcpi_mul", "rd"]
    mulGoldIdxs := mulGoldIdxs ++ idxs
  let mulImplIdxs ← IO.ofExcept <| goldLatchesToImplLatches st2.fullRMap 11849 mulGoldIdxs
  let (gGoldShell, gGoldLanes) ← IO.ofExcept <| buildGoldMulShellAndLanes gGold mulGoldIdxs
  let (gImplShell, gImplLanes) ← IO.ofExcept <|
    buildImplMulShellAndLanes st2.lowered.elabNet gGold.I gGold.O
      st2.piAl.implPiToGoldPi st2.poAl.goldPoToImplPo mulImplIdxs st2.fullRMap
      (fun gRaw nI nO piM poM =>
        remapImplAigerToGoldIo gRaw nI nO piM poM
          st2.lowered.piBitKeysMsb st2.lowered.domains.size)
  let mul47Tw := bundle.shards[46]'(by rw [hSh47]; decide)
  let (pG, goldCutBA, pI, implCutBA) ← IO.ofExcept <|
    NativeWitnessEmit.buildMulCutWitnessOnSubProb gGold gImpl gGoldShell gGoldLanes
      gImplShell gImplLanes st2.fullRMap mulImplIdxs mul47Tw.subProb
  let (shellOrigProb, shellOutsArr, shellLatchOutIdx) ←
    IO.ofExcept <| NativeWitnessEmit.fastBuildStepMiterProb gGoldShell gImplShell st2.fullRMap
  let shellOutIdxs := mulImplIdxs.filterMap fun u => shellLatchOutIdx.getD u none
  let shellTw ← IO.ofExcept <|
    trimCecProbShard "mul_rd_256_shell" shellOrigProb shellOutsArr shellOutIdxs
  let certDir ← resolveCertDir "BioLiveWholeBlock" "bio_w3_wholeblock_mul_certs"
  let mut bvpBatch : Array ByteArray := Array.mkEmpty 4
  let mut laneSlices : Array (Nat × Nat) := Array.mkEmpty 4
  let mut mulLanes : Array MulLaneData := Array.mkEmpty 4
  for c in [0:4] do
    let lo := 64 * c
    laneSlices := laneSlices.push (lo, 64)
    let lanePoIdxs := (Array.range 64).map (· + lo)
    let lSp ← IO.ofExcept <| slicePairCoiComb gGoldLanes gImplLanes st2.fullRMap #[] lanePoIdxs
    if lSp.gGold.I != 66 || lSp.gImpl.I != 66 || lSp.gGold.O != 64 || lSp.gImpl.O != 64 then
      throwError "BioLiveWholeBlock: unexpected mul lane {c} dims"
    let some ws := encodeAigPairToBvp1 lSp.gGold lSp.gImpl
      | throwError "BioLiveWholeBlock: encodeAigPairToBvp1 failed on mul lane {c}"
    let bvpBA := wordsToByteArrayLE ws
    bvpBatch := bvpBatch.push bvpBA
    let (fwdPerm, invPerm) ← IO.ofExcept <| findMul33PiPerm lSp.gGold
    let gGoldP := permuteAigPis invPerm lSp.gGold
    let gImplP := permuteAigPis invPerm lSp.gImpl
    let (gAigBA, gArtBA) ←
      ensureScratchSpec1Cert "BioLiveWholeBlock" certDir s!"wb_gold_mul{c}_p" gGoldP
    let (iAigBA, iArtBA) ←
      ensureScratchSpec1Cert "BioLiveWholeBlock" certDir s!"wb_impl_mul{c}_p" gImplP
    mulLanes := mulLanes.push
      { gGold := lSp.gGold, gImpl := lSp.gImpl, gGoldP, gImplP, fwdPerm, invPerm
      , gAigBA, gArtBA, iAigBA, iArtBA, bvpBA }
  let (cutsAndSubBA, bvpLanesBA, linkWitBA) ← IO.ofExcept <|
    NativeWitnessEmit.buildMulCutLinkWitness gGold gImpl gGoldLanes gImplLanes st2.fullRMap
      mul47Tw shellTw pG pI goldCutBA implCutBA laneSlices bvpBatch
  let brTieProb ← IO.ofExcept <|
    buildBridgeTieOffCecProb st2.gImplRaw st2.poAl.bridgeFuncTieOffs
  let brTieOuts := brTieProb.outs.toArray
  let brTieTw ← IO.ofExcept <|
    trimCecProbShard "po_bridge_tieoffs_135" brTieProb brTieOuts (Array.range brTieOuts.size)
  let some irqIdx := (buildPathBitIndexMap BioBdmaOut.qtype).get? (["irq"], 0)
    | throwError "BioLiveWholeBlock: missing irq[0] in BioBdmaOut"
  let gGoldMut : AigerSeq :=
    { gGold with outs := gGold.outs.set! irqIdx (gGold.outs.getD irqIdx 0 ^^^ 1) }
  let (mutProb, mutOutsArr, _) ← IO.ofExcept <| fastBuildStepMiterProb gGoldMut gImpl st2.fullRMap
  let mutTw ← IO.ofExcept <| trimCecProbShard "mut_po_irq0" mutProb mutOutsArr #[irqIdx]
  let some mutHintsBA := findMutantCexHints mutTw.subProb
    | throwError "BioLiveWholeBlock: could not find CEX hint for mut_po_irq0"
  let tPrep := (← IO.monoMsNow) - st1.t0
  IO.println <| s!"  [Phase 3] Gold W2AG (A={gGold.A}) + 47 shards + MulCut + EMAP + mut OK " ++
    s!"({tPrep} ms)"
  return {
    gGold, pkgBA, mwwBA, emapBA, bundle, hSh47, shellTw, goldCutBA, implCutBA,
    cutsAndSubBA, bvpLanesBA, linkWitBA, mulLanes, brTieTw, mutTw, mutHintsBA, tGoldMs, tPrep
  }

/-- Phase 4: Execute verified x86-64 JIT checkers (`MWW1`, `EMAP`, `47 × trimWitnessProc`,
`maskCoverProc`, `2 × aigCutSubstCheckProc`, `mulCutLinkCheckProc`, `46 × non-mul + 1 × shell +
1 × bridge tie-offs + 1 × mutant cecProc`, `8 × ariscaProc`). -/
private def phase4RunJitChecks (st2 : Phase2State) (st3 : Phase3State) : MetaM Phase4State := do
  let tBound0 ← IO.monoMsNow
  let (mwRes, hModWordPost) ← Core.withCurrHeartbeats <| LeanQbe.Attest.runExec
    (mkConst ``modWordToMiterCheckProc) #[st3.pkgBA, st3.bundle.origCec2BA, st3.mwwBA] {}
  unless mwRes.rc == 1 do
    throwError "BioLiveWholeBlock: modWordToMiterCheckProc returned rc={mwRes.rc} (expected 1)"
  let (emapRes, hEmapPost) ← Core.withCurrHeartbeats <| LeanQbe.Attest.runExec
    (mkConst ``elabToMiterCheckProc) #[st2.elabWireBA, st3.bundle.origCec2BA, st3.emapBA] {}
  unless emapRes.rc == 1 do
    throwError "BioLiveWholeBlock: elabToMiterCheckProc returned rc={emapRes.rc} (expected 1)"
  let tBound := (← IO.monoMsNow) - tBound0
  let tCover0 ← IO.monoMsNow
  let trimBatch := st3.bundle.shards.map fun tw =>
    #[st3.bundle.origCec2BA, tw.subCec2BA, tw.witBA]
  let trimResults ← Core.withCurrHeartbeats <|
    LeanQbe.Attest.runExecBatch (mkConst ``trimWitnessProc) trimBatch {}
  let mut trimPrfs : Array Lean.Expr := Array.mkEmpty 47
  for i in [0:47] do
    unless (trimResults[i]!).1.rc == 1 do
      throwError "BioLiveWholeBlock: trimWitnessProc shard {i} rc={(trimResults[i]!).1.rc}"
    trimPrfs := trimPrfs.push (trimResults[i]!).2
  let (covRes, hCoverPost) ← Core.withCurrHeartbeats <| LeanQbe.Attest.runExec
    (mkApp (mkConst ``maskCoverProc) (mkNatLit maskCoverCapBio)) #[st3.bundle.coverBA] {}
  unless covRes.rc == 1 do
    throwError "BioLiveWholeBlock: maskCoverProc returned rc={covRes.rc} (expected 1)"
  let tCover := (← IO.monoMsNow) - tCover0
  let tCut0 ← IO.monoMsNow
  let cutResults ← Core.withCurrHeartbeats <| LeanQbe.Attest.runExecBatch
    (mkConst ``aigCutSubstCheckProc) #[#[st3.goldCutBA], #[st3.implCutBA]] {}
  for i in [0:2] do
    unless (cutResults[i]!).1.rc == 1 do
      throwError "BioLiveWholeBlock: aigCutSubstCheckProc {i} rc={(cutResults[i]!).1.rc}"
  let hGoldCutPost := (cutResults[0]!).2
  let hImplCutPost := (cutResults[1]!).2
  let (linkRes, hMulLinkPost) ← Core.withCurrHeartbeats <| LeanQbe.Attest.runExec
    (mkConst ``mulCutLinkCheckProc) #[st3.cutsAndSubBA, st3.bvpLanesBA, st3.linkWitBA] {}
  unless linkRes.rc == 1 do
    throwError "BioLiveWholeBlock: mulCutLinkCheckProc returned rc={linkRes.rc} (expected 1)"
  let tMulCut := (← IO.monoMsNow) - tCut0
  let tCec0 ← IO.monoMsNow
  let mut cecBatch : Array (Array ByteArray) := Array.mkEmpty 49
  let mut cecWant : Array UInt64 := Array.mkEmpty 49
  for i in [0:46] do
    if hlt : i < st3.bundle.shards.size then
      cecBatch := cecBatch.push #[(st3.bundle.shards[i]'hlt).subCec2BA, ByteArray.empty]
      cecWant := cecWant.push 20
  cecBatch := cecBatch.push #[st3.brTieTw.subCec2BA, ByteArray.empty]
  cecWant := cecWant.push 20
  cecBatch := cecBatch.push #[st3.mutTw.subCec2BA, st3.mutHintsBA]
  cecWant := cecWant.push 10
  cecBatch := cecBatch.push #[st3.shellTw.subCec2BA, ByteArray.empty]
  cecWant := cecWant.push 20
  let cecProcE := mkApp (mkConst ``cecProc) (mkNatLit cecWorkCapBio)
  let cecResults ← Core.withCurrHeartbeats <| LeanQbe.Attest.runExecBatch cecProcE cecBatch {}
  let mut cecPrfs : Array Lean.Expr := Array.mkEmpty 48
  for i in [0:49] do
    let got := (cecResults[i]!).1.rc; let want := cecWant[i]!
    unless got == want do
      throwError "BioLiveWholeBlock: cecProc item {i} returned rc={got} (expected {want})"
    if i < 48 then cecPrfs := cecPrfs.push (cecResults[i]!).2
  let hShellCecPost := (cecResults[48]!).2
  let tCec := (← IO.monoMsNow) - tCec0
  let tAr0 ← IO.monoMsNow
  let mut arBatch : Array (Array ByteArray) := Array.mkEmpty 8
  for lane in st3.mulLanes do
    arBatch := arBatch.push #[lane.gAigBA, lane.gArtBA]
    arBatch := arBatch.push #[lane.iAigBA, lane.iArtBA]
  let arProcE := mkApp (mkConst ``ariscaProc) (mkNatLit ariscaWorkCapBio)
  let arResults ← Core.withCurrHeartbeats <| LeanQbe.Attest.runExecBatch arProcE arBatch {}
  let mut arPostPrfs : Array Lean.Expr := Array.mkEmpty 8
  for i in [0:8] do
    let got := (arResults[i]!).1.rc
    unless got == 20 do
      throwError "BioLiveWholeBlock: ariscaProc item {i} returned rc={got} (expected 20)"
    arPostPrfs := arPostPrfs.push (arResults[i]!).2
  let tAr := (← IO.monoMsNow) - tAr0
  IO.println <| s!"  [Phase 4] JIT checks OK: bound={tBound}ms cover={tCover}ms " ++
    s!"mulCut={tMulCut}ms cec={tCec}ms arisca={tAr}ms"
  return {
    hModWordPost, hEmapPost, trimPrfs, hCoverPost, hGoldCutPost, hImplCutPost, hMulLinkPost,
    cecPrfs, hShellCecPost, arPostPrfs, tBound, tCover, tMulCut, tCec, tAr
  }

/-! ## 3. Phase 5: Symbolic `SizedBytes` Slice Assembly & Ground Theorem Declaration -/

/-- Assemble the `LiveMulCutSbBundle` for Shard 47 (`mul_rd_ff_256`, `4 × 64 = 256` FFs) via
verified x86-64 `aigCutSubstCheckProc` × `2` + `mulCutLinkCheckProc` `MCL1` + shell `cecProc` +
`ariscaProc` (`spec = 1`) × `8` + `BioZeroGapCore.bvp1_unsat_of_ariscaSpec1_fast`. -/
private def buildBioMulCutBundle (ns : Name) (st3 : Phase3State) (st4 : Phase4State)
    (mulTriple mulSubSb : Lean.Expr) : MetaM Lean.Expr := do
  let sbTy := mkConst ``SizedBytes
  let natTy := mkConst ``Nat
  let boolTy := mkConst ``Bool
  let u32Ty := mkConst ``UInt32
  let optSbTy := mkApp (mkConst ``Option [.zero]) sbTy
  let p32 := mkNatLit (2 ^ 32)
  let (gCutSbs, oG) ← destructNativePost st4.hGoldCutPost 1
  let (iCutSbs, oI) ← destructNativePost st4.hImplCutPost 1
  let (lnkSbs, oL) ← destructNativePost st4.hMulLinkPost 3
  let (shSbs, oShell) ← destructNativePost st4.hShellCecPost 2
  let goldCutSb := gCutSbs[0]!; let implCutSb := iCutSbs[0]!
  let cutsAndSubSb := lnkSbs[0]!; let bvpLanesSb := lnkSbs[1]!; let linkWitSb := lnkSbs[2]!
  let shellSb := shSbs[0]!; let shellHintsSb := shSbs[1]!
  let oneU32 ← mkNumeral u32Ty 1
  let mut bvpSbs : Array Lean.Expr := Array.mkEmpty 4
  let mut laneUnsatPrfs : Array Lean.Expr := Array.mkEmpty 4
  for c in [0:4] do
    let some lane := st3.mulLanes[c]? | throwError "BioLiveWholeBlock: missing mulLane {c}"
    let gGoldNm := ns ++ Name.mkSimple s!"_mulGoldCone_{c}"
    let gImplNm := ns ++ Name.mkSimple s!"_mulImplCone_{c}"
    let gGoldPNm := ns ++ Name.mkSimple s!"_mulGoldPerm_{c}"
    let gImplPNm := ns ++ Name.mkSimple s!"_mulImplPerm_{c}"
    let fwdNm := ns ++ Name.mkSimple s!"_mulFwdPerm_{c}"
    let invNm := ns ++ Name.mkSimple s!"_mulInvPerm_{c}"
    let natArrTy := mkApp (mkConst ``Array [.zero]) natTy
    addDeclHB <| .defnDecl
      { name := gGoldNm, levelParams := [], type := mkConst ``AigerSeq
      , value := ← mkCombAigerSeqExpr lane.gGold, hints := .regular 0, safety := .safe }
    addDeclHB <| .defnDecl
      { name := gImplNm, levelParams := [], type := mkConst ``AigerSeq
      , value := ← mkCombAigerSeqExpr lane.gImpl, hints := .regular 0, safety := .safe }
    addDeclHB <| .defnDecl
      { name := gGoldPNm, levelParams := [], type := mkConst ``AigerSeq
      , value := ← mkCombAigerSeqExpr lane.gGoldP, hints := .regular 0, safety := .safe }
    addDeclHB <| .defnDecl
      { name := gImplPNm, levelParams := [], type := mkConst ``AigerSeq
      , value := ← mkCombAigerSeqExpr lane.gImplP, hints := .regular 0, safety := .safe }
    addDeclHB <| .defnDecl
      { name := fwdNm, levelParams := [], type := natArrTy
      , value := mkNatArrExpr lane.fwdPerm, hints := .regular 0, safety := .safe }
    addDeclHB <| .defnDecl
      { name := invNm, levelParams := [], type := natArrTy
      , value := mkNatArrExpr lane.invPerm, hints := .regular 0, safety := .safe }
    let gGoldC := mkConst gGoldNm; let gImplC := mkConst gImplNm
    let gGoldPC := mkConst gGoldPNm; let gImplPC := mkConst gImplPNm
    let fwdC := mkConst fwdNm; let invC := mkConst invNm
    let hPostG := st4.arPostPrfs[2 * c]!
    let hPostI := st4.arPostPrfs[2 * c + 1]!
    let (arGSbs, oArG) ← destructNativePost hPostG 2
    let (arISbs, oArI) ← destructNativePost hPostI 2
    let aigSbG := arGSbs[0]!; let artSbG := arGSbs[1]!
    let aigSbI := arISbs[0]!; let artSbI := arISbs[1]!
    let bvpSb := mkSbLit lane.bvpBA
    bvpSbs := bvpSbs.push bvpSb
    let hWfG := mkDefEqRefl boolTy (mkApp (mkConst ``checkCombAigerWf) gGoldC) (mkConst ``Bool.true)
    let hWfI := mkDefEqRefl boolTy (mkApp (mkConst ``checkCombAigerWf) gImplC) (mkConst ``Bool.true)
    let hWfGp := mkDefEqRefl boolTy
      (mkApp (mkConst ``checkCombAigerWf) gGoldPC) (mkConst ``Bool.true)
    let hWfIp := mkDefEqRefl boolTy
      (mkApp (mkConst ``checkCombAigerWf) gImplPC) (mkConst ``Bool.true)
    let hEqGp := mkDefEqRefl boolTy
      (mkApp3 (mkConst ``checkPermuteAigPis) invC gGoldC gGoldPC) (mkConst ``Bool.true)
    let hEqIp := mkDefEqRefl boolTy
      (mkApp3 (mkConst ``checkPermuteAigPis) invC gImplC gImplPC) (mkConst ``Bool.true)
    let hPermChk := mkDefEqRefl boolTy
      (mkApp3 (mkConst ``checkPiPermInv) (mkApp (mkConst ``AigerSeq.I) gGoldC) fwdC invC)
      (mkConst ``Bool.true)
    let hIEq := mkDefEqRefl natTy
      (mkApp (mkConst ``AigerSeq.I) gGoldC) (mkApp (mkConst ``AigerSeq.I) gImplC)
    let hOEq := mkDefEqRefl natTy
      (mkApp (mkConst ``AigerSeq.O) gGoldC) (mkApp (mkConst ``AigerSeq.O) gImplC)
    let hOLt ← mkDecideProof (← mkLt (mkApp (mkConst ``AigerSeq.O) gGoldC) p32)
    let hEncG := mkDefEqRefl sbTy (mkApp (mkConst ``encodeAigerSeqSizedFast) gGoldPC) aigSbG
    let hEncI := mkDefEqRefl sbTy (mkApp (mkConst ``encodeAigerSeqSizedFast) gImplPC) aigSbI
    let hEncBvp := mkDefEqRefl optSbTy
      (mkApp2 (mkConst ``encodeAigPairToBvp1SbFast) gGoldC gImplC)
      (mkApp2 (mkConst ``Option.some [.zero]) sbTy bvpSb)
    let hArtLenG ← mkDecideProof (← mkLe (mkNatLit 12) (mkApp (mkConst ``SizedBytes.len) artSbG))
    let hArtLenI ← mkDecideProof (← mkLe (mkNatLit 12) (mkApp (mkConst ``SizedBytes.len) artSbI))
    let hSpecG := mkDefEqRefl u32Ty (mkApp2 (mkConst ``sbWord32) artSbG (mkNatLit 2)) oneU32
    let hSpecI := mkDefEqRefl u32Ty (mkApp2 (mkConst ``sbWord32) artSbI (mkNatLit 2)) oneU32
    let lanePrf ← addCheckedThm ns s!"mulLaneUnsat_{c}" <|
      mkAppN (mkConst ``bvp1_unsat_of_ariscaSpec1_perm_fast)
        #[ mkNatLit ariscaWorkCapBio, mkNatLit ariscaWorkCapBio
         , gGoldC, gImplC, gGoldPC, gImplPC, fwdC, invC
         , aigSbG, artSbG, aigSbI, artSbI, bvpSb, oArG, oArI
         , hWfG, hWfI, hWfGp, hWfIp, hEqGp, hEqIp, hPermChk
         , hIEq, hOEq, hOLt
         , mkBltLen aigSbG, mkBltLen aigSbI, mkBltLen bvpSb
         , hEncG, hEncI, hEncBvp, hArtLenG, hArtLenI, hSpecG, hSpecI, hPostG, hPostI ]
    laneUnsatPrfs := laneUnsatPrfs.push lanePrf
  let (arListE, hAriscaAll) ← buildListForallGen sbTy bvpSbs laneUnsatPrfs fun sbF => do
    withLocalDeclD `prog (mkConst ``BVProgInit.BVLogicalExpr) fun pF => do
      let parseTy ← mkEq
        (mkApp (mkConst ``BVProgInit.parse) (mkApp (mkConst ``SizedBytes.toList) sbF))
        (mkApp2 (mkConst ``Option.some [.zero]) (mkConst ``BVProgInit.BVLogicalExpr) pF)
      mkForallFVars #[pF] (mkForall `hP .default parseTy
        (mkApp (mkConst ``BVProgInit.BVLogicalExpr.Unsat) pF))
  let hAriscaAll ← addCheckedThm ns "mulAriscaAll" hAriscaAll
  let mf ← buildMulCutFramingProofs ns "mul_" mulSubSb shellSb goldCutSb implCutSb
    cutsAndSubSb bvpLanesSb arListE bvpSbs
  let hShellEquiv ← addCheckedThm ns "mulShellEquiv" <|
    mkAppN (mkConst ``miterEquiv_of_cecRunExecPost)
      #[mkNatLit cecWorkCapBio, shellSb, shellHintsSb, oShell, st4.hShellCecPost]
  let bundleVal := mkAppN (mkConst ``LiveMulCutSbBundle.mk)
    #[ mulTriple, goldCutSb, implCutSb, shellSb, cutsAndSubSb, bvpLanesSb, linkWitSb, arListE
     , oG, oI, oL, mf.hBufLens, mf.hCutsValid, mf.hCutsFrame, mf.hLanesFrame
     , st4.hGoldCutPost, st4.hImplCutPost, st4.hMulLinkPost, hShellEquiv, hAriscaAll ]
  let bNm := ns ++ `_mulRd256_bundle
  addDeclHB <| .defnDecl
    { name := bNm, levelParams := [], type := mkConst ``LiveMulCutSbBundle
    , value := bundleVal, hints := .abbrev, safety := .safe }
  return mkConst bNm

/-- Phase 5: Assemble `SizedBytes` boundary + Shard 47 `LiveMulCutSbBundle` proofs and declare
unconditional `Live.bio_silicon_verified`, `Live.bio_silicon_inherits_all_top_props`, alias
`Live.bio_silicon_inherits_top_props`, standalone `Live.po_bridge_tieoffs_135_unsat_post`, and
`Live.mut_po_irq0_sat_post`. -/
private def phase5DeclareZeroGapCerts (st1 : Phase1State) (st2 : Phase2State)
    (st3 : Phase3State) (st4 : Phase4State) : MetaM Unit := do
  let stateSzE := mkApp (mkConst ``QType.size) (mkConst ``BioBdmaState.qtype)
  let inSzE := mkApp (mkConst ``QType.size) (mkConst ``BioBdmaSiliconWrapIn.qtype)
  let outSzE := mkApp (mkConst ``QType.size) (mkConst ``BioBdmaOut.qtype)
  let (invMaskC, invBitC) ← declareInvBitDefs liveNs stateSzE (packInvBitMask st2.fullRMap)
  let (covSbs, oCov) ← destructNativePost st4.hCoverPost 1
  let (mwSbs, oW) ← destructNativePost st4.hModWordPost 3
  let (elabSbs, oE) ← destructNativePost st2.hElabPost 1
  let (emapSbs, oM) ← destructNativePost st4.hEmapPost 3
  let (vspSbs, oV) ← destructNativePost st2.hVspPost 3
  let coverSb := covSbs[0]!
  let pkgC := mwSbs[0]!; let origC := mwSbs[1]!; let wordWitC := mwSbs[2]!
  let elabC := elabSbs[0]!; let emapC := emapSbs[2]!
  let nlC := vspSbs[0]!; let vspC := vspSbs[2]!
  let nlSbC := mkConst (liveNs ++ `bioNetlist_bytes)
  let elabSbC := mkConst (liveNs ++ `elabAigWire_bytes)
  let hBioShaC ← transportSha256Eq liveNs "bioShaC" nlSbC nlC
    (mkConst (liveNs ++ `bioNetlist_sha256_verified))
  let hPkgEq ← Core.withCurrHeartbeats <| buildModWordPkgEqProof "BioLiveWholeBlock" liveNs
    ``bioBdmaModWordPkg bioBdmaModWordPkg.fns ``ZeroGapSlice.encodeModWordPkgHdrSized
    ``bioBdmaQuartzPkgSb_eq_of_fnLits pkgC
  IO.println "  [Phase 5a] pkgEq (59 W2AG fns) OK"
  let mkSplitData (i : Nat) : MetaM LiveShardSplitData := do
    let some tw := st3.bundle.shards[i]?
      | throwError "BioLiveWholeBlock: missing trimmed shard {i}"
    return { subCec2BA := tw.subCec2BA, origIdxBA := encodeU32ArrayBA tw.origIdx
           , outIdxsBA := encodeU32ArrayBA tw.outIdx, hTrimPost := st4.trimPrfs[i]! }
  let mut nonMulShards : Array LiveShardSplitData := Array.mkEmpty 46
  for i in [0:46] do nonMulShards := nonMulShards.push (← mkSplitData i)
  let mulShard ← mkSplitData 46
  let sp ← Core.withCurrHeartbeats <| buildZeroGapShardProofs liveNs cecWorkCapBio
    { sbMod4Lemma := ``sb_toList_len_mod4_eq_zero
    , origIdxLenLemma := ``origIdx_len_eq_of_cecHdr20
    , trimSplitLemma := ``trimWitnessPost_of_sbSplit
    , miterEquivLemma := ``miterEquiv_of_cecRunExecPost }
    st3.bundle.origCec2BA st3.bundle.nOrigOuts st3.bundle.totalCoverEntries
    nonMulShards mulShard (st4.cecPrfs.extract 0 46) origC coverSb
  IO.println "  [Phase 5b] shard proofs (47 trims + 46 CEC + cover) OK"
  let bp ← Core.withCurrHeartbeats <| buildZeroGapBoundaryProofs liveNs
    { inSz := BioBdmaSiliconWrapIn.qtype.size, stateSz := BioBdmaState.qtype.size, nPo := 1297
    , inSzE, stateSzE, outSzE
    , piLitFnName := ``canonicalBioPiLit, poSrcFnName := ``bioOutSrcBit
    , mwwHdrLemma := ``bioMwwHdr_of_split, mwwStOffLemma := ``bioMwwStOff_of_words
    , mwwRootInPiLemma := ``bioMwwRootInPi_of_slice, mwwRootInStLemma := ``bioMwwRootInSt_of_slice
    , mwwPoIdxLemma := ``bioMwwPoIdx_of_slice, mwwRmapLemma := ``bioMwwRmap_of_slice
    , emapPiBndLemma := ``bioEmapPiBnd_of_slice, emapFlopLemma := ``bioEmapFlop_of_slice
    , rmapFwdE := st2.rmapFwdC, rmapInvE := st2.rmapInvC, rmapChkE := st2.rmapChkC
    , mwwBA := st3.mwwBA, emapBA := st3.emapBA }
    invMaskC origC wordWitC emapC sp
  IO.println "  [Phase 5c] boundary slice proofs (MWW1 + EMAP) OK"
  let mulBundleC ← Core.withCurrHeartbeats <|
    buildBioMulCutBundle liveNs st3 st4 sp.mulTriple sp.mulSubSb
  IO.println "  [Phase 5d] Shard 47 MulCut + MCL1 + shell + 4x ARiSCA kernel proofs OK"
  let emapBytesNm := liveNs ++ `emap_bytes
  let vspBytesNm := liveNs ++ `vsp_bytes
  addDeclHB <| .defnDecl
    { name := emapBytesNm, levelParams := [], type := mkConst ``SizedBytes, value := emapC
    , hints := .regular 0, safety := .safe }
  addDeclHB <| .defnDecl
    { name := vspBytesNm, levelParams := [], type := mkConst ``SizedBytes, value := vspC
    , hints := .regular 0, safety := .safe }
  let cutListE := mkApp3 (mkConst ``List.cons [.zero]) (mkConst ``LiveMulCutSbBundle)
    mulBundleC (mkApp (mkConst ``List.nil [.zero]) (mkConst ``LiveMulCutSbBundle))
  let exVal := mkAppN (mkConst ``bio_zero_gap_live)
    #[ mkNatLit maskCoverCapBio, st2.rmapC, invBitC, st2.bijC
     , nlC, elabC, pkgC, origC, emapC, vspC, wordWitC, coverSb
     , hPkgEq
     , sp.origHdr20Sb, sp.origBodySb
     , mkNatLit st3.bundle.nOrigOuts, mkNatLit st3.bundle.totalCoverEntries
     , sp.nonMulListE, cutListE
     , oW, oE, oM, oV, oCov
     , sp.hOrigHdrV, sp.hOrigBodyV, sp.hOrigSplit, sp.hOrigHdrLen, sp.hOrigOutEq
     , sp.hOutValid, sp.hAlign, sp.hOrigIdxLen, sp.hTrimAll, sp.hEntEq, sp.hCovSplit
     , st4.hCoverPost, sp.hNonMulAll
     , st4.hModWordPost, bp.hWordHdr, st2.hElabPost, st4.hEmapPost, st2.hVspPost, hBioShaC
     , bp.hEmapDims, bp.hOrigAVal, bp.hMwwInPi, bp.hMwwInSt, bp.hEmapPiBnd, bp.hEmapFlop
     , bp.hRmapAgree, bp.hPoIdxEq ]
  let exNm := liveNs ++ `zeroGap_exists
  let exTy ← withLocalDeclD `w (mkConst ``ElabAigWire) fun wF =>
    withLocalDeclD `emap (mkConst ``ElabToMiterMap) fun eF => do
      let flEq ← mkEq (mkApp (mkConst ``ElabAigWire.nFlop) wF) stateSzE
      withLocalDeclD `hFlopSz flEq fun hFlF => do
        let p1 ← mkEq (mkApp (mkConst ``parseElabAigWire)
            (mkApp (mkConst ``SizedBytes.toList) elabSbC))
          (mkApp2 (mkConst ``Option.some [.zero]) (mkConst ``ElabAigWire) wF)
        let p2 ← mkEq (mkApp (mkConst ``parseElabToMiterMap)
            (mkApp (mkConst ``SizedBytes.toList) (mkConst emapBytesNm)))
          (mkApp2 (mkConst ``Option.some [.zero]) (mkConst ``ElabToMiterMap) eF)
        let encPi := mkApp3 (mkConst ``encodePhysPiOfEmap)
          (mkConst ``BioBdmaSiliconWrapIn.qtype)
          (mkApp (mkConst ``ElabToMiterMap.piMap) eF)
          (mkApp (mkConst ``ElabAigWire.nPi) wF)
        let cert := mkAppN (mkConst ``BioZeroGapCert)
          #[ mkApp (mkConst ``SizedBytes.toList) nlSbC
           , mkApp (mkConst ``SizedBytes.toList) (mkConst vspBytesNm)
           , wF, mkApp (mkConst ``ElabToMiterMap.poMap) eF
           , hFlF, encPi, st2.rmapC, invBitC ]
        let inner ← mkAppM ``And #[p1, ← mkAppM ``And #[p2, cert]]
        let ex3 ← mkAppM ``Exists #[← mkLambdaFVars #[hFlF] inner]
        let ex2 ← mkAppM ``Exists #[← mkLambdaFVars #[eF] ex3]
        mkAppM ``Exists #[← mkLambdaFVars #[wF] ex2]
  addDeclHB <| .thmDecl { name := exNm, levelParams := [], type := exTy, value := exVal }
  let exC := mkConst exNm
  let wNm := liveNs ++ `siliconWire
  addDeclHB <| .defnDecl
    { name := wNm, levelParams := [], type := mkConst ``ElabAigWire
    , value := ← mkAppM ``Classical.choose #[exC], hints := .regular 0, safety := .safe }
  let exS1 ← mkAppM ``Classical.choose_spec #[exC]
  let emapNm := liveNs ++ `siliconEmap
  addDeclHB <| .defnDecl
    { name := emapNm, levelParams := [], type := mkConst ``ElabToMiterMap
    , value := ← mkAppM ``Classical.choose #[exS1], hints := .regular 0, safety := .safe }
  let exS2 ← mkAppM ``Classical.choose_spec #[exS1]
  let hFlopNm := liveNs ++ `siliconWire_nFlop
  let hFlopTy ← mkEq (mkApp (mkConst ``ElabAigWire.nFlop) (mkConst wNm)) stateSzE
  addDeclHB <| .thmDecl
    { name := hFlopNm, levelParams := [], type := hFlopTy
    , value := ← mkAppM ``Classical.choose #[exS2] }
  let exS3 ← mkAppM ``Classical.choose_spec #[exS2]
  let wParseTy ← mkEq (mkApp (mkConst ``parseElabAigWire)
      (mkApp (mkConst ``SizedBytes.toList) elabSbC))
    (mkApp2 (mkConst ``Option.some [.zero]) (mkConst ``ElabAigWire) (mkConst wNm))
  addDeclHB <| .thmDecl
    { name := liveNs ++ `siliconWire_parse, levelParams := [], type := wParseTy
    , value := ← mkAppM ``And.left #[exS3] }
  let eParseTy ← mkEq (mkApp (mkConst ``parseElabToMiterMap)
      (mkApp (mkConst ``SizedBytes.toList) (mkConst emapBytesNm)))
    (mkApp2 (mkConst ``Option.some [.zero]) (mkConst ``ElabToMiterMap) (mkConst emapNm))
  addDeclHB <| .thmDecl
    { name := liveNs ++ `siliconEmap_parse, levelParams := [], type := eParseTy
    , value := ← mkAppM ``And.left #[← mkAppM ``And.right #[exS3]] }
  let encNm := liveNs ++ `siliconEncodePhysPi
  let encVal := mkApp3 (mkConst ``encodePhysPiOfEmap)
    (mkConst ``BioBdmaSiliconWrapIn.qtype)
    (mkApp (mkConst ``ElabToMiterMap.piMap) (mkConst emapNm))
    (mkApp (mkConst ``ElabAigWire.nPi) (mkConst wNm))
  addDeclHB <| .defnDecl
    { name := encNm, levelParams := [], type := ← inferType encVal
    , value := encVal, hints := .abbrev, safety := .safe }
  let stepNm := liveNs ++ `siliconStep
  let stepVal := mkAppN (mkConst ``siliconStepOfElabWire)
    #[ mkConst ``BioBdmaSiliconWrapIn.qtype, mkConst ``BioBdmaState.qtype, mkNatLit 1297
     , mkConst wNm, mkApp (mkConst ``ElabToMiterMap.poMap) (mkConst emapNm)
     , mkConst hFlopNm, mkConst encNm ]
  addDeclHB <| .defnDecl
    { name := stepNm, levelParams := [], type := ← inferType stepVal
    , value := stepVal, hints := .abbrev, safety := .safe }
  let certNm := liveNs ++ `bio_silicon_verified
  let certTy := mkAppN (mkConst ``BioZeroGapCert)
    #[ mkApp (mkConst ``SizedBytes.toList) nlSbC
     , mkApp (mkConst ``SizedBytes.toList) (mkConst vspBytesNm)
     , mkConst wNm, mkApp (mkConst ``ElabToMiterMap.poMap) (mkConst emapNm)
     , mkConst hFlopNm, mkConst encNm, st2.rmapC, invBitC ]
  let certVal ← mkAppM ``And.right #[← mkAppM ``And.right #[exS3]]
  addDeclHB <| .thmDecl { name := certNm, levelParams := [], type := certTy, value := certVal }
  let allTopNm := liveNs ++ `bio_silicon_inherits_all_top_props
  let allTopTy := mkApp5 (mkConst ``BioSiliconAllTopProps)
    (mkConst ``BioFunctionalPins) (mkConst stepNm) st2.rmapC st2.bijC invBitC
  let allTopVal := mkAppN (mkConst ``bioZeroGapCert_inherits_all_top_props)
    #[ mkApp (mkConst ``SizedBytes.toList) nlSbC
     , mkApp (mkConst ``SizedBytes.toList) (mkConst vspBytesNm)
     , mkConst wNm, mkApp (mkConst ``ElabToMiterMap.poMap) (mkConst emapNm)
     , mkConst hFlopNm, mkConst encNm, st2.rmapC, invBitC
     , st2.bijC, mkConst certNm ]
  addDeclHB <| .thmDecl
    { name := allTopNm, levelParams := [], type := allTopTy, value := allTopVal }
  let topNm := liveNs ++ `bio_silicon_inherits_top_props
  let topTy := mkApp4 (mkConst ``BioSiliconTopProps)
    (mkConst stepNm) st2.rmapC invBitC st2.bijC
  let topVal := mkAppN (mkConst ``bioZeroGapCert_inherits_top_props)
    #[ mkApp (mkConst ``SizedBytes.toList) nlSbC
     , mkApp (mkConst ``SizedBytes.toList) (mkConst vspBytesNm)
     , mkConst wNm, mkApp (mkConst ``ElabToMiterMap.poMap) (mkConst emapNm)
     , mkConst hFlopNm, mkConst encNm, st2.rmapC, invBitC
     , st2.bijC, mkConst certNm ]
  addDeclHB <| .thmDecl { name := topNm, levelParams := [], type := topTy, value := topVal }
  let hBrTie := st4.cecPrfs[46]!
  addDeclHB <| .thmDecl
    { name := liveNs ++ `po_bridge_tieoffs_135_unsat_post, levelParams := []
    , type := ← inferType hBrTie, value := hBrTie }
  let hMut := st4.cecPrfs[47]!
  addDeclHB <| .thmDecl
    { name := liveNs ++ `mut_po_irq0_sat_post, levelParams := []
    , type := ← inferType hMut, value := hMut }
  let imgs ← LeanQbe.Attest.loadedImages; let fms ← LeanQbe.Attest.loadedFlatModules
  IO.println <| s!"BioLiveWholeBlock WHOLE-BLOCK OK: 11,849/11,849 FF + 1,297 POs " ++
    s!"(47/47 shards = 13,146/13,146 outs + standalone 135 bridge tie-offs rc=20 + " ++
    s!"mut_po_irq0 rc=10), imgs={imgs}, flat={fms}, sha={st1.tSha}ms, gold={st3.tGoldMs}ms, " ++
    s!"elabVsp={st2.tElabAig}ms, prep={st3.tPrep}ms, bound={st4.tBound}ms, " ++
    s!"cover={st4.tCover}ms, mulCut={st4.tMulCut}ms, cec={st4.tCec}ms, arisca={st4.tAr}ms"

end

/-! ## 4. Live Ground Attestation & Strict Axiom Audit -/

public section
run_meta do
  for nm in
      #[ ``sha256HashProc, ``LeanQbe.T.Amd64.Examples.NativeHmacHkdf.hmacHkdfRealX64
       , ``elabAigCheckProc, ``elabToMiterCheckProc
       , ``LeanQbe.T.Amd64.Examples.NativeElabAig.elabAigRealX64
       , ``verilogSpanCheckProc, ``LeanQbe.T.Amd64.Examples.NativeVerilogSpan.verilogSpanRealX64
       , ``modWordToMiterCheckProc, ``LeanQbe.T.Amd64.Examples.NativeWordAig.wordAigRealX64
       , ``trimWitnessProc, ``maskCoverProc
       , ``LeanQbe.T.Amd64.Examples.NativeShardCover.shardCoverRealX64
       , ``aigCutSubstCheckProc, ``mulCutLinkCheckProc
       , ``LeanQbe.T.Amd64.Examples.NativeMulCut.mulCutRealX64
       , ``cecProc, ``LeanQbe.T.Amd64.Examples.NativeCec.cecRealX64
       , ``ariscaProc, ``LeanQbe.T.Amd64.Examples.NativeAriscaCheck.ariscaReal ] do
    Core.withCurrHeartbeats <| LeanQbe.T.Native.Std3Guard.checkDeclStd3 nm
  let st1 ← Core.withCurrHeartbeats phase1AttestNetlistSha256
  let st2 ← Core.withCurrHeartbeats (phase2ElabAndAttestFrontend st1)
  let st3 ← Core.withCurrHeartbeats (phase3PrepareWitnesses st1 st2)
  let st4 ← Core.withCurrHeartbeats (phase4RunJitChecks st2 st3)
  Core.withCurrHeartbeats (phase5DeclareZeroGapCerts st1 st2 st3 st4)
end

#print axioms Live.bijective_rmap_11849
#print axioms Live.bioNetlist_sha256_verified
#print axioms Live.elab_aig_11849_verified
#print axioms Live.bio_silicon_verified
#print axioms Live.bio_silicon_inherits_all_top_props
#print axioms Live.bio_silicon_inherits_top_props
#print axioms Live.po_bridge_tieoffs_135_unsat_post
#print axioms Live.mut_po_irq0_sat_post

run_meta do
  let imgs ← LeanQbe.Attest.loadedImages; let fms ← LeanQbe.Attest.loadedFlatModules
  unless imgs == 8 || (imgs == 0 && fms == 8) do
    let msg := s!"BioLiveWholeBlock: expected 8 loaded images " ++
      s!"(sha256+vsp+elabAig+wordAig+shardCover+mulCut+cec+arisca), got ({imgs},{fms})"
    throwError "{msg}"
  let bijAxs ← collectAxioms ``Live.bijective_rmap_11849
  for ax in bijAxs do
    unless LeanQbe.T.Native.Std3Guard.allowedStd3Axioms.contains ax do
      throwError "BioLiveWholeBlock: Live.bijective_rmap_11849 has non-std3 axiom {ax}"
  JitCecCore.auditStd3PlusNativeObs
    [ ``Live.bio_silicon_verified
    , ``Live.bio_silicon_inherits_all_top_props
    , ``Live.bio_silicon_inherits_top_props ] 111
  JitCecCore.auditStd3PlusNativeObs
    [ ``Live.bioNetlist_sha256_verified
    , ``Live.elab_aig_11849_verified
    , ``Live.po_bridge_tieoffs_135_unsat_post
    , ``Live.mut_po_irq0_sat_post ] 1
  IO.println <| s!"BioLiveWholeBlock AXIOM AUDIT OK: imgs={imgs}, flat={fms}, " ++
    "kernel_bijective_rmap=std3, 111_obs_47_of_47_ground_thm, std3_plus_obs=true"

end Bao1xBioNetlist.BioLiveWholeBlock
