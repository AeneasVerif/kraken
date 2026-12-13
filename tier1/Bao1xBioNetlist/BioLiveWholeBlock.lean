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
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Top.TopSiliconTransfer
public import LeanQbe.T.Examples.Cec.Netlist.RMapBijectivity
public import LeanQbe.T.Examples.Cec.Netlist.SiliconMiterBridge
public import LeanQbe.T.Examples.Cec.Netlist.ZeroGapSlice
public import LeanQbe.T.Examples.Cec.Netlist.ZeroGapGeneric
public import LeanQbe.T.Examples.Cec.ElabAigNative.Cert
public import LeanQbe.T.Examples.Cec.VerilogSpanNative.Cert
public import LeanQbe.T.Examples.Cec.ShardCoverNative.Cert
public import LeanQbe.T.Examples.Quartz.Backend.WordAigNative.Cert
public import LeanQbe.T.Examples.Quartz.Backend.WordAigNative.ModSound
public import LeanQbe.T.Examples.Native.CecProc
import Tier1.Host.CecX64
import Tier1.Host.X64
import LeanQbe.T.Amd64.Examples.NativeVerilogSpan
meta import Lean
meta import LeanQbeAttest
meta import Tier1.PostKit
meta import Bao1xNetlist.JitCecCore
meta import Bao1xBioNetlist.BioNetlistLocate
meta import Bao1xBioNetlist.BioElab
meta import LeanQbe.T.Examples.Quartz.Bao1x.Netlist.Layer4Core
meta import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Netlist.BioArtifacts
meta import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Netlist.BioWholeBlockShards
meta import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Netlist.BioWholeBlockAlign
meta import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Netlist.BioZeroGapCore
meta import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Top.TopSiliconTransfer
meta import Tier1.Host.CecX64
meta import Tier1.Host.X64
meta import LeanQbe.T.Amd64.Examples.NativeVerilogSpan
meta import LeanQbe.T.Examples.Cec.ElabAigNative.Cert
meta import LeanQbe.T.Examples.Cec.ElabAigNative.Emit
meta import LeanQbe.T.Examples.Cec.VerilogSpanNative.Cert
meta import LeanQbe.T.Examples.Cec.VerilogSpanNative.SiliconEmit
meta import LeanQbe.T.Examples.Cec.ShardCoverNative.Cert
meta import LeanQbe.T.Examples.Quartz.Backend.WordAigNative.Cert
meta import LeanQbe.T.Examples.Quartz.Backend.WordAigNative.ModSound
meta import LeanQbe.T.Examples.Quartz.Backend.WordAigNative.ModEmit
meta import LeanQbe.T.Examples.Crypto.HmacHkdf.Cert
meta import LeanQbe.T.Examples.Native.CecProc
meta import LeanQbe.T.Examples.Cec.Seq.Aiger
meta import LeanQbe.T.Examples.Cec.Netlist.Parser
meta import LeanQbe.T.Examples.Cec.Netlist.RMapBuilder
meta import LeanQbe.T.Examples.Cec.Netlist.SiliconAlign
meta import LeanQbe.T.Examples.Cec.Netlist.RMapBijectivity
meta import LeanQbe.T.Examples.Cec.Netlist.NativeWitnessEmit
meta import LeanQbe.T.Native.Std3Guard

/-!
# Live-Silicon Zero-Gap Whole-Block Baochip-1x BIO (`11,849` FF + `1,297` PO) Ground Theorem Builder
(`BioLiveWholeBlock`)

Opt-in live-silicon whole-block theorem module (NOT in `defaultTargets` in `tier1/lakefile.toml`
so CI builds netlist-free placeholder targets without external silicon files).

When built with `BAOCHIP_BIO_NETLIST_DIR` pointing at fabricated `bio_netlist_redacted.v`
(`9,992,158` B, SHA-256 `1e563262…04c7ef`), executes **`6` verified x86-64 JIT images**
in-process (`NativeHmacHkdf`, `NativeVerilogSpan`, `NativeElabAig`, `NativeWordAig`,
`NativeShardCover`, `Tier1.Host.CecX64`) with zero external CLI binaries:
1. **`NativeHmacHkdf` (`sha256HashProc` × `1`):** fail-closed SHA-256 verification of
   `bio_netlist_redacted.v` against `BioArtifacts.bioNetlistSha256`.
2. **Kernel `BijectiveRMap 11849` (`RMapBijectivity.PackedPerm16k`):** proves
   `Live.bijective_rmap_11849 : BijectiveRMap 11849 Live.rmap` directly in Lean's kernel
   (`<= std3`, `0` `_native_obs`).
3. **`NativeWordAig` (`modWordToMiterCheckProc` × `1`):** verifies the `59`-module
   `BioWholeBlockShards.bioBdmaModWordPkg` against the left half of `origCec2BA` (`13,146`
   outputs = `11,849` FFs + `1,297` POs).
4. **`NativeElabAig` (`elabAigCheckProc` × `1` + `elabToMiterCheckProc` × `1`):** verifies the
   `11,849`-FF `ELAG` v1 lowering and `EMAP` right-half linkage into `origCec2BA`.
5. **`NativeVerilogSpan` (`verilogSpanCheckProc` × `1`):** certifies `VSP1` raw Verilog byte-span
   satisfaction directly over SHA-256-pinned `bio_netlist_redacted.v`.
6. **`NativeShardCover` (`trimWitnessProc` × `47` + `maskCoverProc` × `1`):** certifies every
   COI-trimmed `CEC2` shard and `13,146 / 13,146` output coverage.
7. **`Tier1.Host.CecX64` (`cecProc` × `46` non-mul shards `rc = 20` + `1` `po_bridge_tieoffs_135`
   `rc = 20` + `1` negative-control mutant `mut_po_irq0` `rc = 10` SAT):** discharges `46 / 47`
   whole-block shards (`11,593` FFs + `1,297` POs = `12,890 / 13,146` outputs = `98.1%`) plus all
   `135` functional `peri_axi2ahb` constant tie-offs.
8. Invokes `BioZeroGapCore.bio_zero_gap_live_of_mulCut` to declare
   `Live.bio_silicon_verified_of_mulCut` (`<= std3` + `99` `_native_obs` ONLY), parameterized by
   ONLY the single explicit `mul_rd_ff_256` (`256` FFs) `MiterEquiv` hypothesis — ready for direct
   closure with W3-B's `MulCutAigBridge` + `NativeAriscaCheck.ariscaReal`!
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
open LeanQbe.T.Examples.Cec.ElabAigNative
open LeanQbe.T.Examples.Cec.VerilogSpanNative
open LeanQbe.T.Examples.Cec.ShardCoverNative
open LeanQbe.T.Examples.Cec.Netlist.SiliconMiterBridge
open LeanQbe.T.Examples.Cec.Netlist.ZeroGapSlice
open LeanQbe.T.Examples.Cec.Netlist.ZeroGapGeneric
open LeanQbe.T.Examples.Native.CecProc
open LeanQbe.T.Examples.Cec.Netlist
open LeanQbe.T.Examples.Cec.Netlist.RMapBuilder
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
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Top
open Layer4Core
open JitCecCore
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
    sha256Digest msgSb.toList = expected := by
  have hEq : (sizedOutputs #[outSb])[0]! = sha256Digest (sizedInputs #[msgSb])[0]! :=
    hPost.2.2.2
  have hO0 : (sizedOutputs #[outSb])[0]! = outSb.toList := by simp [sizedOutputs]
  have hI0 : (sizedInputs #[msgSb])[0]! = msgSb.toList := by simp [sizedInputs]
  rw [hO0, hI0] at hEq
  exact hEq.symm.trans hOut

/-- Extract `TopSiliconTransfer.BioSiliconStepEquiv` directly from `BioZeroGapCert` (`<= std3`). -/
theorem bioSiliconStep_of_cert
    {nlBs vspWitBs : List UInt8}
    {w : ElabAigWire} {poMap : Array Nat} {hFlopSz : w.nFlop = BioBdmaState.qtype.size}
    {encodePhysPi : BioBdmaSiliconWrapIn.qtype.interp → Bits w.nPi}
    {rmap : Fin BioBdmaState.qtype.size → Fin BioBdmaState.qtype.size}
    {invBit : Fin BioBdmaState.qtype.size → Bool}
    (hCert : BioZeroGapCert nlBs vspWitBs w poMap hFlopSz encodePhysPi rmap invBit) :
    BioSiliconStepEquiv BioFunctionalPins BioBdmaOut.qtype.pack
      (siliconStepOfElabWire w poMap hFlopSz encodePhysPi) rmap invBit :=
  hCert.2.2.1

end

/-! ## 1. Low-Level `MetaM` Proof & `SizedBytes` Slicing Helpers -/

meta section

private def cecWorkCapBio : Nat := 0x8000000
private def maskCoverCapBio : Nat := 16384
private def liveNs : Name := `Bao1xBioNetlist.BioLiveWholeBlock.Live

private abbrev mkSbLit : ByteArray → Lean.Expr := Tier1.PostKit.mkSbLit
private abbrev mkDefEqRefl : Lean.Expr → Lean.Expr → Lean.Expr → Lean.Expr :=
  Tier1.PostKit.mkDefEqRefl
private abbrev mkSbValidProof : Lean.Expr → Lean.Expr := Tier1.PostKit.mkSbValidProof
private abbrev buildListForallGen := Tier1.PostKit.buildListForallGen

private def destructNativePost (hPost : Lean.Expr) (nIns : Nat) :
    MetaM (Array Lean.Expr × Lean.Expr) := do
  let parts ← Tier1.PostKit.destructNativePost hPost nIns
  return (parts.inSbs, parts.outsE)

private def addCheckedThm (ns : Name) (tag : String) (val : Lean.Expr) : MetaM Lean.Expr := do
  let nm := ns ++ Name.mkSimple s!"_chk_{tag}"
  addDecl <| .thmDecl { name := nm, levelParams := [], type := ← inferType val, value := val }
  return mkConst nm

private def rdU32BA (ba : ByteArray) (off : Nat) : Nat :=
  (ba.get! off).toNat ||| ((ba.get! (off + 1)).toNat <<< 8) |||
  ((ba.get! (off + 2)).toNat <<< 16) ||| ((ba.get! (off + 3)).toNat <<< 24)

private def mkBltLen (sbE : Lean.Expr) : Lean.Expr :=
  mkDefEqRefl (mkConst ``Bool)
    (mkApp2 (mkConst ``Nat.blt)
      (mkApp2 (mkConst ``Nat.mul) (mkNatLit 8) (mkApp (mkConst ``SizedBytes.len) sbE))
      (mkNatLit 4294967296))
    (mkConst ``Bool.true)

private def mkAllBltLen (bsE : Lean.Expr) : Lean.Expr :=
  let sbTy := mkConst ``SizedBytes
  let lam := mkLambda `b .default sbTy
    (mkApp2 (mkConst ``Nat.blt)
      (mkApp2 (mkConst ``Nat.mul) (mkNatLit 8) (mkApp (mkConst ``SizedBytes.len) (mkBVar 0)))
      (mkNatLit 4294967296))
  mkDefEqRefl (mkConst ``Bool)
    (mkApp3 (mkConst ``List.all [.zero]) sbTy bsE lam) (mkConst ``Bool.true)

private def mkSbConcatEq (a b full : Lean.Expr) : Lean.Expr :=
  mkAppN (mkConst ``sbConcat_eq_of_fast)
    #[a, b, full, mkBltLen a,
      mkDefEqRefl (mkConst ``SizedBytes) (mkApp2 (mkConst ``sbConcatFast) a b) full]

private def mkSbConcat3Eq (a b c full : Lean.Expr) : Lean.Expr :=
  mkAppN (mkConst ``sbConcat3_eq_of_fast)
    #[a, b, c, full, mkBltLen a, mkBltLen b,
      mkDefEqRefl (mkConst ``SizedBytes)
        (mkApp2 (mkConst ``sbConcatFast) a (mkApp2 (mkConst ``sbConcatFast) b c)) full]

private def mkSbConcatAndListEq (a bsE full : Lean.Expr) : Lean.Expr :=
  mkAppN (mkConst ``sbConcat_sbConcatList_eq_of_fast)
    #[a, bsE, full, mkBltLen a, mkAllBltLen bsE,
      mkDefEqRefl (mkConst ``SizedBytes)
        (mkApp2 (mkConst ``sbConcatFast) a (mkApp (mkConst ``sbConcatListFast) bsE)) full]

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
  addDecl <| .defnDecl
    { name := fwdNm, levelParams := [], type := permTy, value := mkPackedPermExpr fwd
    , hints := .regular 0, safety := .safe }
  addDecl <| .defnDecl
    { name := invNm, levelParams := [], type := permTy, value := mkPackedPermExpr inv
    , hints := .regular 0, safety := .safe }
  let nE := mkNatLit 11849
  let chkApp := mkApp3 (mkConst ``PackedPerm16k.checkPermBijective)
    nE (mkConst fwdNm) (mkConst invNm)
  addDecl <| .thmDecl
    { name := chkNm, levelParams := [], type := ← mkEq chkApp (mkConst ``Bool.true)
    , value := ← mkEqRefl (mkConst ``Bool.true) }
  let rmapVal := mkAppN (mkConst ``PackedPerm16k.permFn)
    #[nE, mkConst fwdNm, mkConst invNm, mkConst chkNm]
  let stateSzE := mkApp (mkConst ``QType.size) (mkConst ``BioBdmaState.qtype)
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

private def packInvBitMask (rm : RMap) : Nat := Id.run do
  let mut mask : Nat := 0
  for u in [0:rm.entries.size] do
    match rm.entries.getD u .free with
    | .goldBit _ true => mask := mask ||| (1 <<< u)
    | _ => pure ()
  return mask

private def findMutantCexHints (p : CecProb) : Option ByteArray := Id.run do
  let nPi := p.orig.A
  let nG := p.orig.nodes.size
  let total := nPi + 1 + nG
  let mut vals : Array UInt64 := Array.replicate total 0
  let mut rng : UInt64 := 0x9E3779B97F4A7C15
  let nextRand (s : UInt64) : UInt64 := s * 6364136223846793005 + 1442695040888963407
  for round in [0:32] do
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
      let va := vals.getD (la >>> 1).toNat 0
      let vb := vals.getD (lb >>> 1).toNat 0
      let ea := if (la &&& 1) == 1 then ~~~va else va
      let eb := if (lb &&& 1) == 1 then ~~~vb else vb
      vals := vals.set! (nPi + 1 + i) (ea &&& eb)
    let mut diff : UInt64 := 0
    for (l1, l2) in p.outs do
      let v1 := vals.getD (l1 >>> 1).toNat 0
      let v2 := vals.getD (l2 >>> 1).toNat 0
      let e1 := if (l1 &&& 1) == 1 then ~~~v1 else v1
      let e2 := if (l2 &&& 1) == 1 then ~~~v2 else v2
      diff := diff ||| (e1 ^^^ e2)
    if diff != 0 then
      let mut lane : Nat := 0
      for b in [0:64] do
        if ((diff >>> b.toUInt64) &&& 1) == 1 then lane := b; break
      let nWords := (nPi + 31) / 32
      let mut piWords : Array UInt32 := Array.replicate nWords 0
      for k in [0:nPi] do
        let w := vals.getD (k + 1) 0
        if ((w >>> lane.toUInt64) &&& 1) == 1 then
          let wi := k / 32
          let bit := (1 : UInt32) <<< (k % 32).toUInt32
          piWords := piWords.set! wi (piWords[wi]! ||| bit)
      return some (ByteArray.mk (encodeCecHints [.cexPi piWords]).toArray)
  return none

/-! ## 2. Phased Live-Silicon Zero-Gap Attestation Pipeline (Phases 1–5) -/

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

private structure Phase3State where
  gGold      : AigerSeq
  pkgBA      : ByteArray
  mwwBA      : ByteArray
  emapBA     : ByteArray
  bundle     : FullMiterTrimBundle
  hSh47      : bundle.shards.size = 47
  brTieTw    : TrimShardWitness
  mutTw      : TrimShardWitness
  mutHintsBA : ByteArray
  tGoldMs    : Nat
  tPrep      : Nat

private structure Phase4State where
  hModWordPost : Lean.Expr
  hEmapPost    : Lean.Expr
  trimPrfs     : Array Lean.Expr
  hCoverPost   : Lean.Expr
  cecPrfs      : Array Lean.Expr
  tBound       : Nat
  tCover       : Nat
  tCec         : Nat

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
  let (res, hPost) ← LeanQbe.Attest.runExec (mkConst ``sha256HashProc) #[nlBytes] {}
  unless res.rc == 1 && res.outputs.size == 1 do
    throwError "BioLiveWholeBlock: sha256HashProc failed (rc={res.rc}, nOut={res.outputs.size})"
  let gotBA := res.outputs[0]!
  unless gotBA.toList == bioNetlistSha256Bytes do
    throwError "BioLiveWholeBlock: SHA-256 mismatch against pinned BioArtifacts.bioNetlistSha256"
  let parts ← Tier1.PostKit.destructNativePost hPost 1 (some 1)
  let msgSb := parts.inSbs[0]!
  let outSb := (parts.outSbs?.getD #[])[0]!
  let expectedE := mkConst ``bioNetlistSha256Bytes
  let hOut := Tier1.PostKit.mkSbToListEqOfList outSb expectedE
  let prf := mkApp6 (mkConst ``bioSha256Digest_eq_of_runExecPost)
    msgSb outSb parts.rcE expectedE hPost hOut
  let bytesNm := liveNs ++ `bioNetlist_bytes
  addDecl <| .defnDecl
    { name := bytesNm, levelParams := [], type := mkConst ``SizedBytes, value := msgSb
    , hints := .regular 0, safety := .safe }
  let thmTy ← mkEq
    (mkApp (mkConst ``sha256Digest) (mkApp (mkConst ``SizedBytes.toList) (mkConst bytesNm)))
    expectedE
  addDecl <| .thmDecl
    { name := liveNs ++ `bioNetlist_sha256_verified, levelParams := []
    , type := thmTy, value := prf }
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
  let fullRMap : RMap := { rmBase with piConsts := piAl.goldPiConsts }
  unless checkBijectivePermRMap fullRMap 11849 do
    throwError "BioLiveWholeBlock: checkBijectivePermRMap(11849) failed"
  let (rmapC, bijC, rmapFwdC, rmapInvC, rmapChkC) ←
    declareKernelBijectiveRMap11849 liveNs fullRMap
  let tElab0 ← IO.monoMsNow
  let (gImplRaw, elagWire) ← IO.ofExcept <| emitElabAigWitness lowered.elabNet
  let elabWireBA := fastEncodeElabAigWireBA elagWire
  let (elabRes, hElabPost) ← LeanQbe.Attest.runExec (mkConst ``elabAigCheckProc) #[elabWireBA] {}
  unless elabRes.rc == 1 do
    throwError "BioLiveWholeBlock: elabAigCheckProc returned rc={elabRes.rc} (expected 1)"
  let (elabSbs, elabOutsE) ← destructNativePost hElabPost 1
  let elabSb := elabSbs[0]!
  let elabBytesNm := liveNs ++ `elabAigWire_bytes
  addDecl <| .defnDecl
    { name := elabBytesNm, levelParams := [], type := mkConst ``SizedBytes, value := elabSb
    , hints := .regular 0, safety := .safe }
  let elabThmTy ← mkEq
    (mkApp (mkConst ``checkElabAigWire) (mkApp (mkConst ``SizedBytes.toList) (mkConst elabBytesNm)))
    (mkConst ``Bool.true)
  addDecl <| .thmDecl
    { name := liveNs ++ `elab_aig_11849_verified, levelParams := []
    , type := elabThmTy
    , value := mkApp3 (mkConst ``checkElabAigWire_of_runExecPost) elabSb elabOutsE hElabPost }
  let vspBA ← IO.ofExcept <|
    emitElabVerilogSpanWitnessBA st1.nlBytes lowered.elabNet elagWire elabWireBA
  let (vspRes, hVspPost) ← LeanQbe.Attest.runExec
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
  IO.println s!"  [Phase 3] Gold W2AG (A={gGold.A}) + 47 shards + EMAP + mut OK ({tPrep} ms)"
  return {
    gGold, pkgBA, mwwBA, emapBA, bundle, hSh47, brTieTw, mutTw, mutHintsBA, tGoldMs, tPrep
  }

/-- Phase 4: Execute verified x86-64 JIT checkers (`MWW1`, `EMAP`, `47 × trimWitnessProc`,
`maskCoverProc`, `46 × cecProc rc=20` + `po_bridge_tieoffs_135 rc=20` + `mut_po_irq0 rc=10`). -/
private def phase4RunJitChecks (st2 : Phase2State) (st3 : Phase3State) : MetaM Phase4State := do
  let tBound0 ← IO.monoMsNow
  let (mwRes, hModWordPost) ← LeanQbe.Attest.runExec
    (mkConst ``modWordToMiterCheckProc) #[st3.pkgBA, st3.bundle.origCec2BA, st3.mwwBA] {}
  unless mwRes.rc == 1 do
    throwError "BioLiveWholeBlock: modWordToMiterCheckProc returned rc={mwRes.rc} (expected 1)"
  let (emapRes, hEmapPost) ← LeanQbe.Attest.runExec
    (mkConst ``elabToMiterCheckProc) #[st2.elabWireBA, st3.bundle.origCec2BA, st3.emapBA] {}
  unless emapRes.rc == 1 do
    throwError "BioLiveWholeBlock: elabToMiterCheckProc returned rc={emapRes.rc} (expected 1)"
  let tBound := (← IO.monoMsNow) - tBound0
  let tCover0 ← IO.monoMsNow
  let trimBatch := st3.bundle.shards.map fun tw =>
    #[st3.bundle.origCec2BA, tw.subCec2BA, tw.witBA]
  let trimResults ← LeanQbe.Attest.runExecBatch (mkConst ``trimWitnessProc) trimBatch {}
  let mut trimPrfs : Array Lean.Expr := Array.mkEmpty 47
  for i in [0:47] do
    unless (trimResults[i]!).1.rc == 1 do
      throwError "BioLiveWholeBlock: trimWitnessProc shard {i} rc={(trimResults[i]!).1.rc}"
    trimPrfs := trimPrfs.push (trimResults[i]!).2
  let (covRes, hCoverPost) ← LeanQbe.Attest.runExec
    (mkApp (mkConst ``maskCoverProc) (mkNatLit maskCoverCapBio)) #[st3.bundle.coverBA] {}
  unless covRes.rc == 1 do
    throwError "BioLiveWholeBlock: maskCoverProc returned rc={covRes.rc} (expected 1)"
  let tCover := (← IO.monoMsNow) - tCover0
  let tCec0 ← IO.monoMsNow
  let mut cecBatch : Array (Array ByteArray) := Array.mkEmpty 48
  let mut cecWant : Array UInt64 := Array.mkEmpty 48
  for i in [0:46] do
    if hlt : i < st3.bundle.shards.size then
      cecBatch := cecBatch.push #[(st3.bundle.shards[i]'hlt).subCec2BA, ByteArray.empty]
      cecWant := cecWant.push 20
  cecBatch := cecBatch.push #[st3.brTieTw.subCec2BA, ByteArray.empty]
  cecWant := cecWant.push 20
  cecBatch := cecBatch.push #[st3.mutTw.subCec2BA, st3.mutHintsBA]
  cecWant := cecWant.push 10
  let cecProcE := mkApp (mkConst ``cecProc) (mkNatLit cecWorkCapBio)
  let cecResults ← LeanQbe.Attest.runExecBatch cecProcE cecBatch {}
  let mut cecPrfs : Array Lean.Expr := Array.mkEmpty 48
  for i in [0:48] do
    let got := (cecResults[i]!).1.rc; let want := cecWant[i]!
    unless got == want do
      throwError "BioLiveWholeBlock: cecProc item {i} returned rc={got} (expected {want})"
    cecPrfs := cecPrfs.push (cecResults[i]!).2
  let tCec := (← IO.monoMsNow) - tCec0
  IO.println s!"  [Phase 4] JIT checks OK: bound={tBound}ms cover={tCover}ms cec={tCec}ms"
  return {
    hModWordPost, hEmapPost, trimPrfs, hCoverPost, cecPrfs, tBound, tCover, tCec
  }

/-! ## 3. Phase 5: Symbolic `SizedBytes` Slice Assembly & Ground Theorem Declaration -/

private structure BioShardProofs where
  origHdr20Sb : Lean.Expr
  origBodySb  : Lean.Expr
  nonMulListE : Lean.Expr
  mulTriple   : Lean.Expr
  mulSubSb    : Lean.Expr
  hOrigHdrV   : Lean.Expr
  hOrigBodyV  : Lean.Expr
  hOrigSplit  : Lean.Expr
  hOrigHdrLen : Lean.Expr
  hOrigOutEq  : Lean.Expr
  hOutValid   : Lean.Expr
  hAlign      : Lean.Expr
  hOrigIdxLen : Lean.Expr
  hTrimAll    : Lean.Expr
  hEntEq      : Lean.Expr
  hCovSplit   : Lean.Expr
  hNonMulAll  : Lean.Expr

private def buildBioPkgEqProof (ns : Name) (pkgC : Lean.Expr) : MetaM Lean.Expr := do
  let sbTy := mkConst ``SizedBytes
  let pkgVal := (← getConstInfo ``bioBdmaModWordPkg).value!
  let mut cur := (pkgVal.getArg! 0).getArg! 1
  let mut fnExprs : Array Lean.Expr := #[]
  while true do
    match cur with
    | .letE _ _ v b _ => cur := b.instantiate1 v
    | _ =>
      if cur.isAppOfArity ``List.cons 3 then
        fnExprs := fnExprs.push (cur.getArg! 1)
        cur := cur.getArg! 2
      else break
  let fns := bioBdmaModWordPkg.fns
  if fnExprs.size != fns.size then
    let msg := s!"BioLiveWholeBlock: expected {fns.size} fn exprs in bioBdmaModWordPkg, " ++
      s!"got {fnExprs.size}"
    throwError "{msg}"
  let mut litExprs : Array Lean.Expr := Array.mkEmpty fns.size
  let mut eqPrfs : Array Lean.Expr := Array.mkEmpty fns.size
  let encFnC := mkConst ``encodeModWordFnSizedFast
  for i in [0:fns.size] do
    let litE := mkSbLit (encodeModWordFnBA fns[i]!)
    litExprs := litExprs.push litE
    let lhs := mkApp encFnC fnExprs[i]!
    let ty ← mkEq lhs litE
    let nm := ns ++ Name.mkSimple s!"_chk_pkgFn_{i}"
    addDecl <| .thmDecl
      { name := nm, levelParams := [], type := ty, value := mkDefEqRefl sbTy lhs litE }
    eqPrfs := eqPrfs.push (mkConst nm)
  let nilSb := mkApp (mkConst ``List.nil [.zero]) sbTy
  let mut hMap :=
    mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkApp (mkConst ``List [.zero]) sbTy) nilSb
  let mut lhsAcc := nilSb
  let mut rhsAcc := nilSb
  for revI in [0:fns.size] do
    let i := fns.size - 1 - revI
    let lhsI := mkApp encFnC fnExprs[i]!
    let rhsI := litExprs[i]!
    hMap := mkAppN (mkConst ``list_cons_eq) #[sbTy, lhsI, rhsI, lhsAcc, rhsAcc, eqPrfs[i]!, hMap]
    lhsAcc := mkApp3 (mkConst ``List.cons [.zero]) sbTy lhsI lhsAcc
    rhsAcc := mkApp3 (mkConst ``List.cons [.zero]) sbTy rhsI rhsAcc
  let hConcat := mkDefEqRefl sbTy
    (mkApp2 (mkConst ``sbConcatFast)
      (mkApp (mkConst ``ZeroGapSlice.encodeModWordPkgHdrSized) (mkNatLit fns.size))
      (mkApp (mkConst ``sbConcatListFast) rhsAcc))
    pkgC
  addCheckedThm ns "pkgEq" <| mkAppN (mkConst ``bioBdmaQuartzPkgSb_eq_of_fnLits)
    #[pkgC, rhsAcc, mkBltLen pkgC, hMap, hConcat]

private def buildBioShardProofs (ns : Name) (st3 : Phase3State) (st4 : Phase4State)
    (origSb coverSb : Lean.Expr) : MetaM BioShardProofs := do
  let sbTy := mkConst ``SizedBytes
  let natTy := mkConst ``Nat
  let pairSbTy ← mkAppM ``Prod #[sbTy, sbTy]
  let tripleSbTy ← mkAppM ``Prod #[sbTy, pairSbTy]
  let mut tripleExprs : Array Lean.Expr := Array.mkEmpty 47
  let mut outValPrfs : Array Lean.Expr := Array.mkEmpty 47
  let mut alignPrfs : Array Lean.Expr := Array.mkEmpty 47
  let mut origIdxPrfs : Array Lean.Expr := Array.mkEmpty 47
  let mut trimPrfs : Array Lean.Expr := Array.mkEmpty 47
  let mut nonMulEquivPrfs : Array Lean.Expr := Array.mkEmpty 46
  for i in [0:47] do
    let some tw := st3.bundle.shards[i]?
      | throwError "BioLiveWholeBlock: missing trimmed shard {i}"
    let hTrim := st4.trimPrfs[i]!
    let (tSbs, oT) ← destructNativePost hTrim 3
    let subSb := tSbs[1]!; let witSb := tSbs[2]!
    let origIdxSb := mkSbLit (encodeU32ArrayBA tw.origIdx)
    let outIdxsSb := mkSbLit (encodeU32ArrayBA tw.outIdx)
    let hdr20Sb := mkSbLit (tw.subCec2BA.extract 0 20)
    let bodySb := mkSbLit (tw.subCec2BA.extract 20 tw.subCec2BA.size)
    let pairE := mkApp4 (mkConst ``Prod.mk [.zero, .zero]) sbTy sbTy origIdxSb outIdxsSb
    let tripleE := mkApp4 (mkConst ``Prod.mk [.zero, .zero]) sbTy pairSbTy subSb pairE
    tripleExprs := tripleExprs.push tripleE
    let hV1 := mkSbValidProof origIdxSb; let hV2 := mkSbValidProof outIdxsSb
    outValPrfs := outValPrfs.push hV2
    let hMod := mkDefEqRefl natTy
      (← mkAppM ``HMod.hMod #[mkApp (mkConst ``SizedBytes.len) outIdxsSb, mkNatLit 4]) (mkNatLit 0)
    alignPrfs := alignPrfs.push (mkApp2 (mkConst ``sb_toList_len_mod4_eq_zero) outIdxsSb hMod)
    let hHdrV := mkSbValidProof hdr20Sb; let hBodyV := mkSbValidProof bodySb
    let hSubSplit := mkSbConcatEq hdr20Sb bodySb subSb
    let hHdrLen ← mkDecideProof (← mkLe (mkNatLit 16) (mkApp (mkConst ``SizedBytes.len) hdr20Sb))
    let rd12 := mkApp (mkConst ``UInt32.toNat)
      (mkApp2 (mkConst ``rdU32At) (mkApp (mkConst ``SizedBytes.toList) hdr20Sb) (mkNatLit 12))
    let hMatch := mkDefEqRefl natTy (mkApp (mkConst ``SizedBytes.len) origIdxSb)
      (← mkMul (mkNatLit 4) rd12)
    origIdxPrfs := origIdxPrfs.push <|
      mkAppN (mkConst ``origIdx_len_eq_of_cecHdr20)
        #[origIdxSb, subSb, hdr20Sb, bodySb, hHdrV, hBodyV, hSubSplit, hHdrLen, hMatch]
    let hWitSplit := mkSbConcatEq origIdxSb outIdxsSb witSb
    trimPrfs := trimPrfs.push <|
      mkAppN (mkConst ``trimWitnessPost_of_sbSplit)
        #[origSb, subSb, witSb, origIdxSb, outIdxsSb, oT, hV1, hV2, hWitSplit, hTrim]
    if i < 46 then
      let hCec := st4.cecPrfs[i]!
      let (cSbs, oC) ← destructNativePost hCec 2
      nonMulEquivPrfs := nonMulEquivPrfs.push <|
        mkAppN (mkConst ``miterEquiv_of_cecRunExecPost)
          #[mkNatLit cecWorkCapBio, subSb, cSbs[1]!, oC, hCec]
  let nonMulTriples := tripleExprs.extract 0 46
  let mulTriple := tripleExprs[46]!
  let mulSubSb := mulTriple.getArg! 2
  let nonMulListE := nonMulTriples.foldr
    (fun e acc => mkApp3 (mkConst ``List.cons [.zero]) tripleSbTy e acc)
    (mkApp (mkConst ``List.nil [.zero]) tripleSbTy)
  let mkAllForall (prfs : Array Lean.Expr) (mkProp : Lean.Expr → MetaM Lean.Expr) :
      MetaM Lean.Expr := do
    let (_, p) ← buildListForallGen tripleSbTy tripleExprs prfs mkProp; return p
  let hOutValid ← mkAllForall outValPrfs fun tF => do
    pure (mkApp (mkConst ``SizedBytes.Valid) (← mkAppM ``Prod.snd #[← mkAppM ``Prod.snd #[tF]]))
  let hAlign ← mkAllForall alignPrfs fun tF => do
    let s2 ← mkAppM ``Prod.snd #[← mkAppM ``Prod.snd #[tF]]
    let l ← mkAppM ``List.length #[mkApp (mkConst ``SizedBytes.toList) s2]
    mkEq (← mkAppM ``HMod.hMod #[l, mkNatLit 4]) (mkNatLit 0)
  let hOrigIdxLen ← mkAllForall origIdxPrfs fun tF => do
    let s0 ← mkAppM ``Prod.fst #[tF]; let s1 ← mkAppM ``Prod.fst #[← mkAppM ``Prod.snd #[tF]]
    withLocalDeclD `subProb (mkConst ``CecProb) fun pF => do
      let parseTy ← mkEq (mkApp (mkConst ``parseCecProb) (mkApp (mkConst ``SizedBytes.toList) s0))
        (mkApp2 (mkConst ``Option.some [.zero]) (mkConst ``CecProb) pF)
      let lenL ← mkAppM ``List.length #[mkApp (mkConst ``SizedBytes.toList) s1]
      let gSz ← mkAppM ``Array.size
        #[mkApp (mkConst ``Aig.nodes) (mkApp (mkConst ``CecProb.orig) pF)]
      mkForallFVars #[pF] (mkForall `hSub .default parseTy (← mkEq lenL (← mkMul (mkNatLit 4) gSz)))
  let hTrimAll ← mkAllForall trimPrfs fun tF => do
    let s0 ← mkAppM ``Prod.fst #[tF]
    let s1 ← mkAppM ``Prod.fst #[← mkAppM ``Prod.snd #[tF]]
    let s2 ← mkAppM ``Prod.snd #[← mkAppM ``Prod.snd #[tF]]
    let witL ← mkAppM ``HAppend.hAppend
      #[mkApp (mkConst ``SizedBytes.toList) s1, mkApp (mkConst ``SizedBytes.toList) s2]
    let insArr ← mkArrayLit (mkApp (mkConst ``List [.zero]) (mkConst ``UInt8))
      [mkApp (mkConst ``SizedBytes.toList) origSb, mkApp (mkConst ``SizedBytes.toList) s0, witL]
    let pred ← withLocalDeclD `obs (mkConst ``NativeObs) fun obsF => do
      let p1 := mkApp2 (mkConst ``trimWitnessPost) insArr obsF
      let p2 ← mkEq (mkApp (mkConst ``NativeObs.rc) obsF)
        (mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit 1))
      mkLambdaFVars #[obsF] (mkApp2 (mkConst ``And) p1 p2)
    mkAppM ``Exists #[pred]
  let (_, hNonMulAll) ← buildListForallGen tripleSbTy nonMulTriples nonMulEquivPrfs fun tF => do
    let s0 ← mkAppM ``Prod.fst #[tF]
    withLocalDeclD `subProb (mkConst ``CecProb) fun pF => do
      let parseTy ← mkEq (mkApp (mkConst ``parseCecProb) (mkApp (mkConst ``SizedBytes.toList) s0))
        (mkApp2 (mkConst ``Option.some [.zero]) (mkConst ``CecProb) pF)
      mkForallFVars #[pF] (mkForall `hSub .default parseTy
        (mkApp (mkConst ``MiterEquiv) (mkApp (mkConst ``CecProb.toMiter) pF)))
  let allListE ← mkAppM ``HAppend.hAppend
    #[nonMulListE, mkApp3 (mkConst ``List.cons [.zero]) tripleSbTy mulTriple
      (mkApp (mkConst ``List.nil [.zero]) tripleSbTy)]
  let projOutLam ← withLocalDeclD `t tripleSbTy fun tF => do
    mkLambdaFVars #[tF] (← mkAppM ``Prod.snd #[← mkAppM ``Prod.snd #[tF]])
  let flatListE ← mkAppM ``List.map #[projOutLam, allListE]
  let flatSbE := mkApp (mkConst ``sbConcatList) flatListE
  let origHdr20Sb := mkSbLit (st3.bundle.origCec2BA.extract 0 20)
  let origBodySb := mkSbLit (st3.bundle.origCec2BA.extract 20 st3.bundle.origCec2BA.size)
  let hOrigHdrV := mkSbValidProof origHdr20Sb; let hOrigBodyV := mkSbValidProof origBodySb
  let hOrigSplit := mkSbConcatEq origHdr20Sb origBodySb origSb
  let hOrigHdrLen ← mkDecideProof
    (← mkLe (mkNatLit 20) (mkApp (mkConst ``SizedBytes.len) origHdr20Sb))
  let rd16 := mkApp (mkConst ``UInt32.toNat)
    (mkApp2 (mkConst ``rdU32At) (mkApp (mkConst ``SizedBytes.toList) origHdr20Sb) (mkNatLit 16))
  let hOrigOutEq := mkDefEqRefl natTy rd16 (mkNatLit st3.bundle.nOrigOuts)
  let hEntEq := mkDefEqRefl natTy
    (← mkAppM ``HDiv.hDiv #[mkApp (mkConst ``SizedBytes.len) flatSbE, mkNatLit 4])
    (mkNatLit st3.bundle.totalCoverEntries)
  let covHdrSbE := mkApp (mkConst ``SizedBytes.ofList)
    (mkApp2 (mkConst ``encodeCoverHdr) (mkNatLit st3.bundle.nOrigOuts)
      (mkNatLit st3.bundle.totalCoverEntries))
  let hCovSplit := mkSbConcatAndListEq covHdrSbE flatListE coverSb
  let hOrigSplit ← addCheckedThm ns "origSplit" hOrigSplit
  let hOrigOutEq ← addCheckedThm ns "origOutEq" hOrigOutEq
  let hOutValid ← addCheckedThm ns "outValid" hOutValid
  let hAlign ← addCheckedThm ns "align" hAlign
  let hOrigIdxLen ← addCheckedThm ns "origIdxLen" hOrigIdxLen
  let hTrimAll ← addCheckedThm ns "trimAll" hTrimAll
  let hEntEq ← addCheckedThm ns "entEq" hEntEq
  let hCovSplit ← addCheckedThm ns "covSplit" hCovSplit
  let hNonMulAll ← addCheckedThm ns "nonMulAll" hNonMulAll
  return { origHdr20Sb, origBodySb, nonMulListE, mulTriple, mulSubSb, hOrigHdrV, hOrigBodyV
         , hOrigSplit, hOrigHdrLen, hOrigOutEq, hOutValid, hAlign, hOrigIdxLen, hTrimAll
         , hEntEq, hCovSplit, hNonMulAll }

private structure BioBoundaryProofs where
  hWordHdr   : Lean.Expr
  hEmapDims  : Lean.Expr
  hOrigAVal  : Lean.Expr
  hMwwInPi   : Lean.Expr
  hMwwInSt   : Lean.Expr
  hEmapPiBnd : Lean.Expr
  hEmapFlop  : Lean.Expr
  hRmapAgree : Lean.Expr
  hPoIdxEq   : Lean.Expr

private def buildBioBoundaryProofs (ns : Name) (st2 : Phase2State) (st3 : Phase3State)
    (invMaskC origSb wordWitSb emapSb : Lean.Expr) (sp : BioShardProofs) :
    MetaM BioBoundaryProofs := do
  let natTy := mkConst ``Nat
  let boolTy := mkConst ``Bool
  let stateSzE := mkApp (mkConst ``QType.size) (mkConst ``BioBdmaState.qtype)
  let inSzE := mkApp (mkConst ``QType.size) (mkConst ``BioBdmaSiliconWrapIn.qtype)
  let outSzE := mkApp (mkConst ``QType.size) (mkConst ``BioBdmaOut.qtype)
  let nFns := rdU32BA st3.mwwBA 4
  let nFr := rdU32BA st3.mwwBA 8
  let nSl := rdU32BA st3.mwwBA 12
  let nSL := rdU32BA st3.mwwBA 16
  let nAux := rdU32BA st3.mwwBA 20
  let rootFrOff := mwwFrameMetaOff nFns + 8 * (nFr - 1)
  let rootBase := rdU32BA st3.mwwBA (rootFrOff + 4)
  let rootSlOff := mwwSlotMetaOff nFns nFr + 12 * rootBase
  let rootInLitOff := rdU32BA st3.mwwBA rootSlOff
  let piByteOff := mwwSlotLitsOff nFns nFr nSl + 4 * rootInLitOff
  let stByteOff := piByteOff + 4 * BioBdmaSiliconWrapIn.qtype.size
  let stEndOff := stByteOff + 4 * BioBdmaState.qtype.size
  let poByteOff := mwwPoIdxOff nFns nFr nSl nSL nAux
  let rmByteOff := mwwRmapOff nFns nFr nSl nSL nAux 1297
  let sliceSb (ba : ByteArray) (lo hi : Nat) : Lean.Expr := mkSbLit (ba.extract lo hi)
  let wHdr40Sb := sliceSb st3.mwwBA 0 40
  let wRest0Sb := sliceSb st3.mwwBA 40 st3.mwwBA.size
  let hWHdrSp := mkSbConcatEq wHdr40Sb wRest0Sb wordWitSb
  let mkHdrRd (off : Nat) : Lean.Expr := mkApp (mkConst ``UInt32.toNat)
    (mkApp2 (mkConst ``rdU32At) (mkApp (mkConst ``SizedBytes.toList) wHdr40Sb) (mkNatLit off))
  let hWordHdr := mkAppN (mkConst ``bioMwwHdr_of_split)
    #[ wHdr40Sb, wRest0Sb, wordWitSb, mkSbValidProof wHdr40Sb, mkSbValidProof wRest0Sb, hWHdrSp
     , ← mkDecideProof (← mkLe (mkNatLit 40) (mkApp (mkConst ``SizedBytes.len) wHdr40Sb))
     , mkDefEqRefl natTy (mkHdrRd 24) (mkNatLit 1297)
     , mkDefEqRefl natTy (mkHdrRd 28) stateSzE
     , mkDefEqRefl natTy (mkHdrRd 32) stateSzE
     , mkDefEqRefl natTy (mkHdrRd 36) outSzE ]
  let wPrePiSb := sliceSb st3.mwwBA 0 piByteOff
  let wPiSb := sliceSb st3.mwwBA piByteOff stByteOff
  let wPostPiSb := sliceSb st3.mwwBA stByteOff st3.mwwBA.size
  let wPreStSb := sliceSb st3.mwwBA 0 stByteOff
  let wStSb := sliceSb st3.mwwBA stByteOff stEndOff
  let wPostStSb := sliceSb st3.mwwBA stEndOff st3.mwwBA.size
  let wPrePoSb := sliceSb st3.mwwBA 0 poByteOff
  let wPoSb := sliceSb st3.mwwBA poByteOff rmByteOff
  let wRmSb := sliceSb st3.mwwBA rmByteOff st3.mwwBA.size
  let wPreRmSb := sliceSb st3.mwwBA 0 rmByteOff
  let eNPi := rdU32BA st3.emapBA 8
  let eHdr24Sb := sliceSb st3.emapBA 0 24
  let eRest0Sb := sliceSb st3.emapBA 24 st3.emapBA.size
  let ePiSb := sliceSb st3.emapBA 24 (24 + 4 * eNPi)
  let ePostPiSb := sliceSb st3.emapBA (24 + 4 * eNPi) st3.emapBA.size
  let ePreFlSb := sliceSb st3.emapBA 0 (24 + 4 * eNPi)
  let eFlSb := sliceSb st3.emapBA (24 + 4 * eNPi) (24 + 4 * (eNPi + BioBdmaState.qtype.size))
  let ePostFlSb := sliceSb st3.emapBA (24 + 4 * (eNPi + BioBdmaState.qtype.size)) st3.emapBA.size
  let hOrigAVal ← do
    let rd8 := mkApp (mkConst ``UInt32.toNat)
      (mkApp2 (mkConst ``rdU32At) (mkApp (mkConst ``SizedBytes.toList) sp.origHdr20Sb) (mkNatLit 8))
    let hGe ← mkDecideProof (← mkLe (← mkAdd inSzE stateSzE) rd8)
    let hEq8 := mkAppN (mkConst ``rdU32At_sbConcat_left)
      #[sp.origHdr20Sb, sp.origBodySb, origSb, mkNatLit 8, sp.hOrigHdrV, sp.hOrigBodyV,
        sp.hOrigSplit,
        ← mkDecideProof (← mkLe (mkNatLit 12) (mkApp (mkConst ``SizedBytes.len) sp.origHdr20Sb))]
    let hEq8N ← mkCongrArg (mkConst ``UInt32.toNat) hEq8
    let leLam ← withLocalDeclD `x natTy fun xF => do
      mkLambdaFVars #[xF] (← mkLe (← mkAdd inSzE stateSzE) xF)
    mkEqMPR (← mkCongrArg leLam hEq8N) hGe
  let hEmapSp0 := mkSbConcatEq eHdr24Sb eRest0Sb emapSb
  let mkEmapRdWordEq (idx want : Nat) : MetaM Lean.Expr := do
    let hRdU := mkAppN (mkConst ``rdU32At_sbConcat_left)
      #[eHdr24Sb, eRest0Sb, emapSb, mkNatLit (4 * idx), mkSbValidProof eHdr24Sb,
        mkSbValidProof eRest0Sb, hEmapSp0,
        ← mkDecideProof (← mkLe (mkNatLit (4 * idx + 4))
          (mkApp (mkConst ``SizedBytes.len) eHdr24Sb))]
    let hLenE ← mkDecideProof (← mkLe (mkNatLit (4 * idx + 4))
      (mkApp (mkConst ``SizedBytes.len) emapSb))
    let leLam ← withLocalDeclD `l natTy fun lF => do
      mkLambdaFVars #[lF] (← mkLe (mkNatLit (4 * idx + 4)) lF)
    let hLenList ← mkEqMPR
      (← mkCongrArg leLam (mkApp (mkConst ``SizedBytes.toList_length) emapSb)) hLenE
    let h32 := mkAppN (mkConst ``rd32At_eq_rdU32At)
      #[mkApp (mkConst ``SizedBytes.toList) emapSb, mkNatLit (4 * idx), hLenList]
    let hComb ← mkEqTrans h32 hRdU
    mkEqTrans (← mkCongrArg (mkConst ``UInt32.toNat) hComb)
      (mkDefEqRefl natTy (mkApp (mkConst ``UInt32.toNat)
        (mkApp2 (mkConst ``rdU32At) (mkApp (mkConst ``SizedBytes.toList) eHdr24Sb)
          (mkNatLit (4 * idx)))) (mkNatLit want))
  let hEmapNPi ← mkEmapRdWordEq 2 eNPi
  let hEmapNFlop ← mkEmapRdWordEq 3 BioBdmaState.qtype.size
  let hEmapNPo ← mkEmapRdWordEq 4 1297
  let hEmapDims ← mkAppM ``And.intro #[hEmapNFlop, hEmapNPo]
  let mkMwwWordEq (off val : Nat) : MetaM Lean.Expr := do
    if off + 4 ≤ 40 then
      let hRd := mkAppN (mkConst ``rdU32At_sbConcat_left)
        #[wHdr40Sb, wRest0Sb, wordWitSb, mkNatLit off, mkSbValidProof wHdr40Sb,
          mkSbValidProof wRest0Sb, hWHdrSp,
          ← mkDecideProof (← mkLe (mkNatLit (off + 4))
            (mkApp (mkConst ``SizedBytes.len) wHdr40Sb))]
      mkEqTrans (← mkCongrArg (mkConst ``UInt32.toNat) hRd)
        (mkDefEqRefl natTy (mkHdrRd off) (mkNatLit val))
    else
      let preS := sliceSb st3.mwwBA 0 off
      let midS := sliceSb st3.mwwBA off (off + 4)
      let postS := sliceSb st3.mwwBA (off + 4) st3.mwwBA.size
      let hSp := mkSbConcat3Eq preS midS postS wordWitSb
      let hOff := mkDefEqRefl natTy (mkApp (mkConst ``SizedBytes.len) preS) (mkNatLit off)
      let hMid := mkAppN (mkConst ``rdU32At_sbMiddle0)
        #[preS, midS, postS, wordWitSb, mkNatLit off, mkSbValidProof preS, mkSbValidProof midS,
          mkSbValidProof postS, hSp, hOff,
          ← mkDecideProof (← mkLe (mkNatLit 4) (mkApp (mkConst ``SizedBytes.len) midS))]
      mkEqTrans (← mkCongrArg (mkConst ``UInt32.toNat) hMid)
        (mkDefEqRefl natTy (mkApp (mkConst ``UInt32.toNat)
          (mkApp2 (mkConst ``sbWord32) midS (mkNatLit 0))) (mkNatLit val))
  let hW4 ← mkMwwWordEq 4 nFns
  let hW8 ← mkMwwWordEq 8 nFr
  let hW12 ← mkMwwWordEq 12 nSl
  let hW16 ← mkMwwWordEq 16 nSL
  let hW20 ← mkMwwWordEq 20 nAux
  let hW24 ← mkMwwWordEq 24 1297
  let hRootBase ← mkMwwWordEq (rootFrOff + 4) rootBase
  let hRootInOff ← mkMwwWordEq rootSlOff rootInLitOff
  let hFrOff := mkDefEqRefl natTy
    (← mkAdd (← mkAdd (mkApp (mkConst ``mwwFrameMetaOff) (mkNatLit nFns))
      (← mkMul (mkNatLit 8) (← mkSub (mkNatLit nFr) (mkNatLit 1)))) (mkNatLit 4))
    (mkNatLit (rootFrOff + 4))
  let hSlOff := mkDefEqRefl natTy
    (← mkAdd (mkApp2 (mkConst ``mwwSlotMetaOff) (mkNatLit nFns) (mkNatLit nFr))
      (← mkMul (mkNatLit 12) (mkNatLit rootBase)))
    (mkNatLit rootSlOff)
  let hPiOffConst := mkDefEqRefl natTy
    (← mkAdd (mkApp3 (mkConst ``mwwSlotLitsOff) (mkNatLit nFns) (mkNatLit nFr) (mkNatLit nSl))
      (← mkMul (mkNatLit 4) (mkNatLit rootInLitOff)))
    (mkApp (mkConst ``SizedBytes.len) wPrePiSb)
  let hStOffConst := mkDefEqRefl natTy
    (← mkAdd (mkApp3 (mkConst ``mwwSlotLitsOff) (mkNatLit nFns) (mkNatLit nFr) (mkNatLit nSl))
      (← mkMul (mkNatLit 4) (← mkAdd (mkNatLit rootInLitOff) inSzE)))
    (mkApp (mkConst ``SizedBytes.len) wPreStSb)
  let hPoOffConst := mkDefEqRefl natTy
    (mkAppN (mkConst ``mwwPoIdxOff)
      #[mkNatLit nFns, mkNatLit nFr, mkNatLit nSl, mkNatLit nSL, mkNatLit nAux])
    (mkApp (mkConst ``SizedBytes.len) wPrePoSb)
  let hRmOffConst := mkDefEqRefl natTy
    (mkAppN (mkConst ``mwwRmapOff)
      #[mkNatLit nFns, mkNatLit nFr, mkNatLit nSl, mkNatLit nSL, mkNatLit nAux, mkNatLit 1297])
    (mkApp (mkConst ``SizedBytes.len) wPreRmSb)
  let hPiOffEq := mkAppN (mkConst ``mwwPiOff_of_words)
    #[wordWitSb, mkNatLit nFns, mkNatLit nFr, mkNatLit nSl, mkNatLit (rootFrOff + 4),
      mkNatLit rootBase, mkNatLit rootSlOff, mkNatLit rootInLitOff,
      mkApp (mkConst ``SizedBytes.len) wPrePiSb,
      hW4, hW8, hW12, hFrOff, hRootBase, hSlOff, hRootInOff, hPiOffConst]
  let hStOffEq := mkAppN (mkConst ``bioMwwStOff_of_words)
    #[wordWitSb, mkNatLit nFns, mkNatLit nFr, mkNatLit nSl, mkNatLit (rootFrOff + 4),
      mkNatLit rootBase, mkNatLit rootSlOff, mkNatLit rootInLitOff,
      mkApp (mkConst ``SizedBytes.len) wPreStSb,
      hW4, hW8, hW12, hFrOff, hRootBase, hSlOff, hRootInOff, hStOffConst]
  let hPoOffEq := mkAppN (mkConst ``mwwPoOff_of_words)
    #[wordWitSb, mkNatLit nFns, mkNatLit nFr, mkNatLit nSl, mkNatLit nSL, mkNatLit nAux,
      mkApp (mkConst ``SizedBytes.len) wPrePoSb,
      hW4, hW8, hW12, hW16, hW20, hPoOffConst]
  let hRmOffEq := mkAppN (mkConst ``mwwRmOff_of_words)
    #[wordWitSb, mkNatLit nFns, mkNatLit nFr, mkNatLit nSl, mkNatLit nSL, mkNatLit nAux,
      mkNatLit 1297, mkApp (mkConst ``SizedBytes.len) wPreRmSb,
      hW4, hW8, hW12, hW16, hW20, hW24, hRmOffConst]
  let hMwwInPi ← do
    let pred ← withLocalDeclD `k natTy fun kF => withLocalDeclD `w (mkConst ``UInt32) fun wF => do
      mkLambdaFVars #[kF, wF] (← mkAppM ``BEq.beq #[wF, mkApp (mkConst ``canonicalBioPiLit) kF])
    let chkE := mkAppN (mkConst ``checkSbWords) #[wPiSb, pred, mkNatLit 0, inSzE]
    pure <| mkAppN (mkConst ``bioMwwRootInPi_of_slice)
      #[ wordWitSb, wPrePiSb, wPiSb, wPostPiSb
       , mkSbValidProof wPrePiSb, mkSbValidProof wPiSb, mkSbValidProof wPostPiSb
       , mkSbConcat3Eq wPrePiSb wPiSb wPostPiSb wordWitSb, hPiOffEq
       , ← mkDecideProof
           (← mkLe (← mkMul (mkNatLit 4) inSzE) (mkApp (mkConst ``SizedBytes.len) wPiSb))
       , mkDefEqRefl boolTy chkE (mkConst ``Bool.true) ]
  let hMwwInSt ← do
    let pred ← withLocalDeclD `g natTy fun gF => withLocalDeclD `w (mkConst ``UInt32) fun wF => do
      let idx ← mkMul (mkNatLit 2) (← mkAdd (← mkAdd inSzE (mkNatLit 1)) gF)
      mkLambdaFVars #[gF, wF] (← mkAppM ``BEq.beq #[wF, mkApp (mkConst ``UInt32.ofNat) idx])
    let chkE := mkAppN (mkConst ``checkSbWords) #[wStSb, pred, mkNatLit 0, stateSzE]
    pure <| mkAppN (mkConst ``bioMwwRootInSt_of_slice)
      #[ wordWitSb, wPreStSb, wStSb, wPostStSb
       , mkSbValidProof wPreStSb, mkSbValidProof wStSb, mkSbValidProof wPostStSb
       , mkSbConcat3Eq wPreStSb wStSb wPostStSb wordWitSb, hStOffEq
       , ← mkDecideProof
           (← mkLe (← mkMul (mkNatLit 4) stateSzE) (mkApp (mkConst ``SizedBytes.len) wStSb))
       , mkDefEqRefl boolTy chkE (mkConst ``Bool.true) ]
  let hPoIdxEq ← do
    let pred ← withLocalDeclD `j natTy fun jF => withLocalDeclD `w (mkConst ``UInt32) fun wF => do
      mkLambdaFVars #[jF, wF] (← mkAppM ``BEq.beq #[mkApp (mkConst ``UInt32.toNat) wF,
        mkApp (mkConst ``bioOutSrcBit) jF])
    let chkE := mkAppN (mkConst ``checkSbWords) #[wPoSb, pred, mkNatLit 0, mkNatLit 1297]
    pure <| mkAppN (mkConst ``bioMwwPoIdx_of_slice)
      #[ wordWitSb, wPrePoSb, wPoSb, wRmSb
       , mkSbValidProof wPrePoSb, mkSbValidProof wPoSb, mkSbValidProof wRmSb
       , mkSbConcat3Eq wPrePoSb wPoSb wRmSb wordWitSb, hPoOffEq
       , ← mkDecideProof (← mkLe (mkNatLit (4 * 1297)) (mkApp (mkConst ``SizedBytes.len) wPoSb))
       , mkDefEqRefl boolTy chkE (mkConst ``Bool.true) ]
  let hRmapAgree ← do
    let pred ← withLocalDeclD `u natTy fun uF => withLocalDeclD `w (mkConst ``UInt32) fun wF => do
      let sh ← mkAppM ``HShiftRight.hShiftRight #[wF, mkApp (mkConst ``UInt32.ofNat) (mkNatLit 1)]
      let c1 ← mkAppM ``BEq.beq #[mkApp (mkConst ``UInt32.toNat) sh,
        mkApp2 (mkConst ``PackedPerm16k.get) st2.rmapFwdC uF]
      let lo ← mkAppM ``HAnd.hAnd #[wF, mkApp (mkConst ``UInt32.ofNat) (mkNatLit 1)]
      let c2 ← mkAppM ``BEq.beq #[← mkAppM ``bne #[lo, mkApp (mkConst ``UInt32.ofNat) (mkNatLit 0)],
        mkApp2 (mkConst ``Nat.testBit) invMaskC uF]
      mkLambdaFVars #[uF, wF] (mkApp2 (mkConst ``and) c1 c2)
    let chkE := mkAppN (mkConst ``checkSbWords) #[wRmSb, pred, mkNatLit 0, stateSzE]
    pure <| mkAppN (mkConst ``bioMwwRmap_of_slice)
      #[ wordWitSb, wPreRmSb, wRmSb, st2.rmapFwdC, st2.rmapInvC, st2.rmapChkC, invMaskC
       , mkSbValidProof wPreRmSb, mkSbValidProof wRmSb
       , mkSbConcatEq wPreRmSb wRmSb wordWitSb, hRmOffEq
       , ← mkDecideProof
           (← mkLe (← mkMul (mkNatLit 4) stateSzE) (mkApp (mkConst ``SizedBytes.len) wRmSb))
       , mkDefEqRefl boolTy chkE (mkConst ``Bool.true) ]
  let hEmapPiBnd ← do
    let pred ← withLocalDeclD `i natTy fun iF => withLocalDeclD `w (mkConst ``UInt32) fun wF => do
      let c1 ← mkAppM ``BEq.beq #[wF, mkApp (mkConst ``UInt32.ofNat) (mkNatLit 0xFFFFFFFF)]
      let sh ← mkAppM ``HShiftRight.hShiftRight #[wF, mkApp (mkConst ``UInt32.ofNat) (mkNatLit 1)]
      let c2 ← mkDecide (← mkLe (mkApp (mkConst ``UInt32.toNat) sh) inSzE)
      mkLambdaFVars #[iF, wF] (mkApp2 (mkConst ``or) c1 c2)
    let chkE := mkAppN (mkConst ``checkSbWords) #[ePiSb, pred, mkNatLit 0, mkNatLit eNPi]
    pure <| mkAppN (mkConst ``bioEmapPiBnd_of_slice)
      #[ emapSb, eHdr24Sb, ePiSb, ePostPiSb, mkNatLit eNPi
       , mkSbValidProof eHdr24Sb, mkSbValidProof ePiSb, mkSbValidProof ePostPiSb
       , mkSbConcat3Eq eHdr24Sb ePiSb ePostPiSb emapSb
       , mkDefEqRefl natTy (mkApp (mkConst ``SizedBytes.len) eHdr24Sb) (mkNatLit 24), hEmapNPi
       , ← mkDecideProof (← mkLe (mkNatLit (4 * eNPi)) (mkApp (mkConst ``SizedBytes.len) ePiSb))
       , mkDefEqRefl boolTy chkE (mkConst ``Bool.true) ]
  let hEmapFlop ← do
    let pred ← withLocalDeclD `u natTy fun uF => withLocalDeclD `w (mkConst ``UInt32) fun wF => do
      let base := mkApp (mkConst ``UInt32.ofNat) (← mkMul (mkNatLit 2)
        (← mkAdd (← mkAdd inSzE (mkNatLit 1))
          (mkApp2 (mkConst ``PackedPerm16k.get) st2.rmapFwdC uF)))
      let invU ← mkAppM ``ite #[← mkEq (mkApp2 (mkConst ``Nat.testBit) invMaskC uF)
        (mkConst ``Bool.true),
        mkApp (mkConst ``UInt32.ofNat) (mkNatLit 1), mkApp (mkConst ``UInt32.ofNat) (mkNatLit 0)]
      let rhs ← mkAppM ``HXor.hXor #[base, invU]
      mkLambdaFVars #[uF, wF] (← mkAppM ``BEq.beq #[wF, rhs])
    let chkE := mkAppN (mkConst ``checkSbWords) #[eFlSb, pred, mkNatLit 0, stateSzE]
    pure <| mkAppN (mkConst ``bioEmapFlop_of_slice)
      #[ emapSb, ePreFlSb, eFlSb, ePostFlSb, mkNatLit eNPi
       , st2.rmapFwdC, st2.rmapInvC, st2.rmapChkC, invMaskC
       , mkSbValidProof ePreFlSb, mkSbValidProof eFlSb, mkSbValidProof ePostFlSb
       , mkSbConcat3Eq ePreFlSb eFlSb ePostFlSb emapSb, hEmapNPi
       , mkDefEqRefl natTy (mkApp (mkConst ``SizedBytes.len) ePreFlSb)
           (← mkMul (mkNatLit 4) (mkApp (mkConst ``offEmapFlop) (mkNatLit eNPi)))
       , ← mkDecideProof
           (← mkLe (← mkMul (mkNatLit 4) stateSzE) (mkApp (mkConst ``SizedBytes.len) eFlSb))
       , mkDefEqRefl boolTy chkE (mkConst ``Bool.true) ]
  let hWordHdr ← addCheckedThm ns "wordHdr" hWordHdr
  let hEmapDims ← addCheckedThm ns "emapDims" hEmapDims
  let hOrigAVal ← addCheckedThm ns "origAVal" hOrigAVal
  let hMwwInPi ← addCheckedThm ns "mwwInPi" hMwwInPi
  let hMwwInSt ← addCheckedThm ns "mwwInSt" hMwwInSt
  let hPoIdxEq ← addCheckedThm ns "poIdxEq" hPoIdxEq
  let hRmapAgree ← addCheckedThm ns "rmapAgree" hRmapAgree
  let hEmapPiBnd ← addCheckedThm ns "emapPiBnd" hEmapPiBnd
  let hEmapFlop ← addCheckedThm ns "emapFlop" hEmapFlop
  return { hWordHdr, hEmapDims, hOrigAVal, hMwwInPi, hMwwInSt, hEmapPiBnd, hEmapFlop
         , hRmapAgree, hPoIdxEq }

/-- Phase 5: Assemble `SizedBytes` boundary proofs and declare
`Live.bio_silicon_verified_of_mulCut`, `Live.po_bridge_tieoffs_135_unsat_post`, and
`Live.mut_po_irq0_sat_post`. -/
private def phase5DeclareZeroGapCerts (st1 : Phase1State) (st2 : Phase2State)
    (st3 : Phase3State) (st4 : Phase4State) : MetaM Unit := do
  let natTy := mkConst ``Nat
  let stateSzE := mkApp (mkConst ``QType.size) (mkConst ``BioBdmaState.qtype)
  let finStTy := mkApp (mkConst ``Fin) stateSzE
  let boolTy := mkConst ``Bool
  let invMaskVal := packInvBitMask st2.fullRMap
  let invMaskNm := liveNs ++ `invBitMask
  addDecl <| .defnDecl
    { name := invMaskNm, levelParams := [], type := natTy, value := mkNatLit invMaskVal
    , hints := .abbrev, safety := .safe }
  let invMaskC := mkConst invMaskNm
  let invBitNm := liveNs ++ `invBit
  let invBitVal ← withLocalDeclD `u finStTy fun uF => do
    mkLambdaFVars #[uF] (mkApp2 (mkConst ``Nat.testBit) invMaskC (← mkAppM ``Fin.val #[uF]))
  addDecl <| .defnDecl
    { name := invBitNm, levelParams := [], type := ← mkArrow finStTy boolTy, value := invBitVal
    , hints := .abbrev, safety := .safe }
  let invBitC := mkConst invBitNm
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
  let hNlEq := mkDefEqRefl (mkConst ``SizedBytes) nlSbC nlC
  let hBioShaRawC := mkConst (liveNs ++ `bioNetlist_sha256_verified)
  let shaLam := mkLambda `s .default (mkConst ``SizedBytes)
    (mkApp3 (mkConst ``Eq [.succ .zero])
      (mkApp (mkConst ``List [.zero]) (mkConst ``UInt8))
      (mkApp (mkConst ``sha256Digest) (mkApp (mkConst ``SizedBytes.toList) (mkBVar 0)))
      (mkConst ``bioNetlistSha256Bytes))
  let hBioShaC ← addCheckedThm liveNs "bioShaC" (← mkEqMP (← mkCongrArg shaLam hNlEq) hBioShaRawC)
  let hPkgEq ← buildBioPkgEqProof liveNs pkgC
  IO.println "  [Phase 5a] pkgEq (59 W2AG fns) OK"
  let sp ← buildBioShardProofs liveNs st3 st4 origC coverSb
  IO.println "  [Phase 5b] shard proofs (47 trims + 46 CEC + cover) OK"
  let bp ← buildBioBoundaryProofs liveNs st2 st3 invMaskC origC wordWitC emapC sp
  IO.println "  [Phase 5c] boundary slice proofs (MWW1 + EMAP) OK"
  let emapBytesNm := liveNs ++ `emap_bytes
  let vspBytesNm := liveNs ++ `vsp_bytes
  let mulRdBytesNm := liveNs ++ `mulRd256_cec2_bytes
  addDecl <| .defnDecl
    { name := emapBytesNm, levelParams := [], type := mkConst ``SizedBytes, value := emapC
    , hints := .regular 0, safety := .safe }
  addDecl <| .defnDecl
    { name := vspBytesNm, levelParams := [], type := mkConst ``SizedBytes, value := vspC
    , hints := .regular 0, safety := .safe }
  addDecl <| .defnDecl
    { name := mulRdBytesNm, levelParams := [], type := mkConst ``SizedBytes, value := sp.mulSubSb
    , hints := .regular 0, safety := .safe }
  let mulCutHypTy ← withLocalDeclD `subProb (mkConst ``CecProb) fun pF => do
    let parseTy ← mkEq
      (mkApp (mkConst ``parseCecProb) (mkApp (mkConst ``SizedBytes.toList) (mkConst mulRdBytesNm)))
      (mkApp2 (mkConst ``Option.some [.zero]) (mkConst ``CecProb) pF)
    mkForallFVars #[pF] (mkForall `hSub .default parseTy
      (mkApp (mkConst ``MiterEquiv) (mkApp (mkConst ``CecProb.toMiter) pF)))
  let mainVal ← withLocalDeclD `hMulCut mulCutHypTy fun hMulF => do
    let body := mkAppN (mkConst ``bio_zero_gap_live_of_mulCut)
      #[ mkNatLit maskCoverCapBio, st2.rmapC, invBitC, st2.bijC
       , nlC, elabC, pkgC, origC, emapC, vspC, wordWitC, coverSb
       , hPkgEq
       , sp.origHdr20Sb, sp.origBodySb
       , mkNatLit st3.bundle.nOrigOuts, mkNatLit st3.bundle.totalCoverEntries
       , sp.nonMulListE, sp.mulTriple
       , oW, oE, oM, oV, oCov
       , sp.hOrigHdrV, sp.hOrigBodyV, sp.hOrigSplit, sp.hOrigHdrLen, sp.hOrigOutEq
       , sp.hOutValid, sp.hAlign, sp.hOrigIdxLen, sp.hTrimAll, sp.hEntEq, sp.hCovSplit
       , st4.hCoverPost, sp.hNonMulAll
       , st4.hModWordPost, bp.hWordHdr, st2.hElabPost, st4.hEmapPost, st2.hVspPost, hBioShaC
       , bp.hEmapDims, bp.hOrigAVal, bp.hMwwInPi, bp.hMwwInSt, bp.hEmapPiBnd, bp.hEmapFlop
       , bp.hRmapAgree, bp.hPoIdxEq, hMulF ]
    mkLambdaFVars #[hMulF] body
  let mainTy ← withLocalDeclD `hMulCut mulCutHypTy fun _ => do
    let conc ← withLocalDeclD `w (mkConst ``ElabAigWire) fun wF =>
      withLocalDeclD `emap (mkConst ``ElabToMiterMap) fun eF => do
        let flEq ← mkEq (mkApp (mkConst ``ElabAigWire.nFlop) wF) stateSzE
        withLocalDeclD `hFlopSz flEq fun hFlF => do
          let p1 ← mkEq (mkApp (mkConst ``parseElabAigWire)
              (mkApp (mkConst ``SizedBytes.toList) (mkConst (liveNs ++ `elabAigWire_bytes))))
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
    pure <| mkForall `hMulCut .default mulCutHypTy conc
  addDecl <| .thmDecl
    { name := liveNs ++ `bio_silicon_verified_of_mulCut, levelParams := []
    , type := mainTy, value := mainVal }
  let topVal ← withLocalDeclD `hMulCut mulCutHypTy fun hMulF => do
    let ex := mkApp (mkConst (liveNs ++ `bio_silicon_verified_of_mulCut)) hMulF
    let exS1 ← mkAppM ``Classical.choose_spec #[ex]
    let exS2 ← mkAppM ``Classical.choose_spec #[exS1]
    let exS3 ← mkAppM ``Classical.choose_spec #[exS2]
    let certPrf ← mkAppM ``And.right #[← mkAppM ``And.right #[exS3]]
    let hStepPrf ← mkAppM ``bioSiliconStep_of_cert #[certPrf]
    let topPrf ← mkAppM ``siliconStep_inherits_top_props #[st2.bijC, hStepPrf]
    mkLambdaFVars #[hMulF] topPrf
  addDecl <| .thmDecl
    { name := liveNs ++ `bio_silicon_inherits_top_props_of_mulCut, levelParams := []
    , type := ← inferType topVal, value := topVal }
  let hBrTie := st4.cecPrfs[46]!
  addDecl <| .thmDecl
    { name := liveNs ++ `po_bridge_tieoffs_135_unsat_post, levelParams := []
    , type := ← inferType hBrTie, value := hBrTie }
  let hMut := st4.cecPrfs[47]!
  addDecl <| .thmDecl
    { name := liveNs ++ `mut_po_irq0_sat_post, levelParams := []
    , type := ← inferType hMut, value := hMut }
  let imgs ← LeanQbe.Attest.loadedImages; let fms ← LeanQbe.Attest.loadedFlatModules
  IO.println <| s!"BioLiveWholeBlock ZERO-GAP OK: 11,849/11,849 FF + 1,297 POs " ++
    s!"(46/47 shards = 12,890/13,146 outs + 135 bridge tie-offs rc=20 + mut_po_irq0 rc=10; " ++
    s!"only mul_rd_ff_256 hypothesis open), imgs={imgs}, flat={fms}, sha={st1.tSha}ms, " ++
    s!"gold={st3.tGoldMs}ms, elabVsp={st2.tElabAig}ms, prep={st3.tPrep}ms, " ++
    s!"bound={st4.tBound}ms, cover={st4.tCover}ms, cec={st4.tCec}ms"

end

/-! ## 4. Live Zero-Gap Ground Attestation & Strict Axiom Audit -/

public section
set_option maxHeartbeats 8000000 in
run_meta do
  let st1 ← Core.withCurrHeartbeats phase1AttestNetlistSha256
  let st2 ← Core.withCurrHeartbeats (phase2ElabAndAttestFrontend st1)
  let st3 ← Core.withCurrHeartbeats (phase3PrepareWitnesses st1 st2)
  let st4 ← Core.withCurrHeartbeats (phase4RunJitChecks st2 st3)
  Core.withCurrHeartbeats (phase5DeclareZeroGapCerts st1 st2 st3 st4)
end

#print axioms Live.bijective_rmap_11849
#print axioms Live.bioNetlist_sha256_verified
#print axioms Live.elab_aig_11849_verified
#print axioms Live.bio_silicon_verified_of_mulCut
#print axioms Live.bio_silicon_inherits_top_props_of_mulCut
#print axioms Live.po_bridge_tieoffs_135_unsat_post
#print axioms Live.mut_po_irq0_sat_post

run_meta do
  let imgs ← LeanQbe.Attest.loadedImages; let fms ← LeanQbe.Attest.loadedFlatModules
  unless imgs == 6 || (imgs == 0 && fms == 6) do
    let msg := s!"BioLiveWholeBlock: expected 6 loaded images " ++
      s!"(sha256+vsp+elabAig+wordAig+shardCover+cec), got ({imgs},{fms})"
    throwError "{msg}"
  let bijAxs ← collectAxioms ``Live.bijective_rmap_11849
  for ax in bijAxs do
    unless LeanQbe.T.Native.Std3Guard.allowedStd3Axioms.contains ax do
      throwError "BioLiveWholeBlock: Live.bijective_rmap_11849 has non-std3 axiom {ax}"
  auditStd3PlusNativeObs
    [``Live.bio_silicon_verified_of_mulCut, ``Live.bio_silicon_inherits_top_props_of_mulCut] 99
  auditStd3PlusNativeObs
    [ ``Live.bioNetlist_sha256_verified
    , ``Live.elab_aig_11849_verified
    , ``Live.po_bridge_tieoffs_135_unsat_post
    , ``Live.mut_po_irq0_sat_post ] 1
  IO.println <| s!"BioLiveWholeBlock ZERO-GAP AXIOM AUDIT OK: imgs={imgs}, flat={fms}, " ++
    "kernel_bijective_rmap=std3, 99_obs_ground_thm, std3_plus_obs=true"

end Bao1xBioNetlist.BioLiveWholeBlock
