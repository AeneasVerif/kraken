/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TinySilicon.ZeroGapDimacs
public import LeanQbe.T.Examples.Quartz.TinySilicon.Verify.PostPnrStructuralAudit
public import LeanQbe.T.Examples.Quartz.TinySilicon.Verify.ZeroGapBuilder
public import LeanQbe.T.Examples.Cec.Netlist.SiliconMiterBridge
public import LeanQbe.T.Examples.Cec.Netlist.RMapBijectivity
public import LeanQbe.T.Examples.Crypto.HmacHkdf.Cert
public import LeanQbe.T.Examples.Quartz.Backend.WordAigNative.Cert
public import LeanQbe.T.Examples.Quartz.Bao1x.Netlist.QuartzWordCerts.Codec
public import LeanQbe.T.Examples.Cec.ElabAigNative.Cert
public import LeanQbe.T.Examples.Cec.VerilogSpanNative.Cert
public import LeanQbe.T.Examples.Cec.ShardCoverNative.Cert
public import LeanQbe.T.Examples.Bitblast.Ref.Tseitin
public import LeanQbe.T.Examples.Cec.Model.Strash
public import LeanQbe.T.Examples.Cec.Model.Checker
public import LeanQbe.T.Examples.Native.CecProc
public import LeanQbe.T.Examples.Quartz.Backend.FastEncode
public import LeanQbe.T.Native.Std3Guard
public import Tier1.PostKit
public import LeanQbeAttest
import Tier1.Host
import Tier1.Host.CecX64
import LeanQbe.T.Amd64.Examples.NativeHmacHkdf
import LeanQbe.T.Amd64.Examples.NativeWordAig
import LeanQbe.T.Amd64.Examples.NativeElabAig
import LeanQbe.T.Amd64.Examples.NativeVerilogSpan
import LeanQbe.T.Amd64.Examples.NativeShardCover
public meta import Lean
public meta import LeanQbeAttest
public meta import Tier1.PostKit
public meta import TinySilicon.ZeroGapDimacs
public meta import LeanQbe.T.Examples.Quartz.TinySilicon.Verify.PostPnrStructuralAudit
public meta import LeanQbe.T.Examples.Quartz.TinySilicon.Verify.ZeroGapBuilder
public meta import LeanQbe.T.Examples.Cec.Netlist.SiliconMiterBridge
public meta import LeanQbe.T.Examples.Cec.Netlist.RMapBijectivity
public meta import LeanQbe.T.Examples.Cec.Netlist.NativeWitnessEmit
public meta import LeanQbe.T.Examples.Crypto.HmacHkdf.Cert
public meta import LeanQbe.T.Examples.Quartz.Backend.WordAigNative.Cert
public meta import LeanQbe.T.Examples.Quartz.Bao1x.Netlist.QuartzWordCerts.Codec
public meta import LeanQbe.T.Examples.Cec.ElabAigNative.Cert
public meta import LeanQbe.T.Examples.Cec.VerilogSpanNative.Cert
public meta import LeanQbe.T.Examples.Cec.ShardCoverNative.Cert
public meta import LeanQbe.T.Examples.Bitblast.Ref.Tseitin
public meta import LeanQbe.T.Examples.Cec.Model.Strash
public meta import LeanQbe.T.Examples.Cec.Model.Checker
public meta import LeanQbe.T.Examples.Native.CecProc
public meta import LeanQbe.T.Examples.Quartz.Backend.FastEncode
public meta import LeanQbe.T.Native.Std3Guard
meta import Tier1.Host
meta import Tier1.Host.CecX64
meta import LeanQbe.T.Amd64.Examples.NativeHmacHkdf
meta import LeanQbe.T.Amd64.Examples.NativeWordAig
meta import LeanQbe.T.Amd64.Examples.NativeElabAig
meta import LeanQbe.T.Amd64.Examples.NativeVerilogSpan
meta import LeanQbe.T.Amd64.Examples.NativeShardCover
public meta import Bao1xNetlist.JitCecCore

/-!
# Chip-Agnostic Tier-1 JIT-Attested Zero-Gap Post-P&R Certification Driver
(`TinySilicon.ZeroGapCert`)

Reusable Tier-1 Zero-Gap post-P&R open-PDK verification infrastructure uniting all 6 verified
x86-64 JIT images (`sha256HashProc`, `modWordToMiterCheckProc`, `elabAigCheckProc`,
`elabToMiterCheckProc`, `verilogSpanCheckProc`, `cecProc`, plus optional COI sharding via
`trimWitnessProc` + `maskCoverProc`) with **zero** unproved lowering hypotheses and **zero**
full-buffer kernel byte decoding:

1. **Pure `<= std3` Lifting Bridges (`#assert_std3`):**
   - `sha256Digest_of_runExec`, `modWordToMiterPost_of_runExec`, `elabAigPost_of_runExec`,
     `elabToMiterPost_of_runExec`, `verilogSpanPost_of_runExec`, `miterEquiv_of_cecRunExec`,
     `miterEquiv_of_subSbTrivial`, `miterNonEquiv_of_checkMutantCex`, and COI-sharded
     `miterEquiv_of_shardedCecPosts`.
   - Re-exports `TinySilicon.ZeroGapDimacs` (`sbRdU32`, `gateSliceSb`, `outSliceSb`,
     `encodeMiterDimacsSb`, `miterEquiv_of_lratRunExec_eq`, `miterNonEquiv_of_checkMutantCex`)
     plus `checkTinyBoundary` discharging `SiliconMiterBridge.BoundaryAlign` in one `rfl` check.
   - Master composition theorem `zeroGap_stepEquiv_of_sbPosts` plus multi-cycle trace equivalence
     (`traceEquiv_of_qSeqSiliconStepEquiv`) and unconditional safety transfer
     (`safetyOut_of_qSeqSiliconStepEquiv`, `safetyOut_trace_of_qSeqSiliconStepEquiv`).
2. **Reusable `MetaM` Driver (`certifyPostPnrZeroGap`):**
   - Executes all verified native x86-64 checkers (direct or COI-sharded via verified x86-64
     FRAIGing + Kissat `cecProc`) + a kernel-checked 1-bit flipped negative-control mutant,
     declaring `<ns>.nl_sha256_verified`, `<ns>.bijective_rmap`, `<ns>.postpnr_step_equiv`, and
     `<ns>.mutant_nonequiv`.
   - Provides `auditStd3PlusNativeObs` verifying strictly `<= std3` + pinned `_native_obs` only.
-/

set_option autoImplicit false

namespace ZeroGapCert

open Std.Internal.Sat
open LeanQbe.T.Native
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Crypto.HmacHkdf
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Model
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.Netlist
open LeanQbe.T.Examples.Cec.Netlist.SiliconAlign
open LeanQbe.T.Examples.Cec.Netlist.RMapBijectivity
open LeanQbe.T.Examples.Cec.Netlist.SiliconMiterBridge
open LeanQbe.T.Examples.Cec.ElabAigNative
open LeanQbe.T.Examples.Cec.VerilogSpanNative
open LeanQbe.T.Examples.Cec.ShardCoverNative
open LeanQbe.T.Examples.Native.CecProc
open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Backend
open LeanQbe.T.Examples.Quartz.Backend.TraceEquiv
open LeanQbe.T.Examples.Quartz.Backend.WordAigNative
open LeanQbe.T.Examples.Quartz.TinySilicon.Emit.Verilog2001
open LeanQbe.T.Examples.Quartz.TinySilicon.Verify.PostPnrStructuralAudit
open LeanQbe.T.Examples.Quartz.TinySilicon.Verify.ZeroGapBuilder
open QuartzWordCerts

/-! ## 1. Pure `<= std3` Hex Codec, `O(1)` GMP `SizedBytes` Word Reads, & Range Checkers -/

@[expose] public section

/-- Decode a single ASCII hexadecimal digit (`0-9`, `a-f`, `A-F`) into `0..15`. -/
def hexNibble (c : Char) : Nat :=
  if '0' ≤ c && c ≤ '9' then c.toNat - '0'.toNat
  else if 'a' ≤ c && c ≤ 'f' then c.toNat - 'a'.toNat + 10
  else if 'A' ≤ c && c ≤ 'F' then c.toNat - 'A'.toNat + 10
  else 0

/-- Decode a list of hexadecimal characters pairwise into bytes. -/
def hexCharsToBytes : List Char → List UInt8
  | hi :: lo :: rest => UInt8.ofNat (hexNibble hi * 16 + hexNibble lo) :: hexCharsToBytes rest
  | _ => []

/-- Convert a 64-character SHA-256 hex digest string into its 32-byte `List UInt8`. -/
def hexToBytes32 (hex : String) : List UInt8 :=
  hexCharsToBytes hex.toList

/-- `O(1)` GMP `MWW1` root-input literal read directly from `witSb`. -/
def sbMwwRootInLit (witSb : SizedBytes) (k : Nat) : UInt32 :=
  let nFns := (sbRdU32 witSb 4).toNat
  let nFrames := (sbRdU32 witSb 8).toNat
  let nTotalSlots := (sbRdU32 witSb 12).toNat
  let rootBase := (sbRdU32 witSb (mwwFrameMetaOff nFns + 8 * (nFrames - 1) + 4)).toNat
  let litOff := (sbRdU32 witSb (mwwSlotMetaOff nFns nFrames + 12 * rootBase)).toNat
  sbRdU32 witSb (mwwSlotLitsOff nFns nFrames nTotalSlots + 4 * (litOff + k))

/-- `O(1)` GMP `MWW1` connected-PO index read directly from `witSb`. -/
def sbMwwPoIdxAt (witSb : SizedBytes) (j : Nat) : Nat :=
  let nFns := (sbRdU32 witSb 4).toNat
  let nFrames := (sbRdU32 witSb 8).toNat
  let nTotalSlots := (sbRdU32 witSb 12).toNat
  let nSlotLits := (sbRdU32 witSb 16).toNat
  let nAux := (sbRdU32 witSb 20).toNat
  (sbRdU32 witSb (mwwPoIdxOff nFns nFrames nTotalSlots nSlotLits nAux + 4 * j)).toNat

/-- `O(1)` GMP `MWW1` `RMap` word read directly from `witSb`. -/
def sbMwwRmapWordAt (witSb : SizedBytes) (u : Nat) : UInt32 :=
  let nFns := (sbRdU32 witSb 4).toNat
  let nFrames := (sbRdU32 witSb 8).toNat
  let nTotalSlots := (sbRdU32 witSb 12).toNat
  let nSlotLits := (sbRdU32 witSb 16).toNat
  let nAux := (sbRdU32 witSb 20).toNat
  let nConnPo := (sbRdU32 witSb 24).toNat
  sbRdU32 witSb (mwwRmapOff nFns nFrames nTotalSlots nSlotLits nAux nConnPo + 4 * u)

/-- Scalar dimension header check for `checkTinyBoundaryConn` (supporting `connOutW ≤ outW`,
explicitly right-associated `&&`). -/
def checkTinyDimsConn (inW stateW outW connOutW nPi : Nat)
    (origSb witSb elabSb emapSb : SizedBytes) : Bool :=
  decide (inW + stateW ≤ (sbRdU32 origSb 8).toNat) &&
  (decide (2 * (inW + 1 + stateW) < 4294967296) &&
  (decide ((sbRdU32 witSb 24).toNat = connOutW) &&
  (decide ((sbRdU32 witSb 28).toNat = stateW) &&
  (decide ((sbRdU32 witSb 32).toNat = stateW) &&
  (decide ((sbRdU32 witSb 36).toNat = outW) &&
  (decide ((sbRdU32 elabSb 12).toNat = nPi) &&
  (decide ((sbRdU32 elabSb 16).toNat = stateW) &&
  (decide ((sbRdU32 emapSb 8).toNat = nPi) &&
  (decide ((sbRdU32 emapSb 12).toNat = stateW) &&
   decide ((sbRdU32 emapSb 16).toNat = connOutW))))))))))

/-- Scalar dimension header check for `checkTinyBoundary` (`connOutW = outW`). -/
def checkTinyDims (inW stateW outW nPi : Nat)
    (origSb witSb elabSb emapSb : SizedBytes) : Bool :=
  checkTinyDimsConn inW stateW outW outW nPi origSb witSb elabSb emapSb

/-- `MWW1` left-boundary literal, `RMap`, and PO-identity check via `sbRdU32` + `checkRange`. -/
def checkTinyMwwBoundary (inW stateW outW : Nat) (witSb : SizedBytes)
    (rmap : Fin stateW → Fin stateW) (invBit : Fin stateW → Bool) : Bool :=
  checkRange inW (fun k => sbMwwRootInLit witSb k == UInt32.ofNat (2 * (k + 1))) &&
  (checkRange stateW (fun g =>
    sbMwwRootInLit witSb (inW + g) == UInt32.ofNat (2 * (inW + 1 + g))) &&
  (checkRange stateW (fun u =>
    if h : u < stateW then
      let uF : Fin stateW := ⟨u, h⟩
      let rw := sbMwwRmapWordAt witSb u
      (rw >>> 1).toNat == (rmap uF).val && (((rw &&& 1) != 0) == invBit uF)
    else true) &&
   checkRange outW (fun j => sbMwwPoIdxAt witSb j == j)))

/-- `EMAP` right-boundary PI-bound and flop-mapping check via `sbRdU32` + `checkRange`. -/
def checkTinyEmapBoundary (inW stateW nPi : Nat) (emapSb : SizedBytes)
    (rmap : Fin stateW → Fin stateW) (invBit : Fin stateW → Bool) : Bool :=
  checkRange nPi (fun i =>
    let ml := sbRdU32 emapSb (4 * (offEmapPi + i))
    ml == 0xFFFFFFFF || decide ((ml >>> 1).toNat ≤ inW)) &&
  checkRange stateW (fun u =>
    if h : u < stateW then
      let uF : Fin stateW := ⟨u, h⟩
      let expFlop :=
        UInt32.ofNat (2 * (inW + 1 + (rmap uF).val)) ^^^ (if invBit uF then 1 else 0)
      sbRdU32 emapSb (4 * (offEmapFlop nPi + u)) == expFlop
    else true)

/-- Complete `O(inW + stateW + connOutW + nPi)` GMP-backed kernel boundary check supporting
projected connected outputs (`connOutW ≤ outW`, e.g., internal `clk_en` omitted from external
pins). -/
def checkTinyBoundaryConn (inW stateW outW connOutW nPi : Nat)
    (origSb witSb elabSb emapSb : SizedBytes)
    (rmap : Fin stateW → Fin stateW) (invBit : Fin stateW → Bool) : Bool :=
  checkTinyDimsConn inW stateW outW connOutW nPi origSb witSb elabSb emapSb &&
  (checkTinyMwwBoundary inW stateW connOutW witSb rmap invBit &&
   checkTinyEmapBoundary inW stateW nPi emapSb rmap invBit)

/-- Complete `O(inW + stateW + outW + nPi)` GMP-backed kernel boundary check discharging
`BoundaryAlign`, `w.nFlop = State.size`, `emap.nConnPo = Out.size`, and all `MWW1` dims. -/
def checkTinyBoundary (inW stateW outW nPi : Nat)
    (origSb witSb elabSb emapSb : SizedBytes)
    (rmap : Fin stateW → Fin stateW) (invBit : Fin stateW → Bool) : Bool :=
  checkTinyBoundaryConn inW stateW outW outW nPi origSb witSb elabSb emapSb rmap invBit

/-- `O(|poIdxs|)` GMP-backed kernel check verifying that every listed `ELAG` PO index `j` is in
bounds (`j < nPo`) and carries AIG literal `0` (constant `false`, e.g. SRAM `A_BIST_*` tie-offs). -/
def checkElabPoConstZero (elabSb : SizedBytes) (poIdxs : List Nat) : Bool :=
  let numNets := (sbRdU32 elabSb 8).toNat
  let nPi     := (sbRdU32 elabSb 12).toNat
  let nFlop   := (sbRdU32 elabSb 16).toNat
  let nPo     := (sbRdU32 elabSb 20).toNat
  let nAnd    := (sbRdU32 elabSb 24).toNat
  let oO      := offPo nAnd numNets nPi nFlop
  poIdxs.all fun j => decide (j < nPo) && (sbRdU32 elabSb (4 * (oO + 2 * j + 1)) == 0)

/-- `O(|poIdxs|)` GMP-backed kernel check verifying that every listed `ELAG` PO index `j` is in
bounds (`j < nPo`) and carries AIG literal `1` (constant `true`, e.g. SRAM `A_DLY` hard `tiehi`). -/
def checkElabPoConstOne (elabSb : SizedBytes) (poIdxs : List Nat) : Bool :=
  let numNets := (sbRdU32 elabSb 8).toNat
  let nPi     := (sbRdU32 elabSb 12).toNat
  let nFlop   := (sbRdU32 elabSb 16).toNat
  let nPo     := (sbRdU32 elabSb 20).toNat
  let nAnd    := (sbRdU32 elabSb 24).toNat
  let oO      := offPo nAnd numNets nPi nFlop
  poIdxs.all fun j => decide (j < nPo) && (sbRdU32 elabSb (4 * (oO + 2 * j + 1)) == 1)

/-- `O(|pairs|)` GMP-backed kernel check verifying that every `(poIdx, piIdx)` pair is in bounds
and carries positive uninverted PI literal `2 * (piIdx + 1)` (e.g. `u_sram.A_CLK -> clk`). -/
def checkElabPoPosPi (elabSb : SizedBytes) (pairs : List (Nat × Nat)) : Bool :=
  let numNets := (sbRdU32 elabSb 8).toNat
  let nPi     := (sbRdU32 elabSb 12).toNat
  let nFlop   := (sbRdU32 elabSb 16).toNat
  let nPo     := (sbRdU32 elabSb 20).toNat
  let nAnd    := (sbRdU32 elabSb 24).toNat
  let oO      := offPo nAnd numNets nPi nFlop
  pairs.all fun p =>
    decide (p.1 < nPo) && decide (p.2 < nPi) &&
    (sbRdU32 elabSb (4 * (oO + 2 * p.1 + 1)) == UInt32.ofNat (2 * (p.2 + 1)))

/-- Single-pass `O(nConnPo)` GMP check that a concrete `List Nat` literal equals `emap.poMap`. -/
def checkEmapPoListAux (emapSb : SizedBytes) (oPo j : Nat) : List Nat → Bool
  | [] => true
  | x :: xs =>
    (sbRdU32 emapSb (4 * (oPo + j))).toNat == x && checkEmapPoListAux emapSb oPo (j + 1) xs

/-- `O(nConnPo)` GMP reads + pure small-`Nat` `Nodup` check verifying that `emapPoIdxs` equals
`emap.poMap` and together with `staticPoIdxs` forms an exact duplicate-free partition of ALL
`elabWire.nPo` PO indices (zero quadratic `sbRdU32` re-evaluation in Lean's kernel!). -/
def checkElabPoPartition (elabSb emapSb : SizedBytes)
    (emapPoIdxs staticPoIdxs : List Nat) : Bool :=
  let nPo     := (sbRdU32 elabSb 20).toNat
  let nPi     := (sbRdU32 emapSb 8).toNat
  let nFlop   := (sbRdU32 emapSb 12).toNat
  let nConnPo := (sbRdU32 emapSb 16).toNat
  let oPo     := offEmapPo nPi nFlop
  let allPos  := emapPoIdxs ++ staticPoIdxs
  decide (emapPoIdxs.length = nConnPo) &&
  checkEmapPoListAux emapSb oPo 0 emapPoIdxs &&
  decide (allPos.length = nPo) &&
  allPos.all (fun j => decide (j < nPo)) &&
  checkListNodup allPos

/-- Project a `(subSb, origIdxSb, outIdxsSb)` `SizedBytes` triple to `NativeShardEntry`. -/
def sbTripleToShardEntry (t : SizedBytes × SizedBytes × SizedBytes) : NativeShardEntry where
  subBs := t.1.toList
  origIdxBs := t.2.1.toList
  outIdxsBs := t.2.2.toList

/-- Multi-cycle state evolution of a silicon step function over structured `In.interp` streams. -/
def siliconStateAt {In : QType} {nFF nPO : Nat}
    (siStep : BitVec nFF → In.interp → BitVec nFF × BitVec nPO)
    (a0 : BitVec nFF) (inputs : Nat → In.interp) : Nat → BitVec nFF
  | 0 => a0
  | k + 1 => (siStep (siliconStateAt siStep a0 inputs k) (inputs k)).1

/-- Multi-cycle output of a silicon step function over structured `In.interp` streams. -/
def siliconOutAt {In : QType} {nFF nPO : Nat}
    (siStep : BitVec nFF → In.interp → BitVec nFF × BitVec nPO)
    (a0 : BitVec nFF) (inputs : Nat → In.interp) (t : Nat) : BitVec nPO :=
  (siStep (siliconStateAt siStep a0 inputs t) (inputs t)).2

end

/-! ## 2. Pure `<= std3` Native-Postcondition Lifting & Soundness Theorems -/

public section

/-- Exact equivalence between `ElabAigNative.rd32At b.toList off` and `sbRdU32 b off` in bounds. -/
theorem rd32At_sb_toList (b : SizedBytes) (off : Nat) (h : off + 4 ≤ b.len) :
    rd32At b.toList off = sbRdU32 b off := by
  have hLen : b.toList.length = b.len := SizedBytes.toList_length b
  have h0 : off < b.toList.length := by omega
  have h1 : off + 1 < b.toList.length := by omega
  have h2 : off + 2 < b.toList.length := by omega
  have h3 : off + 3 < b.toList.length := by omega
  have hEq : rd32At b.toList off = rdU32At b.toList off := by
    simp [rd32At, rdU32At, show off + 4 ≤ b.toList.length by omega,
      List.getD_eq_getElem?_getD, h0, h1, h2, h3]
  rw [hEq, rdU32At_sb_toList]

/-- Exact equivalence between `ElabAigNative.rdWord b.toList idx` and
`(sbRdU32 b (4 * idx)).toNat`. -/
theorem rdWord_sb_toList (b : SizedBytes) (idx : Nat) (h : 4 * idx + 4 ≤ b.len) :
    rdWord b.toList idx = (sbRdU32 b (4 * idx)).toNat := by
  unfold rdWord
  rw [rd32At_sb_toList b (4 * idx) h]

theorem mwwRootInLit_sb_toList (witSb : SizedBytes) (k : Nat) :
    mwwRootInLit witSb.toList k = sbMwwRootInLit witSb k := by
  simp only [mwwRootInLit, mwwSlotLit, mwwSlotLitOff, sbMwwRootInLit, rdU32At_sb_toList]

theorem mwwPoIdxAt_sb_toList (witSb : SizedBytes) (j : Nat) :
    mwwPoIdxAt witSb.toList j = sbMwwPoIdxAt witSb j := by
  simp only [mwwPoIdxAt, sbMwwPoIdxAt, rdU32At_sb_toList]

theorem mwwRmapWordAt_sb_toList (witSb : SizedBytes) (u : Nat) :
    mwwRmapWordAt witSb.toList u = sbMwwRmapWordAt witSb u := by
  simp only [mwwRmapWordAt, sbMwwRmapWordAt, rdU32At_sb_toList]

/-- Lift a verified `sha256HashProc` execution postcondition to
`sha256Digest msgSb.toList = expected`. -/
theorem sha256Digest_of_runExec (msgSb outSb : SizedBytes) (rc : BitVec 64)
    (expected : List UInt8)
    (hPost : NativeProc.post sha256HashProc (sizedInputs #[msgSb])
      (NativeObs.mk rc (sizedOutputs #[outSb])))
    (hOut : outSb.toList = expected) :
    sha256Digest msgSb.toList = expected := by
  have hEq : (sizedOutputs #[outSb])[0]! = sha256Digest (sizedInputs #[msgSb])[0]! := hPost.2.2.2
  have hO0 : (sizedOutputs #[outSb])[0]! = outSb.toList := by simp [sizedOutputs]
  have hI0 : (sizedInputs #[msgSb])[0]! = msgSb.toList := by simp [sizedInputs]
  rw [hO0, hI0] at hEq
  exact hEq.symm.trans hOut

/-- Lift a passing `modWordToMiterCheckProc` (`rc = 1#64`) `runExec` postcondition. -/
theorem modWordToMiterPost_of_runExec {pkgSb origSb witSb : SizedBytes} {outs : NativeOutputs}
    (hPost : NativeProc.post modWordToMiterCheckProc (sizedInputs #[pkgSb, origSb, witSb])
      (NativeObs.mk 1#64 outs)) :
    ∃ obs : NativeObs,
      modWordToMiterPost #[pkgSb.toList, origSb.toList, witSb.toList] obs ∧ obs.rc = 1#64 := by
  refine ⟨NativeObs.mk 1#64 outs, ?_, rfl⟩
  simpa [modWordToMiterCheckProc, sizedInputs] using hPost

/-- Extract `∃ origProb, parseCecProb origSb.toList = some origProb` directly from a passing
`modWordToMiterCheckProc` (`rc = 1#64`) postcondition (zero kernel parsing of `origSb`). -/
theorem exists_parseCecProb_of_modWordRunExec {pkgSb origSb witSb : SizedBytes}
    {outs : NativeOutputs}
    (hPost : NativeProc.post modWordToMiterCheckProc (sizedInputs #[pkgSb, origSb, witSb])
      (NativeObs.mk 1#64 outs)) :
    ∃ origProb : CecProb, parseCecProb origSb.toList = some origProb ∧
      CecProbLayout origSb.toList origProb := by
  obtain ⟨obs, hP, hRc⟩ := modWordToMiterPost_of_runExec hPost
  have hRaw := modWordMiterRawOk_of_post hP hRc
  rcases hRaw.1 with ⟨h20, _, hmag, hver, hnodes, hne, hle, hlen⟩
  exact parseCecProb_of_layout h20 hmag hver rfl rfl rfl hnodes hne hle hlen hRaw.2.1.1 hRaw.2.1.2

/-- Lift a passing `elabAigCheckProc` (`rc = 1#64`) `runExec` postcondition. -/
theorem elabAigPost_of_runExec {elabSb : SizedBytes} {outs : NativeOutputs}
    (hPost : NativeProc.post elabAigCheckProc (sizedInputs #[elabSb])
      (NativeObs.mk 1#64 outs)) :
    ∃ obs : NativeObs, elabAigPost #[elabSb.toList] obs ∧ obs.rc = 1#64 := by
  refine ⟨NativeObs.mk 1#64 outs, ?_, rfl⟩
  simpa [elabAigCheckProc, sizedInputs] using hPost

/-- Extract `∃ w, parseElabAigWire elabSb.toList = some w ∧ w.toAig.Wf` from `elabAigCheckProc`. -/
theorem exists_parseElabAigWire_of_runExec {elabSb : SizedBytes} {outs : NativeOutputs}
    (hPost : NativeProc.post elabAigCheckProc (sizedInputs #[elabSb])
      (NativeObs.mk 1#64 outs)) :
    ∃ w : ElabAigWire, parseElabAigWire elabSb.toList = some w ∧ w.toAig.Wf := by
  obtain ⟨obs, hP, hRc⟩ := elabAigPost_of_runExec hPost
  exact (hP hRc (by simp)).2

/-- Lift a passing `elabToMiterCheckProc` (`rc = 1#64`) `runExec` postcondition. -/
theorem elabToMiterPost_of_runExec {elabSb origSb emapSb : SizedBytes} {outs : NativeOutputs}
    (hPost : NativeProc.post elabToMiterCheckProc (sizedInputs #[elabSb, origSb, emapSb])
      (NativeObs.mk 1#64 outs)) :
    ∃ obs : NativeObs,
      elabToMiterPost #[elabSb.toList, origSb.toList, emapSb.toList] obs ∧ obs.rc = 1#64 := by
  refine ⟨NativeObs.mk 1#64 outs, ?_, rfl⟩
  simpa [elabToMiterCheckProc, sizedInputs] using hPost

/-- Extract `∃ emap, parseElabToMiterMap emapSb.toList = some emap` from `elabToMiterCheckProc`. -/
theorem exists_parseElabToMiterMap_of_runExec {elabSb origSb emapSb : SizedBytes}
    {outs : NativeOutputs}
    (hPost : NativeProc.post elabToMiterCheckProc (sizedInputs #[elabSb, origSb, emapSb])
      (NativeObs.mk 1#64 outs)) :
    ∃ emap : ElabToMiterMap, parseElabToMiterMap emapSb.toList = some emap := by
  obtain ⟨obs, hP, hRc⟩ := elabToMiterPost_of_runExec hPost
  have hChk : checkElabToMiterWire elabSb.toList origSb.toList emapSb.toList = true :=
    hP hRc (by simp)
  unfold checkElabToMiterWire at hChk
  split at hChk; · simp at hChk
  split at hChk; · simp at hChk
  split at hChk; · simp at hChk
  split at hChk; · simp at hChk
  dsimp only at hChk
  split at hChk; · simp at hChk
  split at hChk; · simp at hChk
  split at hChk; · simp at hChk
  rename_i hLenOk _ _ hMapOk _ _ hMapSz
  have hMap24 : ¬ (emapSb.toList.length < 24) := by
    intro hlt; apply hLenOk; simp [hlt]
  have hMapHdr :
      (rdWord emapSb.toList 0 != emapMagic || rdWord emapSb.toList 1 != emapVersion) = false :=
    Bool.eq_false_iff.mpr hMapOk
  have hMapLen :
      (emapSb.toList.length != 4 * emapTotalWords (rdWord emapSb.toList 2)
        (rdWord emapSb.toList 3) (rdWord emapSb.toList 4) (rdWord emapSb.toList 5)) = false := by
    apply Bool.eq_false_iff.mpr
    intro hne; apply hMapSz; simp [hne]
  unfold parseElabToMiterMap
  dsimp only
  simp only [hMap24, ↓reduceIte, hMapHdr, Bool.false_eq_true, hMapLen]
  exact ⟨_, rfl⟩

/-- Lift a passing `verilogSpanCheckProc` (`rc = 1#64`) `runExec` postcondition. -/
theorem verilogSpanPost_of_runExec {nlSb elabSb vspSb : SizedBytes} {outs : NativeOutputs}
    (hPost : NativeProc.post verilogSpanCheckProc (sizedInputs #[nlSb, elabSb, vspSb])
      (NativeObs.mk 1#64 outs)) :
    ∃ obs : NativeObs,
      verilogSpanPost #[nlSb.toList, elabSb.toList, vspSb.toList] obs ∧ obs.rc = 1#64 := by
  refine ⟨NativeObs.mk 1#64 outs, ?_, rfl⟩
  simpa [verilogSpanCheckProc, sizedInputs] using hPost

/-- Symbolic `trimWitnessProc` split via `sbConcat` (`O(1)` in kernel, zero byte decoding). -/
theorem trimWitnessPost_of_sbSplit {origSb subSb witSb origIdxSb outIdxsSb : SizedBytes}
    {outs : NativeOutputs}
    (hV1 : origIdxSb.Valid) (hV2 : outIdxsSb.Valid)
    (hWit : sbConcat origIdxSb outIdxsSb = witSb)
    (hPost : NativeProc.post trimWitnessProc (sizedInputs #[origSb, subSb, witSb])
      (NativeObs.mk 1#64 outs)) :
    ∃ obs : NativeObs,
      trimWitnessPost #[origSb.toList, subSb.toList, origIdxSb.toList ++ outIdxsSb.toList] obs ∧
        obs.rc = 1#64 := by
  refine ⟨NativeObs.mk 1#64 outs, ?_, rfl⟩
  have h : trimWitnessPost #[origSb.toList, subSb.toList, witSb.toList]
      (NativeObs.mk 1#64 outs) := by
    simpa [trimWitnessProc, sizedInputs] using hPost
  rwa [← hWit, toList_sbConcat hV1 hV2] at h

/-- Lift a passing verified x86-64 structural FRAIGing + Kissat `cecProc` (`rc = 20#64`)
`runExec` postcondition directly to `∀ subProb, parseCecProb subSb.toList = some subProb →
MiterEquiv subProb.toMiter` (zero external SAT solver, zero DIMACS/LRAT!). -/
theorem miterEquiv_of_cecRunExec {workCap : Nat} {subSb hintsSb : SizedBytes}
    {outs : NativeOutputs}
    (hPost : NativeProc.post (cecProc workCap) (sizedInputs #[subSb, hintsSb])
      (NativeObs.mk 20#64 outs)) :
    ∀ subProb : CecProb, parseCecProb subSb.toList = some subProb → MiterEquiv subProb.toMiter :=
  fun _ hParse =>
    miterEquiv_of_cecPost
      (by simpa [cecProc, sizedInputs, LeanQbe.T.Examples.Cec.Spec.cecAccept64] using hPost) hParse

/-- **COI-Sharded Full-Miter Equivalence (`miterEquiv_of_shardedCecPosts`, `<= std3`):**
Composes `K` `trimWitnessProc` runs + `1` `maskCoverProc` run + `K` `cecProc` runs into full
`MiterEquiv origProb.toMiter` via `ShardCoverNative.miterEquiv_of_native_trim_cover` using `sbRdU32`
(zero full-buffer kernel parsing, scaling to `TV0Bio` ~850 FFs and beyond). -/
theorem miterEquiv_of_shardedCecPosts {covCap : Nat}
    {origSb coverSb : SizedBytes} {origProb : CecProb} {oCov : NativeOutputs}
    (origOutCount totalEnt : Nat)
    (sbShards : List (SizedBytes × SizedBytes × SizedBytes))
    (hOrigParse : parseCecProb origSb.toList = some origProb)
    (hOrigOutEq : (sbRdU32 origSb 16).toNat = origOutCount)
    (hOutValid : ∀ t ∈ sbShards, t.2.2.Valid)
    (hAlign : ∀ t ∈ sbShards, t.2.2.len % 4 = 0)
    (hOrigIdxLen : ∀ t ∈ sbShards, t.2.1.len = 4 * (sbRdU32 t.1 12).toNat)
    (hTrimPosts : ∀ t ∈ sbShards,
      ∃ obs : NativeObs,
        trimWitnessPost #[origSb.toList, t.1.toList, t.2.1.toList ++ t.2.2.toList] obs ∧
          obs.rc = 1#64)
    (hEntEq : (sbConcatList (sbShards.map (·.2.2))).len / 4 = totalEnt)
    (hCovSplit : sbConcat (SizedBytes.ofList (encodeCoverHdr origOutCount totalEnt))
      (sbConcatList (sbShards.map (·.2.2))) = coverSb)
    (hCoverPost : NativeProc.post (maskCoverProc covCap) (sizedInputs #[coverSb])
      (NativeObs.mk 1#64 oCov))
    (hShardEquiv : ∀ t ∈ sbShards, ∀ subProb : CecProb,
      parseCecProb t.1.toList = some subProb → MiterEquiv subProb.toMiter) :
    MiterEquiv origProb.toMiter := by
  let shards := sbShards.map sbTripleToShardEntry
  have hOrigLay := parseCecProb_layout hOrigParse
  have hNOut : origProb.outs.length = origOutCount := by
    rw [← hOrigLay.nOut_eq, rdU32At_sb_toList, hOrigOutEq]
  have hMapOuts : shards.map (·.outIdxsBs) = (sbShards.map (·.2.2)).map SizedBytes.toList := by
    dsimp only [shards]
    rw [List.map_map, List.map_map]; rfl
  have hOutSbsV : ∀ b ∈ sbShards.map (·.2.2), b.Valid := by
    intro b hb
    rcases List.mem_map.mp hb with ⟨t, ht, rfl⟩
    exact hOutValid t ht
  have hFlat : (sbConcatList (sbShards.map (·.2.2))).toList =
      ((sbShards.map (·.2.2)).map SizedBytes.toList).flatten :=
    toList_sbConcatList _ hOutSbsV
  have hNEnt : ((sbShards.map (·.2.2)).map SizedBytes.toList).flatten.length / 4 = totalEnt := by
    rw [← hFlat, SizedBytes.toList_length, hEntEq]
  have hCovList : coverSb.toList =
      encodeCoverHdr origOutCount totalEnt ++
        ((sbShards.map (·.2.2)).map SizedBytes.toList).flatten := by
    rw [← hCovSplit, toList_sbConcat (SizedBytes.ofList_valid _)
          (sbConcatList_valid _ hOutSbsV), SizedBytes.toList_ofList, hFlat]
  have hCovRaw : maskCoverPost #[coverSb.toList] (NativeObs.mk 1#64 oCov) := by
    simpa [maskCoverProc, sizedInputs] using hCoverPost
  have hCovOk : MaskCoverOk
      (encodeCoverHdr origProb.outs.length ((shards.map (·.outIdxsBs)).flatten.length / 4) ++
        (shards.map (·.outIdxsBs)).flatten) := by
    rw [hNOut, hMapOuts, hNEnt, ← hCovList]
    exact maskCoverOk_of_post hCovRaw rfl
  refine miterEquiv_of_native_trim_cover hOrigParse shards ?_ ?_ ?_ hCovOk ?_
  · intro s hs
    rcases List.mem_map.mp hs with ⟨t, ht, rfl⟩
    dsimp only [sbTripleToShardEntry]
    rw [SizedBytes.toList_length]
    exact hAlign t ht
  · intro s hs subProb hSub
    rcases List.mem_map.mp hs with ⟨t, ht, rfl⟩
    dsimp only [sbTripleToShardEntry] at hSub ⊢
    have hSubLay := parseCecProb_layout hSub
    rw [SizedBytes.toList_length, hOrigIdxLen t ht, ← rdU32At_sb_toList, hSubLay.nGates_eq]
  · intro s hs
    rcases List.mem_map.mp hs with ⟨t, ht, rfl⟩
    obtain ⟨obs, hTP, hTRc⟩ := hTrimPosts t ht
    exact trimWitnessOk_of_post hTP hTRc
  · intro s hs subProb hSub
    rcases List.mem_map.mp hs with ⟨t, ht, rfl⟩
    exact hShardEquiv t ht subProb hSub

/-! ## 3. Non-Kernel-Decoding Extractors & Master `zeroGap_stepEquiv_of_sbPosts` (`<= std3`) -/

/-- Canonical `ElabAigWire` extracted existentially from a passing `elabAigCheckProc` post. -/
@[expose] noncomputable def elabWireOfPost {elabSb : SizedBytes} {outs : NativeOutputs}
    (hPost : NativeProc.post elabAigCheckProc (sizedInputs #[elabSb])
      (NativeObs.mk 1#64 outs)) : ElabAigWire :=
  Classical.choose (exists_parseElabAigWire_of_runExec hPost)

theorem elabWireOfPost_parse {elabSb : SizedBytes} {outs : NativeOutputs}
    (hPost : NativeProc.post elabAigCheckProc (sizedInputs #[elabSb])
      (NativeObs.mk 1#64 outs)) :
    parseElabAigWire elabSb.toList = some (elabWireOfPost hPost) :=
  (Classical.choose_spec (exists_parseElabAigWire_of_runExec hPost)).1

/-- Canonical `ElabToMiterMap` extracted existentially from a passing `elabToMiterCheckProc`
postcondition. -/
@[expose] noncomputable def emapOfPost {elabSb origSb emapSb : SizedBytes}
    {outs : NativeOutputs}
    (hPost : NativeProc.post elabToMiterCheckProc (sizedInputs #[elabSb, origSb, emapSb])
      (NativeObs.mk 1#64 outs)) : ElabToMiterMap :=
  Classical.choose (exists_parseElabToMiterMap_of_runExec hPost)

theorem emapOfPost_parse {elabSb origSb emapSb : SizedBytes} {outs : NativeOutputs}
    (hPost : NativeProc.post elabToMiterCheckProc (sizedInputs #[elabSb, origSb, emapSb])
      (NativeObs.mk 1#64 outs)) :
    parseElabToMiterMap emapSb.toList = some (emapOfPost hPost) :=
  Classical.choose_spec (exists_parseElabToMiterMap_of_runExec hPost)

private theorem parseElabAigWire_dims_sb {elabSb : SizedBytes} {w : ElabAigWire}
    (hParse : parseElabAigWire elabSb.toList = some w) :
    w.nPi = (sbRdU32 elabSb 12).toNat ∧ w.nFlop = (sbRdU32 elabSb 16).toNat := by
  have hLen : elabSb.toList.length = elabSb.len := SizedBytes.toList_length elabSb
  unfold parseElabAigWire at hParse
  by_cases hc1 : elabSb.toList.length < 32
  · rw [ite_eq_left hc1] at hParse; cases hParse
  rw [ite_eq_right hc1] at hParse
  by_cases hc2 :
      (rdWord elabSb.toList 0 != elabAigMagic || rdWord elabSb.toList 1 != elabAigVersion) = true
  · rw [ite_eq_left hc2] at hParse; cases hParse
  rw [ite_eq_right hc2] at hParse; dsimp only at hParse
  by_cases hc3 :
      (elabSb.toList.length != 4 * elabAigTotalWords (rdWord elabSb.toList 2)
        (rdWord elabSb.toList 3) (rdWord elabSb.toList 4) (rdWord elabSb.toList 5)
        (rdWord elabSb.toList 6) (rdWord elabSb.toList 7) ||
       decide (rdWord elabSb.toList 3 + rdWord elabSb.toList 4 + 1 +
         rdWord elabSb.toList 6 > elabAigMaxVar)) = true
  · rw [ite_eq_left hc3] at hParse; cases hParse
  rw [ite_eq_right hc3] at hParse
  have hW := Option.some.inj hParse
  subst hW
  exact ⟨rdWord_sb_toList elabSb 3 (by omega), rdWord_sb_toList elabSb 4 (by omega)⟩

private theorem parseElabAigWire_poLit_sb {elabSb : SizedBytes} {w : ElabAigWire}
    (hParse : parseElabAigWire elabSb.toList = some w) :
    w.nPo = (sbRdU32 elabSb 20).toNat ∧
    ∀ j < w.nPo,
      w.poLits.getD j 0 =
        sbRdU32 elabSb
          (4 * (offPo (sbRdU32 elabSb 24).toNat (sbRdU32 elabSb 8).toNat
            (sbRdU32 elabSb 12).toNat (sbRdU32 elabSb 16).toNat + 2 * j + 1)) := by
  have hLen : elabSb.toList.length = elabSb.len := SizedBytes.toList_length elabSb
  unfold parseElabAigWire at hParse
  by_cases hc1 : elabSb.toList.length < 32
  · rw [ite_eq_left hc1] at hParse; cases hParse
  rw [ite_eq_right hc1] at hParse
  by_cases hc2 :
      (rdWord elabSb.toList 0 != elabAigMagic || rdWord elabSb.toList 1 != elabAigVersion) = true
  · rw [ite_eq_left hc2] at hParse; cases hParse
  rw [ite_eq_right hc2] at hParse; dsimp only at hParse
  by_cases hc3 :
      (elabSb.toList.length != 4 * elabAigTotalWords (rdWord elabSb.toList 2)
        (rdWord elabSb.toList 3) (rdWord elabSb.toList 4) (rdWord elabSb.toList 5)
        (rdWord elabSb.toList 6) (rdWord elabSb.toList 7) ||
       decide (rdWord elabSb.toList 3 + rdWord elabSb.toList 4 + 1 +
         rdWord elabSb.toList 6 > elabAigMaxVar)) = true
  · rw [ite_eq_left hc3] at hParse; cases hParse
  rw [ite_eq_right hc3] at hParse
  have hF3 : (elabSb.toList.length != 4 * elabAigTotalWords (rdWord elabSb.toList 2)
      (rdWord elabSb.toList 3) (rdWord elabSb.toList 4) (rdWord elabSb.toList 5)
      (rdWord elabSb.toList 6) (rdWord elabSb.toList 7)) = false := by
    have hOr := Bool.eq_false_iff.mpr hc3
    exact (Bool.or_eq_false_iff.mp hOr).1
  have hTotLen : elabSb.len = 4 * elabAigTotalWords (rdWord elabSb.toList 2)
      (rdWord elabSb.toList 3) (rdWord elabSb.toList 4) (rdWord elabSb.toList 5)
      (rdWord elabSb.toList 6) (rdWord elabSb.toList 7) :=
    hLen.symm.trans (bne_eq_false_iff_eq.mp hF3)
  have hW := Option.some.inj hParse
  subst hW
  have hW2 : rdWord elabSb.toList 2 = (sbRdU32 elabSb 8).toNat :=
    rdWord_sb_toList elabSb 2 (by omega)
  have hW3 : rdWord elabSb.toList 3 = (sbRdU32 elabSb 12).toNat :=
    rdWord_sb_toList elabSb 3 (by omega)
  have hW4 : rdWord elabSb.toList 4 = (sbRdU32 elabSb 16).toNat :=
    rdWord_sb_toList elabSb 4 (by omega)
  have hW5 : rdWord elabSb.toList 5 = (sbRdU32 elabSb 20).toNat :=
    rdWord_sb_toList elabSb 5 (by omega)
  have hW6 : rdWord elabSb.toList 6 = (sbRdU32 elabSb 24).toNat :=
    rdWord_sb_toList elabSb 6 (by omega)
  refine ⟨hW5, fun j hj => ?_⟩
  dsimp only at hj
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, hj, ↓reduceDIte, Option.getD_some]
  have hBnd : 4 * (offPo (rdWord elabSb.toList 6) (rdWord elabSb.toList 2)
      (rdWord elabSb.toList 3) (rdWord elabSb.toList 4) + 2 * j + 1) + 4 ≤ elabSb.len := by
    rw [hTotLen]
    unfold elabAigTotalWords offPo offFlop offPi offNet
    omega
  rw [rd32At_sb_toList elabSb _ hBnd, hW2, hW3, hW4, hW6]

/-- **Kernel-Checked Blackbox Static Constant-Zero PO Theorem (`<= std3`):**
If `checkElabPoConstZero elabSb poIdxs = true`, then every listed PO bit `j ∈ poIdxs` (e.g.,
all `73` SRAM `A_BIST_{CLK,ADDR,DIN,BM}` tie-off bits cut from `u_sram`) is in bounds and
evaluates unconditionally to `false` on `elabWireOfPost hPost` across ALL inputs and ALL states! -/
theorem elabWireOfPost_po_eval_false {elabSb : SizedBytes} {outs : NativeOutputs}
    (poIdxs : List Nat)
    (hPost : NativeProc.post elabAigCheckProc (sizedInputs #[elabSb])
      (NativeObs.mk 1#64 outs))
    (hChk : checkElabPoConstZero elabSb poIdxs = true) :
    let w := elabWireOfPost hPost
    ∀ j ∈ poIdxs, j < w.nPo ∧
      ∀ (inp : Bits w.nPi) (st : Bits w.nFlop),
        w.toAig.evalLit (encodeEnvRaw w.nPi w.nFlop inp st) (w.poLits.getD j 0) = false := by
  intro w j hjMem
  have ⟨hNPo, hLit⟩ := parseElabAigWire_poLit_sb (elabWireOfPost_parse hPost)
  have hItem := List.all_eq_true.mp hChk j hjMem
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hItem
  have hjLt : j < w.nPo := by rw [hNPo]; exact hItem.1
  refine ⟨hjLt, fun inp st => ?_⟩
  rw [hLit j hjLt, hItem.2]
  simp only [Aig.evalLit, show ((0 : UInt32) >>> 1).toNat = 0 from rfl,
    show (((0 : UInt32) &&& 1) != 0) = false from rfl, Aig.evalNode_zero, Bool.xor_false]

/-- Named-spec wrapper of `elabWireOfPost_po_eval_false` carrying `(portName, bitIdx, poIdx)`
provenance directly in the kernel theorem (`<= std3`). -/
theorem elabWireOfPost_po_specs_eval_false {elabSb : SizedBytes} {outs : NativeOutputs}
    (specs : List (String × Nat × Nat))
    (hPost : NativeProc.post elabAigCheckProc (sizedInputs #[elabSb])
      (NativeObs.mk 1#64 outs))
    (hChk : checkElabPoConstZero elabSb (specs.map (·.2.2)) = true) :
    let w := elabWireOfPost hPost
    ∀ t ∈ specs, t.2.2 < w.nPo ∧
      ∀ (inp : Bits w.nPi) (st : Bits w.nFlop),
        w.toAig.evalLit (encodeEnvRaw w.nPi w.nFlop inp st) (w.poLits.getD t.2.2 0) = false := by
  intro w t ht
  exact elabWireOfPost_po_eval_false (specs.map (·.2.2)) hPost hChk t.2.2
    (List.mem_map_of_mem ht)

/-- **Kernel-Checked Blackbox Static Constant-One PO Theorem (`<= std3`):**
If `checkElabPoConstOne elabSb poIdxs = true`, then every listed PO bit `j ∈ poIdxs` (e.g.,
`u_sram.A_DLY` hard `tiehi`) is in bounds and evaluates unconditionally to `true` across ALL
inputs and ALL states! -/
theorem elabWireOfPost_po_eval_true {elabSb : SizedBytes} {outs : NativeOutputs}
    (poIdxs : List Nat)
    (hPost : NativeProc.post elabAigCheckProc (sizedInputs #[elabSb])
      (NativeObs.mk 1#64 outs))
    (hChk : checkElabPoConstOne elabSb poIdxs = true) :
    let w := elabWireOfPost hPost
    ∀ j ∈ poIdxs, j < w.nPo ∧
      ∀ (inp : Bits w.nPi) (st : Bits w.nFlop),
        w.toAig.evalLit (encodeEnvRaw w.nPi w.nFlop inp st) (w.poLits.getD j 0) = true := by
  intro w j hjMem
  have ⟨hNPo, hLit⟩ := parseElabAigWire_poLit_sb (elabWireOfPost_parse hPost)
  have hItem := List.all_eq_true.mp hChk j hjMem
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hItem
  have hjLt : j < w.nPo := by rw [hNPo]; exact hItem.1
  refine ⟨hjLt, fun inp st => ?_⟩
  rw [hLit j hjLt, hItem.2]
  simp only [Aig.evalLit, show ((1 : UInt32) >>> 1).toNat = 0 from rfl,
    show (((1 : UInt32) &&& 1) != 0) = true from rfl, Aig.evalNode_zero, Bool.false_xor]

/-- Named-spec wrapper of `elabWireOfPost_po_eval_true` (`<= std3`). -/
theorem elabWireOfPost_po_specs_eval_true {elabSb : SizedBytes} {outs : NativeOutputs}
    (specs : List (String × Nat × Nat))
    (hPost : NativeProc.post elabAigCheckProc (sizedInputs #[elabSb])
      (NativeObs.mk 1#64 outs))
    (hChk : checkElabPoConstOne elabSb (specs.map (·.2.2)) = true) :
    let w := elabWireOfPost hPost
    ∀ t ∈ specs, t.2.2 < w.nPo ∧
      ∀ (inp : Bits w.nPi) (st : Bits w.nFlop),
        w.toAig.evalLit (encodeEnvRaw w.nPi w.nFlop inp st) (w.poLits.getD t.2.2 0) = true := by
  intro w t ht
  exact elabWireOfPost_po_eval_true (specs.map (·.2.2)) hPost hChk t.2.2
    (List.mem_map_of_mem ht)

/-- **Kernel-Checked Blackbox Root-Clock Positive PI Literal Theorem (`<= std3`):**
If `checkElabPoPosPi elabSb pairs = true`, then every `(poIdx, piIdx)` pair is in bounds and
`w.poLits.getD poIdx 0 = UInt32.ofNat (2 * (piIdx + 1))` (exact positive uninverted PI wire!). -/
theorem elabWireOfPost_po_eq_pos_pi {elabSb : SizedBytes} {outs : NativeOutputs}
    (pairs : List (Nat × Nat))
    (hPost : NativeProc.post elabAigCheckProc (sizedInputs #[elabSb])
      (NativeObs.mk 1#64 outs))
    (hChk : checkElabPoPosPi elabSb pairs = true) :
    let w := elabWireOfPost hPost
    ∀ p ∈ pairs, p.1 < w.nPo ∧ p.2 < w.nPi ∧
      w.poLits.getD p.1 0 = UInt32.ofNat (2 * (p.2 + 1)) := by
  intro w p hpMem
  have ⟨hNPi, _⟩ := parseElabAigWire_dims_sb (elabWireOfPost_parse hPost)
  have ⟨hNPo, hLit⟩ := parseElabAigWire_poLit_sb (elabWireOfPost_parse hPost)
  have hItem := List.all_eq_true.mp hChk p hpMem
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hItem
  have hjLt : p.1 < w.nPo := by rw [hNPo]; exact hItem.1.1
  have hiLt : p.2 < w.nPi := by rw [hNPi]; exact hItem.1.2
  exact ⟨hjLt, hiLt, (hLit p.1 hjLt).trans hItem.2⟩

/-- Named-spec wrapper of `elabWireOfPost_po_eq_pos_pi` (`<= std3`). -/
theorem elabWireOfPost_po_specs_eq_pos_pi {elabSb : SizedBytes} {outs : NativeOutputs}
    (specs : List (String × Nat × Nat × Nat))
    (hPost : NativeProc.post elabAigCheckProc (sizedInputs #[elabSb])
      (NativeObs.mk 1#64 outs))
    (hChk : checkElabPoPosPi elabSb (specs.map fun t => (t.2.2.1, t.2.2.2)) = true) :
    let w := elabWireOfPost hPost
    ∀ t ∈ specs, t.2.2.1 < w.nPo ∧ t.2.2.2 < w.nPi ∧
      w.poLits.getD t.2.2.1 0 = UInt32.ofNat (2 * (t.2.2.2 + 1)) := by
  intro w t ht
  exact elabWireOfPost_po_eq_pos_pi (specs.map fun u => (u.2.2.1, u.2.2.2)) hPost hChk
    (t.2.2.1, t.2.2.2) (List.mem_map_of_mem ht)

private theorem parseElabToMiterMap_fields_sb {emapSb : SizedBytes} {emap : ElabToMiterMap}
    (hParse : parseElabToMiterMap emapSb.toList = some emap) :
    emap.nPi = (sbRdU32 emapSb 8).toNat ∧
    emap.nFlop = (sbRdU32 emapSb 12).toNat ∧
    emap.nConnPo = (sbRdU32 emapSb 16).toNat ∧
    (∀ i < emap.nPi, emap.piMap.getD i 0xFFFFFFFF = sbRdU32 emapSb (4 * (offEmapPi + i))) ∧
    (∀ u < emap.nFlop,
      emap.flopMap.getD u 0 = sbRdU32 emapSb (4 * (offEmapFlop emap.nPi + u))) ∧
    emap.poMap.toList =
      (List.range (sbRdU32 emapSb 16).toNat).map fun j =>
        (sbRdU32 emapSb
          (4 * (offEmapPo (sbRdU32 emapSb 8).toNat (sbRdU32 emapSb 12).toNat + j))).toNat := by
  have hLen : emapSb.toList.length = emapSb.len := SizedBytes.toList_length emapSb
  unfold parseElabToMiterMap at hParse
  by_cases hc1 : emapSb.toList.length < 24
  · rw [ite_eq_left hc1] at hParse; cases hParse
  rw [ite_eq_right hc1] at hParse
  by_cases hc2 :
      (rdWord emapSb.toList 0 != emapMagic || rdWord emapSb.toList 1 != emapVersion) = true
  · rw [ite_eq_left hc2] at hParse; cases hParse
  rw [ite_eq_right hc2] at hParse; dsimp only at hParse
  by_cases hc3 :
      (emapSb.toList.length != 4 * emapTotalWords (rdWord emapSb.toList 2)
        (rdWord emapSb.toList 3) (rdWord emapSb.toList 4) (rdWord emapSb.toList 5)) = true
  · rw [ite_eq_left hc3] at hParse; cases hParse
  rw [ite_eq_right hc3] at hParse
  have hTotLen : emapSb.len = 4 * emapTotalWords (rdWord emapSb.toList 2)
      (rdWord emapSb.toList 3) (rdWord emapSb.toList 4) (rdWord emapSb.toList 5) := by
    have hF : (emapSb.toList.length != 4 * emapTotalWords (rdWord emapSb.toList 2)
        (rdWord emapSb.toList 3) (rdWord emapSb.toList 4) (rdWord emapSb.toList 5)) = false :=
      Bool.eq_false_iff.mpr hc3
    exact hLen.symm.trans (bne_eq_false_iff_eq.mp hF)
  have hM := Option.some.inj hParse
  subst hM
  have hW2 : rdWord emapSb.toList 2 = (sbRdU32 emapSb 8).toNat :=
    rdWord_sb_toList emapSb 2 (by omega)
  have hW3 : rdWord emapSb.toList 3 = (sbRdU32 emapSb 12).toNat :=
    rdWord_sb_toList emapSb 3 (by omega)
  have hW4 : rdWord emapSb.toList 4 = (sbRdU32 emapSb 16).toNat :=
    rdWord_sb_toList emapSb 4 (by omega)
  refine ⟨hW2, hW3, hW4, ?_, ?_, ?_⟩
  · intro i hi
    dsimp only at hi
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simp [hi]),
      Option.getD_some, Array.getElem_ofFn]
    exact rd32At_sb_toList emapSb (4 * (offEmapPi + i))
      (by unfold emapTotalWords at hTotLen; unfold offEmapPi; omega)
  · intro u hu
    dsimp only at hu
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simp [hu]),
      Option.getD_some, Array.getElem_ofFn]
    exact rd32At_sb_toList emapSb (4 * (offEmapFlop (rdWord emapSb.toList 2) + u))
      (by unfold emapTotalWords at hTotLen; unfold offEmapFlop; omega)
  · apply List.ext_getElem
    · simp [hW4]
    · intro j hj1 hj2
      simp only [Array.getElem_toList, Array.getElem_ofFn, List.getElem_map, List.getElem_range]
      rw [← hW2, ← hW3]
      exact rdWord_sb_toList emapSb
        (offEmapPo (rdWord emapSb.toList 2) (rdWord emapSb.toList 3) + j)
        (by unfold emapTotalWords at hTotLen; unfold offEmapPo; simp at hj1; omega)

private theorem checkEmapPoListAux_eq (emapSb : SizedBytes) (oPo : Nat) :
    ∀ (j : Nat) (xs : List Nat),
      checkEmapPoListAux emapSb oPo j xs = true →
      xs = (List.range xs.length).map fun k => (sbRdU32 emapSb (4 * (oPo + (j + k)))).toNat
  | _, [], _ => rfl
  | j, x :: xs, h => by
    simp only [checkEmapPoListAux, Bool.and_eq_true, beq_iff_eq] at h
    have ih := checkEmapPoListAux_eq emapSb oPo (j + 1) xs h.2
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map, ← h.1]
    congr 1
    refine ih.trans (List.map_congr_left fun k _ => ?_)
    have hAdd : j + 1 + k = j + (k + 1) := by omega
    simp [Function.comp, hAdd]

/-- **Kernel-Checked Exhaustive `elabWire` PO Partition Theorem (`<= std3`):**
Proves that the CEC-mitered POs (`emap.poMap.toList`) and non-mitered static blackbox POs
(`staticPoIdxs`) are pairwise disjoint (`List.Nodup`), all `< w.nPo`, and together have exact
length `w.nPo` — guaranteeing ZERO unaccounted or duplicate POs in `w`! -/
theorem elabWireOfPost_po_partition {elabSb origSb emapSb : SizedBytes}
    {outsE outsM : NativeOutputs} (emapPoIdxs staticPoIdxs : List Nat)
    (hElabPost : NativeProc.post elabAigCheckProc (sizedInputs #[elabSb])
      (NativeObs.mk 1#64 outsE))
    (hEmapPost : NativeProc.post elabToMiterCheckProc (sizedInputs #[elabSb, origSb, emapSb])
      (NativeObs.mk 1#64 outsM))
    (hChk : checkElabPoPartition elabSb emapSb emapPoIdxs staticPoIdxs = true) :
    let w := elabWireOfPost hElabPost
    let emap := emapOfPost hEmapPost
    (emap.poMap.toList ++ staticPoIdxs).length = w.nPo ∧
    (emap.poMap.toList ++ staticPoIdxs).Nodup ∧
    ∀ j ∈ emap.poMap.toList ++ staticPoIdxs, j < w.nPo := by
  intro w emap
  have hNPo := (parseElabAigWire_poLit_sb (elabWireOfPost_parse hElabPost)).1
  have hPoList := (parseElabToMiterMap_fields_sb (emapOfPost_parse hEmapPost)).2.2.2.2.2
  unfold checkElabPoPartition at hChk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hChk
  have hEq : emap.poMap.toList = emapPoIdxs := by
    rw [hPoList, ← hChk.1.1.1.1]
    have hAux := checkEmapPoListAux_eq emapSb
      (offEmapPo (sbRdU32 emapSb 8).toNat (sbRdU32 emapSb 12).toNat) 0 emapPoIdxs hChk.1.1.1.2
    simpa [Nat.zero_add] using hAux.symm
  rw [hNPo, hEq]
  refine ⟨hChk.1.1.2, nodup_of_checkListNodup hChk.2, fun j hj => ?_⟩
  have hAll := List.all_eq_true.mp hChk.1.2 j hj
  exact of_decide_eq_true hAll

/-- Extract `w.nFlop = stateW` directly from `elabAigCheckProc` + `sbRdU32 elabSb 16`. -/
theorem elabWireOfPost_nFlop {elabSb : SizedBytes} {outs : NativeOutputs} {stateW : Nat}
    (hPost : NativeProc.post elabAigCheckProc (sizedInputs #[elabSb])
      (NativeObs.mk 1#64 outs))
    (hFlop : (sbRdU32 elabSb 16).toNat = stateW) :
    (elabWireOfPost hPost).nFlop = stateW :=
  (parseElabAigWire_dims_sb (elabWireOfPost_parse hPost)).2.trans hFlop

/-- Extract `(sbRdU32 elabSb 16).toNat = stateW` from `checkTinyBoundaryConn`. -/
theorem checkTinyBoundaryConn_elabNFlop {inW stateW outW connOutW nPi : Nat}
    {origSb witSb elabSb emapSb : SizedBytes}
    {rmap : Fin stateW → Fin stateW} {invBit : Fin stateW → Bool}
    (h : checkTinyBoundaryConn inW stateW outW connOutW nPi
      origSb witSb elabSb emapSb rmap invBit = true) :
    (sbRdU32 elabSb 16).toNat = stateW := by
  simp only [checkTinyBoundaryConn, checkTinyDimsConn, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨_, _, _, _, _, _, _, hElabFlop, _, _, _⟩, _, _⟩
  exact hElabFlop

/-- Extract `(sbRdU32 elabSb 16).toNat = stateW` from `checkTinyBoundary`. -/
theorem checkTinyBoundary_elabNFlop {inW stateW outW nPi : Nat}
    {origSb witSb elabSb emapSb : SizedBytes}
    {rmap : Fin stateW → Fin stateW} {invBit : Fin stateW → Bool}
    (h : checkTinyBoundary inW stateW outW nPi origSb witSb elabSb emapSb rmap invBit = true) :
    (sbRdU32 elabSb 16).toNat = stateW :=
  checkTinyBoundaryConn_elabNFlop h

private theorem evalPiLit_canonical {nIn : Nat} (inBits : BitVec nIn) {k : Nat}
    (hk : k < nIn) (h32 : 2 * (k + 1) < 2 ^ 32) :
    (UInt32.ofNat (2 * (k + 1)) >>> 1).toNat ≤ nIn ∧
    evalPiLit inBits (UInt32.ofNat (2 * (k + 1))) = inBits.getLsbD k := by
  let lit : UInt32 := UInt32.ofNat (2 * (k + 1))
  have hLitN : lit.toNat = 2 * (k + 1) := by
    change (BitVec.ofNat 32 (2 * (k + 1))).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h32]
  have hDiv : (lit >>> 1).toNat = k + 1 := by
    rw [UInt32.toNat_shiftRight, hLitN, show (1 : UInt32).toNat % 32 = 1 from rfl,
        Nat.shiftRight_eq_div_pow]; omega
  have hAnd : (lit &&& 1) = 0 := by
    apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    change (lit &&& 1).toNat = 0
    rw [UInt32.toNat_and, hLitN, show (1 : UInt32).toNat = 1 from rfl, Nat.and_one_is_mod]; omega
  refine ⟨by change (lit >>> 1).toNat ≤ nIn; omega, ?_⟩
  unfold evalPiLit
  dsimp only
  rw [hDiv, hAnd]
  have hNe : ¬ (k + 1 = 0) := by omega
  have hSub : k + 1 - 1 = k := by omega
  simp only [hNe, ↓reduceIte, hSub, show ((0 : UInt32) != 0) = false from rfl, Bool.xor_false]

/-- **Projected Master Zero-Gap Single-Step Bridge (`zeroGap_stepEquiv_of_sbPosts_proj`,
`<= std3`):**
Generalizes `zeroGap_stepEquiv_of_sbPosts` to any connected output projection
`projOut : Out.interp → BitVec nConnPo` agreeing bit-for-bit on the low `nConnPo` bits of
`Out.pack` (e.g., dropping internal `clk_en` bit `[24]` from `Tv0V3SocOut` while exposing all 24
physical Tiny Tapeout pins via `tv0V3PinPack`). -/
theorem zeroGap_stepEquiv_of_sbPosts_proj
    {In State Out : QType} {nConnPo : Nat}
    (m : QSeqModule In State Out)
    (projOut : Out.interp → BitVec nConnPo)
    (hProjBit : ∀ (out : Out.interp) (j : Fin nConnPo),
      (Out.pack out).getLsbD j.val = (projOut out).getLsbD j.val)
    (pkg : ModWordPkg)
    (callees : List (Option Nat))
    (nlSb pkgSb origSb witSb elabSb emapSb vspSb : SizedBytes)
    {oMww oElab oEmap oVsp : NativeOutputs}
    (nPi : Nat)
    (rmap : Fin State.size → Fin State.size)
    (invBit : Fin State.size → Bool)
    (hPkgEq : pkgSb = encodeModWordPkgSized pkg)
    (hPkgSz : pkg.fns.size < 2 ^ 32)
    (hPkgU32 : pkg.fns.toList.all modWordFnWordsU32 = true)
    (hRoot : pkg.fns[pkg.fns.size - 1]? = some (flattenModQSeq callees m))
    (hWf : m.Wf)
    (hCallees : CalleesOk pkg (pkg.fns.size - 1) callees (m.step QType.interp QType.interpFn))
    (hMwwPost : NativeProc.post modWordToMiterCheckProc (sizedInputs #[pkgSb, origSb, witSb])
      (NativeObs.mk 1#64 oMww))
    (hElabPost : NativeProc.post elabAigCheckProc (sizedInputs #[elabSb])
      (NativeObs.mk 1#64 oElab))
    (hEmapPost : NativeProc.post elabToMiterCheckProc (sizedInputs #[elabSb, origSb, emapSb])
      (NativeObs.mk 1#64 oEmap))
    (hVspPost : NativeProc.post verilogSpanCheckProc (sizedInputs #[nlSb, elabSb, vspSb])
      (NativeObs.mk 1#64 oVsp))
    (hMiter : ∀ origProb : CecProb, parseCecProb origSb.toList = some origProb →
      MiterEquiv origProb.toMiter)
    (hBoundChk : checkTinyBoundaryConn In.size State.size Out.size nConnPo nPi
      origSb witSb elabSb emapSb rmap invBit = true) :
    let w := elabWireOfPost hElabPost
    let emap := emapOfPost hEmapPost
    let hFlopSz : w.nFlop = State.size :=
      elabWireOfPost_nFlop hElabPost (checkTinyBoundaryConn_elabNFlop hBoundChk)
    QSeqSiliconStepEquiv m (fun _ => True) projOut
      (siliconStepOfElabWire w emap.poMap hFlopSz (encodePhysPiOfEmap emap.piMap w.nPi))
      rmap invBit ∧
    (∃ v : VerilogSpanWire,
      parseVerilogSpanWire vspSb.toList = some v ∧
      ∀ (inp : Bits w.nPi) (st : Bits w.nFlop),
        let ρ := encodeEnvRaw w.nPi w.nFlop inp st
        ByteSpanNetlistSat nlSb.toList w v
          (fun id => w.toAig.evalLit ρ (w.netToLit.getD id 0))) := by
  dsimp only
  obtain ⟨origProb, hOrigParse, hOrigLay⟩ := exists_parseCecProb_of_modWordRunExec hMwwPost
  have hElabParse := elabWireOfPost_parse hElabPost
  have hMapParse := emapOfPost_parse hEmapPost
  obtain ⟨hWPi, hWFlop⟩ := parseElabAigWire_dims_sb hElabParse
  obtain ⟨hMPi, hMFlop, hMConn, hMPiGet, hMFlopGet, _⟩ := parseElabToMiterMap_fields_sb hMapParse
  have hChk := hBoundChk
  simp only [checkTinyBoundaryConn, Bool.and_eq_true] at hChk
  rcases hChk with ⟨hDims, hMwwB, hEmapB⟩
  simp only [checkTinyDimsConn, Bool.and_eq_true, decide_eq_true_eq] at hDims
  rcases hDims with ⟨hOrigABnd, h32Raw, hWit24, hWit28, hWit32, hWit36,
    hElabPi, hElabFlop, hEmapPi, hEmapFlop, hEmapConn⟩
  simp only [checkTinyMwwBoundary, Bool.and_eq_true] at hMwwB
  rcases hMwwB with ⟨hInPiChk, hInStChk, hRmChk, hPoChk⟩
  simp only [checkTinyEmapBoundary, Bool.and_eq_true] at hEmapB
  rcases hEmapB with ⟨hEmapPiChk, hEmapFlopChk⟩
  have hPkgParse : parseModWordPkg pkgSb.toList = some pkg := by
    rw [hPkgEq]
    exact parseModWordPkg_encodeModWordPkgSized pkg hPkgSz (List.all_eq_true.mp hPkgU32)
  have hLeft : ModWordLeftBundle m origSb.toList origProb nConnPo witSb.toList :=
    { pkgBs := pkgSb.toList, pkg := pkg, callees := callees
    , hPost := modWordToMiterPost_of_runExec hMwwPost
    , hPkg := hPkgParse, hRoot := hRoot, hWf := hWf, hCallees := hCallees
    , hConnPo := by rw [rdU32At_sb_toList]; exact hWit24
    , hFlopW := by rw [rdU32At_sb_toList]; exact hWit28
    , hStateW := by rw [rdU32At_sb_toList]; exact hWit32
    , hOutW := by rw [rdU32At_sb_toList]; exact hWit36 }
  have hRight : ElabRightBundle nlSb.toList elabSb.toList origSb.toList emapSb.toList vspSb.toList
      (elabWireOfPost hElabPost) (emapOfPost hEmapPost) :=
    { hElabPost := elabAigPost_of_runExec hElabPost
    , hElabParse := hElabParse
    , hEmapPost := elabToMiterPost_of_runExec hEmapPost
    , hMapParse := hMapParse
    , hVspPost := verilogSpanPost_of_runExec hVspPost }
  have hOrigA : In.size + State.size ≤ origProb.orig.A := by
    rw [← hOrigLay.nPi_eq, rdU32At_sb_toList]; exact hOrigABnd
  have h32 : 2 * (In.size + 1 + State.size) < 2 ^ 32 := h32Raw
  have hWPiEq : (elabWireOfPost hElabPost).nPi = nPi := hWPi.trans hElabPi
  have hMPiEq : (emapOfPost hEmapPost).nPi = nPi := hMPi.trans hEmapPi
  have hMFlopEq : (emapOfPost hEmapPost).nFlop = State.size := hMFlop.trans hEmapFlop
  have hMConnEq : (emapOfPost hEmapPost).nConnPo = nConnPo := hMConn.trans hEmapConn
  have hFlopSz : (elabWireOfPost hElabPost).nFlop = State.size :=
    elabWireOfPost_nFlop hElabPost (checkTinyBoundaryConn_elabNFlop hBoundChk)
  have hBound : BoundaryAlign (fun _ : In.interp => True) projOut origProb witSb.toList
      (elabWireOfPost hElabPost) (emapOfPost hEmapPost)
      (encodePhysPiOfEmap (emapOfPost hEmapPost).piMap (elabWireOfPost hElabPost).nPi)
      rmap invBit := by
    refine boundaryAlign_of_origEnvOfPack hFlopSz hOrigA h32 ?_ ?_ ?_ ?_ ?_ ?_
    · intro k hk
      have hLit : mwwRootInLit witSb.toList k = UInt32.ofNat (2 * (k + 1)) := by
        rw [mwwRootInLit_sb_toList]
        exact beq_iff_eq.mp (checkRange_sound hInPiChk k hk)
      rw [hLit]
      have hC := fun inp => evalPiLit_canonical (In.pack inp) hk (by omega)
      exact ⟨(hC In.default).1, fun inp _ => (hC inp).2⟩
    · intro g hg
      rw [mwwRootInLit_sb_toList]
      exact beq_iff_eq.mp (checkRange_sound hInStChk g hg)
    · intro i hi
      dsimp only
      intro hNe
      have hiM : i < (emapOfPost hEmapPost).nPi := by omega
      have hiN : i < nPi := by omega
      have hGet := hMPiGet i hiM
      have hChkI := checkRange_sound hEmapPiChk i hiN
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hChkI
      rw [hGet] at hNe ⊢
      rcases hChkI with hDead | hLe
      · exact absurd hDead hNe
      · exact hLe
    · intro u
      have huM : u.val < (emapOfPost hEmapPost).nFlop := by omega
      have hGet := hMFlopGet u.val huM
      rw [hMPiEq] at hGet
      have hChkU := checkRange_sound hEmapFlopChk u.val u.isLt
      simp only [u.isLt, ↓reduceDIte, beq_iff_eq] at hChkU
      rw [hGet]
      exact hChkU
    · intro u
      have hChkU := checkRange_sound hRmChk u.val u.isLt
      simp only [u.isLt, ↓reduceDIte, Bool.and_eq_true, beq_iff_eq] at hChkU
      rw [mwwRmapWordAt_sb_toList]
      exact hChkU
    · intro out j
      have hJ : mwwPoIdxAt witSb.toList j.val = j.val := by
        rw [mwwPoIdxAt_sb_toList]
        exact beq_iff_eq.mp (checkRange_sound hPoChk j.val j.isLt)
      rw [hJ]
      exact hProjBit out j
  exact qSeqSiliconStepEquiv_of_miter_and_posts m (fun _ => True) projOut
    (encodePhysPiOfEmap (emapOfPost hEmapPost).piMap (elabWireOfPost hElabPost).nPi)
    rmap invBit hOrigParse hFlopSz hMConnEq hLeft hRight (hMiter origProb hOrigParse) hBound

/-- **Master Chip-Agnostic Zero-Gap Single-Step Bridge (`zeroGap_stepEquiv_of_sbPosts`,
`<= std3`):**
Composes ALL 5 verified native checker postconditions (`modWordToMiterCheckProc`,
`elabAigCheckProc`, `elabToMiterCheckProc`, `verilogSpanCheckProc`, and `MiterEquiv` from either
direct `cecProc` or COI-sharded `miterEquiv_of_shardedCecPosts`) with `O(1)` GMP `checkTinyBoundary`
directly into `QSeqSiliconStepEquiv` + `ByteSpanNetlistSat` — with **zero** unproved lowering
hypotheses and **zero** full-buffer kernel byte decoding! -/
theorem zeroGap_stepEquiv_of_sbPosts
    {In State Out : QType}
    (m : QSeqModule In State Out)
    (pkg : ModWordPkg)
    (callees : List (Option Nat))
    (nlSb pkgSb origSb witSb elabSb emapSb vspSb : SizedBytes)
    {oMww oElab oEmap oVsp : NativeOutputs}
    (nPi : Nat)
    (rmap : Fin State.size → Fin State.size)
    (invBit : Fin State.size → Bool)
    (hPkgEq : pkgSb = encodeModWordPkgSized pkg)
    (hPkgSz : pkg.fns.size < 2 ^ 32)
    (hPkgU32 : pkg.fns.toList.all modWordFnWordsU32 = true)
    (hRoot : pkg.fns[pkg.fns.size - 1]? = some (flattenModQSeq callees m))
    (hWf : m.Wf)
    (hCallees : CalleesOk pkg (pkg.fns.size - 1) callees (m.step QType.interp QType.interpFn))
    (hMwwPost : NativeProc.post modWordToMiterCheckProc (sizedInputs #[pkgSb, origSb, witSb])
      (NativeObs.mk 1#64 oMww))
    (hElabPost : NativeProc.post elabAigCheckProc (sizedInputs #[elabSb])
      (NativeObs.mk 1#64 oElab))
    (hEmapPost : NativeProc.post elabToMiterCheckProc (sizedInputs #[elabSb, origSb, emapSb])
      (NativeObs.mk 1#64 oEmap))
    (hVspPost : NativeProc.post verilogSpanCheckProc (sizedInputs #[nlSb, elabSb, vspSb])
      (NativeObs.mk 1#64 oVsp))
    (hMiter : ∀ origProb : CecProb, parseCecProb origSb.toList = some origProb →
      MiterEquiv origProb.toMiter)
    (hBoundChk : checkTinyBoundary In.size State.size Out.size nPi
      origSb witSb elabSb emapSb rmap invBit = true) :
    let w := elabWireOfPost hElabPost
    let emap := emapOfPost hEmapPost
    let hFlopSz : w.nFlop = State.size :=
      elabWireOfPost_nFlop hElabPost (checkTinyBoundary_elabNFlop hBoundChk)
    QSeqSiliconStepEquiv m (fun _ => True) Out.pack
      (siliconStepOfElabWire w emap.poMap hFlopSz (encodePhysPiOfEmap emap.piMap w.nPi))
      rmap invBit ∧
    (∃ v : VerilogSpanWire,
      parseVerilogSpanWire vspSb.toList = some v ∧
      ∀ (inp : Bits w.nPi) (st : Bits w.nFlop),
        let ρ := encodeEnvRaw w.nPi w.nFlop inp st
        ByteSpanNetlistSat nlSb.toList w v
          (fun id => w.toAig.evalLit ρ (w.netToLit.getD id 0))) :=
  zeroGap_stepEquiv_of_sbPosts_proj m Out.pack (fun _ _ => rfl) pkg callees
    nlSb pkgSb origSb witSb elabSb emapSb vspSb nPi rmap invBit
    hPkgEq hPkgSz hPkgU32 hRoot hWf hCallees hMwwPost hElabPost hEmapPost hVspPost hMiter hBoundChk

/-! ## 4. Multi-Cycle Trace Equivalence & Unconditional Safety Transfer (`<= std3`) -/

/-- Lift single-step `QSeqSiliconStepEquiv` by induction on cycle `t` to full multi-cycle trace
equivalence for every `RMap`-related initial state `(q0, a0)` and input stream `inputs`. -/
theorem traceEquiv_of_qSeqSiliconStepEquiv
    {In State Out : QType} {nConnPo : Nat}
    {m : QSeqModule In State Out}
    {pinPred : In.interp → Prop}
    {projOut : Out.interp → BitVec nConnPo}
    {siStep : BitVec State.size → In.interp → BitVec State.size × BitVec nConnPo}
    {rmap : Fin State.size → Fin State.size}
    {invBit : Fin State.size → Bool}
    (hStep : QSeqSiliconStepEquiv m pinPred projOut siStep rmap invBit)
    (q0 : State.interp) (a0 : BitVec State.size)
    (hInit : StatesRelated rmap invBit q0 a0)
    (inputs : Nat → In.interp)
    (hPins : ∀ t, pinPred (inputs t)) :
    ∀ t : Nat,
      StatesRelated rmap invBit
        (m.stateAt q0 inputs t) (siliconStateAt siStep a0 inputs t) ∧
      projOut (m.outAt q0 inputs t) = siliconOutAt siStep a0 inputs t := by
  have hSt : ∀ t, StatesRelated rmap invBit
      (m.stateAt q0 inputs t) (siliconStateAt siStep a0 inputs t) := by
    intro t
    induction t with
    | zero => exact hInit
    | succ k ih => exact (hStep _ _ (inputs k) (hPins k) ih).1
  intro t
  exact ⟨hSt t, (hStep _ _ (inputs t) (hPins t) (hSt t)).2⟩

/-- Transfer ANY unconditional single-cycle output safety property from `QSeqModule` directly onto
every arbitrary power-on silicon flip-flop state `a : BitVec State.size` (including `.undef`!). -/
theorem safetyOut_of_qSeqSiliconStepEquiv
    {In State Out : QType} {nConnPo : Nat}
    {m : QSeqModule In State Out}
    {pinPred : In.interp → Prop}
    {projOut : Out.interp → BitVec nConnPo}
    {siStep : BitVec State.size → In.interp → BitVec State.size × BitVec nConnPo}
    {rmap : Fin State.size → Fin State.size}
    {invBit : Fin State.size → Bool}
    (hNoPad : State.hasNoPadding = true)
    (bij : BijectiveRMap State.size rmap)
    (hStep : QSeqSiliconStepEquiv m pinPred projOut siStep rmap invBit)
    {P : BitVec nConnPo → Prop}
    (a : BitVec State.size) (inp : In.interp) (hPin : pinPred inp)
    (hSafe : ∀ q : State.interp, P (projOut (m.stepFn q inp).2)) :
    P (siStep a inp).2 := by
  obtain ⟨q, hRel⟩ := exists_related_quartzInit hNoPad bij invBit a
  rw [← (hStep q a inp hPin hRel).2]
  exact hSafe q

/-- Transfer ANY unconditional output safety property across ALL cycles `t : Nat` from every
arbitrary power-on silicon state `a0 : BitVec State.size`. -/
theorem safetyOut_trace_of_qSeqSiliconStepEquiv
    {In State Out : QType} {nConnPo : Nat}
    {m : QSeqModule In State Out}
    {pinPred : In.interp → Prop}
    {projOut : Out.interp → BitVec nConnPo}
    {siStep : BitVec State.size → In.interp → BitVec State.size × BitVec nConnPo}
    {rmap : Fin State.size → Fin State.size}
    {invBit : Fin State.size → Bool}
    (hNoPad : State.hasNoPadding = true)
    (bij : BijectiveRMap State.size rmap)
    (hStep : QSeqSiliconStepEquiv m pinPred projOut siStep rmap invBit)
    {P : In.interp → BitVec nConnPo → Prop}
    (a0 : BitVec State.size) (inputs : Nat → In.interp) (hPins : ∀ t, pinPred (inputs t))
    (hSafe : ∀ q inp, pinPred inp → P inp (projOut (m.stepFn q inp).2)) :
    ∀ t : Nat, P (inputs t) (siliconOutAt siStep a0 inputs t) := by
  obtain ⟨q0, hInit⟩ := exists_related_quartzInit hNoPad bij invBit a0
  have hTr := traceEquiv_of_qSeqSiliconStepEquiv hStep q0 a0 hInit inputs hPins
  intro t
  rw [← (hTr t).2]
  exact hSafe (m.stateAt q0 inputs t) (inputs t) (hPins t)

#assert_std3 rd32At_sb_toList
#assert_std3 rdWord_sb_toList
#assert_std3 mwwRootInLit_sb_toList
#assert_std3 mwwPoIdxAt_sb_toList
#assert_std3 mwwRmapWordAt_sb_toList
#assert_std3 sha256Digest_of_runExec
#assert_std3 modWordToMiterPost_of_runExec
#assert_std3 exists_parseCecProb_of_modWordRunExec
#assert_std3 elabAigPost_of_runExec
#assert_std3 exists_parseElabAigWire_of_runExec
#assert_std3 elabToMiterPost_of_runExec
#assert_std3 exists_parseElabToMiterMap_of_runExec
#assert_std3 verilogSpanPost_of_runExec
#assert_std3 trimWitnessPost_of_sbSplit
#assert_std3 miterEquiv_of_cecRunExec
#assert_std3 miterEquiv_of_shardedCecPosts
#assert_std3 elabWireOfPost_parse
#assert_std3 emapOfPost_parse
#assert_std3 elabWireOfPost_nFlop
#assert_std3 elabWireOfPost_po_eval_false
#assert_std3 elabWireOfPost_po_specs_eval_false
#assert_std3 elabWireOfPost_po_eval_true
#assert_std3 elabWireOfPost_po_specs_eval_true
#assert_std3 elabWireOfPost_po_eq_pos_pi
#assert_std3 elabWireOfPost_po_specs_eq_pos_pi
#assert_std3 elabWireOfPost_po_partition
#assert_std3 checkTinyBoundaryConn_elabNFlop
#assert_std3 checkTinyBoundary_elabNFlop
#assert_std3 zeroGap_stepEquiv_of_sbPosts_proj
#assert_std3 zeroGap_stepEquiv_of_sbPosts
#assert_std3 traceEquiv_of_qSeqSiliconStepEquiv
#assert_std3 safetyOut_of_qSeqSiliconStepEquiv
#assert_std3 safetyOut_trace_of_qSeqSiliconStepEquiv

end

/-! ## 5. Reusable `MetaM` Zero-Gap Post-P&R Driver (`certifyPostPnrZeroGap`) & Axiom Auditor -/

public meta section

open Lean Meta Elab Command
open LeanQbe.T.Examples.Cec.Netlist.NativeWitnessEmit

/-- Configuration for `certifyPostPnrZeroGap`. -/
public structure ZeroGapConfig where
  targetNs       : Name
  nlPath         : String
  topModName     : String
  cellLib        : CellLib
  modConst       : Name
  pkg            : ModWordPkg
  pkgConst       : Name
  calleesExpr    : Lean.Expr := mkApp (mkConst ``List.nil [.zero])
                                  (mkApp (mkConst ``Option [.zero]) (mkConst ``Nat))
  hWfConst       : Name
  hCalleesConst  : Name
  inW            : Nat
  stateW         : Nat
  outW           : Nat
  inSlices       : List PortSlice
  outSlices      : List PortSlice
  regName        : String := "state_q"
  rmOverride?    : Option RMap := none
  bankLayout?    : Option (Nat × Nat) := none
  invGoldMask    : Nat := 0
  connOutW?      : Option Nat := none
  connOutSizeExpr? : Option Lean.Expr := none
  projOutConst?  : Option Name := none
  hProjBitConst? : Option Name := none
  expectedSha256? : Option String := none
  shardSize?     : Option Nat := none
  cutBb          : Bool := false
  /-- Explicit static pin constraints (`rootPort` / `constBit`) for non-data-boundary cut blackbox
  input pins (e.g. `tv0HarvardSramPinConstraints`). When `cutBb = true`, ANY `bb_in__*` pin
  missing from both `outSlices` and `bbPinConstraints` fails closed! -/
  bbPinConstraints : List BbPinConstraint := []
  /-- Optional fail-closed structural post-P&R clock, async `RESET_B`, and 1-level ICG audit run
  directly on the raw parsed netlist (before `Lower.lean` flattens ICG cells!). -/
  structAudit?   : Option StructuralAuditCfg := none
  /-- Scratch workspace capacity (bytes) for verified x86-64 `cecProc` (default `128 MiB`,
      enabling Tier-0 strash + Tier-1 Kitten + full Tier-2 Kissat FRAIGing). -/
  cecWorkCap     : Nat := 0x8000000
  maskCoverCap   : Nat := 16384
  execCfg        : ExecConfig := {}

/-- Names of all live declarations emitted by `certifyPostPnrZeroGap`. -/
public structure ZeroGapCertNames where
  nlBytesName       : Name
  nlSha256HexName   : Name
  nlSha256ThmName   : Name
  rmapName          : Name
  invBitName        : Name
  bijectiveRMapName : Name
  elabWireName      : Name
  emapName          : Name
  siliconStepName   : Name
  stepEquivThmName  : Name
  mutantProbName    : Name
  mutantNonEquivName : Name
  sha256Hex         : String
  nShards           : Nat
  bbConstZeroPoIdxsName? : Option Name := none
  bbConstZeroThmName?    : Option Name := none
  bbConstOneThmName?     : Option Name := none
  bbRootClkThmName?      : Option Name := none
  structReport?          : Option StructuralAuditReport := none
  deriving Repr, Inhabited

private def byteToHex2 (b : UInt8) : String :=
  let hexDigit (n : Nat) : Char :=
    if n < 10 then Char.ofNat ('0'.toNat + n) else Char.ofNat ('a'.toNat + (n - 10))
  String.ofList [hexDigit (b.toNat / 16), hexDigit (b.toNat % 16)]

private def bytesToHex (ba : ByteArray) : String :=
  String.join (ba.toList.map byteToHex2)

private def mkPackedPermExpr (p : PackedPerm16k) : Lean.Expr :=
  mkAppN (mkConst ``PackedPerm16k.mk)
    #[mkNatLit p.c0, mkNatLit p.c1, mkNatLit p.c2, mkNatLit p.c3,
      mkNatLit p.c4, mkNatLit p.c5, mkNatLit p.c6, mkNatLit p.c7]

/-- Default fallback root for post-P&R netlists when neither a per-target `TINYSILICON_*_NL`
variable nor `TINYSILICON_ARTIFACT_DIR` is set. -/
public def defaultTinySiliconArtifactDir : String :=
  "/tmp/tiny_silicon"

/-- Portable 3-tier post-P&R netlist locator:
1. Per-target env var `targetEnvVar` (fails closed if set to a missing path).
2. Shared `TINYSILICON_ARTIFACT_DIR` env var + `relCandidates` in order (fails closed if set and
   no candidate exists).
3. Clean standard fallback `"/tmp/tiny_silicon"` + `relCandidates`. -/
public def locateTinySiliconNlPath (certTag targetEnvVar : String)
    (relCandidates : List String) : IO String := do
  if let some p ← IO.getEnv targetEnvVar then
    if !p.isEmpty then
      if ← System.FilePath.pathExists p then return p
      throw <| IO.userError s!"{targetEnvVar} is set to `{p}` but does not exist"
  if let some dir ← IO.getEnv "TINYSILICON_ARTIFACT_DIR" then
    if !dir.isEmpty then
      for rel in relCandidates do
        let p := s!"{dir}/{rel}"
        if ← System.FilePath.pathExists p then return p
      throw <| IO.userError
        (s!"{certTag}: TINYSILICON_ARTIFACT_DIR is set to `{dir}` but no expected netlist " ++
         s!"candidate exists; set {targetEnvVar} directly")
  for rel in relCandidates do
    let p := s!"{defaultTinySiliconArtifactDir}/{rel}"
    if ← System.FilePath.pathExists p then return p
  throw <| IO.userError
    (s!"{certTag}: could not locate post-P&R netlist under `{defaultTinySiliconArtifactDir}`; " ++
     s!"set {targetEnvVar} or TINYSILICON_ARTIFACT_DIR")

/-- Declare kernel-checked `BijectiveRMap` + `invBit` via `PackedPerm16k` (`<= std3`, `0` obs). -/
private def declareKernelBijectiveRMap (ns : Name) (stateSizeE : Lean.Expr) (stateW : Nat)
    (rm : RMap) : MetaM (Lean.Expr × Lean.Expr × Lean.Expr) := do
  let (fwd, inv, invBits) ← IO.ofExcept <| PackedPerm16k.rmapToCheckedSignedPerm rm stateW
  let fwdNm := ns ++ `rmapFwd
  let invNm := ns ++ `rmapInv
  let chkNm := ns ++ `rmap_checked
  let rmapNm := ns ++ `rmap
  let invBitNm := ns ++ `invBit
  let bijNm := ns ++ `bijective_rmap
  let permTy := mkConst ``PackedPerm16k
  addDecl <| .defnDecl
    { name := fwdNm, levelParams := [], type := permTy, value := mkPackedPermExpr fwd
    , hints := .regular 0, safety := .safe }
  addDecl <| .defnDecl
    { name := invNm, levelParams := [], type := permTy, value := mkPackedPermExpr inv
    , hints := .regular 0, safety := .safe }
  let nE := mkNatLit stateW
  let chkApp := mkApp3 (mkConst ``PackedPerm16k.checkPermBijective)
    nE (mkConst fwdNm) (mkConst invNm)
  addDecl <| .thmDecl
    { name := chkNm, levelParams := [], type := ← mkEq chkApp (mkConst ``Bool.true)
    , value := ← mkEqRefl (mkConst ``Bool.true) }
  let rmapVal := mkAppN (mkConst ``PackedPerm16k.permFn)
    #[nE, mkConst fwdNm, mkConst invNm, mkConst chkNm]
  let finN := mkApp (mkConst ``Fin) stateSizeE
  addDecl <| .defnDecl
    { name := rmapNm, levelParams := [], type := ← mkArrow finN finN, value := rmapVal
    , hints := .abbrev, safety := .safe }
  let invBitVal ←
    if invBits.all (!·) then
      withLocalDeclD `_u finN fun uF => mkLambdaFVars #[uF] (mkConst ``Bool.false)
    else
      let mut mask : Nat := 0
      for i in [0:invBits.size] do
        if invBits[i]! then mask := mask ||| (1 <<< i)
      withLocalDeclD `u finN fun uF => do
        let uVal ← mkAppM ``Fin.val #[uF]
        mkLambdaFVars #[uF] (mkApp2 (mkConst ``Nat.testBit) (mkNatLit mask) uVal)
  addDecl <| .defnDecl
    { name := invBitNm, levelParams := [], type := ← mkArrow finN (mkConst ``Bool)
    , value := invBitVal, hints := .abbrev, safety := .safe }
  let bijVal := mkAppN (mkConst ``PackedPerm16k.bijectiveRMap_of_checkedPerm)
    #[nE, mkConst fwdNm, mkConst invNm, mkConst chkNm]
  let bijTy := mkApp2 (mkConst ``BijectiveRMap) stateSizeE (mkConst rmapNm)
  addDecl <| .defnDecl
    { name := bijNm, levelParams := [], type := bijTy, value := bijVal
    , hints := .regular 0, safety := .safe }
  return (mkConst rmapNm, mkConst invBitNm, mkConst bijNm)

/-- Build `hMiter : ∀ origProb, parseCecProb origSb.toList = some origProb → MiterEquiv ...` via
COI sharding (`trimWitnessProc` × K + `maskCoverProc` × 1 + `cecProc` × K on x86-64 JIT). -/
private def runShardedCecMiter (cfg : ZeroGapConfig) (origProb : CecProb)
    (origCec2BA : ByteArray) (origSb : Lean.Expr) (chunkSz : Nat) :
    MetaM (Lean.Expr × Nat) := do
  let outsArr := origProb.outs.toArray
  let nOrigOuts := outsArr.size
  let step := max 1 chunkSz
  let mut trimShards : Array TrimShardWitness := #[]
  let mut allOutIdxs : Array Nat := Array.mkEmpty nOrigOuts
  let mut lo := 0
  let mut idx := 0
  while lo < nOrigOuts do
    let hi := min nOrigOuts (lo + step)
    let idxs := (Array.range (hi - lo)).map (· + lo)
    let tw ← IO.ofExcept <| trimCecProbShard s!"shard_{idx}" origProb outsArr idxs
    trimShards := trimShards.push tw
    for oi in tw.outIdx do allOutIdxs := allOutIdxs.push oi
    lo := hi; idx := idx + 1
  let coverBA := encodeCoverBufBA nOrigOuts allOutIdxs
  let nShards := trimShards.size
  let trimBatch := trimShards.map fun tw => #[origCec2BA, tw.subCec2BA, tw.witBA]
  let trimResults ← LeanQbe.Attest.runExecBatch (mkConst ``trimWitnessProc) trimBatch cfg.execCfg
  for i in [0:nShards] do
    unless (trimResults[i]!).1.rc == 1 do
      throwError "ZeroGapCert: trimWitnessProc shard {i} returned rc={(trimResults[i]!).1.rc}"
  let covCap := max cfg.maskCoverCap (nOrigOuts + 16)
  let (covRes, hCoverPost) ← LeanQbe.Attest.runExec
    (mkApp (mkConst ``maskCoverProc) (mkNatLit covCap)) #[coverBA] cfg.execCfg
  unless covRes.rc == 1 do
    throwError "ZeroGapCert: maskCoverProc returned rc={covRes.rc} (expected 1)"
  -- Dispatch verified x86-64 structural FRAIGing + Kissat (`cecProc`) across all non-trivial
  -- shards!
  let mut shardCecPlan : Array (Option Nat) := Array.mkEmpty nShards
  let mut cecBatch : Array (Array ByteArray) := #[]
  for h : i in [0:trimShards.size] do
    let tw := trimShards[i]
    if isTrivialMiterMeta tw.subProb then
      shardCecPlan := shardCecPlan.push none
    else
      let solverIdx := cecBatch.size
      cecBatch := cecBatch.push #[tw.subCec2BA, ByteArray.empty]
      shardCecPlan := shardCecPlan.push (some solverIdx)
  let cecProcE := mkApp (mkConst ``cecProc) (mkNatLit cfg.cecWorkCap)
  let cecResults ←
    if cecBatch.isEmpty then pure #[]
    else LeanQbe.Attest.runExecBatch cecProcE cecBatch cfg.execCfg
  for j in [0:cecResults.size] do
    let rc := (cecResults[j]!).1.rc
    unless rc == (20 : UInt64) do
      throwError "ZeroGapCert: cecProc shard {j} returned rc={rc} (expected 20/UNSAT)"
  let sbTy := mkConst ``SizedBytes
  let natTy := mkConst ``Nat
  let pairSbTy ← mkAppM ``Prod #[sbTy, sbTy]
  let tripleSbTy ← mkAppM ``Prod #[sbTy, pairSbTy]
  let covParts ← Tier1.PostKit.destructNativePost hCoverPost 1
  let coverSb := covParts.inSbs[0]!
  let oCov := covParts.outsE
  let mut tripleExprs : Array Lean.Expr := Array.mkEmpty nShards
  let mut outValPrfs : Array Lean.Expr := Array.mkEmpty nShards
  let mut alignPrfs : Array Lean.Expr := Array.mkEmpty nShards
  let mut origIdxPrfs : Array Lean.Expr := Array.mkEmpty nShards
  let mut trimPrfs : Array Lean.Expr := Array.mkEmpty nShards
  let mut equivPrfs : Array Lean.Expr := Array.mkEmpty nShards
  for h : i in [0:trimShards.size] do
    let tw := trimShards[i]
    let hTrim := (trimResults[i]!).2
    let tParts ← Tier1.PostKit.destructNativePost hTrim 3
    let subSb := tParts.inSbs[1]!
    let witSb := tParts.inSbs[2]!
    let oT := tParts.outsE
    let origIdxSb := Tier1.PostKit.mkSbLit (encodeU32ArrayBA tw.origIdx)
    let outIdxsSb := Tier1.PostKit.mkSbLit (encodeU32ArrayBA tw.outIdx)
    let pairE := mkApp4 (mkConst ``Prod.mk [.zero, .zero]) sbTy sbTy origIdxSb outIdxsSb
    let tripleE := mkApp4 (mkConst ``Prod.mk [.zero, .zero]) sbTy pairSbTy subSb pairE
    tripleExprs := tripleExprs.push tripleE
    let hV1 := Tier1.PostKit.mkSbValidProof origIdxSb
    let hV2 := Tier1.PostKit.mkSbValidProof outIdxsSb
    outValPrfs := outValPrfs.push hV2
    let hMod := Tier1.PostKit.mkDefEqRefl natTy
      (← mkAppM ``HMod.hMod #[mkApp (mkConst ``SizedBytes.len) outIdxsSb, mkNatLit 4]) (mkNatLit 0)
    alignPrfs := alignPrfs.push hMod
    let rd12 := mkApp (mkConst ``UInt32.toNat) (mkApp2 (mkConst ``sbRdU32) subSb (mkNatLit 12))
    let hIdxLen := Tier1.PostKit.mkDefEqRefl natTy
      (mkApp (mkConst ``SizedBytes.len) origIdxSb) (← mkMul (mkNatLit 4) rd12)
    origIdxPrfs := origIdxPrfs.push hIdxLen
    let hWitSplit := Tier1.PostKit.mkDefEqRefl sbTy
      (mkApp2 (mkConst ``sbConcat) origIdxSb outIdxsSb) witSb
    trimPrfs := trimPrfs.push <|
      mkAppN (mkConst ``trimWitnessPost_of_sbSplit)
        #[origSb, subSb, witSb, origIdxSb, outIdxsSb, oT, hV1, hV2, hWitSplit, hTrim]
    match shardCecPlan[i]! with
    | none =>
      let trivApp := mkApp (mkConst ``checkSubSbTrivial) subSb
      let hTriv := Tier1.PostKit.mkDefEqRefl (mkConst ``Bool) trivApp (mkConst ``Bool.true)
      equivPrfs := equivPrfs.push <| mkAppN (mkConst ``miterEquiv_of_subSbTrivial) #[subSb, hTriv]
    | some solverIdx =>
      let hCec := (cecResults[solverIdx]!).2
      let cParts ← Tier1.PostKit.destructNativePost hCec 2
      let hintsSb := cParts.inSbs[1]!
      equivPrfs := equivPrfs.push <|
        mkAppN (mkConst ``miterEquiv_of_cecRunExec)
          #[mkNatLit cfg.cecWorkCap, subSb, hintsSb, cParts.outsE, hCec]
  let (listE, hOutValid) ← Tier1.PostKit.buildListForallGen tripleSbTy tripleExprs outValPrfs
    fun tF => do
      let s2 ← mkAppM ``Prod.snd #[← mkAppM ``Prod.snd #[tF]]
      pure (mkApp (mkConst ``SizedBytes.Valid) s2)
  let hAlign ← Tier1.PostKit.buildListForallMem tripleSbTy tripleExprs alignPrfs (fun tF => do
    let s2 ← mkAppM ``Prod.snd #[← mkAppM ``Prod.snd #[tF]]
    mkEq (← mkAppM ``HMod.hMod #[mkApp (mkConst ``SizedBytes.len) s2, mkNatLit 4]) (mkNatLit 0))
    listE
  let hOrigIdxLen ← Tier1.PostKit.buildListForallMem tripleSbTy tripleExprs origIdxPrfs
    (fun tF => do
      let s0 ← mkAppM ``Prod.fst #[tF]
      let s1 ← mkAppM ``Prod.fst #[← mkAppM ``Prod.snd #[tF]]
      let rd12 := mkApp (mkConst ``UInt32.toNat) (mkApp2 (mkConst ``sbRdU32) s0 (mkNatLit 12))
      mkEq (mkApp (mkConst ``SizedBytes.len) s1) (← mkMul (mkNatLit 4) rd12)) listE
  let hTrimAll ← Tier1.PostKit.buildListForallMem tripleSbTy tripleExprs trimPrfs (fun tF => do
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
    mkAppM ``Exists #[pred]) listE
  let hEquivAll ← Tier1.PostKit.buildListForallMem tripleSbTy tripleExprs equivPrfs (fun tF => do
    let s0 ← mkAppM ``Prod.fst #[tF]
    withLocalDeclD `subProb (mkConst ``CecProb) fun pF => do
      let parseTy ← mkEq (mkApp (mkConst ``parseCecProb) (mkApp (mkConst ``SizedBytes.toList) s0))
        (mkApp2 (mkConst ``Option.some [.zero]) (mkConst ``CecProb) pF)
      let resTy := mkApp (mkConst ``MiterEquiv) (mkApp (mkConst ``CecProb.toMiter) pF)
      mkForallFVars #[pF] (mkForall `hSub .default parseTy resTy)) listE
  let rd16 := mkApp (mkConst ``UInt32.toNat) (mkApp2 (mkConst ``sbRdU32) origSb (mkNatLit 16))
  let hOrigOutEq := Tier1.PostKit.mkDefEqRefl natTy rd16 (mkNatLit nOrigOuts)
  let projOutLam ← withLocalDeclD `t tripleSbTy fun tF => do
    mkLambdaFVars #[tF] (← mkAppM ``Prod.snd #[← mkAppM ``Prod.snd #[tF]])
  let outSbsListE ← mkAppM ``List.map #[projOutLam, listE]
  let flatSbE := mkApp (mkConst ``sbConcatList) outSbsListE
  let totalEnt := allOutIdxs.size
  let hEntEq := Tier1.PostKit.mkDefEqRefl natTy
    (← mkAppM ``HDiv.hDiv #[mkApp (mkConst ``SizedBytes.len) flatSbE, mkNatLit 4])
    (mkNatLit totalEnt)
  let covHdrSbE := mkApp (mkConst ``SizedBytes.ofList)
    (mkApp2 (mkConst ``encodeCoverHdr) (mkNatLit nOrigOuts) (mkNatLit totalEnt))
  let hCovSplit := Tier1.PostKit.mkDefEqRefl sbTy
    (mkApp2 (mkConst ``sbConcat) covHdrSbE flatSbE) coverSb
  let hMiter ← withLocalDeclD `origProb (mkConst ``CecProb) fun pF => do
    let parseTy ← mkEq (mkApp (mkConst ``parseCecProb) (mkApp (mkConst ``SizedBytes.toList) origSb))
      (mkApp2 (mkConst ``Option.some [.zero]) (mkConst ``CecProb) pF)
    withLocalDeclD `hOrig parseTy fun hOrigF => do
      let body := mkAppN (mkConst ``miterEquiv_of_shardedCecPosts)
        #[mkNatLit covCap, origSb, coverSb, pF, oCov, mkNatLit nOrigOuts, mkNatLit totalEnt, listE,
          hOrigF, hOrigOutEq, hOutValid, hAlign, hOrigIdxLen, hTrimAll, hEntEq, hCovSplit,
          hCoverPost, hEquivAll]
      mkLambdaFVars #[pF, hOrigF] body
  return (hMiter, nShards)

/-- Helper emitting kernel-checked blackbox static-pin theorems (`constZero`, `constOne`,
`rootClk`) on `elabWire` with explicit `(portName, bitIdx, poIdx)` provenance. -/
private def emitBbStaticPinCerts (ns : Name) (elabSb origSb emapSb elabOutsE emapOutsE
    hElabPost hEmapPost : Lean.Expr) (bundle : PostPnrZeroGapBundle) :
    MetaM (Option Name × Option Name × Option Name × Option Name) := do
  let natTy := mkConst ``Nat
  let strTy := mkConst ``String
  let mkProdTy (a b : Lean.Expr) := mkApp2 (mkConst ``Prod [.zero, .zero]) a b
  let mkPairE (aTy bTy a b : Lean.Expr) := mkApp4 (mkConst ``Prod.mk [.zero, .zero]) aTy bTy a b
  let pairNNTy := mkProdTy natTy natTy
  let tripleSNNTy := mkProdTy strTy pairNNTy
  let quadSNNNTy := mkProdTy strTy (mkProdTy natTy pairNNTy)
  let mkTriple (t : String × Nat × Nat) :=
    mkPairE strTy pairNNTy (mkStrLit t.1) (mkPairE natTy natTy (mkNatLit t.2.1) (mkNatLit t.2.2))
  let mkQuad (t : String × Nat × Nat × Nat) :=
    mkPairE strTy (mkProdTy natTy pairNNTy) (mkStrLit t.1)
      (mkPairE natTy pairNNTy (mkNatLit t.2.1)
        (mkPairE natTy natTy (mkNatLit t.2.2.1) (mkNatLit t.2.2.2)))
  let (bbCzIdxNm?, bbCzThmNm?) ←
    if bundle.constZeroPoSpecs.isEmpty then pure (none, none)
    else
      let specsNm := ns ++ `bbConstZeroPoSpecs
      let specsListE ← mkListLit tripleSNNTy (bundle.constZeroPoSpecs.toList.map mkTriple)
      addDecl <| .defnDecl
        { name := specsNm, levelParams := [], type := mkApp (mkConst ``List [.zero]) tripleSNNTy
        , value := specsListE, hints := .abbrev, safety := .safe }
      let idxsNm := ns ++ `bbConstZeroPoIdxs
      let idxsListE ← mkListLit natTy (bundle.constZeroPoIdxs.toList.map mkNatLit)
      addDecl <| .defnDecl
        { name := idxsNm, levelParams := [], type := mkApp (mkConst ``List [.zero]) natTy
        , value := idxsListE, hints := .abbrev, safety := .safe }
      let mapIdxFn ← withLocalDeclD `t tripleSNNTy fun tF => do
        let p2 := mkApp3 (mkConst ``Prod.snd [.zero, .zero]) strTy pairNNTy tF
        let j := mkApp3 (mkConst ``Prod.snd [.zero, .zero]) natTy natTy p2
        mkLambdaFVars #[tF] j
      let idxsFromSpecs :=
        mkApp4 (mkConst ``List.map [.zero, .zero]) tripleSNNTy natTy mapIdxFn (mkConst specsNm)
      let czChkApp := mkApp2 (mkConst ``checkElabPoConstZero) elabSb idxsFromSpecs
      let hCzChk := Tier1.PostKit.mkDefEqRefl (mkConst ``Bool) czChkApp (mkConst ``Bool.true)
      let czPrf := mkAppN (mkConst ``elabWireOfPost_po_specs_eval_false)
        #[elabSb, elabOutsE, mkConst specsNm, hElabPost, hCzChk]
      let czTy ← inferType czPrf
      let czThmNm := ns ++ `bb_const_zero_pins_verified
      addDecl <| .thmDecl { name := czThmNm, levelParams := [], type := czTy, value := czPrf }
      pure (some idxsNm, some czThmNm)
  let bbCoThmNm? ←
    if bundle.constOnePoSpecs.isEmpty then pure none
    else
      let specsNm := ns ++ `bbConstOnePoSpecs
      let specsListE ← mkListLit tripleSNNTy (bundle.constOnePoSpecs.toList.map mkTriple)
      addDecl <| .defnDecl
        { name := specsNm, levelParams := [], type := mkApp (mkConst ``List [.zero]) tripleSNNTy
        , value := specsListE, hints := .abbrev, safety := .safe }
      let mapIdxFn ← withLocalDeclD `t tripleSNNTy fun tF => do
        let p2 := mkApp3 (mkConst ``Prod.snd [.zero, .zero]) strTy pairNNTy tF
        let j := mkApp3 (mkConst ``Prod.snd [.zero, .zero]) natTy natTy p2
        mkLambdaFVars #[tF] j
      let idxsFromSpecs :=
        mkApp4 (mkConst ``List.map [.zero, .zero]) tripleSNNTy natTy mapIdxFn (mkConst specsNm)
      let coChkApp := mkApp2 (mkConst ``checkElabPoConstOne) elabSb idxsFromSpecs
      let hCoChk := Tier1.PostKit.mkDefEqRefl (mkConst ``Bool) coChkApp (mkConst ``Bool.true)
      let coPrf := mkAppN (mkConst ``elabWireOfPost_po_specs_eval_true)
        #[elabSb, elabOutsE, mkConst specsNm, hElabPost, hCoChk]
      let coTy ← inferType coPrf
      let coThmNm := ns ++ `bb_const_one_pins_verified
      addDecl <| .thmDecl { name := coThmNm, levelParams := [], type := coTy, value := coPrf }
      pure (some coThmNm)
  let bbClkThmNm? ←
    if bundle.rootClkPoSpecs.isEmpty then pure none
    else
      let specsNm := ns ++ `bbRootClkPoSpecs
      let specsListE ← mkListLit quadSNNNTy (bundle.rootClkPoSpecs.toList.map mkQuad)
      addDecl <| .defnDecl
        { name := specsNm, levelParams := [], type := mkApp (mkConst ``List [.zero]) quadSNNNTy
        , value := specsListE, hints := .abbrev, safety := .safe }
      let mapPairFn ← withLocalDeclD `t quadSNNNTy fun tF => do
        let p2 := mkApp3 (mkConst ``Prod.snd [.zero, .zero]) strTy (mkProdTy natTy pairNNTy) tF
        let pp := mkApp3 (mkConst ``Prod.snd [.zero, .zero]) natTy pairNNTy p2
        let j := mkApp3 (mkConst ``Prod.fst [.zero, .zero]) natTy natTy pp
        let pi := mkApp3 (mkConst ``Prod.snd [.zero, .zero]) natTy natTy pp
        mkLambdaFVars #[tF] (mkPairE natTy natTy j pi)
      let pairsFromSpecs :=
        mkApp4 (mkConst ``List.map [.zero, .zero]) quadSNNNTy pairNNTy mapPairFn (mkConst specsNm)
      let clkChkApp := mkApp2 (mkConst ``checkElabPoPosPi) elabSb pairsFromSpecs
      let hClkChk := Tier1.PostKit.mkDefEqRefl (mkConst ``Bool) clkChkApp (mkConst ``Bool.true)
      let clkPrf := mkAppN (mkConst ``elabWireOfPost_po_specs_eq_pos_pi)
        #[elabSb, elabOutsE, mkConst specsNm, hElabPost, hClkChk]
      let clkTy ← inferType clkPrf
      let clkThmNm := ns ++ `bb_root_clk_pins_verified
      addDecl <| .thmDecl { name := clkThmNm, levelParams := [], type := clkTy, value := clkPrf }
      pure (some clkThmNm)
  let nonMiterConstOne :=
    (bundle.constOnePoSpecs.toList.map (·.2.2)).filter fun j => !bundle.emap.poMap.contains j
  let staticIdxs :=
    bundle.constZeroPoSpecs.toList.map (·.2.2) ++
    nonMiterConstOne ++
    bundle.rootClkPoSpecs.toList.map (·.2.2.1)
  if !staticIdxs.isEmpty then
    let emapPoListE ← mkListLit natTy (bundle.emap.poMap.toList.map mkNatLit)
    let emapPoNm := ns ++ `emapPoIdxs
    addDecl <| .defnDecl
      { name := emapPoNm, levelParams := [], type := mkApp (mkConst ``List [.zero]) natTy
      , value := emapPoListE, hints := .abbrev, safety := .safe }
    let staticIdxsE ← mkListLit natTy (staticIdxs.map mkNatLit)
    let staticIdxsNm := ns ++ `bbNonMiterStaticPoIdxs
    addDecl <| .defnDecl
      { name := staticIdxsNm, levelParams := [], type := mkApp (mkConst ``List [.zero]) natTy
      , value := staticIdxsE, hints := .abbrev, safety := .safe }
    let partChkApp := mkApp4 (mkConst ``checkElabPoPartition)
      elabSb emapSb (mkConst emapPoNm) (mkConst staticIdxsNm)
    let hPartChk := Tier1.PostKit.mkDefEqRefl (mkConst ``Bool) partChkApp (mkConst ``Bool.true)
    let partPrf := mkAppN (mkConst ``elabWireOfPost_po_partition)
      #[elabSb, origSb, emapSb, elabOutsE, emapOutsE, mkConst emapPoNm, mkConst staticIdxsNm,
        hElabPost, hEmapPost, hPartChk]
    let partTy ← inferType partPrf
    addDecl <| .thmDecl
      { name := ns ++ `all_pos_partitioned, levelParams := [], type := partTy, value := partPrf }
  if let some rpt := bundle.structReport? then
    let rptVal := mkAppN (mkConst ``StructuralAuditReport.mk)
      #[mkNatLit rpt.dffCount, mkNatLit rpt.icgCount, mkNatLit rpt.blackboxCount,
        mkNatLit rpt.bbInMiterBits, mkNatLit rpt.bbInStaticBits,
        mkNatLit rpt.bbInConstZeroBits, mkNatLit rpt.bbInConstOneBits,
        mkNatLit rpt.bbInRootClkBits, mkNatLit rpt.bbOutMiterBits,
        mkNatLit rpt.dffResetOkCount, mkNatLit rpt.aonDirectClkFfs,
        mkNatLit rpt.aonSubIcgFfs, mkNatLit rpt.gatedIcgFfs]
    addDecl <| .defnDecl
      { name := ns ++ `structural_audit_report, levelParams := []
      , type := mkConst ``StructuralAuditReport, value := rptVal
      , hints := .abbrev, safety := .safe }
  pure (bbCzIdxNm?, bbCzThmNm?, bbCoThmNm?, bbClkThmNm?)

/-- Reusable chip-agnostic Tier-1 Zero-Gap post-P&R driver. Runs ALL verified x86-64 JIT checkers
(`sha256HashProc`, `modWordToMiterCheckProc`, `elabAigCheckProc`, `elabToMiterCheckProc`,
`verilogSpanCheckProc`, `cecProc`, plus optional `trimWitnessProc` + `maskCoverProc`) and a
kernel-checked 1-bit flipped-output negative-control mutant (`MiterNonEquiv`, `0` obs), declaring
`<ns>.nl_sha256_verified`, `<ns>.bijective_rmap`, `<ns>.postpnr_step_equiv`, and
`<ns>.mutant_nonequiv`. -/
public def certifyPostPnrZeroGap (cfg : ZeroGapConfig) : MetaM ZeroGapCertNames := do
  let ns := cfg.targetNs
  let sbTy := mkConst ``SizedBytes
  let t0 ← IO.monoMsNow
  -- 0. Infer `(In, State, Out)` from `QSeqModule In State Out`
  let modE := mkConst cfg.modConst
  let modTy ← whnf (← inferType modE)
  let (inTyE, stateTyE, outTyE) ← match_expr modTy with
    | QSeqModule i s o => pure (i, s, o)
    | _ => throwError "ZeroGapCert: `{cfg.modConst}` is not a `QSeqModule`, got{indentExpr modTy}"
  let inSizeE := mkApp (mkConst ``QType.size) inTyE
  let stateSizeE := mkApp (mkConst ``QType.size) stateTyE
  let outSizeE := mkApp (mkConst ``QType.size) outTyE
  -- 1. Read raw post-P&R netlist bytes & run verified x86-64 SHA-256 (`sha256HashProc`)
  let nlBytes ← IO.FS.readBinFile cfg.nlPath
  let (shaRes, hShaPost) ← LeanQbe.Attest.runExec (mkConst ``sha256HashProc) #[nlBytes] cfg.execCfg
  unless shaRes.rc == 1 && shaRes.outputs.size == 1 do
    throwError "ZeroGapCert: sha256HashProc failed (rc={shaRes.rc}, outs={shaRes.outputs.size})"
  let shaHex := bytesToHex shaRes.outputs[0]!
  if let some expHex := cfg.expectedSha256? then
    unless shaHex == expHex do
      throwError "ZeroGapCert: SHA-256 mismatch: got {shaHex}, expected {expHex}"
  let shaParts ← Tier1.PostKit.destructNativePost hShaPost 1 (some 1)
  let nlSb := shaParts.inSbs[0]!
  let shaOutSb := (shaParts.outSbs?.getD #[])[0]!
  let shaRcE := shaParts.rcE
  let nlBytesNm := ns ++ `nlBytes
  let shaHexNm := ns ++ `nl_sha256_hex
  let shaThmNm := ns ++ `nl_sha256_verified
  addDecl <| .defnDecl
    { name := nlBytesNm, levelParams := [], type := sbTy, value := nlSb
    , hints := .regular 0, safety := .safe }
  addDecl <| .defnDecl
    { name := shaHexNm, levelParams := [], type := mkConst ``String, value := mkStrLit shaHex
    , hints := .regular 0, safety := .safe }
  let expBytesE := mkApp (mkConst ``hexToBytes32) (mkConst shaHexNm)
  let hShaOut := Tier1.PostKit.mkDefEqRefl
    (mkApp (mkConst ``List [.zero]) (mkConst ``UInt8))
    (mkApp (mkConst ``SizedBytes.toList) shaOutSb) expBytesE
  let shaPrf := mkApp6 (mkConst ``sha256Digest_of_runExec)
    nlSb shaOutSb shaRcE expBytesE hShaPost hShaOut
  let shaThmTy ← mkEq
    (mkApp (mkConst ``sha256Digest) (mkApp (mkConst ``SizedBytes.toList) (mkConst nlBytesNm)))
    expBytesE
  addDecl <| .thmDecl { name := shaThmNm, levelParams := [], type := shaThmTy, value := shaPrf }
  -- 2. Build all untrusted Zero-Gap witnesses + fail-closed structural audit + `BijectiveRMap`
  if cfg.cutBb && cfg.structAudit?.isNone then
    throwError "ZeroGapCert: cutBb = true requires non-skippable structAudit? := some ..."
  let bundle ← IO.ofExcept <| buildPostPnrZeroGapBundle nlBytes cfg.topModName cfg.cellLib
    cfg.pkg cfg.inW cfg.stateW cfg.outW cfg.inSlices cfg.outSlices cfg.regName cfg.rmOverride?
    cfg.bankLayout? cfg.invGoldMask cfg.connOutW? cfg.cutBb cfg.bbPinConstraints cfg.structAudit?
  let (rmapC, invBitC, _) ← declareKernelBijectiveRMap ns stateSizeE cfg.stateW bundle.rm
  -- 3. Dispatch ALL 4 structural native checkers (`MWW1`, `ELAG`, `EMAP`, `VSP1`)
  let (mwwRes, hMwwPost) ← LeanQbe.Attest.runExec (mkConst ``modWordToMiterCheckProc)
    #[bundle.pkgBA, bundle.origCec2BA, bundle.mww1BA] cfg.execCfg
  unless mwwRes.rc == 1 do
    throwError "ZeroGapCert: modWordToMiterCheckProc returned rc={mwwRes.rc} (expected 1)"
  let (elabRes, hElabPost) ← LeanQbe.Attest.runExec (mkConst ``elabAigCheckProc)
    #[bundle.elabBA] cfg.execCfg
  unless elabRes.rc == 1 do
    throwError "ZeroGapCert: elabAigCheckProc returned rc={elabRes.rc} (expected 1)"
  let (emapRes, hEmapPost) ← LeanQbe.Attest.runExec (mkConst ``elabToMiterCheckProc)
    #[bundle.elabBA, bundle.origCec2BA, bundle.emapBA] cfg.execCfg
  unless emapRes.rc == 1 do
    throwError "ZeroGapCert: elabToMiterCheckProc returned rc={emapRes.rc} (expected 1)"
  let (vspRes, hVspPost) ← LeanQbe.Attest.runExec (mkConst ``verilogSpanCheckProc)
    #[nlBytes, bundle.elabBA, bundle.vspBA] cfg.execCfg
  unless vspRes.rc == 1 do
    throwError "ZeroGapCert: verilogSpanCheckProc returned rc={vspRes.rc} (expected 1)"
  let mwwParts ← Tier1.PostKit.destructNativePost hMwwPost 3
  let elabParts ← Tier1.PostKit.destructNativePost hElabPost 1
  let emapParts ← Tier1.PostKit.destructNativePost hEmapPost 3
  let vspParts ← Tier1.PostKit.destructNativePost hVspPost 3
  let pkgSb := mwwParts.inSbs[0]!
  let origSb := mwwParts.inSbs[1]!
  let witSb := mwwParts.inSbs[2]!
  let elabSb := elabParts.inSbs[0]!
  let emapSb := emapParts.inSbs[2]!
  let vspSb := vspParts.inSbs[2]!
  -- 4. Dispatch verified x86-64 structural FRAIGing + Kissat (`cecProc`, direct or COI-sharded)
  let (hMiter, nShards) ← match cfg.shardSize? with
    | none =>
      if isTrivialMiterMeta bundle.origProb then
        let trivApp := mkApp (mkConst ``checkSubSbTrivial) origSb
        let hTriv := Tier1.PostKit.mkDefEqRefl (mkConst ``Bool) trivApp (mkConst ``Bool.true)
        pure (mkAppN (mkConst ``miterEquiv_of_subSbTrivial) #[origSb, hTriv], 1)
      else
        let cecProcE := mkApp (mkConst ``cecProc) (mkNatLit cfg.cecWorkCap)
        let (cecRes, hCecPost) ←
          LeanQbe.Attest.runExec cecProcE #[bundle.origCec2BA, ByteArray.empty] cfg.execCfg
        unless cecRes.rc == (20 : UInt64) do
          throwError "ZeroGapCert: cecProc returned rc={cecRes.rc} (expected 20/UNSAT)"
        let cParts ← Tier1.PostKit.destructNativePost hCecPost 2
        let hintsSb := cParts.inSbs[1]!
        let prf := mkAppN (mkConst ``miterEquiv_of_cecRunExec)
          #[mkNatLit cfg.cecWorkCap, origSb, hintsSb, cParts.outsE, hCecPost]
        pure (prf, 1)
    | some k => runShardedCecMiter cfg bundle.origProb bundle.origCec2BA origSb k
  -- 5. Build and kernel-certify 1-bit flipped-output negative-control mutant (`<= std3`, `0` obs)
  let mutProb ← match bundle.origProb.outs with
    | (l1, l2) :: _ =>
      let pRaw : CecProb := { orig := bundle.origProb.orig, outs := [(l1, l2 ^^^ 1)] }
      let tw ← IO.ofExcept <| trimCecProbShard "mutant_flip0" pRaw #[(l1, l2 ^^^ 1)] #[0]
      pure tw.subProb
    | [] => throwError "ZeroGapCert: origProb has 0 outputs"
  let mutCec2BA := encodeCecProbBA mutProb
  let mutSb := Tier1.PostKit.mkSbLit mutCec2BA
  let some piMask := findMutantCexMask mutProb
    | throwError "ZeroGapCert: failed to find counterexample for 1-bit flipped mutant"
  let piMaskE := mkNatLit piMask
  let mutChkApp := mkApp2 (mkConst ``checkMutantCex) mutSb piMaskE
  let hMutChk := Tier1.PostKit.mkDefEqRefl (mkConst ``Bool) mutChkApp (mkConst ``Bool.true)
  -- 6. Declare witness byte aliases, `elabWire`, `emap`, `siliconStep`, `postpnr_step_equiv`,
  --    and `mutant_nonequiv`
  let addSbDef (suffix : Name) (val : Lean.Expr) : MetaM Name := do
    let nm := ns ++ suffix
    addDecl <| .defnDecl
      { name := nm, levelParams := [], type := sbTy, value := val
      , hints := .regular 0, safety := .safe }
    return nm
  let _ ← addSbDef `pkgBytes pkgSb
  let _ ← addSbDef `origCec2Bytes origSb
  let _ ← addSbDef `mww1Bytes witSb
  let _ ← addSbDef `elabBytes elabSb
  let _ ← addSbDef `emapBytes emapSb
  let vspBytesNm ← addSbDef `vspBytes vspSb
  let mutBytesNm ← addSbDef `mutantCec2Bytes mutSb
  let pkgE := mkConst cfg.pkgConst
  let hPkgEq := Tier1.PostKit.mkDefEqRefl sbTy pkgSb
    (mkApp (mkConst ``encodeModWordPkgSized) pkgE)
  let fnsE := mkApp (mkConst ``ModWordPkg.fns) pkgE
  let fnsSzE ← mkAppM ``Array.size #[fnsE]
  let p32E ← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit 32]
  let hPkgSz ← mkDecideProof (← mkLt fnsSzE p32E)
  let allU32E ← mkAppM ``List.all #[← mkAppM ``Array.toList #[fnsE], mkConst ``modWordFnWordsU32]
  let hPkgU32 := Tier1.PostKit.mkDefEqRefl (mkConst ``Bool) allU32E (mkConst ``Bool.true)
  let lastIdxE ← mkAppM ``HSub.hSub #[fnsSzE, mkNatLit 1]
  let rootLhsE ← mkAppM ``GetElem?.getElem? #[fnsE, lastIdxE]
  let rootRhsE ← mkAppM ``Option.some #[← mkAppM ``flattenModQSeq #[cfg.calleesExpr, modE]]
  let hRoot := Tier1.PostKit.mkDefEqRefl (← inferType rootRhsE) rootLhsE rootRhsE
  let nPiE := mkNatLit bundle.elabWire.nPi
  let useProj := cfg.projOutConst?.isSome && cfg.hProjBitConst?.isSome
  let connOutW := cfg.connOutW?.getD cfg.outW
  let connOutSizeE :=
    if useProj then cfg.connOutSizeExpr?.getD (mkNatLit connOutW) else outSizeE
  let boundChkApp :=
    if useProj then
      mkAppN (mkConst ``checkTinyBoundaryConn)
        #[inSizeE, stateSizeE, outSizeE, connOutSizeE, nPiE,
          origSb, witSb, elabSb, emapSb, rmapC, invBitC]
    else
      mkAppN (mkConst ``checkTinyBoundary)
        #[inSizeE, stateSizeE, outSizeE, nPiE, origSb, witSb, elabSb, emapSb, rmapC, invBitC]
  let hBoundChk := Tier1.PostKit.mkDefEqRefl (mkConst ``Bool) boundChkApp (mkConst ``Bool.true)
  let elabWireNm := ns ++ `elabWire
  let emapNm := ns ++ `emap
  let flopSzNm := ns ++ `elabWire_nFlop
  let siStepNm := ns ++ `siliconStep
  let stepThmNm := ns ++ `postpnr_step_equiv
  let elabWireVal := mkAppN (mkConst ``elabWireOfPost) #[elabSb, elabParts.outsE, hElabPost]
  addDecl <| .defnDecl
    { name := elabWireNm, levelParams := [], type := mkConst ``ElabAigWire, value := elabWireVal
    , hints := .abbrev, safety := .safe }
  let emapVal := mkAppN (mkConst ``emapOfPost)
    #[elabSb, origSb, emapSb, emapParts.outsE, hEmapPost]
  addDecl <| .defnDecl
    { name := emapNm, levelParams := [], type := mkConst ``ElabToMiterMap, value := emapVal
    , hints := .abbrev, safety := .safe }
  let hElabFlopRaw :=
    if useProj then
      mkAppN (mkConst ``checkTinyBoundaryConn_elabNFlop)
        #[inSizeE, stateSizeE, outSizeE, connOutSizeE, nPiE,
          origSb, witSb, elabSb, emapSb, rmapC, invBitC, hBoundChk]
    else
      mkAppN (mkConst ``checkTinyBoundary_elabNFlop)
        #[inSizeE, stateSizeE, outSizeE, nPiE,
          origSb, witSb, elabSb, emapSb, rmapC, invBitC, hBoundChk]
  let flopSzVal := mkAppN (mkConst ``elabWireOfPost_nFlop)
    #[elabSb, elabParts.outsE, stateSizeE, hElabPost, hElabFlopRaw]
  let flopSzTy ← mkEq (mkApp (mkConst ``ElabAigWire.nFlop) (mkConst elabWireNm)) stateSizeE
  addDecl <| .thmDecl
    { name := flopSzNm, levelParams := [], type := flopSzTy, value := flopSzVal }
  let wC := mkConst elabWireNm
  let emapC := mkConst emapNm
  let encPiE := mkAppN (mkConst ``encodePhysPiOfEmap)
    #[inTyE, mkApp (mkConst ``ElabToMiterMap.piMap) emapC,
      mkApp (mkConst ``ElabAigWire.nPi) wC]
  let siStepVal := mkAppN (mkConst ``siliconStepOfElabWire)
    #[inTyE, stateTyE, connOutSizeE, wC, mkApp (mkConst ``ElabToMiterMap.poMap) emapC,
      mkConst flopSzNm, encPiE]
  let bvStTy := mkApp (mkConst ``BitVec) stateSizeE
  let bvOutTy := mkApp (mkConst ``BitVec) connOutSizeE
  let siStepTy ← mkArrow bvStTy
    (← mkArrow (mkApp (mkConst ``QType.interp) inTyE) (← mkAppM ``Prod #[bvStTy, bvOutTy]))
  addDecl <| .defnDecl
    { name := siStepNm, levelParams := [], type := siStepTy, value := siStepVal
    , hints := .abbrev, safety := .safe }
  let pinPredE ← withLocalDeclD `_inp (mkApp (mkConst ``QType.interp) inTyE) fun inpF =>
    mkLambdaFVars #[inpF] (mkConst ``True)
  let projOutE :=
    match cfg.projOutConst? with
    | some c => mkConst c
    | none => mkApp (mkConst ``QType.pack) outTyE
  let leftConj := mkAppN (mkConst ``QSeqSiliconStepEquiv)
    #[inTyE, stateTyE, outTyE, connOutSizeE, modE, pinPredE, projOutE,
      mkConst siStepNm, rmapC, invBitC]
  let rightConj ← withLocalDeclD `v (mkConst ``VerilogSpanWire) fun vF => do
    let vParse ← mkEq
      (mkApp (mkConst ``parseVerilogSpanWire)
        (mkApp (mkConst ``SizedBytes.toList) (mkConst vspBytesNm)))
      (mkApp2 (mkConst ``Option.some [.zero]) (mkConst ``VerilogSpanWire) vF)
    let wNPi := mkApp (mkConst ``ElabAigWire.nPi) wC
    let wNFlop := mkApp (mkConst ``ElabAigWire.nFlop) wC
    let vSat ← withLocalDeclD `inp (mkApp (mkConst ``Bits) wNPi) fun inpF =>
      withLocalDeclD `st (mkApp (mkConst ``Bits) wNFlop) fun stF => do
        let rho := mkApp4 (mkConst ``encodeEnvRaw) wNPi wNFlop inpF stF
        let evalFn ← withLocalDeclD `id (mkConst ``Nat) fun idF => do
          let netLit ← mkAppM ``Array.getD
            #[mkApp (mkConst ``ElabAigWire.netToLit) wC, idF,
              mkApp (mkConst ``UInt32.ofNat) (mkNatLit 0)]
          let ev := mkApp3 (mkConst ``Aig.evalLit)
            (mkApp (mkConst ``ElabAigWire.toAig) wC) rho netLit
          mkLambdaFVars #[idF] ev
        let sat := mkApp4 (mkConst ``ByteSpanNetlistSat)
          (mkApp (mkConst ``SizedBytes.toList) (mkConst nlBytesNm)) wC vF evalFn
        mkForallFVars #[inpF, stF] sat
    let body ← mkLambdaFVars #[vF] (mkApp2 (mkConst ``And) vParse vSat)
    mkAppM ``Exists #[body]
  let stepThmTy := mkApp2 (mkConst ``And) leftConj rightConj
  let stepPrf :=
    match cfg.projOutConst?, cfg.hProjBitConst? with
    | some projC, some hProjC =>
      mkAppN (mkConst ``zeroGap_stepEquiv_of_sbPosts_proj)
        #[inTyE, stateTyE, outTyE, connOutSizeE, modE, mkConst projC, mkConst hProjC,
          pkgE, cfg.calleesExpr,
          nlSb, pkgSb, origSb, witSb, elabSb, emapSb, vspSb,
          mwwParts.outsE, elabParts.outsE, emapParts.outsE, vspParts.outsE,
          nPiE, rmapC, invBitC,
          hPkgEq, hPkgSz, hPkgU32, hRoot, mkConst cfg.hWfConst, mkConst cfg.hCalleesConst,
          hMwwPost, hElabPost, hEmapPost, hVspPost, hMiter, hBoundChk]
    | _, _ =>
      mkAppN (mkConst ``zeroGap_stepEquiv_of_sbPosts)
        #[inTyE, stateTyE, outTyE, modE, pkgE, cfg.calleesExpr,
          nlSb, pkgSb, origSb, witSb, elabSb, emapSb, vspSb,
          mwwParts.outsE, elabParts.outsE, emapParts.outsE, vspParts.outsE,
          nPiE, rmapC, invBitC,
          hPkgEq, hPkgSz, hPkgU32, hRoot, mkConst cfg.hWfConst, mkConst cfg.hCalleesConst,
          hMwwPost, hElabPost, hEmapPost, hVspPost, hMiter, hBoundChk]
  addDecl <| .thmDecl
    { name := stepThmNm, levelParams := [], type := stepThmTy, value := stepPrf }
  let mutProbNm := ns ++ `mutantProb
  let mutParseNm := ns ++ `mutantProb_parse
  let mutThmNm := ns ++ `mutant_nonequiv
  let mutProbVal := mkAppN (mkConst ``mutantProbOfCex) #[mutSb, piMaskE, hMutChk]
  addDecl <| .defnDecl
    { name := mutProbNm, levelParams := [], type := mkConst ``CecProb, value := mutProbVal
    , hints := .abbrev, safety := .safe }
  let mutParseTy ← mkEq
    (mkApp (mkConst ``parseCecProb) (mkApp (mkConst ``SizedBytes.toList) (mkConst mutBytesNm)))
    (mkApp2 (mkConst ``Option.some [.zero]) (mkConst ``CecProb) (mkConst mutProbNm))
  let mutParsePrf := mkAppN (mkConst ``mutantProbOfCex_parse) #[mutSb, piMaskE, hMutChk]
  addDecl <| .thmDecl
    { name := mutParseNm, levelParams := [], type := mutParseTy, value := mutParsePrf }
  let mutThmTy := mkApp (mkConst ``MiterNonEquiv)
    (mkApp (mkConst ``CecProb.toMiter) (mkConst mutProbNm))
  let mutThmPrf := mkAppN (mkConst ``mutantProbOfCex_nonEquiv) #[mutSb, piMaskE, hMutChk]
  addDecl <| .thmDecl
    { name := mutThmNm, levelParams := [], type := mutThmTy, value := mutThmPrf }
  let (bbCzIdxNm?, bbCzThmNm?, bbCoThmNm?, bbClkThmNm?) ←
    emitBbStaticPinCerts ns elabSb origSb emapSb elabParts.outsE emapParts.outsE
      hElabPost hEmapPost bundle
  let dt := (← IO.monoMsNow) - t0
  IO.println <| s!"ZeroGapCert OK [{cfg.topModName}]: {cfg.stateW} FFs, {connOutW} POs, " ++
    s!"shards={nShards}, bbConst0={bundle.constZeroPoSpecs.size}, " ++
    s!"bbConst1={bundle.constOnePoSpecs.size}, bbClk={bundle.rootClkPoSpecs.size}, " ++
    s!"sha256={shaHex.take 16}..., elapsed={dt}ms"
  if let some rpt := bundle.structReport? then
    IO.println <| s!"  StructuralAudit OK: dffs={rpt.dffCount}, rst_b_ok={rpt.dffResetOkCount}, " ++
      s!"icgs_1lvl={rpt.icgCount}, gated_icg={rpt.gatedIcgFfs}, " ++
      s!"aon_direct={rpt.aonDirectClkFfs}, aon_sub_icg={rpt.aonSubIcgFfs}, " ++
      s!"bb={rpt.blackboxCount} (in_miter={rpt.bbInMiterBits}, " ++
      s!"in_clk={rpt.bbInRootClkBits}, in_const0={rpt.bbInConstZeroBits}, " ++
      s!"in_const1={rpt.bbInConstOneBits}, out_miter={rpt.bbOutMiterBits})"
  return
    { nlBytesName := nlBytesNm, nlSha256HexName := shaHexNm, nlSha256ThmName := shaThmNm
    , rmapName := ns ++ `rmap, invBitName := ns ++ `invBit
    , bijectiveRMapName := ns ++ `bijective_rmap
    , elabWireName := elabWireNm, emapName := emapNm, siliconStepName := siStepNm
    , stepEquivThmName := stepThmNm, mutantProbName := mutProbNm
    , mutantNonEquivName := mutThmNm, sha256Hex := shaHex, nShards := nShards
    , bbConstZeroPoIdxsName? := bbCzIdxNm?, bbConstZeroThmName? := bbCzThmNm?
    , bbConstOneThmName? := bbCoThmNm?, bbRootClkThmName? := bbClkThmNm?
    , structReport? := bundle.structReport? }

/-- Audit a list of theorem names in the current environment via the hardened
`Bao1xNetlist.JitCecCore.auditStd3PlusNativeObs` real-TCB verifier (kernel re-check + replay,
purity closure, genuine pinned `_native_obs` / `_interp_obs` axioms, and count bounds). -/
public def auditStd3PlusNativeObs (thms : List Name) (minObs : Nat := 0)
    (maxObs : Option Nat := none) (allowedImgs : Option (List Name) := none) : MetaM Unit :=
  JitCecCore.auditStd3PlusNativeObs thms minObs maxObs allowedImgs

/-- Count genuine pinned `_native_obs` axioms in `thm`'s axiom closure via
`Bao1xNetlist.JitCecCore.classifyAttestObsName?` (after `auditStd3PlusNativeObs` passes). -/
public def countPinnedNativeObs (thm : Name) : MetaM Nat := do
  let axs ← collectAxioms thm
  return (axs.filter fun n => JitCecCore.classifyAttestObsName? n == some .native).size

end

end ZeroGapCert
