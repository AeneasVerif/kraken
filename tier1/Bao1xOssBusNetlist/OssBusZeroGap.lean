/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Bao1xOssBusNetlist.OssBusChanCommon
public import Bao1xOssBusNetlist.OssBusWordPkgsChan
public import Bao1xOssBusNetlist.OssBusRefinesBridge
public import LeanQbe.T.Examples.Cec.Netlist.ZeroGapSlice
public import LeanQbe.T.Examples.Cec.Netlist.SiliconMiterBridge
public meta import Lean
public meta import LeanQbeAttest
public meta import Tier1.PostKit
public meta import Bao1xOssBusNetlist.OssBusChanCommon
public meta import Bao1xOssBusNetlist.OssBusWordPkgsChan
public meta import Bao1xOssBusNetlist.OssBusRefinesBridge
public meta import LeanQbe.T.Examples.Cec.Netlist.ZeroGapSlice
public meta import LeanQbe.T.Examples.Cec.Netlist.SiliconMiterBridge
public meta import LeanQbe.T.Examples.Cec.ElabAigNative.Emit
public meta import LeanQbe.T.Examples.Cec.VerilogSpanNative.SiliconEmit
public meta import LeanQbe.T.Examples.Quartz.Backend.WordAigNative.ModEmit
public meta import LeanQbe.T.Examples.Quartz.Bao1x.Netlist.QuartzWordCerts.Codec

/-!
# Zero-Gap Verified x86-64 JIT Netlist Linkage Core (`OssBusZeroGap`)

Host-image-free pure `<= std3` composition theorems + reusable `MetaM` drivers uniting all 5
verified x86-64 JIT checkers (`NativeHmacHkdf.sha256HashProc`, `NativeWordAig`,
`NativeElabAig.{elabAigCheckProc, elabToMiterCheckProc}`, `NativeVerilogSpan.verilogSpanCheckProc`,
and `Tier1.Host.CecX64.cecProc`) to emit **100% closed, ZERO-open-hypothesis**
`OssBusNetlistStepEquiv` and `ByteSpanNetlistSat` theorems for EVERY open-source Baochip-1x bus
netlist (`56` FF to `4,892` FF, both bijective and Yosys-projected) plus structurally linked
negative-control mutants!
-/

set_option autoImplicit false

namespace Bao1xOssBusNetlist.OssBusZeroGap

open Lean Lean.Meta
open LeanQbe.T.Native
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Crypto.HmacHkdf
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.ElabAigNative
open LeanQbe.T.Examples.Cec.VerilogSpanNative
open LeanQbe.T.Examples.Cec.ShardCoverNative
open LeanQbe.T.Examples.Cec.Netlist
open LeanQbe.T.Examples.Cec.Netlist.RMapBuilder
open LeanQbe.T.Examples.Cec.Netlist.RMapBijectivity
open LeanQbe.T.Examples.Cec.Netlist.NativeWitnessEmit
open LeanQbe.T.Examples.Cec.Netlist.SiliconMiterBridge
open LeanQbe.T.Examples.Cec.Netlist.ZeroGapSlice
open LeanQbe.T.Examples.Native.CecProc
open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Backend
open LeanQbe.T.Examples.Quartz.Backend.TraceEquiv
open LeanQbe.T.Examples.Quartz.Backend.WordAigNative
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Netlist.BioAlign
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus
open QuartzWordCerts
open Bao1xOssBusNetlist.OssBusChanCommon
open Bao1xOssBusNetlist.OssBusWordPkgs
open Bao1xOssBusNetlist.OssBusRefinesBridge

/-! ## 1. Pure `<= std3` Zero-Gap Composition Theorems (Bijective, Projected, & Linked Mutant) -/

@[expose] public section

/-- Width-polymorphic concrete sequential step function of a verified `ElabAigWire` `w`, taking
packed `BitVec In.size` inputs to match `OssBus.OssBusNetlistStepEquiv` definitionally. -/
def siliconStepOfElabWireW {In Out : QType} {nFF : Nat}
    (w : ElabAigWire) (poMap : Array Nat) (hFlopSz : w.nFlop = nFF)
    (encodePhysPi : In.interp → Bits w.nPi)
    (a : BitVec nFF) (pi : BitVec In.size) : BitVec nFF × BitVec Out.size :=
  let stBits : Bits w.nFlop := fun u => a.getLsbD u.val
  let (aSt', aOut') := elabWireSiliconStep w poMap Out.size (encodePhysPi (In.unpack pi)) stBits
  (bvOfFn fun u => aSt' ⟨u.val, hFlopSz.symm ▸ u.isLt⟩, bvOfFn fun j => aOut' j)

/-- Identity canonical PI literal map `k ↦ 2 * (k + 1)` (`0` PI ties). -/
def idPiLit (k : Nat) : UInt32 := UInt32.ofNat (2 * (k + 1))

/-- Depth-bounded structurally recursive binary-split checker (`fuel = 16` covers up to `65,536`
entries with zero `_unsafe_rec`) that every entry `u < n` in `p : PackedPerm16k` is `< lim`. -/
def checkPackedLtAux (p : PackedPerm16k) (lim : Nat) : Nat → Nat → Nat → Bool
  | _, _, 0 => true
  | _, lo, 1 => Nat.blt (p.get lo) lim
  | 0, _, _ + 2 => false
  | fuel + 1, lo, len + 2 =>
    let half := (len + 2) / 2
    checkPackedLtAux p lim fuel lo half &&
      checkPackedLtAux p lim fuel (lo + half) (len + 2 - half)

/-- Top-level `O(n)` / depth `O(log n)` bounds check `∀ u < n, p.get u < lim`. -/
def checkPackedLt (n lim : Nat) (p : PackedPerm16k) : Bool :=
  checkPackedLtAux p lim 16 0 n

/-- Canonical `MWW1` root-state valuation environment for projected (`nFF ≤ State.size`) netlists.
-/
def projOrigEnv {In State : QType} {nFF : Nat}
    (inp : In.interp) (q : State.interp) (projIdx : Fin nFF → Fin State.size)
    (p : Nat) : Bool :=
  if p = 0 then false
  else if hIn : p ≤ In.size then (In.pack inp).getLsbD (p - 1)
  else if hF : p ≤ In.size + nFF then
    (State.pack q).getLsbD (projIdx ⟨p - In.size - 1, by omega⟩).val
  else if p ≤ In.size + nFF + State.size then
    (State.pack q).getLsbD (p - In.size - nFF - 1)
  else false

end

public section

private theorem checkPackedLtAux_sound (p : PackedPerm16k) (lim : Nat) :
    ∀ (fuel lo len : Nat), checkPackedLtAux p lim fuel lo len = true →
      ∀ u, lo ≤ u → u < lo + len → p.get u < lim
  | _, _, 0, _, _, hlo, hhi => by omega
  | _, lo, 1, h, u, hlo, hhi => by
    have hu : u = lo := by omega
    subst hu
    simpa [checkPackedLtAux, Nat.blt_eq] using h
  | 0, _, _ + 2, h, _, _, _ => by cases h
  | fuel + 1, lo, len + 2, h, u, hlo, hhi => by
    unfold checkPackedLtAux at h
    simp only [Bool.and_eq_true] at h
    let half := (len + 2) / 2
    by_cases hlt : u < lo + half
    · exact checkPackedLtAux_sound p lim fuel lo half h.1 u hlo hlt
    · exact checkPackedLtAux_sound p lim fuel (lo + half) (len + 2 - half) h.2 u
        (by omega) (by omega)

theorem checkPackedLt_sound {n lim : Nat} {p : PackedPerm16k}
    (h : checkPackedLt n lim p = true) (u : Fin n) : p.get u.val < lim :=
  checkPackedLtAux_sound p lim 16 0 n h u.val (Nat.zero_le _) (by simp)

/-- Extract `Fin nFF → Fin lim` from a checked `PackedPerm16k`. -/
@[expose] def packedProjFn {nFF lim : Nat} {p : PackedPerm16k}
    (h : checkPackedLt nFF lim p = true) (u : Fin nFF) : Fin lim :=
  ⟨p.get u.val, checkPackedLt_sound h u⟩

private theorem idPiLit_ok (In : QType) (h32 : 2 * (In.size + 1) < 2 ^ 32) :
    ∀ k < In.size, (idPiLit k >>> 1).toNat ≤ In.size ∧
      ∀ inp : In.interp, True → evalPiLit (In.pack inp) (idPiLit k) = (In.pack inp).getLsbD k := by
  intro k hk
  have hlt : 2 * (k + 1) < 2 ^ 32 := by omega
  have hOf : (UInt32.ofNat (2 * (k + 1))).toNat = 2 * (k + 1) := by
    rw [UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt hlt
  have hsh : (idPiLit k >>> 1).toNat = k + 1 := by
    simp only [idPiLit, UInt32.toNat_shiftRight, hOf,
      show (1 : UInt32).toNat % 32 = 1 from rfl, Nat.shiftRight_eq_div_pow, Nat.pow_one]
    omega
  have hlo : (idPiLit k &&& 1) = 0 := by
    apply UInt32.toNat_inj.mp
    simp only [idPiLit, UInt32.toNat_and, hOf,
      show (1 : UInt32).toNat = 1 from rfl, show (0 : UInt32).toNat = 0 from rfl,
      Nat.and_one_is_mod]
    omega
  refine ⟨by omega, fun inp _ => ?_⟩
  simp only [evalPiLit, hsh, hlo, bne_self_eq_false, show k + 1 ≠ 0 by omega, ↓reduceIte,
    Nat.add_sub_cancel, Bool.xor_false]

/-- **Zero-Gap Bijective Live Composition (`oss_zero_gap_bijective_live`, `<= std3`):**
Composes all 5 verified native checkers (`sha256HashProc`, `modWordToMiterCheckProc`,
`elabAigCheckProc`, `elabToMiterCheckProc`, `verilogSpanCheckProc`, `cecProc` `rc = 20`) with
kernel `PackedPerm16k` bijectivity into **100% CLOSED, ZERO-OPEN-HYPOTHESIS**
`OssBusNetlistStepEquiv` + `BijectiveRMap` + SHA-256 + `ByteSpanNetlistSat`! -/
theorem oss_zero_gap_bijective_live {In State Out : QType}
    (m : QSeqModule In State Out) (hModWf : m.Wf) {pkg : ModWordPkg} (cert : OssModWordCert pkg m)
    {fwd inv : PackedPerm16k}
    (hPermChk : PackedPerm16k.checkPermBijective State.size fwd inv = true)
    (h32 : 2 * (In.size + 1 + State.size) < 2 ^ 32)
    (expectedSha : List UInt8)
    (nlSb elabSb pkgSb origSb hintsSb emapSb vspSb wordWitSb : SizedBytes)
    (oW oE oM oV oC : NativeOutputs)
    (hPkgEq : pkgSb = ZeroGapSlice.encodeModWordPkgSized pkg)
    (hModWordPost : NativeProc.post modWordToMiterCheckProc
      (sizedInputs #[pkgSb, origSb, wordWitSb]) (NativeObs.mk 1#64 oW))
    (hElabPost : NativeProc.post elabAigCheckProc (sizedInputs #[elabSb]) (NativeObs.mk 1#64 oE))
    (hEmapPost : NativeProc.post elabToMiterCheckProc
      (sizedInputs #[elabSb, origSb, emapSb]) (NativeObs.mk 1#64 oM))
    (hVspPost : NativeProc.post verilogSpanCheckProc
      (sizedInputs #[nlSb, elabSb, vspSb]) (NativeObs.mk 1#64 oV))
    (hCecPost : cecPost (sizedInputs #[origSb, hintsSb]) ⟨cecAccept64, oC⟩)
    (hNetSha : sha256Digest nlSb.toList = expectedSha)
    (hWordHdr : (rdU32At wordWitSb.toList 24).toNat = Out.size ∧
      (rdU32At wordWitSb.toList 28).toNat = State.size ∧
      (rdU32At wordWitSb.toList 32).toNat = State.size ∧
      (rdU32At wordWitSb.toList 36).toNat = Out.size)
    (hEmapDims : rdWord emapSb.toList 3 = State.size ∧ rdWord emapSb.toList 4 = Out.size)
    (hOrigA : In.size + State.size ≤ (rdU32At origSb.toList 8).toNat)
    (hMwwInPi : ∀ k < In.size, mwwRootInLit wordWitSb.toList k = idPiLit k)
    (hMwwInSt : ∀ g < State.size,
      mwwRootInLit wordWitSb.toList (In.size + g) = UInt32.ofNat (2 * (In.size + 1 + g)))
    (hEmapPiBnd : ∀ i < rdWord emapSb.toList 2,
      let ml := LeanQbe.T.Examples.Cec.ElabAigNative.rd32At emapSb.toList (4 * (offEmapPi + i))
      ml ≠ 0xFFFFFFFF → (ml >>> 1).toNat ≤ In.size)
    (hEmapFlop : ∀ u : Fin State.size,
      LeanQbe.T.Examples.Cec.ElabAigNative.rd32At emapSb.toList
        (4 * (offEmapFlop (rdWord emapSb.toList 2) + u.val)) =
        UInt32.ofNat (2 * (In.size + 1 + (PackedPerm16k.permFn hPermChk u).val)) ^^^
          (if (0 : Nat).testBit u.val then 1 else 0))
    (hRmapAgree : ∀ u : Fin State.size,
      let rw := mwwRmapWordAt wordWitSb.toList u.val
      (rw >>> 1).toNat = (PackedPerm16k.permFn hPermChk u).val ∧
      ((rw &&& 1) != 0) = (0 : Nat).testBit u.val)
    (hPoIdxEq : ∀ j : Fin Out.size, mwwPoIdxAt wordWitSb.toList j.val = j.val) :
    ∃ (w : ElabAigWire) (emap : ElabToMiterMap) (hFlopSz : w.nFlop = State.size),
      parseElabAigWire elabSb.toList = some w ∧
      parseElabToMiterMap emapSb.toList = some emap ∧
      Nonempty (BijectiveRMap State.size (PackedPerm16k.permFn hPermChk)) ∧
      OssBusNetlistStepEquiv m (fun _ => True) (fun _ => True) State.pack Out.pack
        (siliconStepOfElabWireW w emap.poMap hFlopSz (encodePhysPiOfEmap emap.piMap w.nPi))
        (PackedPerm16k.permFn hPermChk) (fun i => (0 : Nat).testBit i.val) ∧
      sha256Digest nlSb.toList = expectedSha ∧
      (∃ v : VerilogSpanWire,
        parseVerilogSpanWire vspSb.toList = some v ∧
        ∀ (inp : Bits w.nPi) (st : Bits w.nFlop),
          let ρ := encodeEnvRaw w.nPi w.nFlop inp st
          ByteSpanNetlistSat nlSb.toList w v (fun id => w.toAig.evalLit ρ (w.netToLit.getD id 0)))
    := by
  subst hPkgEq
  have hModRaw := modWordRawOk_of_runExecPost hModWordPost
  obtain ⟨origProb, hOrigParse, hOrigLay⟩ := exists_parseCecProb_of_modWordRawOk hModRaw
  obtain ⟨p', hP'Parse, hMiter'⟩ := miterEquiv_exists_of_cecPost hCecPost
  have hEqP : origProb = p' := Option.some.inj (hOrigParse.symm.trans hP'Parse)
  have hMiter : MiterEquiv origProb.toMiter := hEqP ▸ hMiter'
  have hElabRaw : elabAigPost #[elabSb.toList] (NativeObs.mk 1#64 oE) := by
    simpa [elabAigCheckProc, sizedInputs] using hElabPost
  obtain ⟨_, w, hElabParse, _⟩ := hElabRaw rfl (by simp)
  have hEmapP := elabToMiterPost_of_runExecPost hEmapPost
  have hEmapChk : checkElabToMiterWire elabSb.toList origSb.toList emapSb.toList = true :=
    hEmapP rfl (by simp)
  obtain ⟨emap, hMapParse, hMapPi, hMapFlop, hMapPo, hMapPiGet, hMapFlopGet⟩ :=
    exists_parseElabToMiterMap_of_check hEmapChk
  obtain ⟨hWPiEq, hWFlopEq⟩ := elabToMiter_dims_eq hElabParse hMapParse hEmapChk
  have hFlopSz : w.nFlop = State.size := hWFlopEq.trans (hMapFlop.trans hEmapDims.1)
  have hConnPoEq : emap.nConnPo = Out.size := hMapPo.trans hEmapDims.2
  have hLeft : ModWordLeftBundle m origSb.toList origProb Out.size wordWitSb.toList :=
    { pkgBs := (ZeroGapSlice.encodeModWordPkgSized pkg).toList
    , pkg := pkg, callees := cert.callees
    , hPost := ⟨NativeObs.mk 1#64 oW,
        by simpa [modWordToMiterCheckProc, sizedInputs] using hModWordPost, rfl⟩
    , hPkg := cert.hPkgParse, hRoot := cert.hRoot, hWf := hModWf, hCallees := cert.hCallees
    , hConnPo := hWordHdr.1, hFlopW := hWordHdr.2.1
    , hStateW := hWordHdr.2.2.1, hOutW := hWordHdr.2.2.2 }
  have hRight : ElabRightBundle nlSb.toList elabSb.toList origSb.toList emapSb.toList vspSb.toList
      w emap :=
    { hElabPost := ⟨NativeObs.mk 1#64 oE, hElabRaw, rfl⟩, hElabParse := hElabParse
    , hEmapPost := ⟨NativeObs.mk 1#64 oM, hEmapP, rfl⟩, hMapParse := hMapParse
    , hVspPost := ⟨NativeObs.mk 1#64 oV, verilogSpanPost_of_runExecPost hVspPost, rfl⟩ }
  have hOrigA' : In.size + State.size ≤ origProb.orig.A := by
    rw [← hOrigLay.nPi_eq]; exact hOrigA
  have hBound : BoundaryAlign (fun _ : In.interp => True) Out.pack origProb wordWitSb.toList
      w emap (encodePhysPiOfEmap emap.piMap w.nPi)
      (PackedPerm16k.permFn hPermChk) (fun i => (0 : Nat).testBit i.val) :=
    boundaryAlign_of_origEnvOfPack hFlopSz hOrigA' h32
      (fun k hk => by rw [hMwwInPi k hk]; exact idPiLit_ok In (by omega) k hk)
      hMwwInSt
      (fun i hi => by
        have hiM : i < emap.nPi := hWPiEq ▸ hi
        rw [hMapPiGet i hiM]; exact hEmapPiBnd i (hMapPi ▸ hiM))
      (fun u => by
        have huM : u.val < emap.nFlop := hMapFlop.symm ▸ hEmapDims.1.symm ▸ u.isLt
        rw [hMapFlopGet u.val huM, hMapPi]; exact hEmapFlop u)
      hRmapAgree
      (fun out j => by rw [hPoIdxEq j])
  have ⟨hStep, hVsp⟩ := qSeqSiliconStepEquiv_of_miter_and_posts m (fun _ => True) Out.pack
    (encodePhysPiOfEmap emap.piMap w.nPi)
    (PackedPerm16k.permFn hPermChk) (fun i => (0 : Nat).testBit i.val)
    hOrigParse hFlopSz hConnPoEq hLeft hRight hMiter hBound
  have hBusEq : OssBusNetlistStepEquiv m (fun _ => True) (fun _ => True) State.pack Out.pack
      (siliconStepOfElabWireW w emap.poMap hFlopSz (encodePhysPiOfEmap emap.piMap w.nPi))
      (PackedPerm16k.permFn hPermChk) (fun i => (0 : Nat).testBit i.val) := by
    intro qSt aSt inp _ _ hRel
    have hs := hStep qSt aSt inp trivial hRel
    have hEqStep : siliconStepOfElabWireW (In := In) (Out := Out) w emap.poMap hFlopSz
        (encodePhysPiOfEmap emap.piMap w.nPi) aSt (In.pack inp) =
        siliconStepOfElabWire (In := In) (State := State) (nConnPo := Out.size) w emap.poMap hFlopSz
          (encodePhysPiOfEmap emap.piMap w.nPi) aSt inp := by
      simp only [siliconStepOfElabWireW, siliconStepOfElabWire, QType.unpack_pack]
    rw [hEqStep]
    exact ⟨trivial, hs.1, hs.2⟩
  exact ⟨w, emap, hFlopSz, hElabParse, hMapParse,
    ⟨PackedPerm16k.bijectiveRMap_of_checkedPerm hPermChk⟩, hBusEq, hNetSha, hVsp⟩

/-! ## 2. Zero-Gap Projected Live Composition (`axil_cdc`, `oss_bio_chan`, `<= std3`) -/

theorem mwwHdr_proj_of_split {nConnPo nFF stateSz outSz : Nat}
    {hdr40Sb restSb wordWitSb : SizedBytes}
    (hV1 : hdr40Sb.Valid) (hV2 : restSb.Valid) (hSp : sbConcat hdr40Sb restSb = wordWitSb)
    (hLen : 40 ≤ hdr40Sb.len)
    (h24 : (rdU32At hdr40Sb.toList 24).toNat = nConnPo)
    (h28 : (rdU32At hdr40Sb.toList 28).toNat = nFF)
    (h32 : (rdU32At hdr40Sb.toList 32).toNat = stateSz)
    (h36 : (rdU32At hdr40Sb.toList 36).toNat = outSz) :
    (rdU32At wordWitSb.toList 24).toNat = nConnPo ∧
    (rdU32At wordWitSb.toList 28).toNat = nFF ∧
    (rdU32At wordWitSb.toList 32).toNat = stateSz ∧
    (rdU32At wordWitSb.toList 36).toNat = outSz := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [rdU32At_sbConcat_left hV1 hV2 hSp (by omega)]; exact h24
  · rw [rdU32At_sbConcat_left hV1 hV2 hSp (by omega)]; exact h28
  · rw [rdU32At_sbConcat_left hV1 hV2 hSp (by omega)]; exact h32
  · rw [rdU32At_sbConcat_left hV1 hV2 hSp (by omega)]; exact h36

theorem mwwRmap_proj_of_slice {nFF stateSz : Nat} {wordWitSb preRmSb rmSb : SizedBytes}
    {projFwd : PackedPerm16k} (hProjBd : checkPackedLt nFF stateSz projFwd = true)
    (hPre : preRmSb.Valid) (hRm : rmSb.Valid)
    (hSplit : sbConcat preRmSb rmSb = wordWitSb)
    (hOffEq :
      mwwRmapOff (rdU32At wordWitSb.toList 4).toNat (rdU32At wordWitSb.toList 8).toNat
        (rdU32At wordWitSb.toList 12).toNat (rdU32At wordWitSb.toList 16).toNat
        (rdU32At wordWitSb.toList 20).toNat (rdU32At wordWitSb.toList 24).toNat = preRmSb.len)
    (hRmLen : 4 * nFF ≤ rmSb.len)
    (hChk : checkSbWords rmSb
      (fun u w => (w >>> 1).toNat == projFwd.get u && ((w &&& 1) != 0) == false) 0 nFF = true) :
    ∀ u : Fin nFF,
      let rw := mwwRmapWordAt wordWitSb.toList u.val
      (rw >>> 1).toNat = (packedProjFn hProjBd u).val ∧ ((rw &&& 1) != 0) = false := by
  intro u
  dsimp only [mwwRmapWordAt, packedProjFn]
  rw [hOffEq, rdU32At_sbConcat_right hPre hRm hSplit (by omega),
    sbWord32_eq_rdU32At rmSb (by omega)]
  have hc := checkSbWords_sound rmSb _ _ 0 hChk u.val (Nat.zero_le _) (by have := u.isLt; omega)
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  exact hc

theorem emapFlop_id_of_slice {inSz nFF : Nat}
    {emapSb preFlSb flSb restSb : SizedBytes} {nPi : Nat}
    (hPre : preFlSb.Valid) (hFl : flSb.Valid) (hRest : restSb.Valid)
    (hSplit : sbConcat preFlSb (sbConcat flSb restSb) = emapSb)
    (hnPi : rdWord emapSb.toList 2 = nPi)
    (hPreLen : preFlSb.len = 4 * offEmapFlop nPi)
    (hFlLen : 4 * nFF ≤ flSb.len)
    (hChk : checkSbWords flSb
      (fun u w => w == UInt32.ofNat (2 * (inSz + 1 + u))) 0 nFF = true) :
    ∀ u : Fin nFF,
      LeanQbe.T.Examples.Cec.ElabAigNative.rd32At emapSb.toList
        (4 * (offEmapFlop (rdWord emapSb.toList 2) + u.val)) =
        UInt32.ofNat (2 * (inSz + 1 + u.val)) := by
  intro u
  rw [hnPi]
  have hEmLen : 4 * (offEmapFlop nPi + u.val) + 4 ≤ emapSb.toList.length := by
    rw [← hSplit, toList_sbConcat hPre (sbConcat_valid hFl hRest),
      toList_sbConcat hFl hRest, List.length_append, List.length_append,
      SizedBytes.toList_length, SizedBytes.toList_length, hPreLen]
    have := u.isLt; omega
  have hPos : 4 * (offEmapFlop nPi + u.val) = preFlSb.len + 4 * u.val := by
    rw [hPreLen]; omega
  rw [rd32At_eq_rdU32At hEmLen, hPos, rdU32At_sbMiddle hPre hFl hRest hSplit (by omega)]
  exact beq_iff_eq.mp (checkSbWords_sound flSb _ _ 0 hChk u.val (Nat.zero_le _)
    (by have := u.isLt; omega))

theorem mwwRootInSt_proj_of_slice {In State : QType} {nFF : Nat}
    {stateInv : State.interp → Prop} {projFwd : PackedPerm16k}
    (hProjBd : checkPackedLt nFF State.size projFwd = true)
    (isConst0 : Nat → Bool) (mergedTgt : Nat → Option Nat)
    (hConst0 : ∀ q, stateInv q → ∀ g < State.size, isConst0 g = true →
      (State.pack q).getLsbD g = false)
    (hMerged : ∀ q, stateInv q → ∀ g < State.size, ∀ u, mergedTgt g = some u →
      ∃ hu : u < nFF, (State.pack q).getLsbD (packedProjFn hProjBd ⟨u, hu⟩).val =
        (State.pack q).getLsbD g)
    {wordWitSb preStSb stSb postStSb : SizedBytes}
    (hPre : preStSb.Valid) (hSt : stSb.Valid) (hPost : postStSb.Valid)
    (hSplit : sbConcat preStSb (sbConcat stSb postStSb) = wordWitSb)
    (hOffEq :
      let nFns := (rdU32At wordWitSb.toList 4).toNat
      let nFr := (rdU32At wordWitSb.toList 8).toNat
      let nSl := (rdU32At wordWitSb.toList 12).toNat
      let rootBase :=
        (rdU32At wordWitSb.toList (mwwFrameMetaOff nFns + 8 * (nFr - 1) + 4)).toNat
      mwwSlotLitsOff nFns nFr nSl +
        4 * (mwwSlotLitOff wordWitSb.toList nFns nFr rootBase + In.size) = preStSb.len)
    (hStLen : 4 * State.size ≤ stSb.len)
    (hChk : checkSbWords stSb
      (fun g w =>
        if isConst0 g then w == 0
        else match mergedTgt g with
          | some u => w == UInt32.ofNat (2 * (In.size + 1 + u))
          | none =>
            (w == UInt32.ofNat (2 * (In.size + 1 + nFF + g))) ||
            (let u := (w >>> 1).toNat - (In.size + 1)
             decide (u < nFF) && (w == UInt32.ofNat (2 * (In.size + 1 + u))) &&
             (projFwd.get u == g)))
      0 State.size = true) :
    ∀ (q : State.interp), stateInv q → ∀ g < State.size,
      let lit := mwwRootInLit wordWitSb.toList (In.size + g)
      (lit = 0 ∧ (State.pack q).getLsbD g = false) ∨
      (∃ u : Fin nFF, lit = UInt32.ofNat (2 * (In.size + 1 + u.val)) ∧
        (State.pack q).getLsbD (packedProjFn hProjBd u).val = (State.pack q).getLsbD g) ∨
      lit = UInt32.ofNat (2 * (In.size + 1 + nFF + g)) := by
  intro q hInv g hg
  dsimp only [mwwRootInLit, mwwSlotLit]
  have hPos :
      mwwSlotLitsOff (rdU32At wordWitSb.toList 4).toNat (rdU32At wordWitSb.toList 8).toNat
        (rdU32At wordWitSb.toList 12).toNat +
      4 * (mwwSlotLitOff wordWitSb.toList (rdU32At wordWitSb.toList 4).toNat
        (rdU32At wordWitSb.toList 8).toNat
        (rdU32At wordWitSb.toList
          (mwwFrameMetaOff (rdU32At wordWitSb.toList 4).toNat +
            8 * ((rdU32At wordWitSb.toList 8).toNat - 1) + 4)).toNat +
        (In.size + g)) = preStSb.len + 4 * g := by
    rw [← Nat.add_assoc, Nat.mul_add, ← Nat.add_assoc, hOffEq]
  rw [hPos, rdU32At_sbMiddle hPre hSt hPost hSplit (by omega)]
  have hc := checkSbWords_sound stSb _ _ 0 hChk g (Nat.zero_le _) (by omega)
  by_cases hC0 : isConst0 g = true
  · simp only [hC0, ↓reduceIte, beq_iff_eq] at hc
    exact Or.inl ⟨hc, hConst0 q hInv g hg hC0⟩
  · simp only [hC0, Bool.false_eq_true, ↓reduceIte] at hc
    cases hM : mergedTgt g with
    | some u =>
      simp only [hM, beq_iff_eq] at hc
      obtain ⟨hu, hEqBit⟩ := hMerged q hInv g hg u hM
      exact Or.inr (Or.inl ⟨⟨u, hu⟩, hc, hEqBit⟩)
    | none =>
      simp only [hM, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
      rcases hc with hFree | ⟨⟨hu, hLit⟩, hPg⟩
      · exact Or.inr (Or.inr hFree)
      · refine Or.inr (Or.inl ⟨⟨(sbWord32 stSb g >>> 1).toNat - (In.size + 1), hu⟩, hLit, ?_⟩)
        dsimp only [packedProjFn]; rw [hPg]

private theorem evalLit_projOrigEnv_pi {In State : QType} {nFF : Nat}
    {g : Aig} (hA : In.size + nFF + State.size ≤ g.A)
    (inp : In.interp) (q : State.interp) (projIdx : Fin nFF → Fin State.size)
    {ml : UInt32} (hLe : (ml >>> 1).toNat ≤ In.size) :
    g.evalLit (projOrigEnv inp q projIdx) ml = evalPiLit (In.pack inp) ml := by
  have hAt : (ml >>> 1).toNat ≤ g.A := by omega
  unfold Aig.evalLit evalPiLit
  by_cases h0 : (ml >>> 1).toNat = 0
  · simp [h0, Aig.evalNode_zero]
  · rw [Aig.evalNode_atom g _ (by omega) hAt]
    simp only [projOrigEnv, h0, ↓reduceIte, hLe, ↓reduceDIte]

private theorem evalLit_projOrigEnv_atom {In State : QType} {nFF : Nat}
    {g : Aig} (hA : In.size + nFF + State.size ≤ g.A)
    (h32 : 2 * (In.size + 1 + nFF + State.size) < 2 ^ 32)
    (inp : In.interp) (q : State.interp) (projIdx : Fin nFF → Fin State.size)
    {idx : Nat} (h1 : 1 ≤ idx) (h2 : idx ≤ In.size + nFF + State.size) :
    g.evalLit (projOrigEnv inp q projIdx) (UInt32.ofNat (2 * idx)) =
      projOrigEnv inp q projIdx idx := by
  have hlt : 2 * idx < 2 ^ 32 := by omega
  have hOf : (UInt32.ofNat (2 * idx)).toNat = 2 * idx := by
    rw [UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt hlt
  have hsh : (UInt32.ofNat (2 * idx) >>> 1).toNat = idx := by
    simp only [UInt32.toNat_shiftRight, hOf,
      show (1 : UInt32).toNat % 32 = 1 from rfl, Nat.shiftRight_eq_div_pow, Nat.pow_one]
    omega
  have hlo : (UInt32.ofNat (2 * idx) &&& 1) = 0 := by
    apply UInt32.toNat_inj.mp
    simp only [UInt32.toNat_and, hOf,
      show (1 : UInt32).toNat = 1 from rfl, show (0 : UInt32).toNat = 0 from rfl,
      Nat.and_one_is_mod]
    omega
  unfold Aig.evalLit
  rw [hsh, hlo, Aig.evalNode_atom g _ h1 (by omega)]
  simp

/-- **Zero-Gap Projected Live Composition (`oss_zero_gap_projected_live`, `<= std3`):**
Composes all 5 verified native checkers with inductive `stateInv` preservation (`hInvPres`) into
**100% CLOSED, ZERO-OPEN-HYPOTHESIS** `OssBusNetlistStepEquiv` over `siliconStepOfElabWireW w`
(`nFF ≤ State.size`, e.g. `axil_cdc` `322`/`330` FF and `oss_bio_chan` `2,607`/`2,842` FF)! -/
theorem oss_zero_gap_projected_live {In State Out : QType} {nFF : Nat}
    (m : QSeqModule In State Out) (hModWf : m.Wf) {pkg : ModWordPkg} (cert : OssModWordCert pkg m)
    (stateInv : State.interp → Prop)
    (hInvPres : ∀ q inp, stateInv q → stateInv (m.stepFn q inp).1)
    {projFwd : PackedPerm16k} (hProjBd : checkPackedLt nFF State.size projFwd = true)
    (h32 : 2 * (In.size + 1 + nFF + State.size) < 2 ^ 32)
    (expectedSha : List UInt8)
    (nlSb elabSb pkgSb origSb hintsSb emapSb vspSb wordWitSb : SizedBytes)
    (oW oE oM oV oC : NativeOutputs)
    (hPkgEq : pkgSb = ZeroGapSlice.encodeModWordPkgSized pkg)
    (hModWordPost : NativeProc.post modWordToMiterCheckProc
      (sizedInputs #[pkgSb, origSb, wordWitSb]) (NativeObs.mk 1#64 oW))
    (hElabPost : NativeProc.post elabAigCheckProc (sizedInputs #[elabSb]) (NativeObs.mk 1#64 oE))
    (hEmapPost : NativeProc.post elabToMiterCheckProc
      (sizedInputs #[elabSb, origSb, emapSb]) (NativeObs.mk 1#64 oM))
    (hVspPost : NativeProc.post verilogSpanCheckProc
      (sizedInputs #[nlSb, elabSb, vspSb]) (NativeObs.mk 1#64 oV))
    (hCecPost : cecPost (sizedInputs #[origSb, hintsSb]) ⟨cecAccept64, oC⟩)
    (hNetSha : sha256Digest nlSb.toList = expectedSha)
    (hWordHdr : (rdU32At wordWitSb.toList 24).toNat = Out.size ∧
      (rdU32At wordWitSb.toList 28).toNat = nFF ∧
      (rdU32At wordWitSb.toList 32).toNat = State.size ∧
      (rdU32At wordWitSb.toList 36).toNat = Out.size)
    (hEmapDims : rdWord emapSb.toList 3 = nFF ∧ rdWord emapSb.toList 4 = Out.size)
    (hOrigA : In.size + nFF + State.size ≤ (rdU32At origSb.toList 8).toNat)
    (hMwwInPi : ∀ k < In.size, mwwRootInLit wordWitSb.toList k = idPiLit k)
    (hMwwInSt : ∀ (q : State.interp), stateInv q → ∀ g < State.size,
      let lit := mwwRootInLit wordWitSb.toList (In.size + g)
      (lit = 0 ∧ (State.pack q).getLsbD g = false) ∨
      (∃ u : Fin nFF, lit = UInt32.ofNat (2 * (In.size + 1 + u.val)) ∧
        (State.pack q).getLsbD (packedProjFn hProjBd u).val = (State.pack q).getLsbD g) ∨
      lit = UInt32.ofNat (2 * (In.size + 1 + nFF + g)))
    (hEmapPiBnd : ∀ i < rdWord emapSb.toList 2,
      let ml := LeanQbe.T.Examples.Cec.ElabAigNative.rd32At emapSb.toList (4 * (offEmapPi + i))
      ml ≠ 0xFFFFFFFF → (ml >>> 1).toNat ≤ In.size)
    (hEmapFlop : ∀ u : Fin nFF,
      LeanQbe.T.Examples.Cec.ElabAigNative.rd32At emapSb.toList
        (4 * (offEmapFlop (rdWord emapSb.toList 2) + u.val)) =
        UInt32.ofNat (2 * (In.size + 1 + u.val)))
    (hRmapAgree : ∀ u : Fin nFF,
      let rw := mwwRmapWordAt wordWitSb.toList u.val
      (rw >>> 1).toNat = (packedProjFn hProjBd u).val ∧ ((rw &&& 1) != 0) = false)
    (hPoIdxEq : ∀ j : Fin Out.size, mwwPoIdxAt wordWitSb.toList j.val = j.val) :
    ∃ (w : ElabAigWire) (emap : ElabToMiterMap) (hFlopSz : w.nFlop = nFF),
      parseElabAigWire elabSb.toList = some w ∧
      parseElabToMiterMap emapSb.toList = some emap ∧
      OssBusNetlistStepEquiv m stateInv (fun _ => True)
        (rmProjSt (packedProjFn hProjBd)) Out.pack
        (siliconStepOfElabWireW w emap.poMap hFlopSz (encodePhysPiOfEmap emap.piMap w.nPi))
        (fun i => i) (fun _ => false) ∧
      sha256Digest nlSb.toList = expectedSha ∧
      (∃ v : VerilogSpanWire,
        parseVerilogSpanWire vspSb.toList = some v ∧
        ∀ (inp : Bits w.nPi) (st : Bits w.nFlop),
          let ρ := encodeEnvRaw w.nPi w.nFlop inp st
          ByteSpanNetlistSat nlSb.toList w v (fun id => w.toAig.evalLit ρ (w.netToLit.getD id 0)))
    := by
  subst hPkgEq
  have hModRaw := modWordRawOk_of_runExecPost hModWordPost
  obtain ⟨origProb, hOrigParse, hOrigLay⟩ := exists_parseCecProb_of_modWordRawOk hModRaw
  obtain ⟨p', hP'Parse, hMiter'⟩ := miterEquiv_exists_of_cecPost hCecPost
  have hEqP : origProb = p' := Option.some.inj (hOrigParse.symm.trans hP'Parse)
  have hMiter : MiterEquiv origProb.toMiter := hEqP ▸ hMiter'
  have hElabRaw : elabAigPost #[elabSb.toList] (NativeObs.mk 1#64 oE) := by
    simpa [elabAigCheckProc, sizedInputs] using hElabPost
  obtain ⟨hElabChk, w, hElabParse, hElabWf⟩ := hElabRaw rfl (by simp)
  have hEmapP := elabToMiterPost_of_runExecPost hEmapPost
  have hEmapChk : checkElabToMiterWire elabSb.toList origSb.toList emapSb.toList = true :=
    hEmapP rfl (by simp)
  obtain ⟨emap, hMapParse, hMapPi, hMapFlop, hMapPo, hMapPiGet, hMapFlopGet⟩ :=
    exists_parseElabToMiterMap_of_check hEmapChk
  obtain ⟨hWPiEq, hWFlopEq⟩ := elabToMiter_dims_eq hElabParse hMapParse hEmapChk
  have hFlopSz : w.nFlop = nFF := hWFlopEq.trans (hMapFlop.trans hEmapDims.1)
  have hConnPoEq : emap.nConnPo = Out.size := hMapPo.trans hEmapDims.2
  have hVspChk : checkVerilogSpanWire nlSb.toList elabSb.toList vspSb.toList = true :=
    verilogSpanPost_of_runExecPost hVspPost rfl (by simp)
  obtain ⟨_, _, _, _, hRightEval⟩ :=
    elabWire_eq_origProb_right hElabParse hElabWf hOrigParse hMapParse hEmapChk
  obtain ⟨wV, vV, hWVParse, hVVParse, _, hByteSat⟩ := checkVerilogSpanWire_sound hElabChk hVspChk
  have hWVEq : w = wV := Option.some.inj (hElabParse.symm.trans hWVParse)
  subst hWVEq
  have hOrigA' : In.size + nFF + State.size ≤ origProb.orig.A := by
    rw [← hOrigLay.nPi_eq]; exact hOrigA
  have hBusEq : OssBusNetlistStepEquiv m stateInv (fun _ => True)
      (rmProjSt (packedProjFn hProjBd)) Out.pack
      (siliconStepOfElabWireW w emap.poMap hFlopSz (encodePhysPiOfEmap emap.piMap w.nPi))
      (fun i => i) (fun _ => false) := by
    intro qSt aSt inp hInv _ hRel
    have haEq : aSt = rmProjSt (packedProjFn hProjBd) qSt := by
      rw [hRel]; apply BitVec.eq_of_getLsbD_eq; intro u hu
      simp only [applyRMap, getLsbD_bvOfFn _ _ hu, Bool.xor_false]
    subst haEq
    let projIdx := packedProjFn hProjBd
    let ρ := projOrigEnv inp qSt projIdx
    have hRootIn : ∀ k < State.size + In.size,
        origProb.orig.evalLit ρ (mwwRootInLit wordWitSb.toList k) =
          (State.pack qSt ++ In.pack inp).getLsbD k := by
      intro k hk
      rw [BitVec.getLsbD_append]
      by_cases hkIn : k < In.size
      · simp only [hkIn, ↓reduceIte]
        rw [hMwwInPi k hkIn]
        have hOk := idPiLit_ok In (by omega) k hkIn
        rw [evalLit_projOrigEnv_pi hOrigA' inp qSt projIdx hOk.1]
        exact hOk.2 inp trivial
      · simp only [hkIn, ↓reduceIte]
        let g := k - In.size
        have hg : g < State.size := by omega
        have hkEq : k = In.size + g := by omega
        rw [hkEq, Nat.add_sub_cancel_left]
        rcases hMwwInSt qSt hInv g hg with ⟨h0, hF⟩ | ⟨u, hU, hBit⟩ | hFree
        · rw [h0, hF]; simp [Aig.evalLit, Aig.evalNode_zero]
        · rw [hU, evalLit_projOrigEnv_atom hOrigA' h32 inp qSt projIdx (by omega) (by omega)]
          have h1 : ¬ (In.size + 1 + u.val = 0) := by omega
          have h2 : ¬ (In.size + 1 + u.val ≤ In.size) := by omega
          have h3 : In.size + 1 + u.val ≤ In.size + nFF := by have := u.isLt; omega
          simp only [projOrigEnv, h1, h2, h3, ↓reduceIte, ↓reduceDIte]
          have hIdx : (⟨In.size + 1 + u.val - In.size - 1, by omega⟩ : Fin nFF) = u :=
            Fin.ext (by dsimp only; omega)
          rw [hIdx]; exact hBit
        · rw [hFree, evalLit_projOrigEnv_atom hOrigA' h32 inp qSt projIdx (by omega) (by omega)]
          have h1 : ¬ (In.size + 1 + nFF + g = 0) := by omega
          have h2 : ¬ (In.size + 1 + nFF + g ≤ In.size) := by omega
          have h3 : ¬ (In.size + 1 + nFF + g ≤ In.size + nFF) := by omega
          have h4 : In.size + 1 + nFF + g ≤ In.size + nFF + State.size := by omega
          simp only [projOrigEnv, h1, h2, h3, h4, ↓reduceIte, ↓reduceDIte]
          congr 1; omega
    have hPkgP : parseModWordPkg (ZeroGapSlice.encodeModWordPkgSized pkg).toList = some pkg :=
      cert.hPkgParse
    have hLeftRes := modWordPkg_eq_origProb_left_of_post m
      (by simpa [modWordToMiterCheckProc, sizedInputs] using hModWordPost) rfl
      hPkgP hOrigParse cert.hRoot hModWf cert.hCallees
      hWordHdr.2.2.1 hWordHdr.2.2.2 ρ qSt inp hRootIn
    dsimp only at hLeftRes
    rw [hWordHdr.1, hWordHdr.2.1] at hLeftRes
    obtain ⟨_, hOutLenL, hLeftPo, hLeftFlop⟩ := hLeftRes
    obtain ⟨hRightPo, hRightFlop⟩ := hRightEval ρ
    have hPiFun : (fun i : Fin w.nPi =>
        let ml := emap.piMap.getD i.val 0xFFFFFFFF
        if ml == 0xFFFFFFFF then false else origProb.orig.evalLit ρ ml) =
        encodePhysPiOfEmap emap.piMap w.nPi inp := by
      funext i
      dsimp only [encodePhysPiOfEmap]
      split
      · rfl
      · next hNe =>
        have hiM : i.val < emap.nPi := hWPiEq ▸ i.isLt
        have hml : emap.piMap.getD i.val 0xFFFFFFFF =
            LeanQbe.T.Examples.Cec.ElabAigNative.rd32At emapSb.toList (4 * (offEmapPi + i.val)) :=
          hMapPiGet i.val hiM
        have hLe := hEmapPiBnd i.val (hMapPi ▸ hiM) (by
          rw [← hml]; exact fun h => hNe (by simp [h]))
        rw [← hml] at hLe
        exact evalLit_projOrigEnv_pi hOrigA' inp qSt projIdx hLe
    have hFlopFun : (fun u : Fin w.nFlop =>
        origProb.orig.evalLit ρ (emap.flopMap.getD u.val 0)) =
        (fun u : Fin w.nFlop => (rmProjSt projIdx qSt).getLsbD u.val) := by
      funext u
      have huN : u.val < nFF := hFlopSz ▸ u.isLt
      have huM : u.val < emap.nFlop := hMapFlop.symm ▸ hEmapDims.1.symm ▸ huN
      rw [hMapFlopGet u.val huM, hMapPi, hEmapFlop ⟨u.val, huN⟩]
      rw [evalLit_projOrigEnv_atom hOrigA' h32 inp qSt projIdx (by omega) (by omega)]
      have h1 : ¬ (In.size + 1 + u.val = 0) := by omega
      have h2 : ¬ (In.size + 1 + u.val ≤ In.size) := by omega
      have h3 : In.size + 1 + u.val ≤ In.size + nFF := by omega
      simp only [projOrigEnv, h1, h2, h3, ↓reduceIte, ↓reduceDIte, rmProjSt,
        getLsbD_bvOfFn _ _ huN]
      have hIdx : (⟨In.size + 1 + u.val - In.size - 1, by omega⟩ : Fin nFF) = ⟨u.val, huN⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [hIdx]
    rw [hPiFun, hFlopFun] at hRightPo hRightFlop
    have hMiterAt : ∀ k < origProb.outs.length,
        origProb.orig.evalLit ρ (origProb.outs.getD k (0, 0)).1 =
          origProb.orig.evalLit ρ (origProb.outs.getD k (0, 0)).2 := by
      intro k hk
      have hGet : origProb.outs.getD k (0, 0) = origProb.outs[k]'hk := by
        simp [List.getD_eq_getElem?_getD, hk]
      rw [hGet]; exact hMiter ρ (origProb.outs[k]'hk) (List.getElem_mem hk)
    refine ⟨hInvPres qSt inp hInv, ?_, ?_⟩
    · apply BitVec.eq_of_getLsbD_eq; intro u hu
      dsimp only [siliconStepOfElabWireW]
      simp only [QType.unpack_pack, applyRMap, rmProjSt, getLsbD_bvOfFn _ _ hu, Bool.xor_false]
      have hEqL := hLeftFlop u hu
      have hEqM := hMiterAt (Out.size + u) (by omega)
      have hEqR := hRightFlop ⟨u, hFlopSz.symm ▸ hu⟩
      rw [hConnPoEq] at hEqR
      obtain ⟨hRmIdx, hRmInv⟩ := hRmapAgree ⟨u, hu⟩
      rw [hRmIdx, hRmInv, Bool.xor_false] at hEqL
      dsimp only [elabWireSiliconStep] at hEqR ⊢
      exact hEqR.symm.trans (hEqM.symm.trans hEqL)
    · apply BitVec.eq_of_getLsbD_eq; intro j hj
      dsimp only [siliconStepOfElabWireW]
      simp only [QType.unpack_pack, getLsbD_bvOfFn _ _ hj]
      have hEqL := hLeftPo j hj
      have hEqM := hMiterAt j (by omega)
      have hEqR := hRightPo ⟨j, hConnPoEq.symm ▸ hj⟩
      rw [hPoIdxEq ⟨j, hj⟩] at hEqL
      dsimp only [elabWireSiliconStep] at hEqR ⊢
      exact hEqL.symm.trans (hEqM.trans hEqR)
  exact ⟨w, emap, hFlopSz, hElabParse, hMapParse, hBusEq, hNetSha, ⟨vV, hVVParse, hByteSat⟩⟩

/-- **Structurally Linked Negative-Control Mutant Certificate (`<= std3`):**
Proves `mutOrigSb` is the exact 1-bit output-0 flip (`l1 ^^^ 1`) of verified `origSb` AND
`MiterNonEquiv` holds on `mutOrigSb` (`cecProc` `rc = 10` SAT). -/
theorem oss_mutant_nonequiv_linked
    (origSb mutOrigSb mutHintsSb preOutSb out0Sb mutOut0Sb postOutSb : SizedBytes)
    (oMut : NativeOutputs) (mutOff : Nat)
    (hPre : preOutSb.Valid) (hO0 : out0Sb.Valid) (hMO0 : mutOut0Sb.Valid) (hPost : postOutSb.Valid)
    (hSpOrig : sbConcat preOutSb (sbConcat out0Sb postOutSb) = origSb)
    (hSpMut : sbConcat preOutSb (sbConcat mutOut0Sb postOutSb) = mutOrigSb)
    (hPreLen : preOutSb.len = mutOff)
    (hLenO0 : out0Sb.len = 4) (hLenMO0 : mutOut0Sb.len = 4)
    (hFlip : sbWord32 mutOut0Sb 0 = sbWord32 out0Sb 0 ^^^ 1)
    (hMutPost : cecPost (sizedInputs #[mutOrigSb, mutHintsSb]) ⟨cecSat64, oMut⟩) :
    (∃ pMut : CecProb, parseCecProb mutOrigSb.toList = some pMut ∧ MiterNonEquiv pMut.toMiter) ∧
    mutOrigSb.len = origSb.len ∧
    rdU32At mutOrigSb.toList mutOff = rdU32At origSb.toList mutOff ^^^ 1 := by
  have hNonEq := miterNonEquiv_exists_of_cecPost hMutPost
  have hLenEq : mutOrigSb.len = origSb.len := by
    rw [← hSpMut, ← hSpOrig]
    simp only [sbConcat, hLenO0, hLenMO0]
  have hRdOrig := rdU32At_sbMiddle0 preOutSb out0Sb postOutSb origSb mutOff
    hPre hO0 hPost hSpOrig hPreLen (by omega)
  have hRdMut := rdU32At_sbMiddle0 preOutSb mutOut0Sb postOutSb mutOrigSb mutOff
    hPre hMO0 hPost hSpMut hPreLen (by omega)
  exact ⟨hNonEq, hLenEq, by rw [hRdMut, hRdOrig, hFlip]⟩

run_meta do
  let p1 ← mkAppM ``And.intro
    #[mkConst ``oss_zero_gap_bijective_live, mkConst ``oss_zero_gap_projected_live]
  let prf ← mkAppM ``And.intro #[p1, mkConst ``oss_mutant_nonequiv_linked]
  let bNm := `Bao1xOssBusNetlist.OssBusZeroGap._std3_bundle
  Lean.addDecl <| .thmDecl
    { name := bNm, levelParams := [], type := ← inferType prf, value := prf }
  JitCecCore.auditStd3PlusNativeObs [bNm] 0 (some 0)

end

/-! ## 3. Reusable `MetaM` Zero-Gap Drivers (`certifyBijectiveZeroGapNativeX64` & Projected) -/

public meta section

private def rdU32BAZ (ba : ByteArray) (off : Nat) : Nat :=
  (ba.get! off).toNat ||| ((ba.get! (off + 1)).toNat <<< 8) |||
  ((ba.get! (off + 2)).toNat <<< 16) ||| ((ba.get! (off + 3)).toNat <<< 24)

private def mkBltLenZ (sbE : Lean.Expr) : Lean.Expr :=
  Tier1.PostKit.mkDefEqRefl (mkConst ``Bool)
    (mkApp2 (mkConst ``Nat.blt)
      (mkApp2 (mkConst ``Nat.mul) (mkNatLit 8) (mkApp (mkConst ``SizedBytes.len) sbE))
      (mkNatLit 4294967296))
    (mkConst ``Bool.true)

private def mkSbConcatEqZ (a b full : Lean.Expr) : Lean.Expr :=
  mkAppN (mkConst ``sbConcat_eq_of_fast)
    #[a, b, full, mkBltLenZ a,
      Tier1.PostKit.mkDefEqRefl (mkConst ``SizedBytes) (mkApp2 (mkConst ``sbConcatFast) a b) full]

private def mkSbConcat3EqZ (a b c full : Lean.Expr) : Lean.Expr :=
  mkAppN (mkConst ``sbConcat3_eq_of_fast)
    #[a, b, c, full, mkBltLenZ a, mkBltLenZ b,
      Tier1.PostKit.mkDefEqRefl (mkConst ``SizedBytes)
        (mkApp2 (mkConst ``sbConcatFast) a (mkApp2 (mkConst ``sbConcatFast) b c)) full]

private def mkPkgSbEqZ (ns : Name) (pfx : String) (pkgName : Name) (pkg : ModWordPkg)
    (pkgC : Lean.Expr) : MetaM Lean.Expr := do
  let sbTy := mkConst ``SizedBytes
  let pkgVal := (← getConstInfo pkgName).value!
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
  if fnExprs.size != pkg.fns.size then
    throwError "OssBusZeroGap [{pfx}]: pkg {pkgName} fnExprs={fnExprs.size} != {pkg.fns.size}"
  let mut litExprs : Array Lean.Expr := Array.mkEmpty pkg.fns.size
  let mut eqPrfs : Array Lean.Expr := Array.mkEmpty pkg.fns.size
  let encFnC := mkConst ``encodeModWordFnSizedFast
  for i in [0:pkg.fns.size] do
    let litE := Tier1.PostKit.mkSbLit (encodeModWordFnBA pkg.fns[i]!)
    litExprs := litExprs.push litE
    let lhs := mkApp encFnC fnExprs[i]!
    let ty ← mkEq lhs litE
    let nm := ns ++ Name.mkSimple s!"_chk_{pfx}_pkgFn_{i}"
    addDecl <| .thmDecl
      { name := nm, levelParams := [], type := ty
      , value := Tier1.PostKit.mkDefEqRefl sbTy lhs litE }
    eqPrfs := eqPrfs.push (mkConst nm)
  let nilSb := mkApp (mkConst ``List.nil [.zero]) sbTy
  let mut hMap := mkApp2 (mkConst ``Eq.refl [.succ .zero])
    (mkApp (mkConst ``List [.zero]) sbTy) nilSb
  let mut lhsAcc := nilSb
  let mut rhsAcc := nilSb
  for revI in [0:pkg.fns.size] do
    let i := pkg.fns.size - 1 - revI
    let lhsI := mkApp encFnC fnExprs[i]!
    let rhsI := litExprs[i]!
    hMap := mkAppN (mkConst ``list_cons_eq) #[sbTy, lhsI, rhsI, lhsAcc, rhsAcc, eqPrfs[i]!, hMap]
    lhsAcc := mkApp3 (mkConst ``List.cons [.zero]) sbTy lhsI lhsAcc
    rhsAcc := mkApp3 (mkConst ``List.cons [.zero]) sbTy rhsI rhsAcc
  let litListE := rhsAcc
  let hdrE := mkApp (mkConst ``QuartzWordCerts.encodeModWordPkgHdrSized) (mkNatLit pkg.fns.size)
  let hConcat := Tier1.PostKit.mkDefEqRefl sbTy
    (mkApp2 (mkConst ``sbConcatFast) hdrE (mkApp (mkConst ``sbConcatListFast) litListE)) pkgC
  let prf := mkAppN (mkConst ``modWordPkgSb_eq_of_fnLits)
    #[mkConst pkgName, pkgC, litListE, mkBltLenZ pkgC, hMap, hConcat]
  addThmC (ns ++ Name.mkSimple s!"_chk_{pfx}_pkgEq") (← inferType prf) prf

private def mkEmapRdWordEqZ (emapSb eHdr24Sb eRest0Sb hEmapSp0 : Lean.Expr) (idx want : Nat) :
    MetaM Lean.Expr := do
  let natTy := mkConst ``Nat
  let hRdU := mkAppN (mkConst ``rdU32At_sbConcat_left)
    #[eHdr24Sb, eRest0Sb, emapSb, mkNatLit (4 * idx), Tier1.PostKit.mkSbValidProof eHdr24Sb,
      Tier1.PostKit.mkSbValidProof eRest0Sb, hEmapSp0,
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
    (Tier1.PostKit.mkDefEqRefl natTy (mkApp (mkConst ``UInt32.toNat)
      (mkApp2 (mkConst ``rdU32At) (mkApp (mkConst ``SizedBytes.toList) eHdr24Sb)
        (mkNatLit (4 * idx)))) (mkNatLit want))

private def mkMwwWordEqZ (mwwBA : ByteArray) (wordWitSb wHdr40Sb wRest0Sb hWHdrSp : Lean.Expr)
    (off val : Nat) : MetaM Lean.Expr := do
  let natTy := mkConst ``Nat
  let sliceSb (lo hi : Nat) : Lean.Expr := Tier1.PostKit.mkSbLit (mwwBA.extract lo hi)
  if off + 4 ≤ 40 then
    let hRd := mkAppN (mkConst ``rdU32At_sbConcat_left)
      #[wHdr40Sb, wRest0Sb, wordWitSb, mkNatLit off, Tier1.PostKit.mkSbValidProof wHdr40Sb,
        Tier1.PostKit.mkSbValidProof wRest0Sb, hWHdrSp,
        ← mkDecideProof (← mkLe (mkNatLit (off + 4))
          (mkApp (mkConst ``SizedBytes.len) wHdr40Sb))]
    let hdrRd := mkApp (mkConst ``UInt32.toNat)
      (mkApp2 (mkConst ``rdU32At) (mkApp (mkConst ``SizedBytes.toList) wHdr40Sb) (mkNatLit off))
    mkEqTrans (← mkCongrArg (mkConst ``UInt32.toNat) hRd)
      (Tier1.PostKit.mkDefEqRefl natTy hdrRd (mkNatLit val))
  else
    let preS := sliceSb 0 off
    let midS := sliceSb off (off + 4)
    let postS := sliceSb (off + 4) mwwBA.size
    let hSp := mkSbConcat3EqZ preS midS postS wordWitSb
    let hOff := Tier1.PostKit.mkDefEqRefl natTy
      (mkApp (mkConst ``SizedBytes.len) preS) (mkNatLit off)
    let hMid := mkAppN (mkConst ``rdU32At_sbMiddle0)
      #[preS, midS, postS, wordWitSb, mkNatLit off, Tier1.PostKit.mkSbValidProof preS,
        Tier1.PostKit.mkSbValidProof midS, Tier1.PostKit.mkSbValidProof postS, hSp, hOff,
        ← mkDecideProof (← mkLe (mkNatLit 4) (mkApp (mkConst ``SizedBytes.len) midS))]
    mkEqTrans (← mkCongrArg (mkConst ``UInt32.toNat) hMid)
      (Tier1.PostKit.mkDefEqRefl natTy (mkApp (mkConst ``UInt32.toNat)
        (mkApp2 (mkConst ``sbWord32) midS (mkNatLit 0))) (mkNatLit val))

private def emitLinkedMutantX64 (ns : Name) (pfx : String) (procE : Lean.Expr)
    (origProb : CecProb) (origBA : ByteArray) (origSb origC : Lean.Expr) : MetaM Unit := do
  let nG := origProb.orig.nodes.size
  let out0Off := 20 + 8 * nG
  let (o0l, o0r) := origProb.outs.head!
  let mutProb : CecProb := { origProb with outs := (o0l ^^^ 1, o0r) :: origProb.outs.tail! }
  let mutBA := encodeCecProbBA mutProb
  let mutHintsBA := findCexHints64BA mutProb
  let (resMut, hMutPost) ← Core.withCurrHeartbeats <|
    LeanQbe.Attest.runExec procE #[mutBA, mutHintsBA] {}
  unless resMut.rc == 10 do
    throwError "OssBusZeroGap [{pfx}]: mutant cecProc returned rc={resMut.rc} (expected 10)"
  Core.withCurrHeartbeats do
    let mParts ← Tier1.PostKit.destructNativePost hMutPost 2
    let mutSb := mParts.inSbs[0]!
    let mutHintsSb := mParts.inSbs[1]!
    let mutC ← addDefC (ns ++ Name.mkSimple s!"{pfx}_mut_orig_sb") (mkConst ``SizedBytes) mutSb
    let preOutSb := Tier1.PostKit.mkSbLit (origBA.extract 0 out0Off)
    let out0Sb := Tier1.PostKit.mkSbLit (origBA.extract out0Off (out0Off + 4))
    let mutOut0Sb := Tier1.PostKit.mkSbLit (mutBA.extract out0Off (out0Off + 4))
    let postOutSb := Tier1.PostKit.mkSbLit (origBA.extract (out0Off + 4) origBA.size)
    let hSpOrig := mkSbConcat3EqZ preOutSb out0Sb postOutSb origSb
    let hSpMut := mkSbConcat3EqZ preOutSb mutOut0Sb postOutSb mutSb
    let hPreLen := Tier1.PostKit.mkDefEqRefl (mkConst ``Nat)
      (mkApp (mkConst ``SizedBytes.len) preOutSb) (mkNatLit out0Off)
    let hLenO0 := Tier1.PostKit.mkDefEqRefl (mkConst ``Nat)
      (mkApp (mkConst ``SizedBytes.len) out0Sb) (mkNatLit 4)
    let hLenMO0 := Tier1.PostKit.mkDefEqRefl (mkConst ``Nat)
      (mkApp (mkConst ``SizedBytes.len) mutOut0Sb) (mkNatLit 4)
    let hFlip := Tier1.PostKit.mkDefEqRefl (mkConst ``UInt32)
      (mkApp2 (mkConst ``sbWord32) mutOut0Sb (mkNatLit 0))
      (← mkAppM ``HXor.hXor #[mkApp2 (mkConst ``sbWord32) out0Sb (mkNatLit 0),
        mkApp (mkConst ``UInt32.ofNat) (mkNatLit 1)])
    let mPrf := mkAppN (mkConst ``oss_mutant_nonequiv_linked)
      #[origC, mutC, mutHintsSb, preOutSb, out0Sb, mutOut0Sb, postOutSb, mParts.outsE,
        mkNatLit out0Off,
        Tier1.PostKit.mkSbValidProof preOutSb, Tier1.PostKit.mkSbValidProof out0Sb,
        Tier1.PostKit.mkSbValidProof mutOut0Sb, Tier1.PostKit.mkSbValidProof postOutSb,
        hSpOrig, hSpMut, hPreLen, hLenO0, hLenMO0, hFlip, hMutPost]
    let _ ← addThmC (ns ++ Name.mkSimple s!"{pfx}_mutant_nonequiv") (← inferType mPrf) mPrf

private def emitElabToMiterDirectBA (w : ElabAigWire) (origProb : CecProb)
    (piMap flopMap : Array UInt32) (poMap : Array Nat) (implGateStart : Nat) :
    ElabToMiterMap × ByteArray :=
  let active := markElabWireActiveGates w poMap
  let origBase := 2 * (origProb.orig.A + 1)
  let gateMap : Array UInt32 := Array.ofFn (n := w.nAnd) fun k =>
    if active[k.val]! then UInt32.ofNat (origBase + 2 * (implGateStart + k.val))
    else 0xFFFFFFFF
  let m : ElabToMiterMap :=
    { nPi := w.nPi, nFlop := w.nFlop, nConnPo := poMap.size, nAnd := w.nAnd
    , piMap := piMap, flopMap := flopMap, poMap := poMap, gateMap := gateMap }
  (m, fastEncodeElabToMiterMapBA m)

/-- **Zero-Gap Native x86-64 Bijective Netlist Certifier (`certifyBijectiveZeroGapNativeX64`):**
Executes all 5 verified x86-64 JIT checkers (`sha256HashProc`, `modWordToMiterCheckProc`,
`elabAigCheckProc`, `elabToMiterCheckProc`, `verilogSpanCheckProc`, `cecProc` `rc = 20`) plus
optional linked 1-bit mutant (`rc = 10`), declaring **100% CLOSED, ZERO-OPEN-HYPOTHESIS**
`<ns>.<pfx>_sha256_verified`, `<ns>.<pfx>_perm_ok`, `<ns>.<pfx>_zero_gap_verified`, and
`<ns>.<pfx>_mutant_nonequiv`! -/
def certifyBijectiveZeroGapNativeX64 {In State Out : QType} {pkg : ModWordPkg}
    (ns : Name) (pfx fileName top : String) (multiClk : Bool)
    (inE stE outE modE modWfE certE : Lean.Expr) (pkgName : Name)
    (qMod : QSeqModule In State Out) (_cert : OssModWordCert pkg qMod)
    (mapTick : String → ClockPolarity → Except String (List String))
    (mapPi : String → Nat → Except String (Option (List String × Nat)))
    (mapPo : List String → Nat → Except String (String × Nat))
    (buildBijectiveRMap : ClockTraceReport → Except String RMap)
    (withMutant : Bool := true) : MetaM Unit := do
  let t0 ← IO.monoMsNow
  let (nlBytes, pin) ← readAndAttestSha256 ns pfx fileName
  let d ← IO.ofExcept <| parseDesign (String.fromUTF8! nlBytes)
  let some m := d.modules.find? (·.name == top) | throwError "missing module {top}"
  let (piKeys, poKeys) ← IO.ofExcept <| collectPortBitKeys m
  let (nlRaw, rpt) ← IO.ofExcept <|
    if multiClk then elaborateModuleMultiClock m genericCellLib
    else elaborateModule m genericCellLib
  let domains := if multiClk then nlRaw.clockDomains else #[]
  let nl ← IO.ofExcept <|
    reorderElabGeneric In Out nlRaw piKeys poKeys domains multiClk mapTick mapPi mapPo
  let rm ← IO.ofExcept <| buildBijectiveRMap rpt
  let (fwd, inv, _) ← IO.ofExcept <| PackedPerm16k.rmapToCheckedSignedPerm rm State.size
  let rmPacked := rmapOfPackedPerm State.size fwd 0
  let (gImpl, elagWire) ← IO.ofExcept <| emitElabAigWitness nl
  let elabWireBA := fastEncodeElabAigWireBA elagWire
  let vspBA ← IO.ofExcept <| emitElabVerilogSpanWitnessBA nlBytes nl elagWire elabWireBA
  let poIdxs := Array.range Out.size
  let pkgBA := encodeModWordPkgBA pkg
  let (gGold, mwwBA) ← IO.ofExcept <|
    buildBaochipModWordToMiterWitnessBA pkg In.size State.size Out.size {} rmPacked poIdxs
  let (origProb, _, _) ← IO.ofExcept <|
    NativeWitnessEmit.fastBuildStepMiterProb gGold gImpl rmPacked
  let origBA := encodeCecProbBA origProb
  let piMap : Array UInt32 := Array.ofFn (n := In.size) fun i => UInt32.ofNat (2 * (i.val + 1))
  let flopMap : Array UInt32 := Array.ofFn (n := State.size) fun u =>
    UInt32.ofNat (2 * (In.size + 1 + fwd.get u.val))
  let (_, emapBA) := emitElabToMiterDirectBA elagWire origProb piMap flopMap poIdxs gGold.A
  let (hintsBA, nMerges, maxCone) := buildOutputFraigHintsBA origProb
  let tPrep ← IO.monoMsNow
  let (resW, hModWordPost) ← Core.withCurrHeartbeats <|
    LeanQbe.Attest.runExec (mkConst ``modWordToMiterCheckProc) #[pkgBA, origBA, mwwBA] {}
  unless resW.rc == 1 do throwError "{pfx}: modWordToMiterCheckProc rc={resW.rc}"
  let (resE, hElabPost) ← Core.withCurrHeartbeats <|
    LeanQbe.Attest.runExec (mkConst ``elabAigCheckProc) #[elabWireBA] {}
  unless resE.rc == 1 do throwError "{pfx}: elabAigCheckProc rc={resE.rc}"
  let (resM, hEmapPost) ← Core.withCurrHeartbeats <|
    LeanQbe.Attest.runExec (mkConst ``elabToMiterCheckProc) #[elabWireBA, origBA, emapBA] {}
  unless resM.rc == 1 do throwError "{pfx}: elabToMiterCheckProc rc={resM.rc}"
  let (resV, hVspPost) ← Core.withCurrHeartbeats <|
    LeanQbe.Attest.runExec (mkConst ``verilogSpanCheckProc) #[nlBytes, elabWireBA, vspBA] {}
  unless resV.rc == 1 do throwError "{pfx}: verilogSpanCheckProc rc={resV.rc}"
  let procE := mkApp (mkConst ``cecProc) (mkNatLit cecWorkCapOss)
  let (resC, hCecPost) ← Core.withCurrHeartbeats <|
    LeanQbe.Attest.runExec procE #[origBA, hintsBA] {}
  unless resC.rc == 20 do
    throwError "{pfx}: cecProc rc={resC.rc} (merges={nMerges}, maxCone={maxCone})"
  let tCec ← IO.monoMsNow
  let (origSb, origC) ← Core.withCurrHeartbeats do
    let natTy := mkConst ``Nat
    let inSzE := mkApp (mkConst ``QType.size) inE
    let stSzE := mkApp (mkConst ``QType.size) stE
    let outSzE := mkApp (mkConst ``QType.size) outE
    let fwdC ← addDefC (ns ++ Name.mkSimple s!"{pfx}_fwd") (mkConst ``PackedPerm16k)
      (mkPackedPermE fwd)
    let invC ← addDefC (ns ++ Name.mkSimple s!"{pfx}_inv") (mkConst ``PackedPerm16k)
      (mkPackedPermE inv)
    let hPermC ← addThmC (ns ++ Name.mkSimple s!"{pfx}_perm_ok")
      (← mkEq (mkApp3 (mkConst ``PackedPerm16k.checkPermBijective) stSzE fwdC invC)
        (mkConst ``Bool.true))
      (mkBoolRefl (mkApp3 (mkConst ``PackedPerm16k.checkPermBijective) stSzE fwdC invC))
    let mwParts ← Tier1.PostKit.destructNativePost hModWordPost 3
    let elParts ← Tier1.PostKit.destructNativePost hElabPost 1
    let emParts ← Tier1.PostKit.destructNativePost hEmapPost 3
    let vsParts ← Tier1.PostKit.destructNativePost hVspPost 3
    let ccParts ← Tier1.PostKit.destructNativePost hCecPost 2
    let pkgSb := mwParts.inSbs[0]!; let origSb := mwParts.inSbs[1]!
    let wordWitSb := mwParts.inSbs[2]!
    let elabSb := elParts.inSbs[0]!; let emapSb := emParts.inSbs[2]!
    let vspSb := vsParts.inSbs[2]!
    let hintsSb := ccParts.inSbs[1]!
    let nlC := mkConst (ns ++ Name.mkSimple s!"{pfx}_bytes")
    let sbTy := mkConst ``SizedBytes
    let elabC ← addDefC (ns ++ Name.mkSimple s!"{pfx}_elab_sb") sbTy elabSb
    let emapC ← addDefC (ns ++ Name.mkSimple s!"{pfx}_emap_sb") sbTy emapSb
    let vspC ← addDefC (ns ++ Name.mkSimple s!"{pfx}_vsp_sb") sbTy vspSb
    let origC ← addDefC (ns ++ Name.mkSimple s!"{pfx}_orig_sb") sbTy origSb
    let hPkgEq ← mkPkgSbEqZ ns pfx pkgName pkg pkgSb
    let sliceMww (lo hi : Nat) := Tier1.PostKit.mkSbLit (mwwBA.extract lo hi)
    let sliceEmap (lo hi : Nat) := Tier1.PostKit.mkSbLit (emapBA.extract lo hi)
    let sliceOrig (lo hi : Nat) := Tier1.PostKit.mkSbLit (origBA.extract lo hi)
    let nFns := rdU32BAZ mwwBA 4; let nFr := rdU32BAZ mwwBA 8; let nSl := rdU32BAZ mwwBA 12
    let nSL := rdU32BAZ mwwBA 16; let nAux := rdU32BAZ mwwBA 20
    let rootFrOff := mwwFrameMetaOff nFns + 8 * (nFr - 1)
    let rootBase := rdU32BAZ mwwBA (rootFrOff + 4)
    let rootSlOff := mwwSlotMetaOff nFns nFr + 12 * rootBase
    let rootInLitOff := rdU32BAZ mwwBA rootSlOff
    let piOff := mwwSlotLitsOff nFns nFr nSl + 4 * rootInLitOff
    let stOff := piOff + 4 * In.size
    let stEnd := stOff + 4 * State.size
    let poOff := mwwPoIdxOff nFns nFr nSl nSL nAux
    let rmOff := mwwRmapOff nFns nFr nSl nSL nAux Out.size
    let wHdr40 := sliceMww 0 40; let wRest0 := sliceMww 40 mwwBA.size
    let hWHdrSp := mkSbConcatEqZ wHdr40 wRest0 wordWitSb
    let mkHdrRd (o : Nat) := mkApp (mkConst ``UInt32.toNat)
      (mkApp2 (mkConst ``rdU32At) (mkApp (mkConst ``SizedBytes.toList) wHdr40) (mkNatLit o))
    let hWordHdr ← addThmC (ns ++ Name.mkSimple s!"_chk_{pfx}_whdr")
      (← inferType (mkAppN (mkConst ``mwwHdr_of_split_gen)
        #[outSzE, stSzE, outSzE, wHdr40, wRest0, wordWitSb,
          Tier1.PostKit.mkSbValidProof wHdr40, Tier1.PostKit.mkSbValidProof wRest0, hWHdrSp,
          ← mkDecideProof (← mkLe (mkNatLit 40) (mkApp (mkConst ``SizedBytes.len) wHdr40)),
          Tier1.PostKit.mkDefEqRefl natTy (mkHdrRd 24) outSzE,
          Tier1.PostKit.mkDefEqRefl natTy (mkHdrRd 28) stSzE,
          Tier1.PostKit.mkDefEqRefl natTy (mkHdrRd 32) stSzE,
          Tier1.PostKit.mkDefEqRefl natTy (mkHdrRd 36) outSzE]))
      (mkAppN (mkConst ``mwwHdr_of_split_gen)
        #[outSzE, stSzE, outSzE, wHdr40, wRest0, wordWitSb,
          Tier1.PostKit.mkSbValidProof wHdr40, Tier1.PostKit.mkSbValidProof wRest0, hWHdrSp,
          ← mkDecideProof (← mkLe (mkNatLit 40) (mkApp (mkConst ``SizedBytes.len) wHdr40)),
          Tier1.PostKit.mkDefEqRefl natTy (mkHdrRd 24) outSzE,
          Tier1.PostKit.mkDefEqRefl natTy (mkHdrRd 28) stSzE,
          Tier1.PostKit.mkDefEqRefl natTy (mkHdrRd 32) stSzE,
          Tier1.PostKit.mkDefEqRefl natTy (mkHdrRd 36) outSzE])
    let oHdr20 := sliceOrig 0 20; let oBody := sliceOrig 20 origBA.size
    let hOSp := mkSbConcatEqZ oHdr20 oBody origSb
    let hOrigA ← do
      let rd8 := mkApp (mkConst ``UInt32.toNat)
        (mkApp2 (mkConst ``rdU32At) (mkApp (mkConst ``SizedBytes.toList) oHdr20) (mkNatLit 8))
      let hGe ← mkDecideProof (← mkLe (← mkAdd inSzE stSzE) rd8)
      let hEq8 := mkAppN (mkConst ``rdU32At_sbConcat_left)
        #[oHdr20, oBody, origSb, mkNatLit 8, Tier1.PostKit.mkSbValidProof oHdr20,
          Tier1.PostKit.mkSbValidProof oBody, hOSp,
          ← mkDecideProof (← mkLe (mkNatLit 12) (mkApp (mkConst ``SizedBytes.len) oHdr20))]
      let leLam ← withLocalDeclD `x natTy fun xF => do
        mkLambdaFVars #[xF] (← mkLe (← mkAdd inSzE stSzE) xF)
      let p ← mkEqMPR (← mkCongrArg leLam (← mkCongrArg (mkConst ``UInt32.toNat) hEq8)) hGe
      addThmC (ns ++ Name.mkSimple s!"_chk_{pfx}_origA") (← inferType p) p
    let eNPi := rdU32BAZ emapBA 8
    let eHdr24 := sliceEmap 0 24; let eRest0 := sliceEmap 24 emapBA.size
    let hEmapSp0 := mkSbConcatEqZ eHdr24 eRest0 emapSb
    let hEmapNPi ← mkEmapRdWordEqZ emapSb eHdr24 eRest0 hEmapSp0 2 eNPi
    let hEmapDims ← do
      let p ← mkAppM ``And.intro
        #[← mkEmapRdWordEqZ emapSb eHdr24 eRest0 hEmapSp0 3 State.size,
          ← mkEmapRdWordEqZ emapSb eHdr24 eRest0 hEmapSp0 4 Out.size]
      addThmC (ns ++ Name.mkSimple s!"_chk_{pfx}_edims") (← inferType p) p
    let hW4 ← mkMwwWordEqZ mwwBA wordWitSb wHdr40 wRest0 hWHdrSp 4 nFns
    let hW8 ← mkMwwWordEqZ mwwBA wordWitSb wHdr40 wRest0 hWHdrSp 8 nFr
    let hW12 ← mkMwwWordEqZ mwwBA wordWitSb wHdr40 wRest0 hWHdrSp 12 nSl
    let hW16 ← mkMwwWordEqZ mwwBA wordWitSb wHdr40 wRest0 hWHdrSp 16 nSL
    let hW20 ← mkMwwWordEqZ mwwBA wordWitSb wHdr40 wRest0 hWHdrSp 20 nAux
    let hW24 ← mkMwwWordEqZ mwwBA wordWitSb wHdr40 wRest0 hWHdrSp 24 Out.size
    let hRootBase ← mkMwwWordEqZ mwwBA wordWitSb wHdr40 wRest0 hWHdrSp (rootFrOff + 4) rootBase
    let hRootInOff ← mkMwwWordEqZ mwwBA wordWitSb wHdr40 wRest0 hWHdrSp rootSlOff rootInLitOff
    let hFrOff := Tier1.PostKit.mkDefEqRefl natTy
      (← mkAdd (← mkAdd (mkApp (mkConst ``mwwFrameMetaOff) (mkNatLit nFns))
        (← mkMul (mkNatLit 8) (← mkSub (mkNatLit nFr) (mkNatLit 1)))) (mkNatLit 4))
      (mkNatLit (rootFrOff + 4))
    let hSlOff := Tier1.PostKit.mkDefEqRefl natTy
      (← mkAdd (mkApp2 (mkConst ``mwwSlotMetaOff) (mkNatLit nFns) (mkNatLit nFr))
        (← mkMul (mkNatLit 12) (mkNatLit rootBase)))
      (mkNatLit rootSlOff)
    let wPrePi := sliceMww 0 piOff; let wPi := sliceMww piOff stOff
    let wPostPi := sliceMww stOff mwwBA.size
    let wPreSt := sliceMww 0 stOff; let wSt := sliceMww stOff stEnd
    let wPostSt := sliceMww stEnd mwwBA.size
    let wPrePo := sliceMww 0 poOff; let wPo := sliceMww poOff rmOff
    let wPreRm := sliceMww 0 rmOff; let wRm := sliceMww rmOff mwwBA.size
    let hPiOff := mkAppN (mkConst ``mwwPiOff_of_words)
      #[wordWitSb, mkNatLit nFns, mkNatLit nFr, mkNatLit nSl, mkNatLit (rootFrOff + 4),
        mkNatLit rootBase, mkNatLit rootSlOff, mkNatLit rootInLitOff,
        mkApp (mkConst ``SizedBytes.len) wPrePi, hW4, hW8, hW12, hFrOff, hRootBase, hSlOff,
        hRootInOff, Tier1.PostKit.mkDefEqRefl natTy
          (← mkAdd (mkApp3 (mkConst ``mwwSlotLitsOff) (mkNatLit nFns) (mkNatLit nFr) (mkNatLit nSl))
            (← mkMul (mkNatLit 4) (mkNatLit rootInLitOff)))
          (mkApp (mkConst ``SizedBytes.len) wPrePi)]
    let hStOff := mkAppN (mkConst ``mwwStOff_of_words_gen)
      #[inSzE, wordWitSb, mkNatLit nFns, mkNatLit nFr, mkNatLit nSl, mkNatLit (rootFrOff + 4),
        mkNatLit rootBase, mkNatLit rootSlOff, mkNatLit rootInLitOff,
        mkApp (mkConst ``SizedBytes.len) wPreSt, hW4, hW8, hW12, hFrOff, hRootBase, hSlOff,
        hRootInOff, Tier1.PostKit.mkDefEqRefl natTy
          (← mkAdd (mkApp3 (mkConst ``mwwSlotLitsOff) (mkNatLit nFns) (mkNatLit nFr) (mkNatLit nSl))
            (← mkMul (mkNatLit 4) (← mkAdd (mkNatLit rootInLitOff) inSzE)))
          (mkApp (mkConst ``SizedBytes.len) wPreSt)]
    let hPoOff := mkAppN (mkConst ``mwwPoOff_of_words)
      #[wordWitSb, mkNatLit nFns, mkNatLit nFr, mkNatLit nSl, mkNatLit nSL, mkNatLit nAux,
        mkApp (mkConst ``SizedBytes.len) wPrePo, hW4, hW8, hW12, hW16, hW20,
        Tier1.PostKit.mkDefEqRefl natTy
          (mkAppN (mkConst ``mwwPoIdxOff) #[mkNatLit nFns, mkNatLit nFr, mkNatLit nSl,
            mkNatLit nSL, mkNatLit nAux]) (mkApp (mkConst ``SizedBytes.len) wPrePo)]
    let hRmOff := mkAppN (mkConst ``mwwRmOff_of_words)
      #[wordWitSb, mkNatLit nFns, mkNatLit nFr, mkNatLit nSl, mkNatLit nSL, mkNatLit nAux,
        mkNatLit Out.size, mkApp (mkConst ``SizedBytes.len) wPreRm, hW4, hW8, hW12, hW16, hW20,
        hW24, Tier1.PostKit.mkDefEqRefl natTy
          (mkAppN (mkConst ``mwwRmapOff) #[mkNatLit nFns, mkNatLit nFr, mkNatLit nSl,
            mkNatLit nSL, mkNatLit nAux, mkNatLit Out.size])
          (mkApp (mkConst ``SizedBytes.len) wPreRm)]
    let hMwwInPi ← do
      let pred ← withLocalDeclD `k natTy fun kF => withLocalDeclD `w (mkConst ``UInt32) fun wF => do
        mkLambdaFVars #[kF, wF] (← mkAppM ``BEq.beq #[wF, mkApp (mkConst ``idPiLit) kF])
      let p := mkAppN (mkConst ``mwwRootInPi_of_slice_gen)
        #[inSzE, mkConst ``idPiLit, wordWitSb, wPrePi, wPi, wPostPi,
          Tier1.PostKit.mkSbValidProof wPrePi, Tier1.PostKit.mkSbValidProof wPi,
          Tier1.PostKit.mkSbValidProof wPostPi, mkSbConcat3EqZ wPrePi wPi wPostPi wordWitSb, hPiOff,
          ← mkDecideProof (← mkLe (← mkMul (mkNatLit 4) inSzE)
            (mkApp (mkConst ``SizedBytes.len) wPi)),
          mkBoolRefl (mkAppN (mkConst ``checkSbWords) #[wPi, pred, mkNatLit 0, inSzE])]
      addThmC (ns ++ Name.mkSimple s!"_chk_{pfx}_mwwPi") (← inferType p) p
    let hMwwInSt ← do
      let pred ← withLocalDeclD `g natTy fun gF => withLocalDeclD `w (mkConst ``UInt32) fun wF => do
        let litG := mkApp (mkConst ``UInt32.ofNat)
          (← mkMul (mkNatLit 2) (← mkAdd (← mkAdd inSzE (mkNatLit 1)) gF))
        mkLambdaFVars #[gF, wF] (← mkAppM ``BEq.beq #[wF, litG])
      let p := mkAppN (mkConst ``mwwRootInSt_of_slice_gen)
        #[inSzE, stSzE, wordWitSb, wPreSt, wSt, wPostSt,
          Tier1.PostKit.mkSbValidProof wPreSt, Tier1.PostKit.mkSbValidProof wSt,
          Tier1.PostKit.mkSbValidProof wPostSt, mkSbConcat3EqZ wPreSt wSt wPostSt wordWitSb, hStOff,
          ← mkDecideProof (← mkLe (← mkMul (mkNatLit 4) stSzE)
            (mkApp (mkConst ``SizedBytes.len) wSt)),
          mkBoolRefl (mkAppN (mkConst ``checkSbWords) #[wSt, pred, mkNatLit 0, stSzE])]
      addThmC (ns ++ Name.mkSimple s!"_chk_{pfx}_mwwSt") (← inferType p) p
    let idNat ← withLocalDeclD `j natTy fun jF => mkLambdaFVars #[jF] jF
    let hPoIdxEq ← do
      let pred ← withLocalDeclD `j natTy fun jF => withLocalDeclD `w (mkConst ``UInt32) fun wF => do
        mkLambdaFVars #[jF, wF] (← mkAppM ``BEq.beq #[mkApp (mkConst ``UInt32.toNat) wF, jF])
      let p := mkAppN (mkConst ``mwwPoIdx_of_slice_gen)
        #[outSzE, idNat, wordWitSb, wPrePo, wPo, wRm,
          Tier1.PostKit.mkSbValidProof wPrePo, Tier1.PostKit.mkSbValidProof wPo,
          Tier1.PostKit.mkSbValidProof wRm, mkSbConcat3EqZ wPrePo wPo wRm wordWitSb, hPoOff,
          ← mkDecideProof (← mkLe (← mkMul (mkNatLit 4) outSzE)
            (mkApp (mkConst ``SizedBytes.len) wPo)),
          mkBoolRefl (mkAppN (mkConst ``checkSbWords) #[wPo, pred, mkNatLit 0, outSzE])]
      addThmC (ns ++ Name.mkSimple s!"_chk_{pfx}_mwwPo") (← inferType p) p
    let invZero := mkNatLit 0
    let hRmapAgree ← do
      let pred ← withLocalDeclD `u natTy fun uF => withLocalDeclD `w (mkConst ``UInt32) fun wF => do
        let sh ← mkAppM ``HShiftRight.hShiftRight #[wF, mkApp (mkConst ``UInt32.ofNat) (mkNatLit 1)]
        let c1 ← mkAppM ``BEq.beq #[mkApp (mkConst ``UInt32.toNat) sh,
          mkApp2 (mkConst ``PackedPerm16k.get) fwdC uF]
        let lo ← mkAppM ``HAnd.hAnd #[wF, mkApp (mkConst ``UInt32.ofNat) (mkNatLit 1)]
        let c2 ← mkAppM ``BEq.beq
          #[← mkAppM ``bne #[lo, mkApp (mkConst ``UInt32.ofNat) (mkNatLit 0)],
            mkApp2 (mkConst ``Nat.testBit) invZero uF]
        mkLambdaFVars #[uF, wF] (mkApp2 (mkConst ``and) c1 c2)
      let p := mkAppN (mkConst ``mwwRmap_of_slice_gen)
        #[stSzE, wordWitSb, wPreRm, wRm, fwdC, invC, hPermC, invZero,
          Tier1.PostKit.mkSbValidProof wPreRm, Tier1.PostKit.mkSbValidProof wRm,
          mkSbConcatEqZ wPreRm wRm wordWitSb, hRmOff,
          ← mkDecideProof (← mkLe (← mkMul (mkNatLit 4) stSzE)
            (mkApp (mkConst ``SizedBytes.len) wRm)),
          mkBoolRefl (mkAppN (mkConst ``checkSbWords) #[wRm, pred, mkNatLit 0, stSzE])]
      addThmC (ns ++ Name.mkSimple s!"_chk_{pfx}_mwwRm") (← inferType p) p
    let ePi := sliceEmap 24 (24 + 4 * eNPi); let ePostPi := sliceEmap (24 + 4 * eNPi) emapBA.size
    let ePreFl := sliceEmap 0 (24 + 4 * eNPi)
    let eFl := sliceEmap (24 + 4 * eNPi) (24 + 4 * (eNPi + State.size))
    let ePostFl := sliceEmap (24 + 4 * (eNPi + State.size)) emapBA.size
    let hEmapPiBnd ← do
      let pred ← withLocalDeclD `i natTy fun iF => withLocalDeclD `w (mkConst ``UInt32) fun wF => do
        let c1 ← mkAppM ``BEq.beq #[wF, mkApp (mkConst ``UInt32.ofNat) (mkNatLit 0xFFFFFFFF)]
        let sh ← mkAppM ``HShiftRight.hShiftRight #[wF, mkApp (mkConst ``UInt32.ofNat) (mkNatLit 1)]
        let c2 ← mkDecide (← mkLe (mkApp (mkConst ``UInt32.toNat) sh) inSzE)
        mkLambdaFVars #[iF, wF] (mkApp2 (mkConst ``or) c1 c2)
      let p := mkAppN (mkConst ``emapPiBnd_of_slice_gen)
        #[inSzE, emapSb, eHdr24, ePi, ePostPi, mkNatLit eNPi,
          Tier1.PostKit.mkSbValidProof eHdr24, Tier1.PostKit.mkSbValidProof ePi,
          Tier1.PostKit.mkSbValidProof ePostPi, mkSbConcat3EqZ eHdr24 ePi ePostPi emapSb,
          Tier1.PostKit.mkDefEqRefl natTy (mkApp (mkConst ``SizedBytes.len) eHdr24) (mkNatLit 24),
          hEmapNPi,
          ← mkDecideProof (← mkLe (mkNatLit (4 * eNPi)) (mkApp (mkConst ``SizedBytes.len) ePi)),
          mkBoolRefl (mkAppN (mkConst ``checkSbWords) #[ePi, pred, mkNatLit 0, mkNatLit eNPi])]
      addThmC (ns ++ Name.mkSimple s!"_chk_{pfx}_emapPi") (← inferType p) p
    let hEmapFlop ← do
      let pred ← withLocalDeclD `u natTy fun uF => withLocalDeclD `w (mkConst ``UInt32) fun wF => do
        let base := mkApp (mkConst ``UInt32.ofNat) (← mkMul (mkNatLit 2)
          (← mkAdd (← mkAdd inSzE (mkNatLit 1)) (mkApp2 (mkConst ``PackedPerm16k.get) fwdC uF)))
        let invU ← mkAppM ``ite
          #[← mkEq (mkApp2 (mkConst ``Nat.testBit) invZero uF) (mkConst ``Bool.true),
            mkApp (mkConst ``UInt32.ofNat) (mkNatLit 1),
            mkApp (mkConst ``UInt32.ofNat) (mkNatLit 0)]
        mkLambdaFVars #[uF, wF] (← mkAppM ``BEq.beq #[wF, ← mkAppM ``HXor.hXor #[base, invU]])
      let p := mkAppN (mkConst ``emapFlop_of_slice_gen)
        #[inSzE, stSzE, emapSb, ePreFl, eFl, ePostFl, mkNatLit eNPi, fwdC, invC, hPermC, invZero,
          Tier1.PostKit.mkSbValidProof ePreFl, Tier1.PostKit.mkSbValidProof eFl,
          Tier1.PostKit.mkSbValidProof ePostFl, mkSbConcat3EqZ ePreFl eFl ePostFl emapSb, hEmapNPi,
          Tier1.PostKit.mkDefEqRefl natTy (mkApp (mkConst ``SizedBytes.len) ePreFl)
            (← mkMul (mkNatLit 4) (mkApp (mkConst ``offEmapFlop) (mkNatLit eNPi))),
          ← mkDecideProof (← mkLe (← mkMul (mkNatLit 4) stSzE)
            (mkApp (mkConst ``SizedBytes.len) eFl)),
          mkBoolRefl (mkAppN (mkConst ``checkSbWords) #[eFl, pred, mkNatLit 0, stSzE])]
      addThmC (ns ++ Name.mkSimple s!"_chk_{pfx}_emapFl") (← inferType p) p
    let h32Prf ← mkDecideProof
      (← mkLt (← mkMul (mkNatLit 2) (← mkAdd (← mkAdd inSzE (mkNatLit 1)) stSzE))
        (← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit 32]))
    let shaC := mkConst (ns ++ Name.mkSimple s!"{pfx}_sha256_verified")
    let expShaE := mkApp (mkConst ``hexToBytes32) (mkStrLit pin.sha256Hex)
    let zgPrf := mkAppN (mkConst ``oss_zero_gap_bijective_live)
      #[inE, stE, outE, modE, modWfE, mkConst pkgName, certE, fwdC, invC, hPermC, h32Prf, expShaE,
        nlC, elabC, pkgSb, origC, hintsSb, emapC, vspC, wordWitSb,
        mwParts.outsE, elParts.outsE, emParts.outsE, vsParts.outsE, ccParts.outsE,
        hPkgEq, hModWordPost, hElabPost, hEmapPost, hVspPost, hCecPost, shaC,
        hWordHdr, hEmapDims, hOrigA, hMwwInPi, hMwwInSt, hEmapPiBnd, hEmapFlop,
        hRmapAgree, hPoIdxEq]
    let _ ← addThmC (ns ++ Name.mkSimple s!"{pfx}_zero_gap_verified") (← inferType zgPrf) zgPrf
    pure (origSb, origC)
  if withMutant then emitLinkedMutantX64 ns pfx procE origProb origBA origSb origC
  let tEnd ← IO.monoMsNow
  let mutStr := if withMutant then " + LINKED MUTANT SAT rc=10" else ""
  IO.println s!"OssBusZeroGap [{pfx}]: PASS CLOSED ZERO-GAP UNSAT rc=20{mutStr} | \
{gImpl.L} FF, miter(G={origProb.orig.nodes.size},O={origProb.outs.length},merges={nMerges},\
maxCone={maxCone}) | prep={tPrep - t0}ms jit={tCec - tPrep}ms tail={tEnd - tCec}ms"

/-- Build the projected (`nFF ≤ State.size`) `origProb`, `mwwBA`, `emapBA` bundle cleanly. -/
private def buildProjectedMiterBA (pkg : ModWordPkg) (w : ElabAigWire) (gImpl : AigerSeq)
    (inSz stSz outSz : Nat) (rm : RMap) (projArr : Array Nat) :
    Except String (CecProb × ByteArray × ByteArray) := do
  let nFF := gImpl.L
  let nPiCec := inSz + nFF + stSz
  let mut rootInLits : Array UInt32 := Array.mkEmpty (inSz + stSz)
  for k in [0:inSz] do rootInLits := rootInLits.push (UInt32.ofNat (2 * (k + 1)))
  for g in [0:stSz] do
    let lit : UInt32 := match rm.entries.getD g .free with
      | .goldBit u false => UInt32.ofNat (2 * (inSz + 1 + u))
      | .goldBit u true => UInt32.ofNat (2 * (inSz + 1 + u)) ^^^ 1
      | .constVal false => 0
      | .constVal true => 1
      | .free => UInt32.ofNat (2 * (inSz + 1 + nFF + g))
    rootInLits := rootInLits.push lit
  let poIdxs := Array.range outSz
  let rmapBind : Array UInt32 := projArr.map fun g => UInt32.ofNat (2 * g)
  -- First pass: compile Gold left-half to learn `nGoldGates`
  let (goldProb, _, _, _) ← buildModWordToMiterWitnessBA pkg nPiCec stSz outSz
    rootInLits poIdxs rmapBind #[] none
  let nGoldG := goldProb.orig.nodes.size
  let origBase := nPiCec + 1
  let mapImplLit (l : UInt32) : UInt32 :=
    if l < 2 then l
    else
      let v := (l >>> 1).toNat
      let pol := l &&& 1
      if v ≤ inSz + nFF then l
      else
        let idx := v - (inSz + nFF + 1)
        UInt32.ofNat (2 * (origBase + nGoldG + idx)) ^^^ pol
  let extraAnds : Array (UInt32 × UInt32) :=
    gImpl.ands.map fun (a, b) => (mapImplLit a, mapImplLit b)
  let mut rhsOuts : Array UInt32 := Array.mkEmpty (outSz + nFF)
  for j in [0:outSz] do rhsOuts := rhsOuts.push (mapImplLit (gImpl.outs.getD j 0))
  for u in [0:nFF] do rhsOuts := rhsOuts.push (mapImplLit (gImpl.latchNext.getD u 0))
  let (origProb, _, _, mwwBA) ← buildModWordToMiterWitnessBA pkg nPiCec stSz outSz
    rootInLits poIdxs rmapBind extraAnds (some rhsOuts)
  let piMap : Array UInt32 := Array.ofFn (n := inSz) fun i => UInt32.ofNat (2 * (i.val + 1))
  let flopMap : Array UInt32 := Array.ofFn (n := nFF) fun u => UInt32.ofNat (2 * (inSz + 1 + u.val))
  let (_, emapBA) := emitElabToMiterDirectBA w origProb piMap flopMap poIdxs nGoldG
  .ok (origProb, mwwBA, emapBA)

/-- **Zero-Gap Native x86-64 Projected Netlist Certifier (`certifyProjectedZeroGapNativeX64`):**
Executes all 5 verified x86-64 JIT checkers for a Yosys-projected (`nFF ≤ State.size`) netlist
(`axil_cdc` `322`/`330` FF and `oss_bio_chan` `2,607`/`2,842` FF), declaring **100% CLOSED,
ZERO-OPEN-HYPOTHESIS** `<ns>.<pfx>_sha256_verified`, `<ns>.<pfx>_proj_bd`,
`<ns>.<pfx>_zero_gap_verified`, and `<ns>.<pfx>_mutant_nonequiv`! -/
def certifyProjectedZeroGapNativeX64 {In State Out : QType} {pkg : ModWordPkg}
    (ns : Name) (pfx fileName top : String) (multiClk : Bool)
    (inE stE outE modE modWfE certE stateInvE invPresE : Lean.Expr)
    (isConst0E mergedTgtE hConst0E hMergedE : Lean.Expr)
    (pkgName : Name) (qMod : QSeqModule In State Out) (_cert : OssModWordCert pkg qMod)
    (mapTick : String → ClockPolarity → Except String (List String))
    (mapPi : String → Nat → Except String (Option (List String × Nat)))
    (mapPo : List String → Nat → Except String (String × Nat))
    (buildRMap : Std.HashMap (String × Nat) Nat → Array (List String × Nat) → Except String RMap)
    (isPrimaryBit : Nat → Bool)
    (withMutant : Bool := true) : MetaM Unit := do
  let t0 ← IO.monoMsNow
  let (nlBytes, pin) ← readAndAttestSha256 ns pfx fileName
  let d ← IO.ofExcept <| parseDesign (String.fromUTF8! nlBytes)
  let some m := d.modules.find? (·.name == top) | throwError "missing module {top}"
  let (piKeys, poKeys) ← IO.ofExcept <| collectPortBitKeys m
  let (nlRaw, rpt) ← IO.ofExcept <|
    if multiClk then elaborateModuleMultiClock m genericCellLib
    else elaborateModule m genericCellLib
  let domains := if multiClk then nlRaw.clockDomains else #[]
  let nl ← IO.ofExcept <|
    reorderElabGeneric In Out nlRaw piKeys poKeys domains multiClk mapTick mapPi mapPo
  let (gImpl, elagWire) ← IO.ofExcept <| emitElabAigWitness nl
  let nFF := gImpl.L
  let rm ← IO.ofExcept <| buildRMap (buildQBitMap rpt) (flattenLeafBitPathsArr State)
  let mut projArr : Array Nat := Array.replicate nFF State.size
  for g in [0:State.size] do
    if isPrimaryBit g then
      match rm.entries.getD g .free with
      | .goldBit u false =>
        if u < nFF && projArr[u]! == State.size then projArr := projArr.set! u g
      | _ => pure ()
  for u in [0:nFF] do
    if projArr[u]! ≥ State.size then
      throwError "{pfx}: missing primary Gold bit for Impl flop {u}"
  let projFwd := PackedPerm16k.ofArray projArr
  let elabWireBA := fastEncodeElabAigWireBA elagWire
  let vspBA ← IO.ofExcept <| emitElabVerilogSpanWitnessBA nlBytes nl elagWire elabWireBA
  let pkgBA := encodeModWordPkgBA pkg
  let (origProb, mwwBA, emapBA) ← IO.ofExcept <|
    buildProjectedMiterBA pkg elagWire gImpl In.size State.size Out.size rm projArr
  let origBA := encodeCecProbBA origProb
  let (hintsBA, nMerges, maxCone) := buildOutputFraigHintsBA origProb
  let tPrep ← IO.monoMsNow
  let (resW, hModWordPost) ← Core.withCurrHeartbeats <|
    LeanQbe.Attest.runExec (mkConst ``modWordToMiterCheckProc) #[pkgBA, origBA, mwwBA] {}
  unless resW.rc == 1 do throwError "{pfx}: modWordToMiterCheckProc rc={resW.rc}"
  let (resE, hElabPost) ← Core.withCurrHeartbeats <|
    LeanQbe.Attest.runExec (mkConst ``elabAigCheckProc) #[elabWireBA] {}
  unless resE.rc == 1 do throwError "{pfx}: elabAigCheckProc rc={resE.rc}"
  let (resM, hEmapPost) ← Core.withCurrHeartbeats <|
    LeanQbe.Attest.runExec (mkConst ``elabToMiterCheckProc) #[elabWireBA, origBA, emapBA] {}
  unless resM.rc == 1 do throwError "{pfx}: elabToMiterCheckProc rc={resM.rc}"
  let (resV, hVspPost) ← Core.withCurrHeartbeats <|
    LeanQbe.Attest.runExec (mkConst ``verilogSpanCheckProc) #[nlBytes, elabWireBA, vspBA] {}
  unless resV.rc == 1 do throwError "{pfx}: verilogSpanCheckProc rc={resV.rc}"
  let procE := mkApp (mkConst ``cecProc) (mkNatLit cecWorkCapOss)
  let (resC, hCecPost) ← Core.withCurrHeartbeats <|
    LeanQbe.Attest.runExec procE #[origBA, hintsBA] {}
  unless resC.rc == 20 do
    throwError "{pfx}: cecProc rc={resC.rc} (merges={nMerges}, maxCone={maxCone})"
  let tCec ← IO.monoMsNow
  let (origSb, origC) ← Core.withCurrHeartbeats do
    let natTy := mkConst ``Nat
    let inSzE := mkApp (mkConst ``QType.size) inE
    let stSzE := mkApp (mkConst ``QType.size) stE
    let outSzE := mkApp (mkConst ``QType.size) outE
    let nFFE := mkNatLit nFF
    let projFwdC ← addDefC (ns ++ Name.mkSimple s!"{pfx}_proj_fwd") (mkConst ``PackedPerm16k)
      (mkPackedPermE projFwd)
    let hProjBdC ← addThmC (ns ++ Name.mkSimple s!"{pfx}_proj_bd")
      (← mkEq (mkApp3 (mkConst ``checkPackedLt) nFFE stSzE projFwdC) (mkConst ``Bool.true))
      (mkBoolRefl (mkApp3 (mkConst ``checkPackedLt) nFFE stSzE projFwdC))
    let mwParts ← Tier1.PostKit.destructNativePost hModWordPost 3
    let elParts ← Tier1.PostKit.destructNativePost hElabPost 1
    let emParts ← Tier1.PostKit.destructNativePost hEmapPost 3
    let vsParts ← Tier1.PostKit.destructNativePost hVspPost 3
    let ccParts ← Tier1.PostKit.destructNativePost hCecPost 2
    let pkgSb := mwParts.inSbs[0]!; let origSb := mwParts.inSbs[1]!
    let wordWitSb := mwParts.inSbs[2]!
    let elabSb := elParts.inSbs[0]!; let emapSb := emParts.inSbs[2]!
    let vspSb := vsParts.inSbs[2]!
    let hintsSb := ccParts.inSbs[1]!
    let nlC := mkConst (ns ++ Name.mkSimple s!"{pfx}_bytes")
    let sbTy := mkConst ``SizedBytes
    let elabC ← addDefC (ns ++ Name.mkSimple s!"{pfx}_elab_sb") sbTy elabSb
    let emapC ← addDefC (ns ++ Name.mkSimple s!"{pfx}_emap_sb") sbTy emapSb
    let vspC ← addDefC (ns ++ Name.mkSimple s!"{pfx}_vsp_sb") sbTy vspSb
    let origC ← addDefC (ns ++ Name.mkSimple s!"{pfx}_orig_sb") sbTy origSb
    let hPkgEq ← mkPkgSbEqZ ns pfx pkgName pkg pkgSb
    let sliceMww (lo hi : Nat) := Tier1.PostKit.mkSbLit (mwwBA.extract lo hi)
    let sliceEmap (lo hi : Nat) := Tier1.PostKit.mkSbLit (emapBA.extract lo hi)
    let sliceOrig (lo hi : Nat) := Tier1.PostKit.mkSbLit (origBA.extract lo hi)
    let nFns := rdU32BAZ mwwBA 4; let nFr := rdU32BAZ mwwBA 8; let nSl := rdU32BAZ mwwBA 12
    let nSL := rdU32BAZ mwwBA 16; let nAux := rdU32BAZ mwwBA 20
    let rootFrOff := mwwFrameMetaOff nFns + 8 * (nFr - 1)
    let rootBase := rdU32BAZ mwwBA (rootFrOff + 4)
    let rootSlOff := mwwSlotMetaOff nFns nFr + 12 * rootBase
    let rootInLitOff := rdU32BAZ mwwBA rootSlOff
    let piOff := mwwSlotLitsOff nFns nFr nSl + 4 * rootInLitOff
    let stOff := piOff + 4 * In.size
    let stEnd := stOff + 4 * State.size
    let poOff := mwwPoIdxOff nFns nFr nSl nSL nAux
    let rmOff := mwwRmapOff nFns nFr nSl nSL nAux Out.size
    let wHdr40 := sliceMww 0 40; let wRest0 := sliceMww 40 mwwBA.size
    let hWHdrSp := mkSbConcatEqZ wHdr40 wRest0 wordWitSb
    let mkHdrRd (o : Nat) := mkApp (mkConst ``UInt32.toNat)
      (mkApp2 (mkConst ``rdU32At) (mkApp (mkConst ``SizedBytes.toList) wHdr40) (mkNatLit o))
    let hWordHdr ← do
      let p := mkAppN (mkConst ``mwwHdr_proj_of_split)
        #[outSzE, nFFE, stSzE, outSzE, wHdr40, wRest0, wordWitSb,
          Tier1.PostKit.mkSbValidProof wHdr40, Tier1.PostKit.mkSbValidProof wRest0, hWHdrSp,
          ← mkDecideProof (← mkLe (mkNatLit 40) (mkApp (mkConst ``SizedBytes.len) wHdr40)),
          Tier1.PostKit.mkDefEqRefl natTy (mkHdrRd 24) outSzE,
          Tier1.PostKit.mkDefEqRefl natTy (mkHdrRd 28) nFFE,
          Tier1.PostKit.mkDefEqRefl natTy (mkHdrRd 32) stSzE,
          Tier1.PostKit.mkDefEqRefl natTy (mkHdrRd 36) outSzE]
      addThmC (ns ++ Name.mkSimple s!"_chk_{pfx}_whdr") (← inferType p) p
    let oHdr20 := sliceOrig 0 20; let oBody := sliceOrig 20 origBA.size
    let hOSp := mkSbConcatEqZ oHdr20 oBody origSb
    let hOrigA ← do
      let sumE ← mkAdd (← mkAdd inSzE nFFE) stSzE
      let rd8 := mkApp (mkConst ``UInt32.toNat)
        (mkApp2 (mkConst ``rdU32At) (mkApp (mkConst ``SizedBytes.toList) oHdr20) (mkNatLit 8))
      let hGe ← mkDecideProof (← mkLe sumE rd8)
      let hEq8 := mkAppN (mkConst ``rdU32At_sbConcat_left)
        #[oHdr20, oBody, origSb, mkNatLit 8, Tier1.PostKit.mkSbValidProof oHdr20,
          Tier1.PostKit.mkSbValidProof oBody, hOSp,
          ← mkDecideProof (← mkLe (mkNatLit 12) (mkApp (mkConst ``SizedBytes.len) oHdr20))]
      let leLam ← withLocalDeclD `x natTy fun xF => do
        mkLambdaFVars #[xF] (← mkLe sumE xF)
      let p ← mkEqMPR (← mkCongrArg leLam (← mkCongrArg (mkConst ``UInt32.toNat) hEq8)) hGe
      addThmC (ns ++ Name.mkSimple s!"_chk_{pfx}_origA") (← inferType p) p
    let eNPi := rdU32BAZ emapBA 8
    let eHdr24 := sliceEmap 0 24; let eRest0 := sliceEmap 24 emapBA.size
    let hEmapSp0 := mkSbConcatEqZ eHdr24 eRest0 emapSb
    let hEmapNPi ← mkEmapRdWordEqZ emapSb eHdr24 eRest0 hEmapSp0 2 eNPi
    let hEmapDims ← do
      let p ← mkAppM ``And.intro
        #[← mkEmapRdWordEqZ emapSb eHdr24 eRest0 hEmapSp0 3 nFF,
          ← mkEmapRdWordEqZ emapSb eHdr24 eRest0 hEmapSp0 4 Out.size]
      addThmC (ns ++ Name.mkSimple s!"_chk_{pfx}_edims") (← inferType p) p
    let hW4 ← mkMwwWordEqZ mwwBA wordWitSb wHdr40 wRest0 hWHdrSp 4 nFns
    let hW8 ← mkMwwWordEqZ mwwBA wordWitSb wHdr40 wRest0 hWHdrSp 8 nFr
    let hW12 ← mkMwwWordEqZ mwwBA wordWitSb wHdr40 wRest0 hWHdrSp 12 nSl
    let hW16 ← mkMwwWordEqZ mwwBA wordWitSb wHdr40 wRest0 hWHdrSp 16 nSL
    let hW20 ← mkMwwWordEqZ mwwBA wordWitSb wHdr40 wRest0 hWHdrSp 20 nAux
    let hW24 ← mkMwwWordEqZ mwwBA wordWitSb wHdr40 wRest0 hWHdrSp 24 Out.size
    let hRootBase ← mkMwwWordEqZ mwwBA wordWitSb wHdr40 wRest0 hWHdrSp (rootFrOff + 4) rootBase
    let hRootInOff ← mkMwwWordEqZ mwwBA wordWitSb wHdr40 wRest0 hWHdrSp rootSlOff rootInLitOff
    let hFrOff := Tier1.PostKit.mkDefEqRefl natTy
      (← mkAdd (← mkAdd (mkApp (mkConst ``mwwFrameMetaOff) (mkNatLit nFns))
        (← mkMul (mkNatLit 8) (← mkSub (mkNatLit nFr) (mkNatLit 1)))) (mkNatLit 4))
      (mkNatLit (rootFrOff + 4))
    let hSlOff := Tier1.PostKit.mkDefEqRefl natTy
      (← mkAdd (mkApp2 (mkConst ``mwwSlotMetaOff) (mkNatLit nFns) (mkNatLit nFr))
        (← mkMul (mkNatLit 12) (mkNatLit rootBase)))
      (mkNatLit rootSlOff)
    let wPrePi := sliceMww 0 piOff; let wPi := sliceMww piOff stOff
    let wPostPi := sliceMww stOff mwwBA.size
    let wPreSt := sliceMww 0 stOff; let wSt := sliceMww stOff stEnd
    let wPostSt := sliceMww stEnd mwwBA.size
    let wPrePo := sliceMww 0 poOff; let wPo := sliceMww poOff rmOff
    let wPreRm := sliceMww 0 rmOff; let wRm := sliceMww rmOff mwwBA.size
    let hPiOff := mkAppN (mkConst ``mwwPiOff_of_words)
      #[wordWitSb, mkNatLit nFns, mkNatLit nFr, mkNatLit nSl, mkNatLit (rootFrOff + 4),
        mkNatLit rootBase, mkNatLit rootSlOff, mkNatLit rootInLitOff,
        mkApp (mkConst ``SizedBytes.len) wPrePi, hW4, hW8, hW12, hFrOff, hRootBase, hSlOff,
        hRootInOff, Tier1.PostKit.mkDefEqRefl natTy
          (← mkAdd (mkApp3 (mkConst ``mwwSlotLitsOff) (mkNatLit nFns) (mkNatLit nFr) (mkNatLit nSl))
            (← mkMul (mkNatLit 4) (mkNatLit rootInLitOff)))
          (mkApp (mkConst ``SizedBytes.len) wPrePi)]
    let hStOff := mkAppN (mkConst ``mwwStOff_of_words_gen)
      #[inSzE, wordWitSb, mkNatLit nFns, mkNatLit nFr, mkNatLit nSl, mkNatLit (rootFrOff + 4),
        mkNatLit rootBase, mkNatLit rootSlOff, mkNatLit rootInLitOff,
        mkApp (mkConst ``SizedBytes.len) wPreSt, hW4, hW8, hW12, hFrOff, hRootBase, hSlOff,
        hRootInOff, Tier1.PostKit.mkDefEqRefl natTy
          (← mkAdd (mkApp3 (mkConst ``mwwSlotLitsOff) (mkNatLit nFns) (mkNatLit nFr) (mkNatLit nSl))
            (← mkMul (mkNatLit 4) (← mkAdd (mkNatLit rootInLitOff) inSzE)))
          (mkApp (mkConst ``SizedBytes.len) wPreSt)]
    let hPoOff := mkAppN (mkConst ``mwwPoOff_of_words)
      #[wordWitSb, mkNatLit nFns, mkNatLit nFr, mkNatLit nSl, mkNatLit nSL, mkNatLit nAux,
        mkApp (mkConst ``SizedBytes.len) wPrePo, hW4, hW8, hW12, hW16, hW20,
        Tier1.PostKit.mkDefEqRefl natTy
          (mkAppN (mkConst ``mwwPoIdxOff) #[mkNatLit nFns, mkNatLit nFr, mkNatLit nSl,
            mkNatLit nSL, mkNatLit nAux]) (mkApp (mkConst ``SizedBytes.len) wPrePo)]
    let hRmOff := mkAppN (mkConst ``mwwRmOff_of_words)
      #[wordWitSb, mkNatLit nFns, mkNatLit nFr, mkNatLit nSl, mkNatLit nSL, mkNatLit nAux,
        mkNatLit Out.size, mkApp (mkConst ``SizedBytes.len) wPreRm, hW4, hW8, hW12, hW16, hW20,
        hW24, Tier1.PostKit.mkDefEqRefl natTy
          (mkAppN (mkConst ``mwwRmapOff) #[mkNatLit nFns, mkNatLit nFr, mkNatLit nSl,
            mkNatLit nSL, mkNatLit nAux, mkNatLit Out.size])
          (mkApp (mkConst ``SizedBytes.len) wPreRm)]
    let hMwwInPi ← do
      let pred ← withLocalDeclD `k natTy fun kF => withLocalDeclD `w (mkConst ``UInt32) fun wF => do
        mkLambdaFVars #[kF, wF] (← mkAppM ``BEq.beq #[wF, mkApp (mkConst ``idPiLit) kF])
      let p := mkAppN (mkConst ``mwwRootInPi_of_slice_gen)
        #[inSzE, mkConst ``idPiLit, wordWitSb, wPrePi, wPi, wPostPi,
          Tier1.PostKit.mkSbValidProof wPrePi, Tier1.PostKit.mkSbValidProof wPi,
          Tier1.PostKit.mkSbValidProof wPostPi, mkSbConcat3EqZ wPrePi wPi wPostPi wordWitSb, hPiOff,
          ← mkDecideProof (← mkLe (← mkMul (mkNatLit 4) inSzE)
            (mkApp (mkConst ``SizedBytes.len) wPi)),
          mkBoolRefl (mkAppN (mkConst ``checkSbWords) #[wPi, pred, mkNatLit 0, inSzE])]
      addThmC (ns ++ Name.mkSimple s!"_chk_{pfx}_mwwPi") (← inferType p) p
    let hMwwInSt ← do
      let mergedTgtApp := mkApp mergedTgtE projFwdC
      let hMergedApp := mkApp2 hMergedE projFwdC hProjBdC
      let pred ← withLocalDeclD `g natTy fun gF => withLocalDeclD `w (mkConst ``UInt32) fun wF => do
        let c0Branch ← mkAppM ``BEq.beq #[wF, mkApp (mkConst ``UInt32.ofNat) (mkNatLit 0)]
        let someBranch ← withLocalDeclD `u natTy fun uF => do
          let litU := mkApp (mkConst ``UInt32.ofNat)
            (← mkMul (mkNatLit 2) (← mkAdd (← mkAdd inSzE (mkNatLit 1)) uF))
          mkLambdaFVars #[uF] (← mkAppM ``BEq.beq #[wF, litU])
        let freeLit := mkApp (mkConst ``UInt32.ofNat)
          (← mkMul (mkNatLit 2) (← mkAdd (← mkAdd (← mkAdd inSzE (mkNatLit 1)) nFFE) gF))
        let isFree ← mkAppM ``BEq.beq #[wF, freeLit]
        let sh ← mkAppM ``HShiftRight.hShiftRight #[wF, mkApp (mkConst ``UInt32.ofNat) (mkNatLit 1)]
        let uExpr ← mkSub (mkApp (mkConst ``UInt32.toNat) sh) (← mkAdd inSzE (mkNatLit 1))
        let litU := mkApp (mkConst ``UInt32.ofNat)
          (← mkMul (mkNatLit 2) (← mkAdd (← mkAdd inSzE (mkNatLit 1)) uExpr))
        let isLive := mkApp2 (mkConst ``and)
          (mkApp2 (mkConst ``and) (← mkDecide (← mkLt uExpr nFFE))
            (← mkAppM ``BEq.beq #[wF, litU]))
          (← mkAppM ``BEq.beq #[mkApp2 (mkConst ``PackedPerm16k.get) projFwdC uExpr, gF])
        let noneBranch := mkApp2 (mkConst ``or) isFree isLive
        let optMatch := mkAppN (mkConst ``Option.casesOn [.succ .zero, .zero])
          #[natTy, mkLambda `_ .default (mkApp (mkConst ``Option [.zero]) natTy) (mkConst ``Bool),
            mkApp mergedTgtApp gF, noneBranch, someBranch]
        let body ← mkAppM ``ite #[← mkEq (mkApp isConst0E gF) (mkConst ``Bool.true),
          c0Branch, optMatch]
        mkLambdaFVars #[gF, wF] body
      let p := mkAppN (mkConst ``mwwRootInSt_proj_of_slice)
        #[inE, stE, nFFE, stateInvE, projFwdC, hProjBdC, isConst0E, mergedTgtApp, hConst0E,
          hMergedApp, wordWitSb, wPreSt, wSt, wPostSt,
          Tier1.PostKit.mkSbValidProof wPreSt, Tier1.PostKit.mkSbValidProof wSt,
          Tier1.PostKit.mkSbValidProof wPostSt, mkSbConcat3EqZ wPreSt wSt wPostSt wordWitSb, hStOff,
          ← mkDecideProof (← mkLe (← mkMul (mkNatLit 4) stSzE)
            (mkApp (mkConst ``SizedBytes.len) wSt)),
          mkBoolRefl (mkAppN (mkConst ``checkSbWords) #[wSt, pred, mkNatLit 0, stSzE])]
      addThmC (ns ++ Name.mkSimple s!"_chk_{pfx}_mwwSt") (← inferType p) p
    let idNat ← withLocalDeclD `j natTy fun jF => mkLambdaFVars #[jF] jF
    let hPoIdxEq ← do
      let pred ← withLocalDeclD `j natTy fun jF => withLocalDeclD `w (mkConst ``UInt32) fun wF => do
        mkLambdaFVars #[jF, wF] (← mkAppM ``BEq.beq #[mkApp (mkConst ``UInt32.toNat) wF, jF])
      let p := mkAppN (mkConst ``mwwPoIdx_of_slice_gen)
        #[outSzE, idNat, wordWitSb, wPrePo, wPo, wRm,
          Tier1.PostKit.mkSbValidProof wPrePo, Tier1.PostKit.mkSbValidProof wPo,
          Tier1.PostKit.mkSbValidProof wRm, mkSbConcat3EqZ wPrePo wPo wRm wordWitSb, hPoOff,
          ← mkDecideProof (← mkLe (← mkMul (mkNatLit 4) outSzE)
            (mkApp (mkConst ``SizedBytes.len) wPo)),
          mkBoolRefl (mkAppN (mkConst ``checkSbWords) #[wPo, pred, mkNatLit 0, outSzE])]
      addThmC (ns ++ Name.mkSimple s!"_chk_{pfx}_mwwPo") (← inferType p) p
    let hRmapAgree ← do
      let pred ← withLocalDeclD `u natTy fun uF => withLocalDeclD `w (mkConst ``UInt32) fun wF => do
        let sh ← mkAppM ``HShiftRight.hShiftRight #[wF, mkApp (mkConst ``UInt32.ofNat) (mkNatLit 1)]
        let c1 ← mkAppM ``BEq.beq #[mkApp (mkConst ``UInt32.toNat) sh,
          mkApp2 (mkConst ``PackedPerm16k.get) projFwdC uF]
        let lo ← mkAppM ``HAnd.hAnd #[wF, mkApp (mkConst ``UInt32.ofNat) (mkNatLit 1)]
        let c2 ← mkAppM ``BEq.beq
          #[← mkAppM ``bne #[lo, mkApp (mkConst ``UInt32.ofNat) (mkNatLit 0)],
            mkConst ``Bool.false]
        mkLambdaFVars #[uF, wF] (mkApp2 (mkConst ``and) c1 c2)
      let p := mkAppN (mkConst ``mwwRmap_proj_of_slice)
        #[nFFE, stSzE, wordWitSb, wPreRm, wRm, projFwdC, hProjBdC,
          Tier1.PostKit.mkSbValidProof wPreRm, Tier1.PostKit.mkSbValidProof wRm,
          mkSbConcatEqZ wPreRm wRm wordWitSb, hRmOff,
          ← mkDecideProof (← mkLe (← mkMul (mkNatLit 4) nFFE)
            (mkApp (mkConst ``SizedBytes.len) wRm)),
          mkBoolRefl (mkAppN (mkConst ``checkSbWords) #[wRm, pred, mkNatLit 0, nFFE])]
      addThmC (ns ++ Name.mkSimple s!"_chk_{pfx}_mwwRm") (← inferType p) p
    let ePi := sliceEmap 24 (24 + 4 * eNPi); let ePostPi := sliceEmap (24 + 4 * eNPi) emapBA.size
    let ePreFl := sliceEmap 0 (24 + 4 * eNPi)
    let eFl := sliceEmap (24 + 4 * eNPi) (24 + 4 * (eNPi + nFF))
    let ePostFl := sliceEmap (24 + 4 * (eNPi + nFF)) emapBA.size
    let hEmapPiBnd ← do
      let pred ← withLocalDeclD `i natTy fun iF => withLocalDeclD `w (mkConst ``UInt32) fun wF => do
        let c1 ← mkAppM ``BEq.beq #[wF, mkApp (mkConst ``UInt32.ofNat) (mkNatLit 0xFFFFFFFF)]
        let sh ← mkAppM ``HShiftRight.hShiftRight #[wF, mkApp (mkConst ``UInt32.ofNat) (mkNatLit 1)]
        let c2 ← mkDecide (← mkLe (mkApp (mkConst ``UInt32.toNat) sh) inSzE)
        mkLambdaFVars #[iF, wF] (mkApp2 (mkConst ``or) c1 c2)
      let p := mkAppN (mkConst ``emapPiBnd_of_slice_gen)
        #[inSzE, emapSb, eHdr24, ePi, ePostPi, mkNatLit eNPi,
          Tier1.PostKit.mkSbValidProof eHdr24, Tier1.PostKit.mkSbValidProof ePi,
          Tier1.PostKit.mkSbValidProof ePostPi, mkSbConcat3EqZ eHdr24 ePi ePostPi emapSb,
          Tier1.PostKit.mkDefEqRefl natTy (mkApp (mkConst ``SizedBytes.len) eHdr24) (mkNatLit 24),
          hEmapNPi,
          ← mkDecideProof (← mkLe (mkNatLit (4 * eNPi)) (mkApp (mkConst ``SizedBytes.len) ePi)),
          mkBoolRefl (mkAppN (mkConst ``checkSbWords) #[ePi, pred, mkNatLit 0, mkNatLit eNPi])]
      addThmC (ns ++ Name.mkSimple s!"_chk_{pfx}_emapPi") (← inferType p) p
    let hEmapFlop ← do
      let pred ← withLocalDeclD `u natTy fun uF => withLocalDeclD `w (mkConst ``UInt32) fun wF => do
        let litU := mkApp (mkConst ``UInt32.ofNat)
          (← mkMul (mkNatLit 2) (← mkAdd (← mkAdd inSzE (mkNatLit 1)) uF))
        mkLambdaFVars #[uF, wF] (← mkAppM ``BEq.beq #[wF, litU])
      let p := mkAppN (mkConst ``emapFlop_id_of_slice)
        #[inSzE, nFFE, emapSb, ePreFl, eFl, ePostFl, mkNatLit eNPi,
          Tier1.PostKit.mkSbValidProof ePreFl, Tier1.PostKit.mkSbValidProof eFl,
          Tier1.PostKit.mkSbValidProof ePostFl, mkSbConcat3EqZ ePreFl eFl ePostFl emapSb, hEmapNPi,
          Tier1.PostKit.mkDefEqRefl natTy (mkApp (mkConst ``SizedBytes.len) ePreFl)
            (← mkMul (mkNatLit 4) (mkApp (mkConst ``offEmapFlop) (mkNatLit eNPi))),
          ← mkDecideProof (← mkLe (← mkMul (mkNatLit 4) nFFE)
            (mkApp (mkConst ``SizedBytes.len) eFl)),
          mkBoolRefl (mkAppN (mkConst ``checkSbWords) #[eFl, pred, mkNatLit 0, nFFE])]
      addThmC (ns ++ Name.mkSimple s!"_chk_{pfx}_emapFl") (← inferType p) p
    let h32Prf ← mkDecideProof
      (← mkLt (← mkMul (mkNatLit 2) (← mkAdd (← mkAdd (← mkAdd inSzE (mkNatLit 1)) nFFE) stSzE))
        (← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit 32]))
    let shaC := mkConst (ns ++ Name.mkSimple s!"{pfx}_sha256_verified")
    let expShaE := mkApp (mkConst ``hexToBytes32) (mkStrLit pin.sha256Hex)
    let zgPrf := mkAppN (mkConst ``oss_zero_gap_projected_live)
      #[inE, stE, outE, nFFE, modE, modWfE, mkConst pkgName, certE, stateInvE, invPresE, projFwdC,
        hProjBdC, h32Prf, expShaE, nlC, elabC, pkgSb, origC, hintsSb, emapC, vspC, wordWitSb,
        mwParts.outsE, elParts.outsE, emParts.outsE, vsParts.outsE, ccParts.outsE,
        hPkgEq, hModWordPost, hElabPost, hEmapPost, hVspPost, hCecPost, shaC,
        hWordHdr, hEmapDims, hOrigA, hMwwInPi, hMwwInSt, hEmapPiBnd, hEmapFlop,
        hRmapAgree, hPoIdxEq]
    let _ ← addThmC (ns ++ Name.mkSimple s!"{pfx}_zero_gap_verified") (← inferType zgPrf) zgPrf
    pure (origSb, origC)
  if withMutant then emitLinkedMutantX64 ns pfx procE origProb origBA origSb origC
  let tEnd ← IO.monoMsNow
  let mutStr := if withMutant then " + LINKED MUTANT SAT rc=10" else ""
  IO.println s!"OssBusZeroGap [{pfx}]: PASS CLOSED PROJECTED ZERO-GAP UNSAT rc=20{mutStr} | \
{nFF}/{State.size} FF, miter(G={origProb.orig.nodes.size},O={origProb.outs.length},\
merges={nMerges},maxCone={maxCone}) | prep={tPrep - t0}ms jit={tCec - tPrep}ms tail={tEnd - tCec}ms"

end

end Bao1xOssBusNetlist.OssBusZeroGap
