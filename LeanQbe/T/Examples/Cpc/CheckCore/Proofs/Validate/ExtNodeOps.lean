/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.CheckCore.Src.Header
public import LeanQbe.T.Examples.Cpc.CheckCore.Src.HeaderLemmas
public import LeanQbe.T.Examples.Cpc.CheckCore.Src.Validate
public import LeanQbe.T.Examples.Cpc.CheckCore.Src.ValidateExt
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Core
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Inv
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Validate
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.ValidateExt
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.SpecMeta
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.Base
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.NodeLit
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.NodeSym
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.NodeOpsCoreInt
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.ExtMeta
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.ExtBase
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.ExtDtWalk
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.Std.BytesU32
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.FrameCalcExt.StateLens
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.StateLens
import Init.Omega

/-!
# Extended Node Helper WP Proofs (`Validate.ExtNodeOps`)

Proves `<= std3` (`set_option framecalc.check true`, `0` sorry, `0` `maxHeartbeats` bumps)
FrameCalc WP soundness for:
- `cpc_check_real_lit` (+ pure bridge `limbsToRat?_isSome_of_rawRealLitOk`)
- `cpc_check_op_real`
- `cpc_is_var_sym_node`
- `cpc_check_node_dt_quant` (`S4-09` `.inline2` `dtTester`, `dtUpdater`, `FORALL`/`EXISTS`)
- `cpc_check_node_sym_mode` (`S4-20` `yr.ret_sort = nr.sort_id` on `.varSym`, `.ctorSym`/`.selSym`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.RegionBytes
open LeanQbe.T.FC.Index64
open LeanQbe.T.FC.BytesU32
open LeanQbe.T.FC.Ext
open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Cpc.CheckCore.Src
open LeanQbe.T.Examples.Cpc.CheckCore.Src.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Src.ValidateExt
open LeanQbe.T.Examples.Cpc.CheckCore.Spec
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.ValidateExt
open LeanQbe.T.Examples.Cpc.CheckCore.Proofs
open scoped LeanQbe.T.FC

/-! ## 1. Pure `limbsToRat?` Bridge & Mode Symbol Focus Helpers -/

/-- Pure soundness bridge: `RawRealLitOk` guarantees `Wire.limbsToRat?` succeeds on the
corresponding `LIT` slice. -/
public theorem limbsToRat?_isSome_of_rawRealLitOk {litBs : List UInt8} {litOff nLit : Nat}
    {a0 a1 : BitVec 32} (h : RawRealLitOk litBs litOff nLit a0 a1) :
    let limbs := (List.range a1.toNat).map fun k =>
      UInt64.ofBitVec (u64AtByteOff litBs litOff (a0.toNat + k))
    (limbsToRat? limbs).isSome = true := by
  dsimp only
  rcases h with ⟨_, ha0 | ⟨ha3, hhdr, hpNe, hqNe, hgcd⟩⟩
  · rw [ha0]; rfl
  · rw [ha3]
    have hr3 : List.range (3#32 : BitVec 32).toNat = [0, 1, 2] := rfl
    rw [hr3]
    simp only [List.map_cons, List.map_nil, Nat.add_zero]
    let hdrW := u64AtByteOff litBs litOff a0.toNat
    let pW := u64AtByteOff litBs litOff (a0.toNat + 1)
    let qW := u64AtByteOff litBs litOff (a0.toNat + 2)
    have hpPos : pW.toNat ≠ 0 := fun hz => hpNe (BitVec.eq_of_toNat_eq hz)
    have hqPos : qW.toNat ≠ 0 := fun hz => hqNe (BitVec.eq_of_toNat_eq hz)
    have hpU : UInt64.ofBitVec pW ≠ 0 := fun hz => hpNe (congrArg UInt64.toBitVec hz)
    have hqU : UInt64.ofBitVec qW ≠ 0 := fun hz => hqNe (congrArg UInt64.toBitVec hz)
    have htopP : nonZeroTopLimbB [UInt64.ofBitVec pW] = true := by
      unfold nonZeroTopLimbB; simp [hpU]
    have htopQ : nonZeroTopLimbB [UInt64.ofBitVec qW] = true := by
      unfold nonZeroTopLimbB; simp [hqU]
    have hlimP : limbsToNat [UInt64.ofBitVec pW] = pW.toNat := by
      simp [limbsToNat]
    have hlimQ : limbsToNat [UInt64.ofBitVec qW] = qW.toNat := by
      simp [limbsToNat]
    have hpB : (pW.toNat == 0) = false := beq_eq_false_iff_ne.mpr hpPos
    have hqB : (qW.toNat == 0) = false := beq_eq_false_iff_ne.mpr hqPos
    have hgB : (Nat.gcd pW.toNat qW.toNat != 1) = false := by rw [hgcd]; decide
    have h2Check : (((2 : UInt64) >>> 1).toNat == 0 ||
        decide (((2 : UInt64) >>> 1).toNat ≥ 1 <<< 62) ||
        ((((2 : UInt64) &&& (1 : UInt64)) |||
          (UInt64.ofNat ((2 : UInt64) >>> 1).toNat <<< 1)) != (2 : UInt64))) = false := by decide
    have h3Check : (((3 : UInt64) >>> 1).toNat == 0 ||
        decide (((3 : UInt64) >>> 1).toNat ≥ 1 <<< 62) ||
        ((((3 : UInt64) &&& (1 : UInt64)) |||
          (UInt64.ofNat ((3 : UInt64) >>> 1).toNat <<< 1)) != (3 : UInt64))) = false := by decide
    rcases hhdr with h2 | h3
    · have h2' : UInt64.ofBitVec hdrW = (2 : UInt64) := by
        change UInt64.ofBitVec (u64AtByteOff litBs litOff a0.toNat) = 2; rw [h2]; rfl
      change (limbsToRat? [UInt64.ofBitVec hdrW, UInt64.ofBitVec pW,
        UInt64.ofBitVec qW]).isSome = true
      rw [h2']; unfold limbsToRat?
      dsimp only
      rw [h2Check]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hsp : splitAtExact ((2 : UInt64) >>> 1).toNat
          [UInt64.ofBitVec pW, UInt64.ofBitVec qW] =
          some ([UInt64.ofBitVec pW], [UInt64.ofBitVec qW]) := rfl
      rw [hsp]; simp [htopP, htopQ, hlimP, hlimQ, hpB, hqB, hgB]
    · have h3' : UInt64.ofBitVec hdrW = (3 : UInt64) := by
        change UInt64.ofBitVec (u64AtByteOff litBs litOff a0.toNat) = 3; rw [h3]; rfl
      change (limbsToRat? [UInt64.ofBitVec hdrW, UInt64.ofBitVec pW,
        UInt64.ofBitVec qW]).isSome = true
      rw [h3']; unfold limbsToRat?
      dsimp only
      rw [h3Check]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hsp : splitAtExact ((3 : UInt64) >>> 1).toNat
          [UInt64.ofBitVec pW, UInt64.ofBitVec qW] =
          some ([UInt64.ofBitVec pW], [UInt64.ofBitVec qW]) := rfl
      rw [hsp]; simp [htopP, htopQ, hlimP, hlimQ, hpB, hqB, hgB]

public theorem rawDag_focus_sym {isCert : Bool} {in0Ptr certPtr : BitVec 64}
    {in0 cert : List UInt8} {symId : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hdag : RawDagFramed isCert in0Ptr in0 certPtr cert)
    (hsym : symId < rawSymBound isCert in0 cert)
    (hm : (cpcBufs isCert in0Ptr in0 certPtr cert ⋆ R) m) :
    ∃ R_sym : Mem 64 → Prop,
      (bytes in0Ptr (probHdrAt in0).toBytes ⋆
        bytes (rawSymAddr in0Ptr certPtr in0 cert symId) (rawSymRec in0 cert symId).toBytes ⋆
        R_sym) m := by
  rcases hdag with ⟨hpf, hin0Fit, hcertB⟩
  have hpb := probLayout_bounds hpf; dsimp only at hpb
  by_cases hltP : symId < (probHdrAt in0).toWire.nSyms.toNat
  · let relOff := 16 * ((probHdrAt in0).toWire.nSorts.toNat + symId)
    have hrelB : relOff + 16 ≤ (in0.drop 64).length :=
      by simp only [List.length_drop, relOff]; omega
    have hm0 := bytes_focus_probHdr hpf.1 (by omega) (cpcBufs_in0 hm)
    have hm1 : (bytes (in0Ptr + 64#64) (in0.drop 64) ⋆
        (bytes in0Ptr (probHdrAt in0).toBytes ⋆
         (if isCert then bytes certPtr cert ⋆ R else R))) m := by framecalc using hm0
    have hm2 := bytes_focus_symRec (off := relOff) hrelB
      (by simp only [List.length_drop]; omega) hm1
    rw [symRecAt_drop 64 relOff, ptr_add_ofNat_assoc in0Ptr 64 relOff] at hm2
    have hA : rawSymAddr in0Ptr certPtr in0 cert symId =
        in0Ptr + BitVec.ofNat 64 (64 + relOff) := by unfold rawSymAddr; simp [hltP, relOff]
    have hR : rawSymRec in0 cert symId = symRecAt in0 (64 + relOff) := by
      unfold rawSymRec; simp [hltP, relOff]
    rw [← hA, ← hR] at hm2
    have hm3 : (bytes in0Ptr (probHdrAt in0).toBytes ⋆
        bytes (rawSymAddr in0Ptr certPtr in0 cert symId) (rawSymRec in0 cert symId).toBytes ⋆
        (bytes (in0Ptr + 64#64) ((in0.drop 64).take relOff) ⋆
         bytes (in0Ptr + 64#64 + BitVec.ofNat 64 (relOff + 16))
           ((in0.drop 64).drop (relOff + 16)) ⋆
         (if isCert then bytes certPtr cert ⋆ R else R))) m := by framecalc using hm2
    exact ⟨_, hm3⟩
  · have hisCert : isCert = true := by
      cases isCert with
      | true => rfl
      | false =>
        simp only [rawSymBound, Bool.false_eq_true, ↓reduceIte] at hsym; exact absurd hsym hltP
    subst hisCert
    simp only [↓reduceIte] at hcertB
    rcases hcertB with ⟨hcf, hcertFit, _, _, _⟩
    have hcb := certLayout_bounds hcf; dsimp only at hcb
    simp only [rawSymBound, ↓reduceIte] at hsym
    let kIdx := symId - (probHdrAt in0).toWire.nSyms.toNat
    let cOff := 64 + 16 * ((certHdrAt cert).toWire.nSortsX.toNat + kIdx)
    have hoffB : cOff + 16 ≤ cert.length := by dsimp only [cOff, kIdx]; omega
    have hmCert : (bytes certPtr cert ⋆ (bytes in0Ptr in0 ⋆ R)) m := cpcBufs_cert rfl hm
    have hmSym := bytes_focus_symRec (off := cOff) hoffB (by omega) hmCert
    have hA : rawSymAddr in0Ptr certPtr in0 cert symId =
        certPtr + BitVec.ofNat 64 cOff := by unfold rawSymAddr; simp [hltP, cOff, kIdx]
    have hR : rawSymRec in0 cert symId = symRecAt cert cOff := by
      unfold rawSymRec; simp [hltP, cOff, kIdx]
    rw [← hA, ← hR] at hmSym
    have hmIn0 : (bytes in0Ptr in0 ⋆
        (bytes (rawSymAddr in0Ptr certPtr in0 cert symId) (rawSymRec in0 cert symId).toBytes ⋆
         bytes certPtr (cert.take cOff) ⋆
         bytes (certPtr + BitVec.ofNat 64 (cOff + 16)) (cert.drop (cOff + 16)) ⋆ R)) m := by
      framecalc using hmSym
    have hmPh := bytes_focus_probHdr hpf.1 (by omega) hmIn0
    have hmFinal : (bytes in0Ptr (probHdrAt in0).toBytes ⋆
        bytes (rawSymAddr in0Ptr certPtr in0 cert symId) (rawSymRec in0 cert symId).toBytes ⋆
        (bytes (in0Ptr + 64#64) (in0.drop 64) ⋆
         bytes certPtr (cert.take cOff) ⋆
         bytes (certPtr + BitVec.ofNat 64 (cOff + 16)) (cert.drop (cOff + 16)) ⋆ R)) m := by
      framecalc using hmPh
    exact ⟨_, hmFinal⟩

public theorem rawDagSymMode_props {mode : BitVec 64} {isCert : Bool}
    {in0Ptr certPtr : BitVec 64} {in0 cert : List UInt8} {symId : Nat}
    (hdag : RawDagFramed isCert in0Ptr in0 certPtr cert)
    (hSymsP : RawSymTableOkMode mode in0 (probHdrAt in0).toWire.layout.symOff
      (probHdrAt in0).toWire.nSyms.toNat 0 (probHdrAt in0).toWire.nSorts.toNat
      ((probHdrAt in0).toWire.layout.poolOff / 4) (probHdrAt in0).toWire.nPool.toNat)
    (hSymsC : isCert = true →
      let ch := (certHdrAt cert).toWire
      RawSymTableOkMode mode cert ch.layout.symXOff ch.nSymsX.toNat
        (probHdrAt in0).toWire.nSyms.toNat
        ((probHdrAt in0).toWire.nSorts.toNat + ch.nSortsX.toNat)
        (ch.layout.poolXOff / 4) ch.nPoolX.toNat)
    (hsym : symId < rawSymBound isCert in0 cert) :
    let yr := rawSymRec in0 cert symId
    let arity := (yr.kind_arity >>> 8).toNat
    let (sBs, sOff) := rawSymPoolSlice in0 cert symId
    let symIsCert := decide ((probHdrAt in0).toWire.nSyms.toNat ≤ symId)
    (symIsCert = true → isCert = true) ∧
    sBs = (if symIsCert then cert else in0) ∧
    rawLocalPoolBase symIsCert in0Ptr certPtr in0 cert =
      (if symIsCert then certPtr else in0Ptr) + BitVec.ofNat 64 (4 * (sOff / 4)) ∧
    sOff % 4 = 0 ∧
    yr.ret_sort.toNat < rawSortBound isCert in0 cert ∧
    4 * (sOff / 4 + yr.arg_pool_off.toNat + arity) ≤ sBs.length ∧
    (∀ j < arity, u32AtBytes sBs (sOff / 4 + yr.arg_pool_off.toNat + j) <
      rawSortBound isCert in0 cert) := by
  rcases hdag with ⟨hpf, hin0Fit, hcertB⟩
  have hpb := probLayout_bounds hpf; dsimp only at hpb
  by_cases hltP : symId < (probHdrAt in0).toWire.nSyms.toNat
  · have hdec : decide ((probHdrAt in0).toWire.nSyms.toNat ≤ symId) = false :=
      decide_eq_false (Nat.not_le.mpr hltP)
    have hrow := hSymsP symId hltP
    dsimp only [RawOneSymOkMode] at hrow
    rw [hpb.2.1, Nat.zero_add,
      show 64 + 16 * (probHdrAt in0).toWire.nSorts.toNat + 16 * symId =
        64 + 16 * ((probHdrAt in0).toWire.nSorts.toNat + symId) by omega] at hrow
    have hyr : rawSymRec in0 cert symId =
        symRecAt in0 (64 + 16 * ((probHdrAt in0).toWire.nSorts.toNat + symId)) := by
      unfold rawSymRec; simp [hltP]
    have hps : rawSymPoolSlice in0 cert symId = (in0, (probHdrAt in0).toWire.layout.poolOff) := by
      unfold rawSymPoolSlice; simp [hltP]
    have hsbGe : (probHdrAt in0).toWire.nSorts.toNat ≤ rawSortBound isCert in0 cert := by
      cases isCert <;> simp [rawSortBound]
    dsimp only; rw [hdec, hyr, hps]
    dsimp only [rawLocalPoolBase]; simp only [Bool.false_eq_true, ite_false]
    have hpoolLen : 4 * ((probHdrAt in0).toWire.layout.poolOff / 4 +
        (probHdrAt in0).toWire.nPool.toNat) ≤ in0.length := by
      have := hpb.2.2.2.2.1; have := hpb.2.2.2.2.2.1; have := hpb.2.2.2.2.2.2.2.1
      have := hpb.2.2.2.2.2.2.2.2.2.1; have := hpb.2.2.2.2.2.2.2.2.2.2.2.1
      have := hpb.2.2.2.2.2.2.2.2.2.2.2.2.2.1; have := hpb.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      omega
    refine ⟨fun h => False.elim h, trivial, by congr 1; congr 1; omega, hpb.2.2.2.2.1,
      Nat.lt_of_lt_of_le hrow.2.2.1 hsbGe, by have := hrow.2.2.2.1; omega,
      fun j hj => Nat.lt_of_lt_of_le (hrow.2.2.2.2 j hj) hsbGe⟩
  · have hgeP : (probHdrAt in0).toWire.nSyms.toNat ≤ symId := Nat.le_of_not_lt hltP
    have hdec : decide ((probHdrAt in0).toWire.nSyms.toNat ≤ symId) = true := decide_eq_true hgeP
    have hisCert : isCert = true := by
      cases isCert with
      | true => rfl
      | false =>
        simp only [rawSymBound, Bool.false_eq_true, ↓reduceIte] at hsym; exact absurd hsym hltP
    subst hisCert
    simp only [↓reduceIte] at hcertB
    rcases hcertB with ⟨hcf, hcertFit, _, _, _⟩
    have hcb := certLayout_bounds hcf; dsimp only at hcb
    have hSymsC' := hSymsC rfl; dsimp only at hSymsC'
    simp only [rawSymBound, ↓reduceIte] at hsym
    let kIdx := symId - (probHdrAt in0).toWire.nSyms.toNat
    have hrow := hSymsC' kIdx (by dsimp only [kIdx]; omega)
    dsimp only [RawOneSymOkMode] at hrow
    rw [hcb.2.1,
      show 64 + 16 * (certHdrAt cert).toWire.nSortsX.toNat + 16 * kIdx =
        64 + 16 * ((certHdrAt cert).toWire.nSortsX.toNat + kIdx) by omega] at hrow
    have hyr : rawSymRec in0 cert symId =
        symRecAt cert (64 + 16 * ((certHdrAt cert).toWire.nSortsX.toNat + kIdx)) := by
      unfold rawSymRec; simp [hltP, kIdx]
    have hps : rawSymPoolSlice in0 cert symId =
        (cert, (certHdrAt cert).toWire.layout.poolXOff) := by
      unfold rawSymPoolSlice; simp [hltP]
    dsimp only; rw [hdec, hyr, hps]
    dsimp only [rawLocalPoolBase, rawSortBound]; simp only [ite_true]
    have hcpoolLen : 4 * ((certHdrAt cert).toWire.layout.poolXOff / 4 +
        (certHdrAt cert).toWire.nPoolX.toNat) ≤ cert.length := by
      have := hcb.2.2.2.2.1; have := hcb.2.2.2.2.2.1; have := hcb.2.2.2.2.2.2.2.1
      have := hcb.2.2.2.2.2.2.2.2.2.1; have := hcb.2.2.2.2.2.2.2.2.2.2.2.1
      have := hcb.2.2.2.2.2.2.2.2.2.2.2.2.2; omega
    refine ⟨fun _ => trivial, trivial, by congr 1; congr 1; omega, hcb.2.2.2.2.1,
      hrow.2.2.1, by have := hrow.2.2.2.1; omega, fun j hj => hrow.2.2.2.2 j hj⟩

public theorem prob_sym_addr_eq (in0Ptr certPtr : BitVec 64) {in0 cert : List UInt8}
    {sidW : BitVec 32} (hlt : sidW.toNat < (probHdrAt in0).toWire.nSyms.toNat) :
    in0Ptr + (64 : Val i64) +
        ((BitVec.setWidth 64 (probHdrAt in0).n_sorts + BitVec.setWidth 64 sidW) <<< (4 : Val i64)) =
      rawSymAddr in0Ptr certPtr in0 cert sidW.toNat := by
  have h1 : (probHdrAt in0).n_sorts.toNat < 2 ^ 32 := (probHdrAt in0).n_sorts.isLt
  have h2 : sidW.toNat < 2 ^ 32 := sidW.isLt
  have hsum : (BitVec.setWidth 64 (probHdrAt in0).n_sorts + BitVec.setWidth 64 sidW).toNat =
      (probHdrAt in0).n_sorts.toNat + sidW.toNat := by
    rw [bv64_add_toNat (by rw [bv32_setWidth64_toNat, bv32_setWidth64_toNat]; omega),
      bv32_setWidth64_toNat, bv32_setWidth64_toNat]
  have hsh : ((BitVec.setWidth 64 (probHdrAt in0).n_sorts + BitVec.setWidth 64 sidW) <<<
      (4 : Val i64)) = BitVec.ofNat 64 (16 * ((probHdrAt in0).n_sorts.toNat + sidW.toNat)) := by
    apply BitVec.eq_of_toNat_eq
    change ((BitVec.setWidth 64 (probHdrAt in0).n_sorts + BitVec.setWidth 64 sidW) <<<
      (4 : Nat)).toNat = _
    rw [BitVec.toNat_shiftLeft, hsum, Nat.shiftLeft_eq,
      bv64_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  unfold rawSymAddr; simp only [hlt, ↓reduceIte]
  rw [hsh]; change in0Ptr + BitVec.ofNat 64 64 + _ = _
  rw [ptr_add_ofNat_assoc]; rfl

public theorem cert_sym_addr_eq (in0Ptr certPtr : BitVec 64) {in0 cert : List UInt8}
    {sidW : BitVec 32} (hge : (probHdrAt in0).toWire.nSyms.toNat ≤ sidW.toNat) :
    certPtr + (64 : Val i64) +
        ((BitVec.setWidth 64 (certHdrAt cert).n_sorts_x +
          BitVec.setWidth 64 (sidW - (probHdrAt in0).n_syms)) <<< (4 : Val i64)) =
      rawSymAddr in0Ptr certPtr in0 cert sidW.toNat := by
  have hnot : ¬ (sidW.toNat < (probHdrAt in0).toWire.nSyms.toNat) := Nat.not_lt.mpr hge
  have hnyEq : (probHdrAt in0).n_syms.toNat = (probHdrAt in0).toWire.nSyms.toNat := rfl
  have hnsxEq : (certHdrAt cert).n_sorts_x.toNat = (certHdrAt cert).toWire.nSortsX.toNat := rfl
  have hge' : (probHdrAt in0).n_syms.toNat ≤ sidW.toNat := by rwa [hnyEq]
  have hsub : (sidW - (probHdrAt in0).n_syms).toNat =
    sidW.toNat - (probHdrAt in0).toWire.nSyms.toNat := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hge'), hnyEq]
  have h1 := (certHdrAt cert).n_sorts_x.isLt
  have h2 := (sidW - (probHdrAt in0).n_syms).isLt
  have hsum : (BitVec.setWidth 64 (certHdrAt cert).n_sorts_x +
      BitVec.setWidth 64 (sidW - (probHdrAt in0).n_syms)).toNat =
      (certHdrAt cert).toWire.nSortsX.toNat + (sidW.toNat - (probHdrAt in0).toWire.nSyms.toNat) :=
        by
    rw [bv64_add_toNat (by rw [bv32_setWidth64_toNat, bv32_setWidth64_toNat]; omega),
      bv32_setWidth64_toNat, bv32_setWidth64_toNat, hsub, hnsxEq]
  have hsh : ((BitVec.setWidth 64 (certHdrAt cert).n_sorts_x +
      BitVec.setWidth 64 (sidW - (probHdrAt in0).n_syms)) <<< (4 : Val i64)) =
      BitVec.ofNat 64 (16 * ((certHdrAt cert).toWire.nSortsX.toNat +
        (sidW.toNat - (probHdrAt in0).toWire.nSyms.toNat))) := by
    apply BitVec.eq_of_toNat_eq
    change ((BitVec.setWidth 64 (certHdrAt cert).n_sorts_x +
      BitVec.setWidth 64 (sidW - (probHdrAt in0).n_syms)) <<< (4 : Nat)).toNat = _
    rw [BitVec.toNat_shiftLeft, hsum, Nat.shiftLeft_eq,
      bv64_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  unfold rawSymAddr; simp only [hnot, ↓reduceIte]
  rw [hsh]; change certPtr + BitVec.ofNat 64 64 + _ = _
  rw [ptr_add_ofNat_assoc]

/-! ## 2. `cpc_check_real_lit` & `cpc_check_op_real` WP Proofs -/

public theorem cpc_check_real_lit_wp (Γ : Env)
    (hRd64 : Γ.Has "cpc_rd_u64" cpcRdU64Spec)
    (hGcd64 : Γ.Has "cpc_gcd64" cpcGcd64Spec) :
    ∀ xs m Q X, cpcCheckRealLitSpec xs m Q X →
      Func.wp Γ cpc_check_real_lit_body xs m Q X := by
  rintro ⟨litBase, nLit, a0, a1, ⟨⟩⟩ m Q X ⟨base, bs, litOff, R, hlb, hfit, hlen, hm, hQ⟩
  have herr0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  have ha0Lt := a0.isLt; have ha1Lt := a1.isLt
  have ha01Add : (BitVec.setWidth 64 a0 + BitVec.setWidth 64 a1).toNat = a0.toNat + a1.toNat := by
    rw [bv64_add_toNat (by rw [bv32_setWidth64_toNat, bv32_setWidth64_toNat]; omega),
      bv32_setWidth64_toNat, bv32_setWidth64_toNat]
  unfold Func.wp cpc_check_real_lit_body
  c0_hstraight
  refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hbndB => ?_)
  have hbnd : a0.toNat + a1.toNat ≤ nLit.toNat := by
    have h1 := bv64_ult_sw32_rhs_false (by dsimp [Arg.val] at hbndB; exact hbndB)
    rwa [ha01Add] at h1
  c0_hstraight
  refine wp_jnz_split' (fun ha10B => ?_) (fun _ => ?_)
  · have ha10 : a1 = 0#32 :=
      of_decide_eq_true (by dsimp [Arg.val, liftCmp, CmpOp.evalBits] at ha10B; exact ha10B)
    c0_hfast_nogrp_nobound
    exact hQ 1#64 (Or.inr rfl) (fun _ => ⟨hbnd, Or.inl ha10⟩)
  · c0_hstraight
    refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun ha13B => ?_)
    have ha13 : a1 = 3#32 :=
      bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at ha13B; exact ha13B)
    have ha13Nat : a1.toNat = 3 := by rw [ha13]; rfl
    (try c0_hstraight)
    apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hRd64
    refine ⟨base, bs, litOff, R, hlb, hfit, by rw [bv32_setWidth64_toNat]; omega, hm, ?_⟩
    refine wp_join0_same (u64AtByteOff bs litOff a0.toNat = 2#64 ∨
        u64AtByteOff bs litOff a0.toNat = 3#64)
      (fun _ hhdr => by
        have ha0p1 : (BitVec.setWidth 64 a0 + (1 : Val i64)).toNat = a0.toNat + 1 := by
          rw [bv64_add1_val_toNat (by rw [bv32_setWidth64_toNat]; omega), bv32_setWidth64_toNat]
        have ha0p2 : (BitVec.setWidth 64 a0 + (2 : Val i64)).toNat = a0.toNat + 2 := by
          rw [bv64_add2_val_toNat (by rw [bv32_setWidth64_toNat]; omega), bv32_setWidth64_toNat]
        (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hRd64
        refine ⟨base, bs, litOff, R, hlb, hfit, by rw [ha0p1]; omega, hm, ?_⟩
        (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hRd64
        refine ⟨base, bs, litOff, R, hlb, hfit, by rw [ha0p2]; omega, hm, ?_⟩
        c0_hstraight
        refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hpNzB => ?_)
        have hpNe : u64AtByteOff bs litOff (a0.toNat + 1) ≠ 0#64 := by
          have h1 := beq_eq_false_iff_ne.mp (by dsimp only [Arg.val] at hpNzB; exact hpNzB)
          rwa [ha0p1] at h1
        c0_hstraight
        refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hqNzB => ?_)
        have hqNe : u64AtByteOff bs litOff (a0.toNat + 2) ≠ 0#64 := by
          have h1 := beq_eq_false_iff_ne.mp (by dsimp only [Arg.val] at hqNzB; exact hqNzB)
          rwa [ha0p2] at h1
        refine wp_join_state (ts := [i64]) (fun r : BitVec 64 => (r, ()))
          (fun r m' => m' = m ∧ Q (r, ()) m)
          (fun _ r m' ⟨hm', hq⟩ => by subst hm'; c0_hfast_nogrp_nobound; exact hq)
          (fun JT hJT => by
            (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hGcd64
            c0_hstraight
            refine wp_jnz_split' (fun hg1B => ?_) (fun _ => by
              c0_hfast_nogrp_nobound; exact hJT 0#64 m ⟨rfl, herr0⟩)
            have hgcd1 : Nat.gcd (u64AtByteOff bs litOff (a0.toNat + 1)).toNat
                (u64AtByteOff bs litOff (a0.toNat + 2)).toNat = 1 := by
              have heq := of_decide_eq_true
                (by dsimp only [Arg.val, liftCmp, CmpOp.evalBits] at hg1B; exact hg1B)
              rw [ha0p1, ha0p2] at heq
              have hle : Nat.gcd (u64AtByteOff bs litOff (a0.toNat + 1)).toNat
                  (u64AtByteOff bs litOff (a0.toNat + 2)).toNat < 2 ^ 64 := by
                have h1 := Nat.gcd_le_left (u64AtByteOff bs litOff (a0.toNat + 2)).toNat
                  (Nat.pos_of_ne_zero fun hz => hpNe (BitVec.eq_of_toNat_eq hz))
                have h2 := (u64AtByteOff bs litOff (a0.toNat + 1)).isLt; omega
              have hnat := congrArg BitVec.toNat heq
              rwa [bv64_ofNat_toNat_of_lt hle] at hnat
            c0_hfast_nogrp_nobound
            exact hJT 1#64 m ⟨rfl, hQ 1#64 (Or.inr rfl) (fun _ =>
              ⟨hbnd, Or.inr ⟨ha13, hhdr, hpNe, hqNe, hgcd1⟩⟩)⟩))
      (fun _ hJH => by
        c0_hstraight
        refine wp_jnz_split' (fun _ => ?_) (fun h2B => by
          have h2 : u64AtByteOff bs litOff a0.toNat = 2#64 := by
            have h1 := bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at h2B; exact h2B)
            rwa [bv32_setWidth64_toNat] at h1
          c0_hfast_nogrp_nobound; exact hJH (Or.inl h2))
        c0_hstraight
        refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun h3B => by
          have h3 : u64AtByteOff bs litOff a0.toNat = 3#64 := by
            have h1 := bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at h3B; exact h3B)
            rwa [bv32_setWidth64_toNat] at h1
          c0_hfast_nogrp_nobound; exact hJH (Or.inr h3)))

public theorem cpc_check_op_real_wp (Γ : Env)
    (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec)
    (hNodeSp : Γ.Has "cpc_node_spack" cpcNodeSpackSpec)
    (hAllSp : Γ.Has "cpc_all_children_spack" cpcAllChildrenSpackSpec) :
    ∀ xs m Q X, cpcCheckOpRealSpec xs m Q X →
      Func.wp Γ cpc_check_op_real_body xs m Q X := by
  rintro ⟨in0Ptr, certPtr, isCertW, selfId, op, declSp, ⟨⟩⟩ m Q X
    ⟨in0, cert, R, hctx, hfr, hm, hQ⟩
  have herr0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  have hdag := hctx.1
  have hselfLt := hctx.2.1
  have hhm : CtxBox ((cpcBufs (isCertW != 0#32) in0Ptr in0 certPtr cert ⋆ R) m) := hm
  clear hm
  let nr := rawNodeRec in0 cert selfId.toNat
  let t := rawLocalPoolLit (isCertW != 0#32) in0 cert
  have hQ' : ∀ r, (r = 0#64 ∨ r = 1#64) →
      (r = 1#64 → RawOpRealOk in0 cert (rawOpChildren t.1 (t.2.1 / 4) nr) op declSp) →
      Q (r, ()) m := by cases (isCertW != 0#32) <;> exact hQ
  clear hQ
  unfold Func.wp cpc_check_op_real_body
  (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hAddr
  refine ⟨isCertW != 0#32, in0, cert, R, hdag, hselfLt, hhm.elim, ?_⟩
  obtain ⟨Rnode, hmNode⟩ := focus_rawNodeRec hdag hselfLt hhm.elim
  (try c0_hstraight)
  refine wp_load_bytes_off 8 rfl (by decide) hmNode rfl
    (by rw [nr.toBytes_length]; decide) (by rw [nr.toBytes_length]; decide) nr.slice_op_ar ?_
  c0_hstraight
  refine wp_join_state (ts := [i32]) (fun cnt : BitVec 32 => (cnt, ()))
    (fun cnt m' => m' = m ∧ cnt.toNat = rawOpCnt nr)
    (fun _ cnt m' ⟨hmEq, hcnt⟩ => ?_)
    (fun JC hJC => by
      refine wp_jnz_split' (fun h3B => ?_) (fun hne3B => ?_)
      · have h3 : (nr.op_ar >>> 16) = 3#32 :=
          of_decide_eq_true (by dsimp [Arg.val, liftCmp, CmpOp.evalBits] at h3B; exact h3B)
        (try c0_hstraight)
        refine wp_load_bytes_off 4 rfl (by decide) hmNode rfl
          (by rw [nr.toBytes_length]; decide) (by rw [nr.toBytes_length]; decide) nr.slice_a1 ?_
        c0_hfast_nogrp_nobound
        exact hJC nr.a1 m ⟨rfl, by unfold rawOpCnt; simp [h3]⟩
      · have hne3 : (nr.op_ar >>> 16) ≠ 3#32 :=
          of_decide_eq_false (by dsimp [Arg.val, liftCmp, CmpOp.evalBits] at hne3B; exact hne3B)
        c0_hfast_nogrp_nobound
        exact hJC (nr.op_ar >>> 16) m ⟨rfl, by unfold rawOpCnt; simp [hne3]⟩)
  subst hmEq
  -- Dispatch chain:
  -- 1. TO_REAL (0x0030)
  c0_hstraight
  refine wp_jnz_split' (fun hopB => ?_) (fun _ => ?_)
  · have hopEq : op = 0x0030#32 :=
      of_decide_eq_true (by dsimp [Arg.val, liftCmp, CmpOp.evalBits] at hopB; exact hopB)
    c0_hstraight
    refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hc1B => ?_)
    have hc1 : rawOpCnt nr = 1 := by
      have heq := bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at hc1B; exact hc1B)
      rw [← hcnt, heq]; rfl
    c0_hstraight
    refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hspB => ?_)
    have hdsp : declSp = 0x0000000200000000#64 :=
      bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at hspB; exact hspB)
    rcases rawOpChildren_cnt1 hctx hfr hc1 with ⟨_, hch1, ha0B, ha0S⟩
    refine wp_join_state (ts := [i64]) (fun r : BitVec 64 => (r, ()))
      (fun r m'' => m'' = m' ∧ Q (r, ()) m')
      (fun _ r m'' ⟨hm'', hq⟩ => by subst hm''; c0_hfast_nogrp_nobound; exact hq)
      (fun JT hJT => by
        (try c0_hstraight)
        refine wp_load_bytes_zero rfl (by decide) hmNode rfl
          (by rw [nr.toBytes_length]; decide) (by rw [nr.toBytes_length]; decide) nr.slice_a0 ?_
        (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hNodeSp
        refine ⟨isCertW != 0#32, in0, cert, R, hdag, ha0B, ha0S, hhm.elim, ?_⟩
        c0_hstraight
        refine wp_jnz_split' (fun heqB => ?_) (fun _ => by
          c0_hfast_nogrp_nobound; exact hJT 0#64 m' ⟨rfl, herr0⟩)
        have hsp0 : rawNodeSpack in0 cert nr.a0.toNat = 0x0000000100000000#64 :=
          of_decide_eq_true (by dsimp [Arg.val, liftCmp, CmpOp.evalBits] at heqB; exact heqB)
        c0_hfast_nogrp_nobound
        exact hJT 1#64 m' ⟨rfl, hQ' 1#64 (Or.inr rfl) (fun _ =>
          Or.inl ⟨hopEq, nr.a0.toNat, hch1, hdsp, hsp0⟩)⟩)
  · -- 2. TO_INT (0x0031)
    c0_hstraight
    refine wp_jnz_split' (fun hopB => ?_) (fun _ => ?_)
    · have hopEq : op = 0x0031#32 :=
        of_decide_eq_true (by dsimp [Arg.val, liftCmp, CmpOp.evalBits] at hopB; exact hopB)
      c0_hstraight
      refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hc1B => ?_)
      have hc1 : rawOpCnt nr = 1 := by
        have heq := bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at hc1B; exact hc1B)
        rw [← hcnt, heq]; rfl
      c0_hstraight
      refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hspB => ?_)
      have hdsp : declSp = 0x0000000100000000#64 :=
        bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at hspB; exact hspB)
      rcases rawOpChildren_cnt1 hctx hfr hc1 with ⟨_, hch1, ha0B, ha0S⟩
      refine wp_join_state (ts := [i64]) (fun r : BitVec 64 => (r, ()))
        (fun r m'' => m'' = m' ∧ Q (r, ()) m')
        (fun _ r m'' ⟨hm'', hq⟩ => by subst hm''; c0_hfast_nogrp_nobound; exact hq)
        (fun JT hJT => by
          (try c0_hstraight)
          refine wp_load_bytes_zero rfl (by decide) hmNode rfl
            (by rw [nr.toBytes_length]; decide) (by rw [nr.toBytes_length]; decide) nr.slice_a0 ?_
          (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hNodeSp
          refine ⟨isCertW != 0#32, in0, cert, R, hdag, ha0B, ha0S, hhm.elim, ?_⟩
          c0_hstraight
          refine wp_jnz_split' (fun heqB => ?_) (fun _ => by
            c0_hfast_nogrp_nobound; exact hJT 0#64 m' ⟨rfl, herr0⟩)
          have hsp0 : rawNodeSpack in0 cert nr.a0.toNat = 0x0000000200000000#64 :=
            of_decide_eq_true (by dsimp [Arg.val, liftCmp, CmpOp.evalBits] at heqB; exact heqB)
          c0_hfast_nogrp_nobound
          exact hJT 1#64 m' ⟨rfl, hQ' 1#64 (Or.inr rfl) (fun _ =>
            Or.inr (Or.inl ⟨hopEq, nr.a0.toNat, hch1, hdsp, hsp0⟩))⟩)
    · -- 3. IS_INT (0x0032)
      c0_hstraight
      refine wp_jnz_split' (fun hopB => ?_) (fun _ => ?_)
      · have hopEq : op = 0x0032#32 :=
          of_decide_eq_true (by dsimp [Arg.val, liftCmp, CmpOp.evalBits] at hopB; exact hopB)
        c0_hstraight
        refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hc1B => ?_)
        have hc1 : rawOpCnt nr = 1 := by
          have heq := bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at hc1B; exact hc1B)
          rw [← hcnt, heq]; rfl
        c0_hstraight
        refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hspB => ?_)
        have hdsp : declSp = 0#64 :=
          bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at hspB; exact hspB)
        rcases rawOpChildren_cnt1 hctx hfr hc1 with ⟨_, hch1, ha0B, ha0S⟩
        refine wp_join_state (ts := [i64]) (fun r : BitVec 64 => (r, ()))
          (fun r m'' => m'' = m' ∧ Q (r, ()) m')
          (fun _ r m'' ⟨hm'', hq⟩ => by subst hm''; c0_hfast_nogrp_nobound; exact hq)
          (fun JT hJT => by
            (try c0_hstraight)
            refine wp_load_bytes_zero rfl (by decide) hmNode rfl
              (by rw [nr.toBytes_length]; decide) (by rw [nr.toBytes_length]; decide) nr.slice_a0 ?_
            (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hNodeSp
            refine ⟨isCertW != 0#32, in0, cert, R, hdag, ha0B, ha0S, hhm.elim, ?_⟩
            c0_hstraight
            refine wp_jnz_split' (fun heqB => ?_) (fun _ => by
              c0_hfast_nogrp_nobound; exact hJT 0#64 m' ⟨rfl, herr0⟩)
            have hsp0 : rawNodeSpack in0 cert nr.a0.toNat = 0x0000000200000000#64 :=
              of_decide_eq_true (by dsimp [Arg.val, liftCmp, CmpOp.evalBits] at heqB; exact heqB)
            c0_hfast_nogrp_nobound
            exact hJT 1#64 m' ⟨rfl, hQ' 1#64 (Or.inr rfl) (fun _ =>
              Or.inr (Or.inr (Or.inl ⟨hopEq, nr.a0.toNat, hch1, hdsp, hsp0⟩)))⟩)
      · -- 4. REAL_NEG / REAL_ABS / REAL_DIV_ZERO
        c0_hstraight
        refine wp_join0_same (op = 0x0033#32 ∨ op = 0x0034#32 ∨ op = 0x0093#32)
          (fun _ hop => by
            c0_hstraight
            refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hc1B => ?_)
            have hc1 : rawOpCnt nr = 1 := by
              have heq := bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at hc1B; exact hc1B)
              rw [← hcnt, heq]; rfl
            c0_hstraight
            refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hspB => ?_)
            have hdsp : declSp = 0x0000000200000000#64 :=
              bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at hspB; exact hspB)
            rcases rawOpChildren_cnt1 hctx hfr hc1 with ⟨_, hch1, ha0B, ha0S⟩
            refine wp_join_state (ts := [i64]) (fun r : BitVec 64 => (r, ()))
              (fun r m'' => m'' = m' ∧ Q (r, ()) m')
              (fun _ r m'' ⟨hm'', hq⟩ => by subst hm''; c0_hfast_nogrp_nobound; exact hq)
              (fun JT hJT => by
                (try c0_hstraight)
                refine wp_load_bytes_zero rfl (by decide) hmNode rfl
                  (by rw [nr.toBytes_length]; decide) (by rw [nr.toBytes_length]; decide)
                    nr.slice_a0 ?_
                (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hNodeSp
                refine ⟨isCertW != 0#32, in0, cert, R, hdag, ha0B, ha0S, hhm.elim, ?_⟩
                c0_hstraight
                refine wp_jnz_split' (fun heqB => ?_) (fun _ => by
                  c0_hfast_nogrp_nobound; exact hJT 0#64 m' ⟨rfl, herr0⟩)
                have hsp0 : rawNodeSpack in0 cert nr.a0.toNat = 0x0000000200000000#64 :=
                  of_decide_eq_true (by dsimp [Arg.val, liftCmp,
                    CmpOp.evalBits] at heqB; exact heqB)
                c0_hfast_nogrp_nobound
                exact hJT 1#64 m' ⟨rfl, hQ' 1#64 (Or.inr rfl) (fun _ =>
                  Or.inr (Or.inr (Or.inr (Or.inl ⟨hop, nr.a0.toNat, hch1, hdsp, hsp0⟩))))⟩))
          (fun _ hJ4 => ?_)
        refine wp_jnz_split' (fun h33B => by
          c0_hfast_nogrp_nobound; exact hJ4 (Or.inl (of_decide_eq_true (by
            dsimp [Arg.val, liftCmp, CmpOp.evalBits] at h33B; exact h33B)))) (fun _ => ?_)
        c0_hstraight
        refine wp_jnz_split' (fun h34B => by
          c0_hfast_nogrp_nobound; exact hJ4 (Or.inr (Or.inl (of_decide_eq_true (by
            dsimp [Arg.val, liftCmp, CmpOp.evalBits] at h34B; exact h34B))))) (fun _ => ?_)
        c0_hstraight
        refine wp_jnz_split' (fun h93B => by
          c0_hfast_nogrp_nobound; exact hJ4 (Or.inr (Or.inr (of_decide_eq_true (by
            dsimp [Arg.val, liftCmp, CmpOp.evalBits] at h93B; exact h93B))))) (fun _ => ?_)
        -- 5. REAL_ADD / REAL_MUL
        c0_hstraight
        refine wp_join0_same (op = 0x0035#32 ∨ op = 0x0037#32)
          (fun _ hop => by
            c0_hstraight
            refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hc2B => ?_)
            have hc2 : 2 ≤ (rawOpChildren t.1 (t.2.1 / 4) nr).length := by
              have h1 := bv32_ult_false (by dsimp [Arg.val] at hc2B; exact hc2B)
              rw [rawOpChildren_length, ← hcnt]; exact h1
            c0_hstraight
            refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hspB => ?_)
            have hdsp : declSp = 0x0000000200000000#64 :=
              bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at hspB; exact hspB)
            (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hAllSp
            refine ⟨in0, cert, R, hctx, hfr, hhm.elim, fun r hr01 hrOk => by
              c0_hfast_nogrp_nobound
              exact hQ' r hr01 (fun h1 =>
                Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hop, hc2, hdsp, hrOk h1⟩)))))⟩)
          (fun _ hJ5 => ?_)
        refine wp_jnz_split' (fun h35B => by
          c0_hfast_nogrp_nobound; exact hJ5 (Or.inl (of_decide_eq_true (by
            dsimp [Arg.val, liftCmp, CmpOp.evalBits] at h35B; exact h35B)))) (fun _ => ?_)
        c0_hstraight
        refine wp_jnz_split' (fun h37B => by
          c0_hfast_nogrp_nobound; exact hJ5 (Or.inr (of_decide_eq_true (by
            dsimp [Arg.val, liftCmp, CmpOp.evalBits] at h37B; exact h37B)))) (fun _ => ?_)
        -- 6. REAL_SUB / REAL_DIV / REAL_DIV_TOTAL
        c0_hstraight
        refine wp_join0_same (op = 0x0036#32 ∨ op = 0x0038#32 ∨ op = 0x0039#32)
          (fun _ hop => by
            c0_hstraight
            refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hc2B => ?_)
            have hc2 : rawOpCnt nr = 2 := by
              have heq := bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at hc2B; exact hc2B)
              rw [← hcnt, heq]; rfl
            c0_hstraight
            refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hspB => ?_)
            have hdsp : declSp = 0x0000000200000000#64 :=
              bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at hspB; exact hspB)
            rcases rawOpChildren_cnt2 hctx hfr hc2 with
              ⟨_, hch2, ha0B, ha0S, ha1B, ha1S⟩
            refine wp_join_state (ts := [i64]) (fun r : BitVec 64 => (r, ()))
              (fun r m'' => m'' = m' ∧ Q (r, ()) m')
              (fun _ r m'' ⟨hm'', hq⟩ => by subst hm''; c0_hfast_nogrp_nobound; exact hq)
              (fun JT hJT => by
                (try c0_hstraight)
                refine wp_load_bytes_zero rfl (by decide) hmNode rfl
                  (by rw [nr.toBytes_length]; decide) (by rw [nr.toBytes_length]; decide)
                    nr.slice_a0 ?_
                (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hNodeSp
                refine ⟨isCertW != 0#32, in0, cert, R, hdag, ha0B, ha0S, hhm.elim, ?_⟩
                c0_hstraight
                refine wp_jnz_split' (fun hsp0B => ?_) (fun _ => by
                  c0_hfast_nogrp_nobound; exact hJT 0#64 m' ⟨rfl, herr0⟩)
                have hsp0 : rawNodeSpack in0 cert nr.a0.toNat = 0x0000000200000000#64 :=
                  of_decide_eq_true (by dsimp [Arg.val, liftCmp,
                    CmpOp.evalBits] at hsp0B; exact hsp0B)
                (try c0_hstraight)
                refine wp_load_bytes_off 4 rfl (by decide) hmNode rfl
                  (by rw [nr.toBytes_length]; decide) (by rw [nr.toBytes_length]; decide)
                    nr.slice_a1 ?_
                (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hNodeSp
                refine ⟨isCertW != 0#32, in0, cert, R, hdag, ha1B, ha1S, hhm.elim, ?_⟩
                c0_hstraight
                refine wp_jnz_split' (fun hsp1B => ?_) (fun _ => by
                  c0_hfast_nogrp_nobound; exact hJT 0#64 m' ⟨rfl, herr0⟩)
                have hsp1 : rawNodeSpack in0 cert nr.a1.toNat = 0x0000000200000000#64 :=
                  of_decide_eq_true (by dsimp [Arg.val, liftCmp,
                    CmpOp.evalBits] at hsp1B; exact hsp1B)
                c0_hfast_nogrp_nobound
                exact hJT 1#64 m' ⟨rfl, hQ' 1#64 (Or.inr rfl) (fun _ =>
                  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                    ⟨hop, nr.a0.toNat, nr.a1.toNat, hch2, hdsp, hsp0, hsp1⟩))))))⟩))
          (fun _ hJ6 => ?_)
        refine wp_jnz_split' (fun h36B => by
          c0_hfast_nogrp_nobound; exact hJ6 (Or.inl (of_decide_eq_true (by
            dsimp [Arg.val, liftCmp, CmpOp.evalBits] at h36B; exact h36B)))) (fun _ => ?_)
        c0_hstraight
        refine wp_jnz_split' (fun h38B => by
          c0_hfast_nogrp_nobound; exact hJ6 (Or.inr (Or.inl (of_decide_eq_true (by
            dsimp [Arg.val, liftCmp, CmpOp.evalBits] at h38B; exact h38B))))) (fun _ => ?_)
        c0_hstraight
        refine wp_jnz_split' (fun h39B => by
          c0_hfast_nogrp_nobound; exact hJ6 (Or.inr (Or.inr (of_decide_eq_true (by
            dsimp [Arg.val, liftCmp, CmpOp.evalBits] at h39B; exact h39B))))) (fun _ => ?_)
        -- 7. REAL_LE .. REAL_GT (0x003A .. 0x003D)
        c0_hstraight
        refine wp_jnz_split' (fun hgeAB => ?_) (fun _ => by c0_hfast_nogrp_nobound; exact herr0)
        c0_hstraight
        refine wp_jnz_split' (fun hleDB => ?_) (fun _ => by c0_hfast_nogrp_nobound; exact herr0)
        have hloA : 0x003A ≤ op.toNat := by
          have := of_decide_eq_true
            (by dsimp [Arg.val, liftCmp, CmpOp.evalBits] at hgeAB; exact hgeAB)
          simpa [BitVec.ule] using this
        have hhiD : op.toNat ≤ 0x003D := by
          have := of_decide_eq_true
            (by dsimp [Arg.val, liftCmp, CmpOp.evalBits] at hleDB; exact hleDB)
          simpa [BitVec.ule] using this
        c0_hstraight
        refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hc2B => ?_)
        have hc2 : rawOpCnt nr = 2 := by
          have heq := bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at hc2B; exact hc2B)
          rw [← hcnt, heq]; rfl
        c0_hstraight
        refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hspB => ?_)
        have hdsp : declSp = 0#64 :=
          bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at hspB; exact hspB)
        rcases rawOpChildren_cnt2 hctx hfr hc2 with ⟨_, hch2, ha0B, ha0S, ha1B, ha1S⟩
        refine wp_join_state (ts := [i64]) (fun r : BitVec 64 => (r, ()))
          (fun r m'' => m'' = m' ∧ Q (r, ()) m')
          (fun _ r m'' ⟨hm'', hq⟩ => by subst hm''; c0_hfast_nogrp_nobound; exact hq)
          (fun JT hJT => by
            (try c0_hstraight)
            refine wp_load_bytes_zero rfl (by decide) hmNode rfl
              (by rw [nr.toBytes_length]; decide) (by rw [nr.toBytes_length]; decide) nr.slice_a0 ?_
            (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hNodeSp
            refine ⟨isCertW != 0#32, in0, cert, R, hdag, ha0B, ha0S, hhm.elim, ?_⟩
            c0_hstraight
            refine wp_jnz_split' (fun hsp0B => ?_) (fun _ => by
              c0_hfast_nogrp_nobound; exact hJT 0#64 m' ⟨rfl, herr0⟩)
            have hsp0 : rawNodeSpack in0 cert nr.a0.toNat = 0x0000000200000000#64 :=
              of_decide_eq_true (by dsimp [Arg.val, liftCmp, CmpOp.evalBits] at hsp0B; exact hsp0B)
            (try c0_hstraight)
            refine wp_load_bytes_off 4 rfl (by decide) hmNode rfl
              (by rw [nr.toBytes_length]; decide) (by rw [nr.toBytes_length]; decide) nr.slice_a1 ?_
            (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hNodeSp
            refine ⟨isCertW != 0#32, in0, cert, R, hdag, ha1B, ha1S, hhm.elim, ?_⟩
            c0_hstraight
            refine wp_jnz_split' (fun hsp1B => ?_) (fun _ => by
              c0_hfast_nogrp_nobound; exact hJT 0#64 m' ⟨rfl, herr0⟩)
            have hsp1 : rawNodeSpack in0 cert nr.a1.toNat = 0x0000000200000000#64 :=
              of_decide_eq_true (by dsimp [Arg.val, liftCmp, CmpOp.evalBits] at hsp1B; exact hsp1B)
            c0_hfast_nogrp_nobound
            exact hJT 1#64 m' ⟨rfl, hQ' 1#64 (Or.inr rfl) (fun _ =>
              Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                ⟨hloA, hhiD, nr.a0.toNat, nr.a1.toNat, hch2, hdsp, hsp0, hsp1⟩))))))⟩)

/-! ## 3. `cpc_is_var_sym_node` WP Proof -/

public theorem cpc_is_var_sym_node_wp (Γ : Env)
    (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec) :
    ∀ xs m Q X, cpcIsVarSymNodeSpec xs m Q X →
      Func.wp Γ cpc_is_var_sym_node_body xs m Q X := by
  rintro ⟨in0Ptr, certPtr, nid, ⟨⟩⟩ m Q X ⟨mode, isCert, in0, cert, R, hdagm, hnid, hsymB, hm, hQ⟩
  have herr0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  have hdag := hdagm.1
  let nr := rawNodeRec in0 cert nid.toNat
  unfold Func.wp cpc_is_var_sym_node_body
  (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hAddr
  refine ⟨isCert, in0, cert, R, hdag, hnid, hm, ?_⟩
  obtain ⟨Rboth, hmBoth⟩ := focus_probHdr_and_rawNodeRec hdag hnid hm
  have hmPh : (bytes in0Ptr (probHdrAt in0).toBytes ⋆
      (bytes (rawNodeAddr in0Ptr certPtr in0 cert nid.toNat) nr.toBytes ⋆ Rboth)) m := by
    framecalc using hmBoth
  have hmNode : (bytes (rawNodeAddr in0Ptr certPtr in0 cert nid.toNat) nr.toBytes ⋆
      (bytes in0Ptr (probHdrAt in0).toBytes ⋆ Rboth)) m := by framecalc using hmBoth
  (try c0_hstraight)
  refine wp_load_bytes_off 8 rfl (by decide) hmNode rfl
    (by rw [nr.toBytes_length]; decide) (by rw [nr.toBytes_length]; decide) nr.slice_op_ar ?_
  c0_hstraight
  refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hopB => ?_)
  have hopEq : nr.op_ar = 0x00050000#32 :=
    bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at hopB; exact hopB)
  (try c0_hstraight)
  refine wp_load_bytes_off 4 rfl (by decide) hmNode rfl
    (by rw [nr.toBytes_length]; decide) (by rw [nr.toBytes_length]; decide) nr.slice_a1 ?_
  c0_hstraight
  refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun ha1B => ?_)
  have ha1Eq : nr.a1 = 0#32 :=
    bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at ha1B; exact ha1B)
  have ha0Lt := hsymB hopEq
  obtain ⟨Rsym, hmSymAll⟩ := rawDag_focus_sym hdag ha0Lt hm
  have hmSym : (bytes (rawSymAddr in0Ptr certPtr in0 cert nr.a0.toNat)
      (rawSymRec in0 cert nr.a0.toNat).toBytes ⋆
      (bytes in0Ptr (probHdrAt in0).toBytes ⋆ Rsym)) m := by framecalc using hmSymAll
  -- Join on `sym_addr = (nr->a0 < ph->n_syms) ? ... : ...`
  refine wp_join_state (ts := [i64]) (fun sa : BitVec 64 => (sa, ()))
    (fun sa m' => m' = m ∧ sa = rawSymAddr in0Ptr certPtr in0 cert nr.a0.toNat)
    (fun _ sa m' ⟨hm', hsa⟩ => by
      subst hm'; subst hsa
      let yr := rawSymRec in0 cert nr.a0.toNat
      refine wp_join_state (ts := [i64]) (fun r : BitVec 64 => (r, ()))
        (fun r m'' => m'' = m' ∧ Q (r, ()) m')
        (fun _ r m'' ⟨hm'', hq⟩ => by subst hm''; c0_hfast_nogrp_nobound; exact hq)
        (fun JT hJT => by
          (try c0_hstraight)
          refine wp_load_bytes_off 4 rfl (by decide) hmSym rfl
            (by rw [yr.toBytes_length]; decide) (by rw [yr.toBytes_length]; decide)
              yr.slice_kind_arity ?_
          c0_hstraight
          refine wp_jnz_split' (fun hvB => ?_) (fun _ => by
            c0_hfast_nogrp_nobound; exact hJT 0#64 m' ⟨rfl, herr0⟩)
          have hvar : (yr.kind_arity &&& 0xFF#32) = 1#32 :=
            of_decide_eq_true (by dsimp [Arg.val, liftCmp, CmpOp.evalBits] at hvB; exact hvB)
          c0_hfast_nogrp_nobound
          exact hJT 1#64 m' ⟨rfl, hQ 1#64 (Or.inr rfl) (fun _ => ⟨hopEq, ha1Eq, hvar⟩)⟩))
    (fun JS hJS => by
      (try c0_hstraight)
      refine wp_load_bytes_zero rfl (by decide) hmNode rfl
        (by rw [nr.toBytes_length]; decide) (by rw [nr.toBytes_length]; decide) nr.slice_a0 ?_
      (try c0_hstraight)
      refine wp_load_hdr64_u32 12 hmPh (congrArg (_ + ·) rfl) (CpcProbHdr.toBytes_length _)
        (by decide) (CpcProbHdr.slice_n_syms _) ?_
      c0_hstraight
      refine wp_jnz_split' (fun hltB => ?_) (fun hgeB => ?_)
      · have hltP : nr.a0.toNat < (probHdrAt in0).toWire.nSyms.toNat :=
          bv32_ult_true (by dsimp [Arg.val] at hltB; exact hltB)
        (try c0_hstraight)
        refine wp_load_hdr64_u32 8 hmPh (congrArg (_ + ·) rfl) (CpcProbHdr.toBytes_length _)
          (by decide) (CpcProbHdr.slice_n_sorts _) ?_
        (try c0_hstraight)
        refine wp_load_bytes_zero rfl (by decide) hmNode rfl
          (by rw [nr.toBytes_length]; decide) (by rw [nr.toBytes_length]; decide) nr.slice_a0 ?_
        c0_hfast_nogrp_nobound
        exact hJS _ m ⟨rfl, prob_sym_addr_eq in0Ptr certPtr hltP⟩
      · have hgeP : (probHdrAt in0).toWire.nSyms.toNat ≤ nr.a0.toNat :=
          bv32_ult_false (by dsimp [Arg.val] at hgeB; exact hgeB)
        have hisCert : isCert = true := by
          cases isCert with
          | true => rfl
          | false =>
            simp only [rawSymBound, Bool.false_eq_true, ↓reduceIte] at ha0Lt
            dsimp only [nr] at hgeP; omega
        subst hisCert
        have hmCert := cpcBufs_cert rfl hm
        have hcf := (hdag.2.2).1
        have hcertFit := (hdag.2.2).2.1
        have hmCh := bytes_focus_certHdr hcf.1 (by omega) hmCert
        (try c0_hstraight)
        refine wp_load_hdr64_u32 8 hmCh (congrArg (_ + ·) rfl) (CpcCertHdr.toBytes_length _)
          (by decide) (CpcCertHdr.slice_n_sorts_x _) ?_
        (try c0_hstraight)
        refine wp_load_bytes_zero rfl (by decide) hmNode rfl
          (by rw [nr.toBytes_length]; decide) (by rw [nr.toBytes_length]; decide) nr.slice_a0 ?_
        (try c0_hstraight)
        refine wp_load_hdr64_u32 12 hmPh (congrArg (_ + ·) rfl) (CpcProbHdr.toBytes_length _)
          (by decide) (CpcProbHdr.slice_n_syms _) ?_
        c0_hfast_nogrp_nobound
        exact hJS _ m ⟨rfl, cert_sym_addr_eq in0Ptr certPtr hgeP⟩)

end LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate
