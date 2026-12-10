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
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.TypingTables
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
open LeanQbe.T.Examples.Cpc.SmtLib2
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

/-! ## 4. Mode Sort-Record Focus & `ExtSortsMatchP` / `ExtNodesMatchP` Typing Bridges -/

/-- Virtual address of global sort record `sid` in `PROB.SORT` (`sid < n_sorts`) or
`CERT.SORTX` (`sid ≥ n_sorts`). -/
@[expose] public noncomputable def rawSortAddr (in0Ptr certPtr : BitVec 64)
    (in0 : List UInt8) (sid : Nat) : BitVec 64 :=
  let ph := (probHdrAt in0).toWire
  if sid < ph.nSorts.toNat then
    in0Ptr + BitVec.ofNat 64 (64 + 16 * sid)
  else
    certPtr + BitVec.ofNat 64 (64 + 16 * (sid - ph.nSorts.toNat))

public theorem rawDag_focus_sort {isCert : Bool} {in0Ptr certPtr : BitVec 64}
    {in0 cert : List UInt8} {sid : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hdag : RawDagFramed isCert in0Ptr in0 certPtr cert)
    (hsid : sid < rawSortBound isCert in0 cert)
    (hm : (cpcBufs isCert in0Ptr in0 certPtr cert ⋆ R) m) :
    ∃ R_sort : Mem 64 → Prop,
      (bytes in0Ptr (probHdrAt in0).toBytes ⋆
        bytes (rawSortAddr in0Ptr certPtr in0 sid)
          (rawSortRec in0 cert (probHdrAt in0).toWire.nSorts.toNat sid).toBytes ⋆
        R_sort) m := by
  rcases hdag with ⟨hpf, hin0Fit, hcertB⟩
  have hpb := probLayout_bounds hpf; dsimp only at hpb
  by_cases hltP : sid < (probHdrAt in0).toWire.nSorts.toNat
  · let relOff := 16 * sid
    have hrelB : relOff + 16 ≤ (in0.drop 64).length := by
      simp only [List.length_drop, relOff]; omega
    have hm0 := bytes_focus_probHdr hpf.1 (by omega) (cpcBufs_in0 hm)
    have hm1 : (bytes (in0Ptr + 64#64) (in0.drop 64) ⋆
        (bytes in0Ptr (probHdrAt in0).toBytes ⋆
         (if isCert then bytes certPtr cert ⋆ R else R))) m := by framecalc using hm0
    have hm2 := bytes_focus_sortRec (off := relOff) hrelB
      (by simp only [List.length_drop]; omega) hm1
    rw [sortRecAt_drop 64 relOff, ptr_add_ofNat_assoc in0Ptr 64 relOff] at hm2
    have hA : rawSortAddr in0Ptr certPtr in0 sid =
        in0Ptr + BitVec.ofNat 64 (64 + relOff) := by unfold rawSortAddr; simp [hltP, relOff]
    have hR : rawSortRec in0 cert (probHdrAt in0).toWire.nSorts.toNat sid =
        sortRecAt in0 (64 + relOff) := by unfold rawSortRec; simp [hltP, relOff]
    rw [← hA, ← hR] at hm2
    have hm3 : (bytes in0Ptr (probHdrAt in0).toBytes ⋆
        bytes (rawSortAddr in0Ptr certPtr in0 sid)
          (rawSortRec in0 cert (probHdrAt in0).toWire.nSorts.toNat sid).toBytes ⋆
        (bytes (in0Ptr + 64#64) ((in0.drop 64).take relOff) ⋆
         bytes (in0Ptr + 64#64 + BitVec.ofNat 64 (relOff + 16))
           ((in0.drop 64).drop (relOff + 16)) ⋆
         (if isCert then bytes certPtr cert ⋆ R else R))) m := by framecalc using hm2
    exact ⟨_, hm3⟩
  · have hisCert : isCert = true := by
      cases isCert with
      | true => rfl
      | false =>
        simp only [rawSortBound, Bool.false_eq_true, ↓reduceIte] at hsid; exact absurd hsid hltP
    subst hisCert
    simp only [↓reduceIte] at hcertB
    rcases hcertB with ⟨hcf, hcertFit, _, _, _⟩
    have hcb := certLayout_bounds hcf; dsimp only at hcb
    simp only [rawSortBound, ↓reduceIte] at hsid
    let kIdx := sid - (probHdrAt in0).toWire.nSorts.toNat
    let cOff := 64 + 16 * kIdx
    have hoffB : cOff + 16 ≤ cert.length := by dsimp only [cOff, kIdx]; omega
    have hmCert : (bytes certPtr cert ⋆ (bytes in0Ptr in0 ⋆ R)) m := cpcBufs_cert rfl hm
    have hmSort := bytes_focus_sortRec (off := cOff) hoffB (by omega) hmCert
    have hA : rawSortAddr in0Ptr certPtr in0 sid =
        certPtr + BitVec.ofNat 64 cOff := by unfold rawSortAddr; simp [hltP, cOff, kIdx]
    have hR : rawSortRec in0 cert (probHdrAt in0).toWire.nSorts.toNat sid =
        sortRecAt cert cOff := by unfold rawSortRec; simp [hltP, cOff, kIdx]
    rw [← hA, ← hR] at hmSort
    have hmIn0 : (bytes in0Ptr in0 ⋆
        (bytes (rawSortAddr in0Ptr certPtr in0 sid)
           (rawSortRec in0 cert (probHdrAt in0).toWire.nSorts.toNat sid).toBytes ⋆
         bytes certPtr (cert.take cOff) ⋆
         bytes (certPtr + BitVec.ofNat 64 (cOff + 16)) (cert.drop (cOff + 16)) ⋆ R)) m := by
      framecalc using hmSort
    have hmPh := bytes_focus_probHdr hpf.1 (by omega) hmIn0
    have hmFinal : (bytes in0Ptr (probHdrAt in0).toBytes ⋆
        bytes (rawSortAddr in0Ptr certPtr in0 sid)
          (rawSortRec in0 cert (probHdrAt in0).toWire.nSorts.toNat sid).toBytes ⋆
        (bytes (in0Ptr + 64#64) (in0.drop 64) ⋆
         bytes certPtr (cert.take cOff) ⋆
         bytes (certPtr + BitVec.ofNat 64 (cOff + 16)) (cert.drop (cOff + 16)) ⋆ R)) m := by
      framecalc using hmPh
    exact ⟨_, hmFinal⟩

public theorem prob_sort_addr_eq (in0Ptr certPtr : BitVec 64) {in0 : List UInt8}
    {sidW : BitVec 32} (hlt : sidW.toNat < (probHdrAt in0).toWire.nSorts.toNat) :
    in0Ptr + (64 : Val i64) + (BitVec.setWidth 64 sidW <<< (4 : Val i64)) =
      rawSortAddr in0Ptr certPtr in0 sidW.toNat := by
  unfold rawSortAddr; simp only [hlt, ↓reduceIte]
  have hsh : (BitVec.setWidth 64 sidW <<< (4 : Val i64)) = BitVec.ofNat 64 (16 * sidW.toNat) :=
    bv32_idx_shl4_eq sidW
  rw [hsh]; change in0Ptr + BitVec.ofNat 64 64 + _ = _
  rw [ptr_add_ofNat_assoc]

public theorem cert_sort_addr_eq (in0Ptr certPtr : BitVec 64) {in0 : List UInt8}
    {sidW : BitVec 32} (hge : (probHdrAt in0).toWire.nSorts.toNat ≤ sidW.toNat) :
    certPtr + (64 : Val i64) +
        (BitVec.setWidth 64 (sidW - (probHdrAt in0).n_sorts) <<< (4 : Val i64)) =
      rawSortAddr in0Ptr certPtr in0 sidW.toNat := by
  have hnot : ¬ (sidW.toNat < (probHdrAt in0).toWire.nSorts.toNat) := Nat.not_lt.mpr hge
  have hnsEq : (probHdrAt in0).n_sorts.toNat = (probHdrAt in0).toWire.nSorts.toNat := rfl
  have hge' : (probHdrAt in0).n_sorts.toNat ≤ sidW.toNat := by rwa [hnsEq]
  have hsub : (sidW - (probHdrAt in0).n_sorts).toNat =
      sidW.toNat - (probHdrAt in0).toWire.nSorts.toNat := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hge'), hnsEq]
  have hsh : (BitVec.setWidth 64 (sidW - (probHdrAt in0).n_sorts) <<< (4 : Val i64)) =
      BitVec.ofNat 64 (16 * (sidW.toNat - (probHdrAt in0).toWire.nSorts.toNat)) := by
    have h1 := bv32_idx_shl4_eq (sidW - (probHdrAt in0).n_sorts)
    rw [hsub] at h1; exact h1
  unfold rawSortAddr; simp only [hnot, ↓reduceIte]
  rw [hsh]; change certPtr + BitVec.ofNat 64 64 + _ = _
  rw [ptr_add_ofNat_assoc]

public theorem rawSortMatchMode_of_exact {mode : BitVec 64} {in0 cert : List UInt8}
    {nSorts sid1 sid2 : Nat} (h : RawSortMatchExact in0 cert nSorts sid1 sid2) :
    RawSortMatchMode mode in0 cert nSorts sid1 sid2 := by
  unfold RawSortMatchMode
  cases modeAllowSubExt mode
  · exact h.1
  · exact h

public theorem rawSortTableMode_sortRec_ok {mode : BitVec 64} {isCert : Bool}
    {in0Ptr certPtr : BitVec 64} {in0 cert : List UInt8} {sid : Nat}
    (hdag : RawDagFramed isCert in0Ptr in0 certPtr cert)
    (hSortsP : RawSortTableOkMode mode in0 (probHdrAt in0).toWire.layout.sortOff
      (probHdrAt in0).toWire.nSorts.toNat 0)
    (hSortsC : isCert = true →
      let ch := (certHdrAt cert).toWire
      RawSortTableOkMode mode cert ch.layout.sortXOff ch.nSortsX.toNat
        (probHdrAt in0).toWire.nSorts.toNat)
    (hsid : sid < rawSortBound isCert in0 cert) :
    let sr := rawSortRec in0 cert (probHdrAt in0).toWire.nSorts.toNat sid
    RawOneSortOkMode mode sr sid ∧
    (sr.kind = 4#32 → sr.a.toNat < sid ∧ sr.b.toNat < sid) := by
  have hpb := probLayout_bounds hdag.1
  have hok : RawOneSortOkMode mode
      (rawSortRec in0 cert (probHdrAt in0).toWire.nSorts.toNat sid) sid := by
    by_cases hlt : sid < (probHdrAt in0).toWire.nSorts.toNat
    · have h1 := hSortsP sid hlt
      rw [hpb.1, Nat.zero_add] at h1
      simpa [rawSortRec, hlt] using h1
    · have hisC : isCert = true := by
        cases isCert with
        | true => rfl
        | false =>
          simp only [rawSortBound, Bool.false_eq_true, ↓reduceIte] at hsid; exact absurd hsid hlt
      subst hisC
      have hcb := certLayout_bounds hdag.2.2.1
      simp only [rawSortBound, ↓reduceIte] at hsid
      have h1 := hSortsC rfl (sid - (probHdrAt in0).toWire.nSorts.toNat) (by omega)
      rw [hcb.1, show (probHdrAt in0).toWire.nSorts.toNat +
          (sid - (probHdrAt in0).toWire.nSorts.toNat) = sid by omega] at h1
      simpa [rawSortRec, hlt] using h1
  refine ⟨hok, fun hk4 => ?_⟩
  let sr := rawSortRec in0 cert (probHdrAt in0).toWire.nSorts.toNat sid
  change sr.kind = 4#32 at hk4
  have hok' : RawOneSortOkMode mode sr sid := hok
  unfold RawOneSortOkMode at hok'
  cases hsub : modeAllowSubExt mode
  · rw [hsub] at hok'; simp only [Bool.false_eq_true, ↓reduceIte] at hok'
    rcases hok'.2.2 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | h | ⟨h, _⟩ <;>
      (rw [hk4] at h; exact absurd h (by decide))
  · rw [hsub] at hok'; simp only [↓reduceIte] at hok'
    rcases hok'.2 with ⟨_, hbr⟩ | ⟨_, ha, hb⟩
    · rcases hbr with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | h | ⟨h, _⟩ <;>
        (rw [hk4] at h; exact absurd h (by decide))
    · exact ⟨ha, hb⟩

/-- Combined sort-table match invariant supporting both `phase1SortPack` sorts (`tag ≠ 4`) and
`CPC_SORT_ARRAY` (`tag = 4`, `kind = 4`, `sorts[s] = .array sorts[sr.a] sorts[sr.b]`). -/
@[expose] public def ExtSortsMatchP (in0 cert : List UInt8) (sorts : Array SmtSort) : Prop :=
  let nSorts := (probHdrAt in0).toWire.nSorts.toNat
  ∀ s (hs : s < sorts.size),
    let sr := rawSortRec in0 cert nSorts s
    let sp := rawSortPack in0 cert nSorts s
    ((sp >>> 32) = 4#64 ∧
      sr.kind = 4#32 ∧
      ∃ (ha : sr.a.toNat < s) (hb : sr.b.toNat < s),
        sorts[s]'hs = .array (sorts[sr.a.toNat]'(by omega)) (sorts[sr.b.toNat]'(by omega))) ∨
    ((sp >>> 32) ≠ 4#64 ∧
      phase1SortPack (sorts[s]'hs) = some sp)

/-- Combined node-table match invariant tracking exact sort index `acc[c].sort = sorts[nr.sort_id]`,
numeral literal summaries, and `.varSym` binder markers. -/
@[expose] public def ExtNodesMatchP (in0 cert : List UInt8) (sorts : Array SmtSort)
    (acc : Array ValidNodeInfo) : Prop :=
  ∀ (c : Nat) (hc : c < acc.size),
    (∃ hsid : (rawNodeRec in0 cert c).sort_id.toNat < sorts.size,
      acc[c].sort = sorts[(rawNodeRec in0 cert c).sort_id.toNat]'hsid) ∧
    (rawNodeNatLitCode in0 cert c ≠ 0xFFFFFFFFFFFFFFFF#64 → acc[c].natLit?.isSome = true) ∧
    ((rawNodeNatLitCode in0 cert c).toNat < 0xFFFFFFFFFFFFFFFE →
      acc[c].natLit? = some (rawNodeNatLitCode in0 cert c).toNat) ∧
    (RawIsVarSymNode in0 cert c → acc[c].varSymId?.isSome = true)

public theorem extNodesMatchP_push {in0 cert : List UInt8} {sorts : Array SmtSort}
    {acc : Array ValidNodeInfo} {info : ValidNodeInfo}
    (hacc : ExtNodesMatchP in0 cert sorts acc)
    (hsid : (rawNodeRec in0 cert acc.size).sort_id.toNat < sorts.size)
    (hsort : info.sort = sorts[(rawNodeRec in0 cert acc.size).sort_id.toNat]'hsid)
    (hns : rawNodeNatLitCode in0 cert acc.size ≠ 0xFFFFFFFFFFFFFFFF#64 →
      info.natLit?.isSome = true)
    (hnv : (rawNodeNatLitCode in0 cert acc.size).toNat < 0xFFFFFFFFFFFFFFFE →
      info.natLit? = some (rawNodeNatLitCode in0 cert acc.size).toNat)
    (hvar : RawIsVarSymNode in0 cert acc.size → info.varSymId?.isSome = true) :
    ExtNodesMatchP in0 cert sorts (acc.push info) := by
  intro c hc; rw [Array.size_push] at hc
  by_cases hlt : c < acc.size
  · simp only [Array.getElem_push_lt hlt]; exact hacc c hlt
  · have heq : c = acc.size := by omega
    subst heq; simp only [Array.getElem_push_eq]; exact ⟨⟨hsid, hsort⟩, hns, hnv, hvar⟩

public theorem extSortsMatchP_nonArray {in0 cert : List UInt8} {sorts : Array SmtSort}
    (hsorts : ExtSortsMatchP in0 cert sorts) {s : Nat} (hs : s < sorts.size)
    (hne4 : (rawSortPack in0 cert (probHdrAt in0).toWire.nSorts.toNat s >>> 32) ≠ 4#64) :
    phase1SortPack (sorts[s]'hs) =
      some (rawSortPack in0 cert (probHdrAt in0).toWire.nSorts.toNat s) := by
  rcases hsorts s hs with ⟨h4, _⟩ | ⟨_, hpk⟩
  · exact absurd h4 hne4
  · exact hpk

public theorem extSortsMatchP_eq_of_matchExact {in0 cert : List UInt8} {sorts : Array SmtSort}
    (hsorts : ExtSortsMatchP in0 cert sorts) {i j : Nat}
    (hi : i < sorts.size) (hj : j < sorts.size)
    (hm : RawSortMatchExact in0 cert (probHdrAt in0).toWire.nSorts.toNat i j) :
    sorts[i]'hi = sorts[j]'hj := by
  by_cases h4 : (rawSortPack in0 cert (probHdrAt in0).toWire.nSorts.toNat i >>> 32) = 4#64
  · have heq := hm.2 h4; subst heq; rfl
  · have hpi := extSortsMatchP_nonArray hsorts hi h4
    have hpj := extSortsMatchP_nonArray hsorts hj (by rwa [← hm.1])
    rw [hm.1] at hpi
    exact phase1SortPack_inj hpi hpj

public theorem extNodesMatchP_nonArray_spack {in0 cert : List UInt8} {sorts : Array SmtSort}
    {acc : Array ValidNodeInfo}
    (hsorts : ExtSortsMatchP in0 cert sorts)
    (hnodes : ExtNodesMatchP in0 cert sorts acc)
    {c : Nat} (hc : c < acc.size)
    (hne4 : (rawNodeSpack in0 cert c >>> 32) ≠ 4#64) :
    phase1SortPack acc[c].sort = some (rawNodeSpack in0 cert c) := by
  rcases (hnodes c hc).1 with ⟨hsid, hsortEq⟩
  rw [hsortEq]
  exact extSortsMatchP_nonArray hsorts hsid hne4

/-! ## 5. Mode Operator Typing Bridges (`Core+ArrGuard`, `Int`, `Real`, `BV`, `Array`) -/

local macro "chk_ext_op" "[" hs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    dsimp only [checkOpTypingB]
    simp only [List.isEmpty_nil, List.map_cons, List.map_nil, ↓reduceDIte, ↓reduceIte,
      beq_self_eq_true, Bool.and_self, Bool.and_true, Bool.true_and, $hs,*]))

private theorem nonArr4_of_eq {sp v : BitVec 64} (h : sp = v) (hv : (v >>> 32) ≠ 4#64) :
    (sp >>> 32) ≠ 4#64 := by
  rw [h]; exact hv

public theorem checkOpTypingB_of_rawOpCore_ext {in0 cert : List UInt8}
    {sorts : Array SmtSort} {acc : Array ValidNodeInfo}
    {children : List Nat} {op : BitVec 32} {selfSid : Nat} (hselfLt : selfSid < sorts.size)
    (hsorts : ExtSortsMatchP in0 cert sorts)
    (hnodes : ExtNodesMatchP in0 cert sorts acc)
    (hchLt : ∀ c ∈ children, c < acc.size)
    (hok : RawOpCoreOk in0 cert children op
      (rawSortPack in0 cert (probHdrAt in0).toWire.nSorts.toNat selfSid))
    (hguard : RawOpCoreArrGuardOk in0 cert children op
      (rawSortPack in0 cert (probHdrAt in0).toWire.nSorts.toNat selfSid) selfSid) :
    ∃ nodeOp : NodeOp,
      NodeOp.ofUInt16? (UInt16.ofNat op.toNat) = some nodeOp ∧
      isNonOpNodeTag nodeOp = false ∧
      isBinderNodeOp nodeOp = false ∧
      checkOpTypingB acc nodeOp children (sorts[selfSid]'hselfLt) = true := by
  let nSorts := (probHdrAt in0).toWire.nSorts.toNat
  let declSp := rawSortPack in0 cert nSorts selfSid
  have hdBoolOf (hdB : declSp = 0#64) : sorts[selfSid]'hselfLt = .bool :=
    (phase1SortPack_eq_bool_iff
      (extSortsMatchP_nonArray hsorts hselfLt (nonArr4_of_eq hdB (by decide)))).mp hdB
  have hcBoolOf {c : Nat} (hcLt : c < acc.size) (hspB : rawNodeSpack in0 cert c = 0#64) :
      acc[c].sort = .bool :=
    (phase1SortPack_eq_bool_iff
      (extNodesMatchP_nonArray_spack hsorts hnodes hcLt (nonArr4_of_eq hspB (by decide)))).mp hspB
  dsimp only [RawOpCoreOk] at hok
  rcases hok with
    ⟨hTF, rfl, hdB⟩ |
    ⟨rfl, c0, rfl, hdB, hsp0⟩ |
    ⟨hAOX, hlen2, hdB, hall⟩ |
    ⟨rfl, c0, c1, rfl, hdB, hsp0, hsp1⟩ |
    ⟨hED, hlen2, hdB, c0, rest, hcons, hall⟩ |
    ⟨rfl, c0, c1, c2, rfl, hsp0, hsp2, hd1⟩ |
    ⟨rfl, c0, rfl, hd0⟩
  · have hd := hdBoolOf hdB; rw [hd]
    rcases hTF with rfl | rfl
    · exact ⟨.boolTrue, rfl, rfl, rfl, by chk_ext_op []⟩
    · exact ⟨.boolFalse, rfl, rfl, rfl, by chk_ext_op []⟩
  · have hd := hdBoolOf hdB; rw [hd]
    have hc0Lt := hchLt c0 (List.mem_cons_self ..)
    have hs0 := hcBoolOf hc0Lt hsp0
    exact ⟨.not, rfl, rfl, rfl, by chk_ext_op [hc0Lt, hs0]⟩
  · have hd := hdBoolOf hdB; rw [hd]
    have hallB : allEqSort .bool
        (children.map fun c => if h : c < acc.size then acc[c].sort else .bool) = true := by
      rw [allEqSort_eq_true_iff]
      intro s hs; rw [List.mem_map] at hs; rcases hs with ⟨c, hcMem, rfl⟩
      have hcLt := hchLt c hcMem; simp only [hcLt, ↓reduceDIte]
      exact hcBoolOf hcLt (hall c hcMem)
    rcases hAOX with rfl | rfl | rfl
    · exact ⟨.and, rfl, rfl, rfl, by chk_ext_op [hlen2, decide_true, hallB]⟩
    · exact ⟨.or, rfl, rfl, rfl, by chk_ext_op [hlen2, decide_true, hallB]⟩
    · exact ⟨.xor, rfl, rfl, rfl, by chk_ext_op [hlen2, decide_true, hallB]⟩
  · have hd := hdBoolOf hdB; rw [hd]
    have hc0Lt := hchLt c0 (List.mem_cons_self ..)
    have hc1Lt := hchLt c1 (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have hs0 := hcBoolOf hc0Lt hsp0; have hs1 := hcBoolOf hc1Lt hsp1
    exact ⟨.implies, rfl, rfl, rfl, by chk_ext_op [hc0Lt, hc1Lt, hs0, hs1]⟩
  · have hd := hdBoolOf hdB; rw [hd]
    subst hcons
    rcases rest with _ | ⟨c1, rs⟩
    · simp only [List.length_cons, List.length_nil] at hlen2; omega
    · have hc0Lt := hchLt c0 (List.mem_cons_self ..)
      have hc1Lt := hchLt c1 (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      have heqC0 : ∀ c ∈ c1 :: rs, ∀ hcLt : c < acc.size, acc[c].sort = acc[c0].sort := by
        intro c hcTail hcLt
        rcases (hnodes c hcLt).1 with ⟨hsidC, hsortC⟩
        rcases (hnodes c0 hc0Lt).1 with ⟨hsid0, hsort0⟩
        rw [hsortC, hsort0]
        apply extSortsMatchP_eq_of_matchExact hsorts hsidC hsid0
        refine ⟨hall c (List.mem_cons_of_mem c0 hcTail), fun h4 => ?_⟩
        have h40 : (rawNodeSpack in0 cert c0 >>> 32) = 4#64 := by
          change (rawNodeSpack in0 cert c >>> 32) = 4#64 at h4
          rw [← hall c (List.mem_cons_of_mem c0 hcTail)]; exact h4
        exact hguard.2.2 hED c0 (c1 :: rs) rfl h40 c hcTail
      have hallS : allEqSort acc[c0].sort
          (acc[c1].sort :: (rs.map fun c =>
            if h : c < acc.size then acc[c].sort else .bool)) = true := by
        rw [allEqSort_eq_true_iff]
        intro s hs
        rcases List.mem_cons.mp hs with rfl | hrs
        · exact heqC0 c1 (List.mem_cons_self ..) hc1Lt
        · rw [List.mem_map] at hrs; rcases hrs with ⟨c, hcRs, rfl⟩
          have hcLt := hchLt c (List.mem_cons_of_mem c0 (List.mem_cons_of_mem c1 hcRs))
          simp only [hcLt, ↓reduceDIte]
          exact heqC0 c (List.mem_cons_of_mem c1 hcRs) hcLt
      rcases hED with rfl | rfl
      · exact ⟨.eq, rfl, rfl, rfl, by chk_ext_op [hc0Lt, hc1Lt, hallS]⟩
      · exact ⟨.distinct, rfl, rfl, rfl, by chk_ext_op [hc0Lt, hc1Lt, hallS]⟩
  · have hc0Lt := hchLt c0 (List.mem_cons_self ..)
    have hc1Lt := hchLt c1 (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have hc2Lt := hchLt c2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have hs0 := hcBoolOf hc0Lt hsp0
    rcases (hnodes c1 hc1Lt).1 with ⟨hsid1, hsort1⟩
    rcases (hnodes c2 hc2Lt).1 with ⟨hsid2, hsort2⟩
    have hd1S : sorts[selfSid]'hselfLt = acc[c1].sort := by
      rw [hsort1]
      apply extSortsMatchP_eq_of_matchExact hsorts hselfLt hsid1
      refine ⟨hd1, fun h4 => ?_⟩
      exact (hguard.2.1 rfl h4 c0 c1 c2 rfl).1.symm
    have hs21 : acc[c1].sort = acc[c2].sort := by
      rw [hsort1, hsort2]
      apply extSortsMatchP_eq_of_matchExact hsorts hsid1 hsid2
      refine ⟨hsp2.symm, fun h4 => ?_⟩
      have h4d : (declSp >>> 32) = 4#64 := by dsimp only [declSp, nSorts]; rw [hd1]; exact h4
      rcases hguard.2.1 rfl h4d c0 c1 c2 rfl with ⟨he1, he2⟩
      exact he1.trans he2.symm
    exact ⟨.ite, rfl, rfl, rfl, by chk_ext_op [hc0Lt, hc1Lt, hc2Lt, hs0, hs21, hd1S]⟩
  · have hc0Lt := hchLt c0 (List.mem_cons_self ..)
    rcases (hnodes c0 hc0Lt).1 with ⟨hsid0, hsort0⟩
    have hd0S : sorts[selfSid]'hselfLt = acc[c0].sort := by
      rw [hsort0]
      apply extSortsMatchP_eq_of_matchExact hsorts hselfLt hsid0
      refine ⟨hd0.symm, fun h4 => ?_⟩
      exact (hguard.1 rfl h4 c0 (List.mem_cons_self ..)).symm
    exact ⟨.purify, rfl, rfl, rfl, by chk_ext_op [hc0Lt, hd0S]⟩

public theorem checkOpTypingB_of_rawOpArrayOk {in0 cert : List UInt8}
    {sorts : Array SmtSort} {acc : Array ValidNodeInfo}
    {children : List Nat} {op : BitVec 32} {selfSid : Nat} (hselfLt : selfSid < sorts.size)
    (hsorts : ExtSortsMatchP in0 cert sorts)
    (hnodes : ExtNodesMatchP in0 cert sorts acc)
    (hchLt : ∀ c ∈ children, c < acc.size)
    (hok : RawOpArrayOk in0 cert children op selfSid) :
    ∃ nodeOp : NodeOp,
      NodeOp.ofUInt16? (UInt16.ofNat op.toNat) = some nodeOp ∧
      isNonOpNodeTag nodeOp = false ∧
      isBinderNodeOp nodeOp = false ∧
      checkOpTypingB acc nodeOp children (sorts[selfSid]'hselfLt) = true := by
  let nSorts := (probHdrAt in0).toWire.nSorts.toNat
  have hArrSort {s : Nat} (hs : s < sorts.size)
      (hk4 : (rawSortRec in0 cert nSorts s).kind = 4#32) :
      let sr := rawSortRec in0 cert nSorts s
      ∃ (ha : sr.a.toNat < s) (hb : sr.b.toNat < s),
        sorts[s]'hs = .array (sorts[sr.a.toNat]'(by omega)) (sorts[sr.b.toNat]'(by omega)) := by
    have htag4 : (rawSortPack in0 cert nSorts s >>> 32) = 4#64 := by
      unfold rawSortPack; dsimp only; rw [bv64_pack_hi32]; change BitVec.setWidth 64 _ = _
      rw [hk4]; rfl
    rcases hsorts s hs with ⟨_, _, ha, hb, heq⟩ | ⟨hne4, _⟩
    · exact ⟨ha, hb, heq⟩
    · exact absurd htag4 hne4
  dsimp only [RawOpArrayOk] at hok
  rcases hok with
    ⟨rfl, arr, idx, rfl, hk4, hidxM, hretM⟩ |
    ⟨rfl, arr, idx, val, rfl, hselfEq, hk4, hidxM, hvalM⟩ |
    ⟨rfl, val, rfl, hk4, hvalM⟩ |
    ⟨rfl, a, b, rfl, habEq, hk4, hretM⟩
  · have harrLt := hchLt arr (List.mem_cons_self ..)
    have hidxLt := hchLt idx (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    rcases (hnodes arr harrLt).1 with ⟨hsidA, hsortA⟩
    rcases (hnodes idx hidxLt).1 with ⟨hsidI, hsortI⟩
    rcases hArrSort hsidA hk4 with ⟨ha, hb, harrEq⟩
    have hidxEq : acc[idx].sort = sorts[(rawSortRec in0 cert nSorts
        (rawNodeRec in0 cert arr).sort_id.toNat).a.toNat]'(by omega) := by
      rw [hsortI]; exact extSortsMatchP_eq_of_matchExact hsorts hsidI (by omega) hidxM
    have hretEq : sorts[selfSid]'hselfLt = sorts[(rawSortRec in0 cert nSorts
        (rawNodeRec in0 cert arr).sort_id.toNat).b.toNat]'(by omega) :=
      extSortsMatchP_eq_of_matchExact hsorts hselfLt (by omega) hretM
    rw [harrEq] at hsortA
    exact ⟨.arraySelect, rfl, rfl, rfl,
      by chk_ext_op [harrLt, hidxLt, hsortA, hidxEq, hretEq]⟩
  · have harrLt := hchLt arr (List.mem_cons_self ..)
    have hidxLt := hchLt idx (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have hvalLt := hchLt val
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    rcases (hnodes arr harrLt).1 with ⟨hsidA, hsortA⟩
    rcases (hnodes idx hidxLt).1 with ⟨hsidI, hsortI⟩
    rcases (hnodes val hvalLt).1 with ⟨hsidV, hsortV⟩
    rcases hArrSort hsidA hk4 with ⟨ha, hb, harrEq⟩
    have hidxEq : acc[idx].sort = sorts[(rawSortRec in0 cert nSorts
        (rawNodeRec in0 cert arr).sort_id.toNat).a.toNat]'(by omega) := by
      rw [hsortI]; exact extSortsMatchP_eq_of_matchExact hsorts hsidI (by omega) hidxM
    have hvalEq : acc[val].sort = sorts[(rawSortRec in0 cert nSorts
        (rawNodeRec in0 cert arr).sort_id.toNat).b.toNat]'(by omega) := by
      rw [hsortV]; exact extSortsMatchP_eq_of_matchExact hsorts hsidV (by omega) hvalM
    have hdEq : sorts[selfSid]'hselfLt =
        .array (sorts[(rawSortRec in0 cert nSorts
                  (rawNodeRec in0 cert arr).sort_id.toNat).a.toNat]'(by omega))
               (sorts[(rawSortRec in0 cert nSorts
                  (rawNodeRec in0 cert arr).sort_id.toNat).b.toNat]'(by omega)) := by
      rw [← harrEq]; simp only [hselfEq]
    rw [harrEq] at hsortA
    exact ⟨.arrayStore, rfl, rfl, rfl,
      by chk_ext_op [harrLt, hidxLt, hvalLt, hsortA, hidxEq, hvalEq, hdEq]⟩
  · have hvalLt := hchLt val (List.mem_cons_self ..)
    rcases (hnodes val hvalLt).1 with ⟨hsidV, hsortV⟩
    rcases hArrSort hselfLt hk4 with ⟨ha, hb, hselfArr⟩
    have hvalEq : acc[val].sort =
        sorts[(rawSortRec in0 cert nSorts selfSid).b.toNat]'(by omega) := by
      rw [hsortV]; exact extSortsMatchP_eq_of_matchExact hsorts hsidV (by omega) hvalM
    rw [hselfArr]
    exact ⟨.arrayConst, rfl, rfl, rfl, by chk_ext_op [hvalLt, hvalEq]⟩
  · have haLt := hchLt a (List.mem_cons_self ..)
    have hbLt := hchLt b (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    rcases (hnodes a haLt).1 with ⟨hsidA, hsortA⟩
    rcases (hnodes b hbLt).1 with ⟨hsidB, hsortB⟩
    rcases hArrSort hsidA hk4 with ⟨ha, hb, haArr⟩
    have hbSortEq : acc[b].sort = acc[a].sort := by
      rw [hsortB, hsortA]; simp only [habEq]
    have hretEq : sorts[selfSid]'hselfLt = sorts[(rawSortRec in0 cert nSorts
        (rawNodeRec in0 cert a).sort_id.toNat).a.toNat]'(by omega) :=
      extSortsMatchP_eq_of_matchExact hsorts hselfLt (by omega) hretM
    rw [haArr] at hsortA
    have hbArr := hbSortEq.trans hsortA
    exact ⟨.arrayDeqDiff, rfl, rfl, rfl,
      by chk_ext_op [haLt, hbLt, hsortA, hbArr, hretEq]⟩

public theorem checkOpTypingB_of_rawOpReal_ext {in0 cert : List UInt8}
    {sorts : Array SmtSort} {acc : Array ValidNodeInfo}
    {children : List Nat} {opW : BitVec 32} {selfSid : Nat} (hselfLt : selfSid < sorts.size)
    (hsorts : ExtSortsMatchP in0 cert sorts)
    (hnodes : ExtNodesMatchP in0 cert sorts acc)
    (hchLt : ∀ c ∈ children, c < acc.size)
    (hok : RawOpRealOk in0 cert children opW
      (rawSortPack in0 cert (probHdrAt in0).toWire.nSorts.toNat selfSid)) :
    ∃ op : NodeOp,
      NodeOp.ofUInt16? (UInt16.ofNat opW.toNat) = some op ∧
      isNonOpNodeTag op = false ∧ isBinderNodeOp op = false ∧
      checkOpTypingB acc op children (sorts[selfSid]'hselfLt) = true := by
  let declSp := rawSortPack in0 cert (probHdrAt in0).toWire.nSorts.toNat selfSid
  have hdPack (hne : (declSp >>> 32) ≠ 4#64) := extSortsMatchP_nonArray hsorts hselfLt hne
  have hcPack {c : Nat} (hc : c < acc.size) (hne : (rawNodeSpack in0 cert c >>> 32) ≠ 4#64) :=
    extNodesMatchP_nonArray_spack hsorts hnodes hc hne
  rcases hok with
    ⟨hopEq, c0, hch, hdR, hs0⟩ |
    ⟨hopEq, c0, hch, hdI, hs0⟩ |
    ⟨hopEq, c0, hch, hdB, hs0⟩ |
    ⟨hopEq, c0, hch, hdR, hs0⟩ |
    ⟨hopEq, hlen, hdR, hall⟩ |
    ⟨hopEq, c0, c1, hch, hdR, hs0, hs1⟩ |
    ⟨hlo, hhi, c0, c1, hch, hdB, hs0, hs1⟩
  · have hc0 : c0 < acc.size := hchLt c0 (by rw [hch]; simp)
    have hd : sorts[selfSid]'hselfLt = .real :=
      (phase1SortPack_eq_real_iff (hdPack (nonArr4_of_eq hdR (by decide)))).mp hdR
    have h0 : acc[c0].sort = .int :=
      (phase1SortPack_eq_int_iff (hcPack hc0 (nonArr4_of_eq hs0 (by decide)))).mp hs0
    refine ⟨.toReal, by rw [hopEq]; rfl, rfl, rfl, ?_⟩
    rw [hd]; chk_ext_op [hch, hc0, h0]
  · have hc0 : c0 < acc.size := hchLt c0 (by rw [hch]; simp)
    have hd : sorts[selfSid]'hselfLt = .int :=
      (phase1SortPack_eq_int_iff (hdPack (nonArr4_of_eq hdI (by decide)))).mp hdI
    have h0 : acc[c0].sort = .real :=
      (phase1SortPack_eq_real_iff (hcPack hc0 (nonArr4_of_eq hs0 (by decide)))).mp hs0
    refine ⟨.toInt, by rw [hopEq]; rfl, rfl, rfl, ?_⟩
    rw [hd]; chk_ext_op [hch, hc0, h0]
  · have hc0 : c0 < acc.size := hchLt c0 (by rw [hch]; simp)
    have hd : sorts[selfSid]'hselfLt = .bool :=
      (phase1SortPack_eq_bool_iff (hdPack (nonArr4_of_eq hdB (by decide)))).mp hdB
    have h0 : acc[c0].sort = .real :=
      (phase1SortPack_eq_real_iff (hcPack hc0 (nonArr4_of_eq hs0 (by decide)))).mp hs0
    refine ⟨.isInt, by rw [hopEq]; rfl, rfl, rfl, ?_⟩
    rw [hd]; chk_ext_op [hch, hc0, h0]
  · have hc0 : c0 < acc.size := hchLt c0 (by rw [hch]; simp)
    have hd : sorts[selfSid]'hselfLt = .real :=
      (phase1SortPack_eq_real_iff (hdPack (nonArr4_of_eq hdR (by decide)))).mp hdR
    have h0 : acc[c0].sort = .real :=
      (phase1SortPack_eq_real_iff (hcPack hc0 (nonArr4_of_eq hs0 (by decide)))).mp hs0
    rw [hd]
    rcases hopEq with h | h | h
    · exact ⟨.realNegOp, by rw [h]; rfl, rfl, rfl, by chk_ext_op [hch, hc0, h0]⟩
    · exact ⟨.realAbs, by rw [h]; rfl, rfl, rfl, by chk_ext_op [hch, hc0, h0]⟩
    · exact ⟨.realDivByZero, by rw [h]; rfl, rfl, rfl, by chk_ext_op [hch, hc0, h0]⟩
  · have hd : sorts[selfSid]'hselfLt = .real :=
      (phase1SortPack_eq_real_iff (hdPack (nonArr4_of_eq hdR (by decide)))).mp hdR
    have hallR : allEqSort .real
        (children.map fun c => if h : c < acc.size then acc[c].sort else .bool) = true := by
      rw [allEqSort_eq_true_iff]
      intro s hs; rw [List.mem_map] at hs; rcases hs with ⟨c, hcM, rfl⟩
      have hcLt := hchLt c hcM; simp only [hcLt, ↓reduceDIte]
      have hsc := hall c hcM
      exact (phase1SortPack_eq_real_iff (hcPack hcLt (nonArr4_of_eq hsc (by decide)))).mp hsc
    rw [hd]
    rcases hopEq with h | h
    · exact ⟨.realAdd, by rw [h]; rfl, rfl, rfl, by chk_ext_op [hlen, decide_true, hallR]⟩
    · exact ⟨.realMul, by rw [h]; rfl, rfl, rfl, by chk_ext_op [hlen, decide_true, hallR]⟩
  · have hc0 : c0 < acc.size := hchLt c0 (by rw [hch]; simp)
    have hc1 : c1 < acc.size := hchLt c1 (by rw [hch]; simp)
    have hd : sorts[selfSid]'hselfLt = .real :=
      (phase1SortPack_eq_real_iff (hdPack (nonArr4_of_eq hdR (by decide)))).mp hdR
    have h0 : acc[c0].sort = .real :=
      (phase1SortPack_eq_real_iff (hcPack hc0 (nonArr4_of_eq hs0 (by decide)))).mp hs0
    have h1 : acc[c1].sort = .real :=
      (phase1SortPack_eq_real_iff (hcPack hc1 (nonArr4_of_eq hs1 (by decide)))).mp hs1
    rw [hd]
    rcases hopEq with h | h | h
    · exact ⟨.realSub, by rw [h]; rfl, rfl, rfl, by chk_ext_op [hch, hc0, hc1, h0, h1]⟩
    · exact ⟨.realDiv, by rw [h]; rfl, rfl, rfl, by chk_ext_op [hch, hc0, hc1, h0, h1]⟩
    · exact ⟨.realDivTotal, by rw [h]; rfl, rfl, rfl, by chk_ext_op [hch, hc0, hc1, h0, h1]⟩
  · have hc0 : c0 < acc.size := hchLt c0 (by rw [hch]; simp)
    have hc1 : c1 < acc.size := hchLt c1 (by rw [hch]; simp)
    have hd : sorts[selfSid]'hselfLt = .bool :=
      (phase1SortPack_eq_bool_iff (hdPack (nonArr4_of_eq hdB (by decide)))).mp hdB
    have h0 : acc[c0].sort = .real :=
      (phase1SortPack_eq_real_iff (hcPack hc0 (nonArr4_of_eq hs0 (by decide)))).mp hs0
    have h1 : acc[c1].sort = .real :=
      (phase1SortPack_eq_real_iff (hcPack hc1 (nonArr4_of_eq hs1 (by decide)))).mp hs1
    rw [hd]
    rcases (show opW.toNat = 0x3A ∨ opW.toNat = 0x3B ∨ opW.toNat = 0x3C ∨ opW.toNat = 0x3D
        by omega) with h | h | h | h
    · exact ⟨.realLe, by rw [h]; rfl, rfl, rfl, by chk_ext_op [hch, hc0, hc1, h0, h1]⟩
    · exact ⟨.realLt, by rw [h]; rfl, rfl, rfl, by chk_ext_op [hch, hc0, hc1, h0, h1]⟩
    · exact ⟨.realGe, by rw [h]; rfl, rfl, rfl, by chk_ext_op [hch, hc0, hc1, h0, h1]⟩
    · exact ⟨.realGt, by rw [h]; rfl, rfl, rfl, by chk_ext_op [hch, hc0, hc1, h0, h1]⟩

public theorem checkOpTypingB_of_rawOpInt_ext {in0 cert : List UInt8}
    {sorts : Array SmtSort} {acc : Array ValidNodeInfo}
    {children : List Nat} {op : BitVec 32} {selfSid : Nat} (hselfLt : selfSid < sorts.size)
    (hsorts : ExtSortsMatchP in0 cert sorts)
    (hnodes : ExtNodesMatchP in0 cert sorts acc)
    (hchLt : ∀ c ∈ children, c < acc.size)
    (hok : RawOpIntOk in0 cert children op
      (rawSortPack in0 cert (probHdrAt in0).toWire.nSorts.toNat selfSid)) :
    ∃ nodeOp : NodeOp,
      NodeOp.ofUInt16? (UInt16.ofNat op.toNat) = some nodeOp ∧
      isNonOpNodeTag nodeOp = false ∧ isBinderNodeOp nodeOp = false ∧
      checkOpTypingB acc nodeOp children (sorts[selfSid]'hselfLt) = true := by
  let declSp := rawSortPack in0 cert (probHdrAt in0).toWire.nSorts.toNat selfSid
  have hdPack (hne : (declSp >>> 32) ≠ 4#64) := extSortsMatchP_nonArray hsorts hselfLt hne
  have hcInt {c : Nat} (hc : c < acc.size) (hs : rawNodeSpack in0 cert c = 0x0000000100000000#64) :
      acc[c].sort = .int :=
    (phase1SortPack_eq_int_iff
      (extNodesMatchP_nonArray_spack hsorts hnodes hc (nonArr4_of_eq hs (by decide)))).mp hs
  dsimp only [RawOpIntOk] at hok
  rcases hok with
    ⟨hU1, c0, rfl, hdI, hsp0⟩ |
    ⟨rfl, c0, rfl, hdB, hsp0⟩ |
    ⟨hAM, hlen2, hdI, hall⟩ |
    ⟨hlo, hhi, c0, c1, rfl, hdI, hsp0, hsp1⟩ |
    ⟨hlo, hhi, c0, c1, rfl, hdB, hsp0, hsp1⟩
  · have hd := (phase1SortPack_eq_int_iff (hdPack (nonArr4_of_eq hdI (by decide)))).mp hdI
    have hc0Lt := hchLt c0 (List.mem_cons_self ..); have hs0 := hcInt hc0Lt hsp0
    rw [hd]; rcases hU1 with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨.intNegOp, rfl, rfl, rfl, by chk_ext_op [hc0Lt, hs0]⟩
    · exact ⟨.intAbs, rfl, rfl, rfl, by chk_ext_op [hc0Lt, hs0]⟩
    · exact ⟨.intPow2, rfl, rfl, rfl, by chk_ext_op [hc0Lt, hs0]⟩
    · exact ⟨.intLog2, rfl, rfl, rfl, by chk_ext_op [hc0Lt, hs0]⟩
    · exact ⟨.intDivByZero, rfl, rfl, rfl, by chk_ext_op [hc0Lt, hs0]⟩
    · exact ⟨.modByZero, rfl, rfl, rfl, by chk_ext_op [hc0Lt, hs0]⟩
  · have hd := (phase1SortPack_eq_bool_iff (hdPack (nonArr4_of_eq hdB (by decide)))).mp hdB
    have hc0Lt := hchLt c0 (List.mem_cons_self ..); have hs0 := hcInt hc0Lt hsp0
    rw [hd]; exact ⟨.intIsPow2, rfl, rfl, rfl, by chk_ext_op [hc0Lt, hs0]⟩
  · have hd := (phase1SortPack_eq_int_iff (hdPack (nonArr4_of_eq hdI (by decide)))).mp hdI
    have hallI : allEqSort .int
        (children.map fun c => if h : c < acc.size then acc[c].sort else .bool) = true := by
      rw [allEqSort_eq_true_iff]; intro s hs; rw [List.mem_map] at hs
      rcases hs with ⟨c, hcMem, rfl⟩; have hcLt := hchLt c hcMem; simp only [hcLt, ↓reduceDIte]
      exact hcInt hcLt (hall c hcMem)
    rw [hd]; rcases hAM with rfl | rfl
    · exact ⟨.intAdd, rfl, rfl, rfl, by chk_ext_op [hlen2, decide_true, hallI]⟩
    · exact ⟨.intMul, rfl, rfl, rfl, by chk_ext_op [hlen2, decide_true, hallI]⟩
  · have hd := (phase1SortPack_eq_int_iff (hdPack (nonArr4_of_eq hdI (by decide)))).mp hdI
    have hc0Lt := hchLt c0 (List.mem_cons_self ..)
    have hc1Lt := hchLt c1 (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have hs0 := hcInt hc0Lt hsp0; have hs1 := hcInt hc1Lt hsp1; rw [hd]
    rcases (show op.toNat = 0x23 ∨ op.toNat = 0x24 ∨ op.toNat = 0x25 ∨
        op.toNat = 0x26 ∨ op.toNat = 0x27 ∨ op.toNat = 0x28 by omega) with
      h1 | h1 | h1 | h1 | h1 | h1
    · rw [h1]; exact ⟨.intSub, rfl, rfl, rfl, by chk_ext_op [hc0Lt, hc1Lt, hs0, hs1]⟩
    · rw [h1]; exact ⟨.intMul, rfl, rfl, rfl,
        by chk_ext_op [allEqSort, List.length_cons, List.length_nil,
          show (0 + 1 + 1 ≥ 2) by omega, decide_true, hc0Lt, hc1Lt, hs0, hs1]⟩
    · rw [h1]; exact ⟨.intDiv, rfl, rfl, rfl, by chk_ext_op [hc0Lt, hc1Lt, hs0, hs1]⟩
    · rw [h1]; exact ⟨.intMod, rfl, rfl, rfl, by chk_ext_op [hc0Lt, hc1Lt, hs0, hs1]⟩
    · rw [h1]; exact ⟨.intDivTotal, rfl, rfl, rfl, by chk_ext_op [hc0Lt, hc1Lt, hs0, hs1]⟩
    · rw [h1]; exact ⟨.intModTotal, rfl, rfl, rfl, by chk_ext_op [hc0Lt, hc1Lt, hs0, hs1]⟩
  · have hd := (phase1SortPack_eq_bool_iff (hdPack (nonArr4_of_eq hdB (by decide)))).mp hdB
    have hc0Lt := hchLt c0 (List.mem_cons_self ..)
    have hc1Lt := hchLt c1 (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have hs0 := hcInt hc0Lt hsp0; have hs1 := hcInt hc1Lt hsp1; rw [hd]
    rcases (show op.toNat = 0x29 ∨ op.toNat = 0x2A ∨ op.toNat = 0x2B ∨ op.toNat = 0x2C
        by omega) with h1 | h1 | h1 | h1
    · rw [h1]; exact ⟨.intLe, rfl, rfl, rfl, by chk_ext_op [hc0Lt, hc1Lt, hs0, hs1]⟩
    · rw [h1]; exact ⟨.intLt, rfl, rfl, rfl, by chk_ext_op [hc0Lt, hc1Lt, hs0, hs1]⟩
    · rw [h1]; exact ⟨.intGe, rfl, rfl, rfl, by chk_ext_op [hc0Lt, hc1Lt, hs0, hs1]⟩
    · rw [h1]; exact ⟨.intGt, rfl, rfl, rfl, by chk_ext_op [hc0Lt, hc1Lt, hs0, hs1]⟩

private theorem mkBv_tag3_ne4 (w : Nat) (hwM : w < maxBvWidth) :
    ((((3#64 <<< 32) ||| BitVec.ofNat 64 w) : BitVec 64) >>> 32) ≠ 4#64 := by
  by_cases hw0 : w = 0
  · subst hw0; decide
  · rcases phase1SortPack_tag_lo (phase1SortPack_mkBv (w := w) (by omega) hwM) with
      ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨_, _, _, _, hsp, ht, _⟩ |
      ⟨_, _, h, _, _, _⟩ | ⟨_, _, h, _, _, _⟩
    · cases h
    · cases h
    · cases h
    · rw [ht]; decide
    · cases h
    · cases h

public theorem checkOpTypingB_of_rawOpBvSimple_ext {in0 cert : List UInt8}
    {sorts : Array SmtSort} {acc : Array ValidNodeInfo}
    {children : List Nat} {op : BitVec 32} {selfSid : Nat} (hselfLt : selfSid < sorts.size)
    (hsorts : ExtSortsMatchP in0 cert sorts)
    (hnodes : ExtNodesMatchP in0 cert sorts acc)
    (hchLt : ∀ c ∈ children, c < acc.size)
    (hok : RawOpBvSimpleOk in0 cert children op
      (rawSortPack in0 cert (probHdrAt in0).toWire.nSorts.toNat selfSid)) :
    ∃ nodeOp : NodeOp,
      NodeOp.ofUInt16? (UInt16.ofNat op.toNat) = some nodeOp ∧
      isNonOpNodeTag nodeOp = false ∧ isBinderNodeOp nodeOp = false ∧
      checkOpTypingB acc nodeOp children (sorts[selfSid]'hselfLt) = true := by
  let declSp := rawSortPack in0 cert (probHdrAt in0).toWire.nSorts.toNat selfSid
  have hdPack (hne : (declSp >>> 32) ≠ 4#64) := extSortsMatchP_nonArray hsorts hselfLt hne
  have hcPack {c : Nat} (hc : c < acc.size) (hne : (rawNodeSpack in0 cert c >>> 32) ≠ 4#64) :=
    extNodesMatchP_nonArray_spack hsorts hnodes hc hne
  dsimp only [RawOpBvSimpleOk] at hok
  rcases hok with ⟨c0, rest, hcons, hbv0, hcases⟩
  have hc0Mem : c0 ∈ children := by rw [hcons]; exact List.mem_cons_self ..
  have hc0Lt := hchLt c0 hc0Mem
  have hc0Ne4 : (rawNodeSpack in0 cert c0 >>> 32) ≠ 4#64 := by rw [hbv0]; decide
  have hc0Pk := hcPack hc0Lt hc0Ne4
  rcases (phase1SortPack_bv_tag_iff hc0Pk).mp hbv0 with ⟨w0, hw0_1, hw0_M, hs0, _, _⟩
  rcases hcases with
    ⟨hG1, rfl, hdEq⟩ | ⟨rfl, rfl, hdB⟩ | ⟨hG3, rfl, hdI⟩ | ⟨hG4, hrNe, hdEq, hall⟩ |
    ⟨hG5, c1, rfl, hdEq, hsp1⟩ | ⟨rfl, c1, rfl, hd1, hsp1⟩ |
    ⟨rfl, hrNe, hbvAll, htw1, htwM, hdTw⟩ | ⟨hlo, hhi, c1, rfl, hdB, hsp1⟩
  · subst hcons
    have hd : sorts[selfSid]'hselfLt = .bv w0 :=
      phase1SortPack_inj (by have h := hdPack (nonArr4_of_eq hdEq hc0Ne4); rwa [hdEq] at h)
        (by rwa [← hs0])
    rw [hd]; rcases hG1 with rfl | rfl
    · exact ⟨.bvnot, rfl, rfl, rfl, by chk_ext_op [hc0Lt, hs0]⟩
    · exact ⟨.bvneg, rfl, rfl, rfl, by chk_ext_op [hc0Lt, hs0]⟩
  · subst hcons
    have hd := (phase1SortPack_eq_bool_iff (hdPack (nonArr4_of_eq hdB (by decide)))).mp hdB
    rw [hd]; exact ⟨.bvnego, rfl, rfl, rfl, by chk_ext_op [hc0Lt, hs0]⟩
  · subst hcons
    have hd := (phase1SortPack_eq_int_iff (hdPack (nonArr4_of_eq hdI (by decide)))).mp hdI
    rw [hd]; rcases hG3 with rfl | rfl | rfl
    · exact ⟨.ubvToInt, rfl, rfl, rfl, by chk_ext_op [hc0Lt, hs0]⟩
    · exact ⟨.sbvToInt, rfl, rfl, rfl, by chk_ext_op [hc0Lt, hs0]⟩
    · exact ⟨.bvSize, rfl, rfl, rfl, by chk_ext_op [hc0Lt, hs0]⟩
  · have hd : sorts[selfSid]'hselfLt = .bv w0 :=
      phase1SortPack_inj (by have h := hdPack (nonArr4_of_eq hdEq hc0Ne4); rwa [hdEq] at h)
        (by rwa [← hs0])
    rw [hd]; rcases rest with _ | ⟨c1, rs⟩
    · exact absurd rfl hrNe
    · subst hcons
      have hc1Lt := hchLt c1 (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      have hallS : allEqSort (.bv w0)
          (acc[c1].sort :: (rs.map fun c =>
            if h : c < acc.size then acc[c].sort else .bool)) = true := by
        rw [allEqSort_eq_true_iff]; intro s hs
        rcases List.mem_cons.mp hs with rfl | hrs
        · have he1 := hall c1 (List.mem_cons_of_mem _ (List.mem_cons_self ..))
          exact phase1SortPack_inj
            (by have h := hcPack hc1Lt (by rw [he1]; exact hc0Ne4); rwa [he1] at h)
            (by rwa [← hs0])
        · rw [List.mem_map] at hrs; rcases hrs with ⟨c, hcRs, rfl⟩
          have hcMem : c ∈ c0 :: c1 :: rs := by simp only [List.mem_cons, hcRs, or_true]
          have hcLt := hchLt c hcMem; simp only [hcLt, ↓reduceDIte]
          have hec := hall c hcMem
          exact phase1SortPack_inj
            (by have h := hcPack hcLt (by rw [hec]; exact hc0Ne4); rwa [hec] at h)
            (by rwa [← hs0])
      rcases hG4 with rfl | rfl | rfl | rfl | rfl
      · exact ⟨.bvand, rfl, rfl, rfl, by chk_ext_op [hc0Lt, hc1Lt, hs0, hallS]⟩
      · exact ⟨.bvor, rfl, rfl, rfl, by chk_ext_op [hc0Lt, hc1Lt, hs0, hallS]⟩
      · exact ⟨.bvxor, rfl, rfl, rfl, by chk_ext_op [hc0Lt, hc1Lt, hs0, hallS]⟩
      · exact ⟨.bvadd, rfl, rfl, rfl, by chk_ext_op [hc0Lt, hc1Lt, hs0, hallS]⟩
      · exact ⟨.bvmul, rfl, rfl, rfl, by chk_ext_op [hc0Lt, hc1Lt, hs0, hallS]⟩
  · subst hcons
    have hc1Lt := hchLt c1 (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have hd : sorts[selfSid]'hselfLt = .bv w0 :=
      phase1SortPack_inj (by have h := hdPack (nonArr4_of_eq hdEq hc0Ne4); rwa [hdEq] at h)
        (by rwa [← hs0])
    have hs1 : acc[c1].sort = .bv w0 :=
      phase1SortPack_inj
        (by have h := hcPack hc1Lt (by rw [hsp1]; exact hc0Ne4); rwa [hsp1] at h)
        (by rwa [← hs0])
    rw [hd]
    rcases (show op.toNat = 0x46 ∨ op.toNat = 0x47 ∨ op.toNat = 0x48 ∨ op.toNat = 0x4A ∨
        op.toNat = 0x4C ∨ op.toNat = 0x4D ∨ op.toNat = 0x4E ∨ op.toNat = 0x4F ∨
        op.toNat = 0x50 ∨ op.toNat = 0x51 ∨ op.toNat = 0x52 ∨ op.toNat = 0x53 by
          rcases hG5 with ⟨h1, h2⟩ | rfl | ⟨h1, h2⟩
          · omega
          · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
          · omega) with
      h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1
    · rw [h1]; exact ⟨.bvnand, rfl, rfl, rfl, by chk_ext_op [hc0Lt, hc1Lt, hs0, hs1]⟩
    · rw [h1]; exact ⟨.bvnor, rfl, rfl, rfl, by chk_ext_op [hc0Lt, hc1Lt, hs0, hs1]⟩
    · rw [h1]; exact ⟨.bvxnor, rfl, rfl, rfl, by chk_ext_op [hc0Lt, hc1Lt, hs0, hs1]⟩
    · rw [h1]; exact ⟨.bvsub, rfl, rfl, rfl, by chk_ext_op [hc0Lt, hc1Lt, hs0, hs1]⟩
    · rw [h1]; exact ⟨.bvudiv, rfl, rfl, rfl, by chk_ext_op [hc0Lt, hc1Lt, hs0, hs1]⟩
    · rw [h1]; exact ⟨.bvurem, rfl, rfl, rfl, by chk_ext_op [hc0Lt, hc1Lt, hs0, hs1]⟩
    · rw [h1]; exact ⟨.bvsdiv, rfl, rfl, rfl, by chk_ext_op [hc0Lt, hc1Lt, hs0, hs1]⟩
    · rw [h1]; exact ⟨.bvsrem, rfl, rfl, rfl, by chk_ext_op [hc0Lt, hc1Lt, hs0, hs1]⟩
    · rw [h1]; exact ⟨.bvsmod, rfl, rfl, rfl, by chk_ext_op [hc0Lt, hc1Lt, hs0, hs1]⟩
    · rw [h1]; exact ⟨.bvshl, rfl, rfl, rfl, by chk_ext_op [hc0Lt, hc1Lt, hs0, hs1]⟩
    · rw [h1]; exact ⟨.bvlshr, rfl, rfl, rfl, by chk_ext_op [hc0Lt, hc1Lt, hs0, hs1]⟩
    · rw [h1]; exact ⟨.bvashr, rfl, rfl, rfl, by chk_ext_op [hc0Lt, hc1Lt, hs0, hs1]⟩
  · subst hcons
    have hc1Lt := hchLt c1 (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have hd : sorts[selfSid]'hselfLt = .bv 1 :=
      phase1SortPack_inj (by have h := hdPack (nonArr4_of_eq hd1 (by decide)); rwa [hd1] at h)
        (phase1SortPack_mkBv (by decide) (by decide))
    have hs1 : acc[c1].sort = .bv w0 :=
      phase1SortPack_inj
        (by have h := hcPack hc1Lt (by rw [hsp1]; exact hc0Ne4); rwa [hsp1] at h)
        (by rwa [← hs0])
    rw [hd]; exact ⟨.bvcomp, rfl, rfl, rfl, by chk_ext_op [hc0Lt, hc1Lt, hs0, hs1]⟩
  · let wOf (c : Nat) : Nat := (BitVec.setWidth 32 (rawNodeSpack in0 cert c)).toNat
    have hmapBv : (children.map fun c => if h : c < acc.size then acc[c].sort else .bool) =
        (children.map wOf).map SmtSort.bv := by
      rw [List.map_map]; apply List.map_congr_left; intro c hcMem
      have hcLt := hchLt c hcMem; dsimp only [Function.comp, wOf]; simp only [hcLt, ↓reduceDIte]
      have hbc := hbvAll c hcMem
      rcases (phase1SortPack_bv_tag_iff (hcPack hcLt (by rw [hbc]; decide))).mp hbc with
        ⟨wc, _, _, hsc, hloc, _⟩
      rw [hsc, hloc]
    have hd : sorts[selfSid]'hselfLt = .bv (children.map wOf).sum :=
      phase1SortPack_inj
        (by have h := hdPack (nonArr4_of_eq hdTw (mkBv_tag3_ne4 _ htwM)); rwa [hdTw] at h)
        (phase1SortPack_mkBv htw1 htwM)
    rw [hd]; rcases rest with _ | ⟨c1, rs⟩
    · exact absurd rfl hrNe
    · subst hcons
      refine ⟨.bvconcat, rfl, rfl, rfl, ?_⟩
      dsimp only [checkOpTypingB]
      have hlenNotLt : ¬ (c0 :: c1 :: rs).length < 2 := by
        simp only [List.length_cons, Nat.not_lt]; omega
      simp only [hlenNotLt, ↓reduceIte, hmapBv]
      have hconsMap : List.map wOf (c0 :: c1 :: rs) = wOf c0 :: List.map wOf (c1 :: rs) := rfl
      rw [hconsMap, sumBvWidths?_map_bv]
      dsimp only [wOf] at htw1 htwM ⊢
      simp only [List.map_cons, Bool.and_eq_true, decide_eq_true_eq, beq_self_eq_true,
        and_true] at htw1 htwM ⊢
      exact ⟨htw1, htwM⟩
  · subst hcons
    have hc1Lt := hchLt c1 (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have hd := (phase1SortPack_eq_bool_iff (hdPack (nonArr4_of_eq hdB (by decide)))).mp hdB
    have hs1 : acc[c1].sort = .bv w0 :=
      phase1SortPack_inj
        (by have h := hcPack hc1Lt (by rw [hsp1]; exact hc0Ne4); rwa [hsp1] at h)
        (by rwa [← hs0])
    rw [hd]
    rcases (show op.toNat = 0x5C ∨ op.toNat = 0x5D ∨ op.toNat = 0x5E ∨ op.toNat = 0x5F ∨
        op.toNat = 0x60 ∨ op.toNat = 0x61 ∨ op.toNat = 0x62 ∨ op.toNat = 0x63 ∨
        op.toNat = 0x64 ∨ op.toNat = 0x65 ∨ op.toNat = 0x66 ∨ op.toNat = 0x67 ∨
        op.toNat = 0x68 ∨ op.toNat = 0x69 ∨ op.toNat = 0x6A by omega) with
      h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1
    · rw [h1]; exact ⟨.bvult, rfl, rfl, rfl, by chk_ext_op [hc0Lt, hc1Lt, hs0, hs1]⟩
    · rw [h1]; exact ⟨.bvule, rfl, rfl, rfl, by chk_ext_op [hc0Lt, hc1Lt, hs0, hs1]⟩
    · rw [h1]; exact ⟨.bvugt, rfl, rfl, rfl, by chk_ext_op [hc0Lt, hc1Lt, hs0, hs1]⟩
    · rw [h1]; exact ⟨.bvuge, rfl, rfl, rfl, by chk_ext_op [hc0Lt, hc1Lt, hs0, hs1]⟩
    · rw [h1]; exact ⟨.bvslt, rfl, rfl, rfl, by chk_ext_op [hc0Lt, hc1Lt, hs0, hs1]⟩
    · rw [h1]; exact ⟨.bvsle, rfl, rfl, rfl, by chk_ext_op [hc0Lt, hc1Lt, hs0, hs1]⟩
    · rw [h1]; exact ⟨.bvsgt, rfl, rfl, rfl, by chk_ext_op [hc0Lt, hc1Lt, hs0, hs1]⟩
    · rw [h1]; exact ⟨.bvsge, rfl, rfl, rfl, by chk_ext_op [hc0Lt, hc1Lt, hs0, hs1]⟩
    · rw [h1]; exact ⟨.bvuaddo, rfl, rfl, rfl, by chk_ext_op [hc0Lt, hc1Lt, hs0, hs1]⟩
    · rw [h1]; exact ⟨.bvsaddo, rfl, rfl, rfl, by chk_ext_op [hc0Lt, hc1Lt, hs0, hs1]⟩
    · rw [h1]; exact ⟨.bvumulo, rfl, rfl, rfl, by chk_ext_op [hc0Lt, hc1Lt, hs0, hs1]⟩
    · rw [h1]; exact ⟨.bvsmulo, rfl, rfl, rfl, by chk_ext_op [hc0Lt, hc1Lt, hs0, hs1]⟩
    · rw [h1]; exact ⟨.bvusubo, rfl, rfl, rfl, by chk_ext_op [hc0Lt, hc1Lt, hs0, hs1]⟩
    · rw [h1]; exact ⟨.bvssubo, rfl, rfl, rfl, by chk_ext_op [hc0Lt, hc1Lt, hs0, hs1]⟩
    · rw [h1]; exact ⟨.bvsdivo, rfl, rfl, rfl, by chk_ext_op [hc0Lt, hc1Lt, hs0, hs1]⟩

public theorem checkOpTypingB_of_rawOpBvIdx_ext {in0 cert : List UInt8}
    {sorts : Array SmtSort} {acc : Array ValidNodeInfo}
    {children : List Nat} {op : BitVec 32} {selfSid : Nat} (hselfLt : selfSid < sorts.size)
    (hsorts : ExtSortsMatchP in0 cert sorts)
    (hnodes : ExtNodesMatchP in0 cert sorts acc)
    (hchLt : ∀ c ∈ children, c < acc.size)
    (hok : RawOpBvIdxOk in0 cert children op
      (rawSortPack in0 cert (probHdrAt in0).toWire.nSorts.toNat selfSid)) :
    ∃ nodeOp : NodeOp,
      NodeOp.ofUInt16? (UInt16.ofNat op.toNat) = some nodeOp ∧
      isNonOpNodeTag nodeOp = false ∧ isBinderNodeOp nodeOp = false ∧
      checkOpTypingB acc nodeOp children (sorts[selfSid]'hselfLt) = true := by
  let declSp := rawSortPack in0 cert (probHdrAt in0).toWire.nSorts.toNat selfSid
  have hdPack (hne : (declSp >>> 32) ≠ 4#64) := extSortsMatchP_nonArray hsorts hselfLt hne
  have hcPack {c : Nat} (hc : c < acc.size) (hne : (rawNodeSpack in0 cert c >>> 32) ≠ 4#64) :=
    extNodesMatchP_nonArray_spack hsorts hnodes hc hne
  dsimp only [RawOpBvIdxOk] at hok
  rcases hok with
    ⟨rfl, cHi, cLo, cBv, rfl, hspHi, hspLo, hbv, hloLeHi, hhiLtW, hdEq⟩ |
    ⟨rfl, cW, cInt, rfl, hspW, hspI, hw1, hwM, hdEq⟩ |
    ⟨hZS, cK, cBv, rfl, hspK, hbv, hkM, hwkM, hdEq⟩ |
    ⟨rfl, cK, cBv, rfl, hspK, hbv, hk1, hkM, hwkM, hdEq⟩ |
    ⟨hRot, cK, cBv, rfl, hspK, hbv, hkNeBad, hdEq⟩
  · have hHiLt := hchLt cHi (List.mem_cons_self ..)
    have hLoLt := hchLt cLo (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have hBvLt := hchLt cBv
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have hsHi := (phase1SortPack_eq_int_iff (hcPack hHiLt (nonArr4_of_eq hspHi (by decide)))).mp
      hspHi
    have hsLo := (phase1SortPack_eq_int_iff (hcPack hLoLt (nonArr4_of_eq hspLo (by decide)))).mp
      hspLo
    rcases (phase1SortPack_bv_tag_iff (hcPack hBvLt (by rw [hbv]; decide))).mp hbv with
      ⟨w, _, hwM, hsBv, hloBv, _⟩
    rw [hloBv] at hhiLtW
    have hhiSmall : (rawNodeNatLitCode in0 cert cHi).toNat < 0xFFFFFFFFFFFFFFFE := by
      change w < 268435456 at hwM; omega
    have hloSmall : (rawNodeNatLitCode in0 cert cLo).toNat < 0xFFFFFFFFFFFFFFFE := by omega
    have hnHi := (hnodes cHi hHiLt).2.2.1 hhiSmall
    have hnLo := (hnodes cLo hLoLt).2.2.1 hloSmall
    have hout1 : 1 ≤ (rawNodeNatLitCode in0 cert cHi).toNat -
        (rawNodeNatLitCode in0 cert cLo).toNat + 1 := by omega
    have houtM : (rawNodeNatLitCode in0 cert cHi).toNat -
        (rawNodeNatLitCode in0 cert cLo).toNat + 1 < maxBvWidth := by
      change _ < 268435456; change w < 268435456 at hwM; omega
    have hd : sorts[selfSid]'hselfLt = .bv ((rawNodeNatLitCode in0 cert cHi).toNat -
        (rawNodeNatLitCode in0 cert cLo).toNat + 1) :=
      phase1SortPack_inj
        (by have h := hdPack (nonArr4_of_eq hdEq (mkBv_tag3_ne4 _ houtM)); rwa [hdEq] at h)
        (phase1SortPack_mkBv hout1 houtM)
    rw [hd]
    exact ⟨.bvextract, rfl, rfl, rfl,
      by chk_ext_op [hHiLt, hLoLt, hBvLt, hsHi, hsLo, hsBv, hnHi, hnLo, hloLeHi, hhiLtW,
        decide_true]⟩
  · have hWLt := hchLt cW (List.mem_cons_self ..)
    have hILt := hchLt cInt (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have hsW := (phase1SortPack_eq_int_iff (hcPack hWLt (nonArr4_of_eq hspW (by decide)))).mp hspW
    have hsI := (phase1SortPack_eq_int_iff (hcPack hILt (nonArr4_of_eq hspI (by decide)))).mp hspI
    have hwSmall : (rawNodeNatLitCode in0 cert cW).toNat < 0xFFFFFFFFFFFFFFFE := by
      change _ < 268435456 at hwM; omega
    have hnW := (hnodes cW hWLt).2.2.1 hwSmall
    have hd : sorts[selfSid]'hselfLt = .bv (rawNodeNatLitCode in0 cert cW).toNat :=
      phase1SortPack_inj
        (by have h := hdPack (nonArr4_of_eq hdEq (mkBv_tag3_ne4 _ hwM)); rwa [hdEq] at h)
        (phase1SortPack_mkBv hw1 hwM)
    rw [hd]
    exact ⟨.intToBv, rfl, rfl, rfl,
      by chk_ext_op [hWLt, hILt, hsW, hsI, hnW, hw1, hwM, decide_true]⟩
  · have hKLt := hchLt cK (List.mem_cons_self ..)
    have hBvLt := hchLt cBv (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have hsK := (phase1SortPack_eq_int_iff (hcPack hKLt (nonArr4_of_eq hspK (by decide)))).mp hspK
    have hbvPk := hcPack hBvLt (by rw [hbv]; decide)
    rcases (phase1SortPack_bv_tag_iff hbvPk).mp hbv with ⟨w, hw1, _, hsBv, hloBv, _⟩
    rw [hloBv] at hwkM hdEq
    have hkSmall : (rawNodeNatLitCode in0 cert cK).toNat < 0xFFFFFFFFFFFFFFFE := by
      change _ < 268435456 at hkM; omega
    have hnK := (hnodes cK hKLt).2.2.1 hkSmall
    have hd : sorts[selfSid]'hselfLt = .bv (w + (rawNodeNatLitCode in0 cert cK).toNat) :=
      phase1SortPack_inj
        (by have h := hdPack (nonArr4_of_eq hdEq (mkBv_tag3_ne4 _ hwkM)); rwa [hdEq] at h)
        (phase1SortPack_mkBv (by omega) hwkM)
    rw [hd]; rcases hZS with rfl | rfl
    · exact ⟨.bvZeroExtend, rfl, rfl, rfl,
        by chk_ext_op [hKLt, hBvLt, hsK, hsBv, hnK, hwkM, decide_true]⟩
    · exact ⟨.bvSignExtend, rfl, rfl, rfl,
        by chk_ext_op [hKLt, hBvLt, hsK, hsBv, hnK, hwkM, decide_true]⟩
  · have hKLt := hchLt cK (List.mem_cons_self ..)
    have hBvLt := hchLt cBv (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have hsK := (phase1SortPack_eq_int_iff (hcPack hKLt (nonArr4_of_eq hspK (by decide)))).mp hspK
    have hbvPk := hcPack hBvLt (by rw [hbv]; decide)
    rcases (phase1SortPack_bv_tag_iff hbvPk).mp hbv with ⟨w, hw1, _, hsBv, hloBv, _⟩
    rw [hloBv] at hwkM hdEq
    have hkSmall : (rawNodeNatLitCode in0 cert cK).toNat < 0xFFFFFFFFFFFFFFFE := by
      change _ < 268435456 at hkM; omega
    have hnK := (hnodes cK hKLt).2.2.1 hkSmall
    have hwk1 : 1 ≤ w * (rawNodeNatLitCode in0 cert cK).toNat := Nat.mul_pos hw1 hk1
    have hd : sorts[selfSid]'hselfLt = .bv (w * (rawNodeNatLitCode in0 cert cK).toNat) :=
      phase1SortPack_inj
        (by have h := hdPack (nonArr4_of_eq hdEq (mkBv_tag3_ne4 _ hwkM)); rwa [hdEq] at h)
        (phase1SortPack_mkBv hwk1 hwkM)
    rw [hd]
    exact ⟨.bvRepeat, rfl, rfl, rfl,
      by chk_ext_op [hKLt, hBvLt, hsK, hsBv, hnK, hk1, hwkM, decide_true]⟩
  · have hKLt := hchLt cK (List.mem_cons_self ..)
    have hBvLt := hchLt cBv (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have hsK := (phase1SortPack_eq_int_iff (hcPack hKLt (nonArr4_of_eq hspK (by decide)))).mp hspK
    have hbvPk := hcPack hBvLt (by rw [hbv]; decide)
    rcases (phase1SortPack_bv_tag_iff hbvPk).mp hbv with ⟨w, _, _, hsBv, _, _⟩
    have hnSome := (hnodes cK hKLt).2.1 hkNeBad
    have hd : sorts[selfSid]'hselfLt = .bv w :=
      phase1SortPack_inj
        (by have h := hdPack (nonArr4_of_eq hdEq (by rw [hbv]; decide)); rwa [hdEq] at h)
        (by rwa [← hsBv])
    rw [hd]; rcases hRot with rfl | rfl
    · exact ⟨.bvRotateLeft, rfl, rfl, rfl, by chk_ext_op [hKLt, hBvLt, hsK, hsBv, hnSome]⟩
    · exact ⟨.bvRotateRight, rfl, rfl, rfl, by chk_ext_op [hKLt, hBvLt, hsK, hsBv, hnSome]⟩

end LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate
