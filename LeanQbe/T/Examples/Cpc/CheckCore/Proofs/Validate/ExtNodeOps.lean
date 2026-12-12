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

private theorem range_map_split {α : Type} (f : Nat → α) (m n : Nat) :
    (List.range (m + n)).map f =
      (List.range m).map f ++ (List.range n).map (fun k => f (m + k)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Nat.add_assoc, List.range_succ, List.map_append, ih, List.range_succ, List.map_append,
      List.append_assoc]
    rfl

private theorem nonZeroTopLimbB_append_singleton (xs : List UInt64) (x : UInt64) :
    nonZeroTopLimbB (xs ++ [x]) = (x != 0) := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    cases ys with
    | nil => rfl
    | cons z zs => simpa [nonZeroTopLimbB] using ih

private theorem nonZeroTopLimbB_of_range_map (f : Nat → UInt64) {n : Nat}
    (hn : 0 < n) (htop : f (n - 1) ≠ 0) :
    nonZeroTopLimbB ((List.range n).map f) = true := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  rw [List.range_succ, List.map_append, List.map_singleton, nonZeroTopLimbB_append_singleton]
  exact bne_iff_ne.mpr (by simpa using htop)

private theorem limbsToNat_pos_of_nonZeroTopLimbB :
    ∀ {ls : List UInt64}, ls ≠ [] → nonZeroTopLimbB ls = true → 0 < limbsToNat ls
  | [], hne, _ => absurd rfl hne
  | [x], _, htop => by
    have hx : x ≠ 0 := bne_iff_ne.mp (by simpa [nonZeroTopLimbB] using htop)
    have hxn : x.toNat ≠ 0 := fun hz => hx (UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hz))
    simp [limbsToNat]; omega
  | _ :: y :: ys, _, htop => by
    have hpos := limbsToNat_pos_of_nonZeroTopLimbB (ls := y :: ys) (List.cons_ne_nil _ _) htop
    change 0 < _ + limbsToNat (y :: ys) * 2 ^ 64; omega

/-- Pure soundness bridge: `RawRealLitOk` guarantees `Wire.limbsToRat?` succeeds on the
corresponding `LIT` slice. -/
public theorem limbsToRat?_isSome_of_rawRealLitOk {litBs : List UInt8} {litOff nLit : Nat}
    {a0 a1 : BitVec 32} (h : RawRealLitOk litBs litOff nLit a0 a1) :
    let limbs := (List.range a1.toNat).map fun k =>
      UInt64.ofBitVec (u64AtByteOff litBs litOff (a0.toNat + k))
    (limbsToRat? limbs).isSome = true := by
  dsimp only
  rcases h with ⟨_, ha0 | ⟨ha3, hnp1, hnpLt, hpTop, hqTop, hgcd⟩⟩
  · rw [ha0]; rfl
  · let f : Nat → UInt64 := fun k =>
      UInt64.ofBitVec (u64AtByteOff litBs litOff (a0.toNat + k))
    let hdrW := u64AtByteOff litBs litOff a0.toNat
    let np := (hdrW >>> 1).toNat
    let nq := a1.toNat - 1 - np
    have hnp1' : 1 ≤ np := hnp1
    have hnpLt' : np < a1.toNat - 1 := hnpLt
    have hnq1 : 1 ≤ nq := by dsimp only [nq]; omega
    have ha1Split : a1.toNat = 1 + (np + nq) := by dsimp only [nq]; omega
    have hlimEq : (List.range a1.toNat).map f =
        UInt64.ofBitVec hdrW ::
          (((List.range np).map fun k => f (1 + k)) ++
           ((List.range nq).map fun k => f (1 + np + k))) := by
      conv => lhs; rw [ha1Split, range_map_split, range_map_split]
      simp only [List.range_one, List.map_cons, List.map_nil, List.singleton_append,
        f, hdrW, Nat.add_zero, Nat.add_assoc]
    change (limbsToRat? ((List.range a1.toNat).map f)).isSome = true
    rw [hlimEq]
    let pLimbs := (List.range np).map fun k => f (1 + k)
    let qLimbs := (List.range nq).map fun k => f (1 + np + k)
    have hpLimbsEq : pLimbs = (List.range np).map fun k =>
        UInt64.ofBitVec (u64AtByteOff litBs litOff (a0.toNat + 1 + k)) := by
      simp only [pLimbs, f, Nat.add_assoc]
    have hqLimbsEq : qLimbs = (List.range nq).map fun k =>
        UInt64.ofBitVec (u64AtByteOff litBs litOff (a0.toNat + 1 + np + k)) := by
      simp only [qLimbs, f, Nat.add_assoc]
    have ha1Lt : a1.toNat < 2 ^ 32 := a1.isLt
    have hpLenEq : ((UInt64.ofBitVec hdrW) >>> 1).toNat = np := rfl
    have hnpLt62 : np < 1 <<< 62 := by omega
    have hhdrRec : (((UInt64.ofBitVec hdrW) &&& (1 : UInt64)) ||| (UInt64.ofNat np <<< 1)) =
        UInt64.ofBitVec hdrW := by
      apply UInt64.eq_of_toBitVec_eq
      change (hdrW &&& 1#64) ||| (BitVec.ofNat 64 np <<< 1#64) = hdrW
      have hofnp : BitVec.ofNat 64 np = hdrW >>> 1#64 := BitVec.eq_of_toNat_eq (by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; rfl)
      rw [hofnp]
      apply BitVec.eq_of_getElem_eq; intro i hi
      rw [BitVec.shiftLeft_eq', BitVec.ushiftRight_eq']
      simp only [BitVec.getElem_or, BitVec.getElem_and, BitVec.getElem_shiftLeft,
        BitVec.getElem_ushiftRight, show (1#64 : BitVec 64).toNat = 1 from rfl]
      cases i with
      | zero => simp
      | succ j =>
        have h1 : (1#64 : BitVec 64)[j + 1] = false := by
          rw [BitVec.getElem_eq_testBit_toNat, show (1#64 : BitVec 64).toNat = 1 from rfl,
            Nat.testBit_succ]
          simp
        simp [h1, show ¬ (j + 1 < 1) by omega, Nat.add_comm 1 j, BitVec.getLsbD_eq_getElem hi]
    have hhdrCheck : (np == 0 || decide (np ≥ 1 <<< 62) ||
        (((UInt64.ofBitVec hdrW &&& (1 : UInt64)) ||| (UInt64.ofNat np <<< 1)) !=
          UInt64.ofBitVec hdrW)) = false := by
      rw [hhdrRec]
      simp [show (np == 0) = false from beq_eq_false_iff_ne.mpr (by omega)]
      omega
    have hsp : splitAtExact np (pLimbs ++ qLimbs) = some (pLimbs, qLimbs) :=
      splitAtExact_append (by simp [pLimbs])
    have hqNonEmpty : qLimbs.isEmpty = false := by
      cases hq : qLimbs with
      | nil => have := congrArg List.length hq; simp [qLimbs] at this; omega
      | cons _ _ => rfl
    have htopP : nonZeroTopLimbB pLimbs = true := by
      refine nonZeroTopLimbB_of_range_map (fun k => f (1 + k)) (by omega) ?_
      intro hz; apply hpTop
      have h1 : u64AtByteOff litBs litOff (a0.toNat + (1 + (np - 1))) = 0#64 :=
        congrArg UInt64.toBitVec hz
      rwa [show a0.toNat + (1 + (np - 1)) = a0.toNat + np by omega] at h1
    have htopQ : nonZeroTopLimbB qLimbs = true := by
      refine nonZeroTopLimbB_of_range_map (fun k => f (1 + np + k)) (by omega) ?_
      intro hz; apply hqTop
      have h1 : u64AtByteOff litBs litOff (a0.toNat + (1 + np + (nq - 1))) = 0#64 :=
        congrArg UInt64.toBitVec hz
      rwa [show a0.toNat + (1 + np + (nq - 1)) = a0.toNat + a1.toNat - 1 by
        dsimp only [nq]; omega] at h1
    have hpNeNil : pLimbs ≠ [] := by
      intro hnil; have := congrArg List.length hnil; simp [pLimbs] at this; omega
    have hqNeNil : qLimbs ≠ [] := by
      intro hnil; have := congrArg List.length hnil; simp [qLimbs] at this; omega
    have hpPos : 0 < limbsToNat pLimbs := limbsToNat_pos_of_nonZeroTopLimbB hpNeNil htopP
    have hqPos : 0 < limbsToNat qLimbs := limbsToNat_pos_of_nonZeroTopLimbB hqNeNil htopQ
    have hgcd' : Nat.gcd (limbsToNat pLimbs) (limbsToNat qLimbs) = 1 := by
      rw [hpLimbsEq, hqLimbsEq]; exact hgcd
    unfold limbsToRat?; dsimp only
    rw [hpLenEq, hhdrCheck]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hsp]; simp only [hqNonEmpty, htopP, htopQ, Bool.not_true, Bool.or_self, Bool.false_eq_true,
      ↓reduceIte, show (limbsToNat pLimbs == 0) = false from beq_eq_false_iff_ne.mpr (by omega),
      show (limbsToNat qLimbs == 0) = false from beq_eq_false_iff_ne.mpr (by omega),
      hgcd', bne_self_eq_false, Option.isSome_some]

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

private theorem limbsToNat_drop_succ (f : Nat → UInt64) {n idx : Nat} (hidx : idx < n) :
    limbsToNat (((List.range n).map f).drop idx) =
      (f idx).toNat + limbsToNat (((List.range n).map f).drop (idx + 1)) * (2 ^ 64) := by
  have h1 : ((List.range n).map f).drop idx =
      f idx :: ((List.range n).map f).drop (idx + 1) := by
    have hlt : idx < ((List.range n).map f).length := by simp [hidx]
    rw [List.drop_eq_getElem_cons hlt]
    simp [List.getElem_map, List.getElem_range]
  rw [h1]; rfl

private theorem limbsToNat_drop_len (f : Nat → UInt64) (n : Nat) :
    limbsToNat (((List.range n).map f).drop n) = 0 := by
  rw [List.drop_of_length_le (by simp)]; rfl

private theorem limbs_mod_bit_step {m rem w bitI : Nat}
    (hm : 2 ≤ m) (hrem : rem < m) (hbit : bitI < 64)
    {rem0 : Nat} (hinv : rem = (rem0 * 2 ^ (64 - (bitI + 1)) + w / 2 ^ (bitI + 1)) % m) :
    let r1 := if rem ≥ m - rem then rem - (m - rem) else rem + rem
    let b := (w / 2 ^ bitI) % 2
    let r2 := if b ≠ 0 then (if r1 = m - 1 then 0 else r1 + 1) else r1
    r2 < m ∧ r2 = (rem0 * 2 ^ (64 - bitI) + w / 2 ^ bitI) % m := by
  dsimp only
  have hr1Lt : (if rem ≥ m - rem then rem - (m - rem) else rem + rem) < m := by
    split <;> omega
  have hr1Mod : (if rem ≥ m - rem then rem - (m - rem) else rem + rem) = (2 * rem) % m := by
    split <;> rename_i hge
    · have h1 : 2 * rem = (rem - (m - rem)) + 1 * m := by omega
      rw [h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    · rw [show 2 * rem = rem + rem by omega, Nat.mod_eq_of_lt (by omega)]
  have hr2Lt : (if (w / 2 ^ bitI) % 2 ≠ 0 then
      (if (if rem ≥ m - rem then rem - (m - rem) else rem + rem) = m - 1 then 0
       else (if rem ≥ m - rem then rem - (m - rem) else rem + rem) + 1)
      else (if rem ≥ m - rem then rem - (m - rem) else rem + rem)) < m := by
    have h1 := hr1Lt
    generalize (if rem ≥ m - rem then rem - (m - rem) else rem + rem) = r1 at h1 ⊢
    split
    · split <;> omega
    · exact h1
  refine ⟨hr2Lt, ?_⟩
  have hpow : 2 ^ (64 - bitI) = 2 * 2 ^ (64 - (bitI + 1)) := by
    rw [show 64 - bitI = (64 - (bitI + 1)) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
  have hwDiv : w / 2 ^ bitI = 2 * (w / 2 ^ (bitI + 1)) + (w / 2 ^ bitI) % 2 := by
    have h1 := (Nat.div_add_mod (w / 2 ^ bitI) 2).symm
    rwa [Nat.div_div_eq_div_mul, ← Nat.pow_succ] at h1
  have hmodEq : (2 * rem + (w / 2 ^ bitI) % 2) % m =
      (rem0 * 2 ^ (64 - bitI) + w / 2 ^ bitI) % m := by
    rw [hinv, hpow]
    calc (2 * ((rem0 * 2 ^ (64 - (bitI + 1)) + w / 2 ^ (bitI + 1)) % m) +
            (w / 2 ^ bitI) % 2) % m
        = ((2 * ((rem0 * 2 ^ (64 - (bitI + 1)) + w / 2 ^ (bitI + 1)) % m)) % m +
            (w / 2 ^ bitI) % 2 % m) % m := by rw [Nat.add_mod]
      _ = ((2 * (rem0 * 2 ^ (64 - (bitI + 1)) + w / 2 ^ (bitI + 1))) % m +
            (w / 2 ^ bitI) % 2 % m) % m := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      _ = (2 * (rem0 * 2 ^ (64 - (bitI + 1)) + w / 2 ^ (bitI + 1)) +
            (w / 2 ^ bitI) % 2) % m := by rw [← Nat.add_mod]
      _ = (rem0 * (2 * 2 ^ (64 - (bitI + 1))) +
            (2 * (w / 2 ^ (bitI + 1)) + (w / 2 ^ bitI) % 2)) % m := by
          congr 1; rw [Nat.mul_add, Nat.mul_left_comm, Nat.add_assoc]
      _ = (rem0 * (2 * 2 ^ (64 - (bitI + 1))) + w / 2 ^ bitI) % m := by rw [← hwDiv]
  rw [← hmodEq]
  have hstep : ((2 * rem) % m + (w / 2 ^ bitI) % 2) % m = (2 * rem + (w / 2 ^ bitI) % 2) % m := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  rw [← hstep, ← hr1Mod]
  generalize hgr : (if rem ≥ m - rem then rem - (m - rem) else rem + rem) = r1 at hr1Lt ⊢
  rcases Nat.mod_two_eq_zero_or_one (w / 2 ^ bitI) with hb0 | hb1
  · simp only [hb0, ne_eq, not_true_eq_false, ↓reduceIte, Nat.add_zero]
    exact (Nat.mod_eq_of_lt hr1Lt).symm
  · simp only [hb1, ne_eq, Nat.one_ne_zero, not_false_eq_true, ↓reduceIte]
    split <;> rename_i heq
    · rw [show r1 + 1 = m by omega, Nat.mod_self]
    · exact (Nat.mod_eq_of_lt (by omega)).symm

private theorem gcd_mod_eq_gcd (a b : Nat) : Nat.gcd (a % b) b = Nat.gcd a b :=
  (Nat.gcd_rec b a).symm.trans (Nat.gcd_comm b a)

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
    refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun ha1Ge3B => ?_)
    have ha1Ge3 : 3 ≤ a1.toNat := by
      have h1 : ¬ (a1.toNat < 3) := by
        simpa [Arg.val, BitVec.ult] using ha1Ge3B
      omega
    (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hRd64
    refine ⟨base, bs, litOff, R, hlb, hfit, by rw [bv32_setWidth64_toNat]; omega, hm, ?_⟩
    c0_hstraight
    let hdrW := u64AtByteOff bs litOff a0.toNat
    have hhdrIdx : (BitVec.setWidth 64 a0).toNat = a0.toNat := bv32_setWidth64_toNat a0
    refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hnpNzB => ?_)
    have hnpGe1 : 1 ≤ (hdrW >>> 1).toNat := by
      have hne := of_decide_eq_false (by dsimp [Arg.val] at hnpNzB; exact hnpNzB)
      change (u64AtByteOff bs litOff (BitVec.setWidth 64 a0).toNat >>> (OfNat.ofNat 1 : Val i64)) ≠
        0#64 at hne
      rw [hhdrIdx] at hne
      have hnz : (hdrW >>> 1).toNat ≠ 0 := fun hz => hne (BitVec.eq_of_toNat_eq hz)
      omega
    c0_hstraight
    refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hnpLtB => ?_)
    have ha1m1 : (BitVec.setWidth 64 a1 - (1 : Val i64)).toNat = a1.toNat - 1 := by
      change (BitVec.setWidth 64 a1 - 1#64).toNat = _
      rw [BitVec.toNat_sub_of_le
            (by rw [BitVec.le_def, bv32_setWidth64_toNat]; change 1 ≤ _; omega),
        bv32_setWidth64_toNat]; rfl
    have hnpLt : (hdrW >>> 1).toNat < a1.toNat - 1 := by
      have hlt : ¬ ((BitVec.setWidth 64 a1 - (1 : Val i64)).toNat ≤
          (u64AtByteOff bs litOff (BitVec.setWidth 64 a0).toNat >>>
            (OfNat.ofNat 1 : Val i64)).toNat) := by
        simpa [Arg.val, BitVec.ule] using hnpLtB
      rw [ha1m1, hhdrIdx] at hlt
      change ¬ (a1.toNat - 1 ≤ (hdrW >>> 1).toNat) at hlt; omega
    let np := (hdrW >>> 1).toNat
    let nq := a1.toNat - 1 - np
    have hnpGe1' : 1 ≤ np := hnpGe1
    have hnpLt' : np < a1.toNat - 1 := hnpLt
    have hnpBv : (u64AtByteOff bs litOff (BitVec.setWidth 64 a0).toNat >>>
        (OfNat.ofNat 1 : Nat)).toNat = np := by rw [hhdrIdx]
    have hnqBv : ((BitVec.setWidth 64 a1 - 1#64) -
        (u64AtByteOff bs litOff (BitVec.setWidth 64 a0).toNat >>>
          (OfNat.ofNat 1 : Nat))).toNat = nq := by
      rw [BitVec.toNat_sub_of_le (by
        rw [BitVec.le_def]; change _ ≤ (BitVec.setWidth 64 a1 - (1 : Val i64)).toNat
        rw [ha1m1, hnpBv]; omega)]
      change (BitVec.setWidth 64 a1 - (1 : Val i64)).toNat - _ = _
      rw [ha1m1, hnpBv]
    have ha0np : (BitVec.setWidth 64 a0 +
        (u64AtByteOff bs litOff (BitVec.setWidth 64 a0).toNat >>>
          (OfNat.ofNat 1 : Nat))).toNat = a0.toNat + np := by
      rw [bv64_add_toNat (by rw [hnpBv, hhdrIdx]; omega), hnpBv, hhdrIdx]
    have ha0a1m1 : (BitVec.setWidth 64 a0 + BitVec.setWidth 64 a1 - (1 : Val i64)).toNat =
        a0.toNat + a1.toNat - 1 := by
      change (BitVec.setWidth 64 a0 + BitVec.setWidth 64 a1 - 1#64).toNat = _
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, ha01Add]; change 1 ≤ _; omega),
        ha01Add]; rfl
    (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hRd64
    refine ⟨base, bs, litOff, R, hlb, hfit, by rw [ha0np]; omega, hm, ?_⟩
    (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hRd64
    refine ⟨base, bs, litOff, R, hlb, hfit, by rw [ha0a1m1]; omega, hm, ?_⟩
    c0_hstraight
    refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hpNzB => ?_)
    have hpTop : u64AtByteOff bs litOff (a0.toNat + np) ≠ 0#64 := by
      have h1 : u64AtByteOff bs litOff (BitVec.setWidth 64 a0 +
          (u64AtByteOff bs litOff (BitVec.setWidth 64 a0).toNat >>>
            (OfNat.ofNat 1 : Nat))).toNat ≠ 0#64 := by
        simpa [Arg.val] using hpNzB
      rwa [ha0np] at h1
    c0_hstraight
    refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hqNzB => ?_)
    have hqTop : u64AtByteOff bs litOff (a0.toNat + a1.toNat - 1) ≠ 0#64 := by
      have h1 : u64AtByteOff bs litOff
          (BitVec.setWidth 64 a0 + BitVec.setWidth 64 a1 - (1 : Val i64)).toNat ≠ 0#64 := by
        simpa [Arg.val] using hqNzB
      rwa [ha0a1m1] at h1
    let pLimbs := (List.range np).map fun k =>
      UInt64.ofBitVec (u64AtByteOff bs litOff (a0.toNat + 1 + k))
    let qLimbs := (List.range nq).map fun k =>
      UInt64.ofBitVec (u64AtByteOff bs litOff (a0.toNat + 1 + np + k))
    have hfinish : Nat.gcd (limbsToNat pLimbs) (limbsToNat qLimbs) = 1 → Q (1#64, ()) m :=
      fun hgcd => hQ 1#64 (Or.inr rfl) fun _ =>
        ⟨hbnd, Or.inr ⟨ha1Ge3, hnpGe1, hnpLt, hpTop, hqTop, hgcd⟩⟩
    have h11Check : ∀ (hnp1 : np = 1) (hnq1 : nq = 1),
        Nat.gcd (u64AtByteOff bs litOff (a0.toNat + np)).toNat
          (u64AtByteOff bs litOff (a0.toNat + a1.toNat - 1)).toNat = 1 →
        Nat.gcd (limbsToNat pLimbs) (limbsToNat qLimbs) = 1 := by
      intro hnp1 hnq1 hg
      have h1 : limbsToNat pLimbs = (u64AtByteOff bs litOff (a0.toNat + np)).toNat := by
        simp [pLimbs, hnp1, limbsToNat]
      have h2 : limbsToNat qLimbs = (u64AtByteOff bs litOff (a0.toNat + a1.toNat - 1)).toNat := by
        have heq : a0.toNat + 1 + np + 0 = a0.toNat + a1.toNat - 1 := by
          dsimp only [nq] at hnq1; omega
        simp [qLimbs, hnq1, limbsToNat, heq]
      rw [h1, h2]; exact hg
    refine wp_join0_same True (fun _ _ => by
      c0_hstraight
      refine wp_join_state (ts := [i64, i64, i64]) (fun (lo, lc, mv) => (lo, lc, mv, ()))
        (fun (lo, lc, mv) m' => m' = m ∧ mv ≠ 0#64 ∧
          ((nq = 1 ∧ lo.toNat = a0.toNat + 1 ∧ lc.toNat = np ∧
              mv = u64AtByteOff bs litOff (a0.toNat + a1.toNat - 1)) ∨
           (np = 1 ∧ lo.toNat = a0.toNat + 2 ∧ lc.toNat = nq ∧
              mv = u64AtByteOff bs litOff (a0.toNat + np))))
        (fun _ ⟨lo, lc, mv⟩ m' ⟨hm', hmvNe, hcases⟩ => by
          subst m'; dsimp only [Blocks.get]; c0_hstraight
          refine wp_jnz_split' (fun hmv1B => ?_) (fun hmvNe1B => ?_)
          · have hmv1 : mv.toNat = 1 := by
              have h1 := of_decide_eq_true (by dsimp [Arg.val] at hmv1B; exact hmv1B)
              exact congrArg BitVec.toNat h1
            c0_hfast_nogrp_nobound; apply hfinish
            rcases hcases with ⟨hnq1, _, _, rfl⟩ | ⟨hnp1, _, _, rfl⟩
            · have hq1 : limbsToNat qLimbs = 1 := by
                have heq : a0.toNat + 1 + np + 0 = a0.toNat + a1.toNat - 1 := by
                  dsimp only [nq] at hnq1; omega
                simp [qLimbs, hnq1, limbsToNat, heq, hmv1]
              rw [hq1, Nat.gcd_one_right]
            · have hp1 : limbsToNat pLimbs = 1 := by
                rw [hnp1] at hmv1
                simp [pLimbs, hnp1, limbsToNat, hmv1]
              rw [hp1, Nat.gcd_one_left]
          · have hmvGe2 : 2 ≤ mv.toNat := by
              have hne1 : mv ≠ 1#64 := of_decide_eq_false (by dsimp [Arg.val] at hmvNe1B
                                                              exact hmvNe1B)
              have hne0 : mv.toNat ≠ 0 := fun hz => hmvNe (BitVec.eq_of_toNat_eq hz)
              have hne1n : mv.toNat ≠ 1 := fun h1 => hne1 (BitVec.eq_of_toNat_eq h1)
              omega
            let limbs := (List.range lc.toNat).map fun k =>
              UInt64.ofBitVec (u64AtByteOff bs litOff (lo.toNat + k))
            have hloLcBnd : lo.toNat + lc.toNat ≤ nLit.toNat := by
              rcases hcases with ⟨hnq1, hlo, hlc, _⟩ | ⟨hnp1, hlo, hlc, _⟩ <;>
                (dsimp only [nq] at *; omega)
            have hlimbsEq : (nq = 1 ∧ limbs = pLimbs ∧
                mv.toNat = limbsToNat qLimbs) ∨
                (np = 1 ∧ limbs = qLimbs ∧ mv.toNat = limbsToNat pLimbs) := by
              rcases hcases with ⟨hnq1, hlo, hlc, rfl⟩ | ⟨hnp1, hlo, hlc, rfl⟩
              · left; refine ⟨hnq1, ?_, ?_⟩
                · simp [limbs, pLimbs, hlo, hlc]
                · have heq : a0.toNat + 1 + np + 0 = a0.toNat + a1.toNat - 1 := by
                    dsimp only [nq] at hnq1; omega
                  simp [qLimbs, hnq1, limbsToNat, heq]
              · right; refine ⟨hnp1, ?_, ?_⟩
                · simp [limbs, qLimbs, hlo, hlc, hnp1, Nat.add_assoc]
                · simp [pLimbs, hnp1, limbsToNat]
            c0_hstraight
            refine wp_loop_inv (ts := [i64, i64])
              (fun (remBv, idxBv, ()) ml => ml = m ∧ idxBv.toNat ≤ lc.toNat ∧
                remBv.toNat < mv.toNat ∧
                remBv.toNat = limbsToNat (limbs.drop idxBv.toNat) % mv.toNat)
              (fun (_, idxBv, ()) _ => idxBv.toNat)
              (fun _ hJout => by
                c0_hfast_nogrp_nobound
                exact hJout (0#64, lc, ()) m ⟨rfl, Nat.le_refl _, by change 0 < mv.toNat; omega, by
                  rw [limbsToNat_drop_len]; simp⟩)
              (fun _ ⟨remBv, idxBv, ⟨⟩⟩ ml ⟨hml, hidxLe, hremLt, hremMod⟩ ihOut => ?_)
            subst ml; (try dsimp only [Blocks.get]); c0_hstraight
            refine wp_jnz_split' (fun hidxPosB => ?_) (fun hidx0B => ?_)
            · have hidxPos : 0 < idxBv.toNat := by
                simpa [Arg.val, BitVec.ult] using hidxPosB
              have hidx1 : (idxBv - (1 : Val i64)).toNat = idxBv.toNat - 1 := by
                change (idxBv - 1#64).toNat = _
                rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1 ≤ idxBv.toNat; omega)]
                rfl
              have hloIdx : (lo + (idxBv - (1 : Val i64))).toNat =
                  lo.toNat + (idxBv.toNat - 1) := by
                rw [bv64_add_toNat (by rw [hidx1]; omega), hidx1]
              (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hRd64
              refine ⟨base, bs, litOff, R, hlb, hfit, by rw [hloIdx]; omega, hm, ?_⟩
              let wBv := u64AtByteOff bs litOff (lo.toNat + (idxBv.toNat - 1))
              c0_hstraight
              refine wp_loop_inv (ts := [i64, i64])
                (fun (rBv, biBv, ()) mlI => mlI = m ∧ biBv.toNat ≤ 64 ∧ rBv.toNat < mv.toNat ∧
                  rBv.toNat = (remBv.toNat * 2 ^ (64 - biBv.toNat) +
                    wBv.toNat / 2 ^ biBv.toNat) % mv.toNat)
                (fun (_, biBv, ()) _ => biBv.toNat)
                (fun _ hJin => by
                  c0_hfast_nogrp_nobound
                  exact hJin (remBv, 64#64, ()) m ⟨rfl, Nat.le_refl _, hremLt, by
                    have hdiv0 : wBv.toNat / 2 ^ 64 = 0 := Nat.div_eq_of_lt wBv.isLt
                    simp [hdiv0, Nat.mod_eq_of_lt hremLt]⟩)
                (fun _ ⟨rBv, biBv, ⟨⟩⟩ mlI ⟨hmlI, hbiLe, hrLt, hrMod⟩ ihIn => ?_)
              subst mlI; (try dsimp only [Blocks.get]); c0_hstraight
              refine wp_jnz_split' (fun hbiPosB => ?_) (fun hbi0B => ?_)
              · have hbiPos : 0 < biBv.toNat := by
                  simpa [Arg.val, BitVec.ult] using hbiPosB
                have hbi1 : (biBv - (1 : Val i64)).toNat = biBv.toNat - 1 := by
                  change (biBv - 1#64).toNat = _
                  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1 ≤ biBv.toNat; omega)]
                  rfl
                have hdiffN : (mv - rBv).toNat = mv.toNat - rBv.toNat := by
                  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)]
                have hm1N : (mv - 1#64).toNat = mv.toNat - 1 := by
                  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1 ≤ mv.toNat; omega)]
                  rfl
                let r1Nat := if rBv.toNat ≥ mv.toNat - rBv.toNat then
                  rBv.toNat - (mv.toNat - rBv.toNat) else rBv.toNat + rBv.toNat
                refine wp_join_state (ts := [i64]) (fun r1 : BitVec 64 => (r1, ()))
                  (fun r1 m1 => m1 = m ∧ r1.toNat = r1Nat ∧ r1.toNat < mv.toNat)
                  (fun _ r1 m1 ⟨hm1, hr1Eq, hr1Lt⟩ => by
                    subst m1; (try dsimp only [Blocks.get]); c0_hstraight
                    have hbi1Mod : (biBv - (1 : Val i64)).toNat % 64 = biBv.toNat - 1 := by
                      rw [hbi1, Nat.mod_eq_of_lt (by omega)]
                    have hbitN : ((u64AtByteOff bs litOff (lo + (idxBv - (1 : Val i64))).toNat >>>
                        ((biBv - (1 : Val i64)).toNat % 64)) &&& 1#64).toNat =
                        (wBv.toNat / 2 ^ (biBv.toNat - 1)) % 2 := by
                      rw [hloIdx, hbi1Mod]
                      change ((wBv >>> (biBv.toNat - 1)) &&& 1#64).toNat = _
                      rw [BitVec.toNat_and, BitVec.toNat_ushiftRight,
                        show (1#64 : BitVec 64).toNat = 2 ^ 1 - 1 from rfl,
                        Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
                    have hstep := limbs_mod_bit_step (m := mv.toNat) (rem := rBv.toNat)
                      (w := wBv.toNat) (bitI := biBv.toNat - 1) hmvGe2 hrLt (by omega)
                      (by rwa [show biBv.toNat - 1 + 1 = biBv.toNat by omega])
                    dsimp only at hstep
                    let r2P (r2 : BitVec 64) (m2 : Mem 64) : Prop :=
                      m2 = m ∧ r2.toNat < mv.toNat ∧
                        r2.toNat = (remBv.toNat * 2 ^ (64 - (biBv.toNat - 1)) +
                          wBv.toNat / 2 ^ (biBv.toNat - 1)) % mv.toNat
                    refine wp_join_state (ts := [i64]) (fun r2 : BitVec 64 => (r2, ())) r2P
                      (fun _ r2 m2 ⟨hm2, hr2Lt, hr2Mod⟩ => by
                        subst m2; (try dsimp only [Blocks.get]); c0_hfast_nogrp_nobound
                        exact ihIn (r2, biBv - (1 : Val i64), ()) m
                          (by dsimp only; rw [hbi1]; omega)
                          ⟨rfl, by rw [hbi1]; omega, hr2Lt, by rw [hbi1]; exact hr2Mod⟩)
                      (fun _ hJr2 => by
                        refine wp_jnz_split' (fun hbitNzB => ?_) (fun hbit0B => ?_)
                        · have hbitNe0 : (wBv.toNat / 2 ^ (biBv.toNat - 1)) % 2 ≠ 0 := by
                            have h1 : ((u64AtByteOff bs litOff
                                (lo + (idxBv - (1 : Val i64))).toNat >>>
                                ((biBv - (1 : Val i64)).toNat % 64)) &&& 1#64) ≠ 0#64 := by
                              simpa [Arg.val, liftCmp, CmpOp.evalBits, lift2] using hbitNzB
                            intro hz; apply h1; apply BitVec.eq_of_toNat_eq; rw [hbitN, hz]; rfl
                          refine wp_join_state (ts := [i64]) (fun r2 : BitVec 64 => (r2, ())) r2P
                            (fun _ r2 m2 h => by
                              have hm2 := h.1; subst m2; c0_hfast_nogrp_nobound
                              exact hJr2 r2 m h)
                            (fun _ hJr2' => by
                              c0_hstraight
                              refine wp_jnz_split' (fun hr1MaxB => ?_) (fun hr1NeMaxB => ?_)
                              · have hr1EqM1 : r1Nat = mv.toNat - 1 := by
                                  have h1 := congrArg BitVec.toNat
                                    (of_decide_eq_true (by dsimp [Arg.val] at hr1MaxB
                                                           exact hr1MaxB))
                                  rw [hr1Eq, hm1N] at h1; exact h1
                                c0_hfast_nogrp_nobound
                                refine hJr2' 0#64 m ⟨rfl, by change 0 < mv.toNat; omega, ?_⟩
                                have h2 := hstep.2
                                dsimp only [r1Nat] at hr1EqM1
                                simp only [hr1EqM1, ↓reduceIte] at h2
                                split at h2
                                · exact h2
                                · exact absurd hbitNe0 (by assumption)
                              · have hr1NeM1 : r1Nat ≠ mv.toNat - 1 := by
                                  intro heq
                                  apply of_decide_eq_false (by dsimp [Arg.val] at hr1NeMaxB
                                                               exact hr1NeMaxB)
                                  apply BitVec.eq_of_toNat_eq; rw [hr1Eq, hm1N]; exact heq
                                have hr1p1 : (r1 + (1 : Val i64)).toNat = r1Nat + 1 := by
                                  have hmvLt := mv.isLt
                                  change (r1 + 1#64).toNat = _
                                  rw [BitVec.toNat_add, hr1Eq,
                                    show (1#64 : BitVec 64).toNat = 1 from rfl,
                                    Nat.mod_eq_of_lt (by omega)]
                                c0_hfast_nogrp_nobound
                                refine hJr2' (r1 + (1 : Val i64)) m ⟨rfl, by rw [hr1p1]; omega, ?_⟩
                                have h2 := hstep.2
                                dsimp only [r1Nat] at hr1NeM1
                                simp only [hr1NeM1, ↓reduceIte] at h2
                                split at h2
                                · rw [hr1p1]; exact h2
                                · exact absurd hbitNe0 (by assumption))
                        · have hbit0 : (wBv.toNat / 2 ^ (biBv.toNat - 1)) % 2 = 0 := by
                            have h1 : ((u64AtByteOff bs litOff
                                (lo + (idxBv - (1 : Val i64))).toNat >>>
                                ((biBv - (1 : Val i64)).toNat % 64)) &&& 1#64) = 0#64 := by
                              simpa [Arg.val, liftCmp, CmpOp.evalBits, lift2] using hbit0B
                            have h2 := congrArg BitVec.toNat h1
                            rwa [hbitN] at h2
                          c0_hfast_nogrp_nobound
                          refine hJr2 r1 m ⟨rfl, hr1Lt, ?_⟩
                          have h2 := hstep.2
                          simp only [hbit0, ne_eq, not_true_eq_false, ↓reduceIte] at h2
                          rw [hr1Eq]; exact h2))
                  (fun _ hJr1 => by
                    c0_hstraight
                    refine wp_jnz_split' (fun hgeB => ?_) (fun hltB => ?_)
                    · have hge : rBv.toNat ≥ mv.toNat - rBv.toNat := by
                        have h1 : (mv - rBv).toNat ≤ rBv.toNat :=
                          of_decide_eq_true (by dsimp [Arg.val, lift2, BitVec.ule] at hgeB
                                                exact hgeB)
                        rw [hdiffN] at h1; exact h1
                      have hsubN : (rBv - (mv - rBv)).toNat =
                          rBv.toNat - (mv.toNat - rBv.toNat) := by
                        rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hdiffN]; omega), hdiffN]
                      c0_hfast_nogrp_nobound
                      exact hJr1 (rBv - (mv - rBv)) m ⟨rfl, by simp [r1Nat, hge, hsubN],
                        by rw [hsubN]; omega⟩
                    · have hlt : ¬ rBv.toNat ≥ mv.toNat - rBv.toNat := by
                        have h1 : ¬ ((mv - rBv).toNat ≤ rBv.toNat) :=
                          of_decide_eq_false (by dsimp [Arg.val, lift2, BitVec.ule] at hltB
                                                 exact hltB)
                        rw [hdiffN] at h1; exact h1
                      have haddN : (rBv + rBv).toNat = rBv.toNat + rBv.toNat := by
                        have hmvLt := mv.isLt
                        rw [bv64_add_toNat (by omega)]
                      c0_hfast_nogrp_nobound
                      exact hJr1 (rBv + rBv) m ⟨rfl, by simp [r1Nat, hlt, haddN],
                        by rw [haddN]; omega⟩)
              · have hbi0 : biBv.toNat = 0 := by
                  have h1 : ¬ (0 < biBv.toNat) := by simpa [Arg.val, BitVec.ult] using hbi0B
                  omega
                rw [hbi0] at hrMod
                have hremNext : rBv.toNat =
                    limbsToNat (limbs.drop (idxBv.toNat - 1)) % mv.toNat := by
                  have hd := limbsToNat_drop_succ
                    (fun k => UInt64.ofBitVec (u64AtByteOff bs litOff (lo.toNat + k)))
                    (n := lc.toNat) (idx := idxBv.toNat - 1) (by omega)
                  rw [show idxBv.toNat - 1 + 1 = idxBv.toNat by omega] at hd
                  change limbsToNat (limbs.drop (idxBv.toNat - 1)) =
                    wBv.toNat + limbsToNat (limbs.drop idxBv.toNat) * 2 ^ 64 at hd
                  rw [hrMod, hremMod, hd, Nat.pow_zero, Nat.div_one, Nat.add_comm wBv.toNat]
                  rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
                c0_hfast_nogrp_nobound
                exact ihOut (rBv, idxBv - (1 : Val i64), ()) m (by dsimp only; rw [hidx1]; omega)
                  ⟨rfl, by rw [hidx1]; omega, hrLt, by rw [hidx1]; exact hremNext⟩
            · have hidx0 : idxBv.toNat = 0 := by
                have h1 : ¬ (0 < idxBv.toNat) := by simpa [Arg.val, BitVec.ult] using hidx0B
                omega
              rw [hidx0, List.drop_zero] at hremMod
              refine wp_join_state (ts := [i64]) (fun r : BitVec 64 => (r, ()))
                (fun r m' => m' = m ∧ Q (r, ()) m)
                (fun _ r m' ⟨hm', hq⟩ => by subst m'; c0_hfast_nogrp_nobound; exact hq)
                (fun _ hJT => by
                  (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]
                  apply hGcd64
                  c0_hstraight
                  refine wp_jnz_split' (fun hg1B => ?_) (fun _ => by
                    c0_hfast_nogrp_nobound; exact hJT 0#64 m ⟨rfl, herr0⟩)
                  have hgcd1 : Nat.gcd remBv.toNat mv.toNat = 1 := by
                    have heq := of_decide_eq_true
                      (by dsimp only [Arg.val, liftCmp, CmpOp.evalBits] at hg1B; exact hg1B)
                    have hle : Nat.gcd remBv.toNat mv.toNat < 2 ^ 64 := by
                      have h1 := Nat.gcd_le_right remBv.toNat (show 0 < mv.toNat by omega)
                      have h2 := mv.isLt; omega
                    have hnat := congrArg BitVec.toNat heq
                    rwa [bv64_ofNat_toNat_of_lt hle] at hnat
                  rw [hremMod, gcd_mod_eq_gcd] at hgcd1
                  c0_hfast_nogrp_nobound
                  refine hJT 1#64 m ⟨rfl, hfinish ?_⟩
                  rcases hlimbsEq with ⟨_, hlEq, hmvEq⟩ | ⟨_, hlEq, hmvEq⟩
                  · rwa [hlEq, hmvEq] at hgcd1
                  · rw [hlEq, hmvEq, Nat.gcd_comm] at hgcd1; exact hgcd1))
        (fun _ hJdisp => by
          refine wp_jnz_split' (fun hnq1B => ?_) (fun _ => ?_)
          · have hnq1 : nq = 1 := by
              have h1 := congrArg BitVec.toNat
                (of_decide_eq_true (by dsimp [Arg.val] at hnq1B; exact hnq1B))
              rwa [hnqBv] at h1
            have ha0p1 : (BitVec.setWidth 64 a0 + (1 : Val i64)).toNat = a0.toNat + 1 := by
              rw [bv64_add1_val_toNat (by rw [bv32_setWidth64_toNat]; omega), bv32_setWidth64_toNat]
            c0_hfast_nogrp_nobound
            refine hJdisp (_, _, _) m ⟨rfl, by rw [ha0a1m1]; exact hqTop,
              Or.inl ⟨hnq1, ha0p1, hnpBv, by rw [ha0a1m1]⟩⟩
          · c0_hstraight
            refine wp_jnz_split' (fun hnp1B => ?_) (fun _ => by
              c0_hfast_nogrp_nobound; exact herr0)
            have hnp1 : np = 1 := by
              have h1 := congrArg BitVec.toNat
                (of_decide_eq_true (by dsimp [Arg.val] at hnp1B; exact hnp1B))
              rwa [hnpBv] at h1
            have ha0p2 : (BitVec.setWidth 64 a0 + (2 : Val i64)).toNat = a0.toNat + 2 := by
              rw [bv64_add2_val_toNat (by rw [bv32_setWidth64_toNat]; omega), bv32_setWidth64_toNat]
            c0_hfast_nogrp_nobound
            refine hJdisp (_, _, _) m ⟨rfl, by rw [ha0np]; exact hpTop,
              Or.inr ⟨hnp1, ha0p2, hnqBv, by rw [ha0np]⟩⟩))
      (fun _ hJ11 => by
        c0_hstraight
        refine wp_jnz_split' (fun hnp1B => ?_) (fun _ => by
          c0_hfast_nogrp_nobound; exact hJ11 trivial)
        c0_hstraight
        refine wp_jnz_split' (fun hnq1B => ?_) (fun _ => by
          c0_hfast_nogrp_nobound; exact hJ11 trivial)
        have hnp1 : np = 1 := by
          have h1 := congrArg BitVec.toNat
            (of_decide_eq_true (by dsimp [Arg.val] at hnp1B; exact hnp1B))
          rwa [hnpBv] at h1
        have hnq1 : nq = 1 := by
          have h1 := congrArg BitVec.toNat
            (of_decide_eq_true (by dsimp [Arg.val] at hnq1B; exact hnq1B))
          rwa [hnqBv] at h1
        refine wp_join_state (ts := [i64]) (fun r : BitVec 64 => (r, ()))
          (fun r m' => m' = m ∧ Q (r, ()) m)
          (fun _ r m' ⟨hm', hq⟩ => by subst hm'; c0_hfast_nogrp_nobound; exact hq)
          (fun _ hJT => by
            (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hGcd64
            c0_hstraight
            refine wp_jnz_split' (fun hg1B => ?_) (fun _ => by
              c0_hfast_nogrp_nobound; exact hJT 0#64 m ⟨rfl, herr0⟩)
            have hgcd1 : Nat.gcd (u64AtByteOff bs litOff (a0.toNat + np)).toNat
                (u64AtByteOff bs litOff (a0.toNat + a1.toNat - 1)).toNat = 1 := by
              have heq := of_decide_eq_true
                (by dsimp only [Arg.val, liftCmp, CmpOp.evalBits] at hg1B; exact hg1B)
              rw [ha0np, ha0a1m1] at heq
              have hle : Nat.gcd (u64AtByteOff bs litOff (a0.toNat + np)).toNat
                  (u64AtByteOff bs litOff (a0.toNat + a1.toNat - 1)).toNat < 2 ^ 64 := by
                have h1 := Nat.gcd_le_left (u64AtByteOff bs litOff (a0.toNat + a1.toNat - 1)).toNat
                  (Nat.pos_of_ne_zero fun hz => hpTop (BitVec.eq_of_toNat_eq hz))
                have h2 := (u64AtByteOff bs litOff (a0.toNat + np)).isLt; omega
              have hnat := congrArg BitVec.toNat heq
              rwa [bv64_ofNat_toNat_of_lt hle] at hnat
            c0_hfast_nogrp_nobound
            exact hJT 1#64 m ⟨rfl, hfinish (h11Check hnp1 hnq1 hgcd1)⟩))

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
    · exact ⟨.boolTrue, rfl, rfl, rfl, by (dsimp only [checkOpTypingB]; simp)⟩
    · exact ⟨.boolFalse, rfl, rfl, rfl, by (dsimp only [checkOpTypingB]; simp)⟩
  · have hd := hdBoolOf hdB; rw [hd]
    have hc0Lt := hchLt c0 (List.mem_cons_self ..)
    have hs0 := hcBoolOf hc0Lt hsp0
    exact ⟨.not, rfl, rfl, rfl, by (dsimp only [checkOpTypingB]; simp [hc0Lt, hs0])⟩
  · have hd := hdBoolOf hdB; rw [hd]
    have hallB : allEqSort .bool
        (children.map fun c => if h : c < acc.size then acc[c].sort else .bool) = true := by
      rw [allEqSort_eq_true_iff]
      intro s hs; rw [List.mem_map] at hs; rcases hs with ⟨c, hcMem, rfl⟩
      have hcLt := hchLt c hcMem; simp only [hcLt, ↓reduceDIte]
      exact hcBoolOf hcLt (hall c hcMem)
    rcases hAOX with rfl | rfl | rfl
    · exact ⟨.and, rfl, rfl, rfl, by (dsimp only [checkOpTypingB]; simp [hlen2, decide_true,
        hallB])⟩
    · exact ⟨.or, rfl, rfl, rfl, by (dsimp only [checkOpTypingB]; simp [hlen2, decide_true, hallB])⟩
    · exact ⟨.xor, rfl, rfl, rfl, by (dsimp only [checkOpTypingB]; simp [hlen2, decide_true,
        hallB])⟩
  · have hd := hdBoolOf hdB; rw [hd]
    have hc0Lt := hchLt c0 (List.mem_cons_self ..)
    have hc1Lt := hchLt c1 (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have hs0 := hcBoolOf hc0Lt hsp0; have hs1 := hcBoolOf hc1Lt hsp1
    exact ⟨.implies, rfl, rfl, rfl, by (dsimp only [checkOpTypingB]; simp [hc0Lt, hc1Lt, hs0, hs1])⟩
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
      · exact ⟨.eq, rfl, rfl, rfl, by (dsimp only [checkOpTypingB]; simp [hc0Lt, hc1Lt, hallS])⟩
      · exact ⟨.distinct, rfl, rfl, rfl, by (dsimp only [checkOpTypingB]; simp [hc0Lt, hc1Lt,
          hallS])⟩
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
    exact ⟨.ite, rfl, rfl, rfl, by (dsimp only [checkOpTypingB]; simp [hc0Lt, hc1Lt, hc2Lt, hs0,
      hs21, hd1S])⟩
  · have hc0Lt := hchLt c0 (List.mem_cons_self ..)
    rcases (hnodes c0 hc0Lt).1 with ⟨hsid0, hsort0⟩
    have hd0S : sorts[selfSid]'hselfLt = acc[c0].sort := by
      rw [hsort0]
      apply extSortsMatchP_eq_of_matchExact hsorts hselfLt hsid0
      refine ⟨hd0.symm, fun h4 => ?_⟩
      exact (hguard.1 rfl h4 c0 (List.mem_cons_self ..)).symm
    exact ⟨.purify, rfl, rfl, rfl, by (dsimp only [checkOpTypingB]; simp [hc0Lt, hd0S])⟩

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
      by (dsimp only [checkOpTypingB]; simp [harrLt, hidxLt, hsortA, hidxEq, hretEq])⟩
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
      by (dsimp only [checkOpTypingB]; simp [harrLt, hidxLt, hvalLt, hsortA, hidxEq, hvalEq, hdEq])⟩
  · have hvalLt := hchLt val (List.mem_cons_self ..)
    rcases (hnodes val hvalLt).1 with ⟨hsidV, hsortV⟩
    rcases hArrSort hselfLt hk4 with ⟨ha, hb, hselfArr⟩
    have hvalEq : acc[val].sort =
        sorts[(rawSortRec in0 cert nSorts selfSid).b.toNat]'(by omega) := by
      rw [hsortV]; exact extSortsMatchP_eq_of_matchExact hsorts hsidV (by omega) hvalM
    rw [hselfArr]
    exact ⟨.arrayConst, rfl, rfl, rfl, by (dsimp only [checkOpTypingB]; simp [hvalLt, hvalEq])⟩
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
      by (dsimp only [checkOpTypingB]; simp [haLt, hbLt, hsortA, hbArr, hretEq])⟩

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
    rw [hd]; (dsimp only [checkOpTypingB]; simp [hch, hc0, h0])
  · have hc0 : c0 < acc.size := hchLt c0 (by rw [hch]; simp)
    have hd : sorts[selfSid]'hselfLt = .int :=
      (phase1SortPack_eq_int_iff (hdPack (nonArr4_of_eq hdI (by decide)))).mp hdI
    have h0 : acc[c0].sort = .real :=
      (phase1SortPack_eq_real_iff (hcPack hc0 (nonArr4_of_eq hs0 (by decide)))).mp hs0
    refine ⟨.toInt, by rw [hopEq]; rfl, rfl, rfl, ?_⟩
    rw [hd]; (dsimp only [checkOpTypingB]; simp [hch, hc0, h0])
  · have hc0 : c0 < acc.size := hchLt c0 (by rw [hch]; simp)
    have hd : sorts[selfSid]'hselfLt = .bool :=
      (phase1SortPack_eq_bool_iff (hdPack (nonArr4_of_eq hdB (by decide)))).mp hdB
    have h0 : acc[c0].sort = .real :=
      (phase1SortPack_eq_real_iff (hcPack hc0 (nonArr4_of_eq hs0 (by decide)))).mp hs0
    refine ⟨.isInt, by rw [hopEq]; rfl, rfl, rfl, ?_⟩
    rw [hd]; (dsimp only [checkOpTypingB]; simp [hch, hc0, h0])
  · have hc0 : c0 < acc.size := hchLt c0 (by rw [hch]; simp)
    have hd : sorts[selfSid]'hselfLt = .real :=
      (phase1SortPack_eq_real_iff (hdPack (nonArr4_of_eq hdR (by decide)))).mp hdR
    have h0 : acc[c0].sort = .real :=
      (phase1SortPack_eq_real_iff (hcPack hc0 (nonArr4_of_eq hs0 (by decide)))).mp hs0
    rw [hd]
    rcases hopEq with h | h | h
    · exact ⟨.realNegOp, by rw [h]; rfl, rfl, rfl, by (dsimp only [checkOpTypingB]; simp [hch,
        hc0, h0])⟩
    · exact ⟨.realAbs, by rw [h]; rfl, rfl, rfl, by (dsimp only [checkOpTypingB]; simp [hch, hc0,
        h0])⟩
    · exact ⟨.realDivByZero, by rw [h]; rfl, rfl, rfl, by (dsimp only [checkOpTypingB]; simp [hch,
        hc0, h0])⟩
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
    · exact ⟨.realAdd, by rw [h]; rfl, rfl, rfl, by (dsimp only [checkOpTypingB]; simp [hlen,
        decide_true, hallR])⟩
    · exact ⟨.realMul, by rw [h]; rfl, rfl, rfl, by (dsimp only [checkOpTypingB]; simp [hlen,
        decide_true, hallR])⟩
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
    · exact ⟨.realSub, by rw [h]; rfl, rfl, rfl, by (dsimp only [checkOpTypingB]; simp [hch, hc0,
        hc1, h0, h1])⟩
    · exact ⟨.realDiv, by rw [h]; rfl, rfl, rfl, by (dsimp only [checkOpTypingB]; simp [hch, hc0,
        hc1, h0, h1])⟩
    · exact ⟨.realDivTotal, by rw [h]; rfl, rfl, rfl, by (dsimp only [checkOpTypingB]; simp [hch,
        hc0, hc1, h0, h1])⟩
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
    · exact ⟨.realLe, by rw [h]; rfl, rfl, rfl, by (dsimp only [checkOpTypingB]; simp [hch, hc0,
        hc1, h0, h1])⟩
    · exact ⟨.realLt, by rw [h]; rfl, rfl, rfl, by (dsimp only [checkOpTypingB]; simp [hch, hc0,
        hc1, h0, h1])⟩
    · exact ⟨.realGe, by rw [h]; rfl, rfl, rfl, by (dsimp only [checkOpTypingB]; simp [hch, hc0,
        hc1, h0, h1])⟩
    · exact ⟨.realGt, by rw [h]; rfl, rfl, rfl, by (dsimp only [checkOpTypingB]; simp [hch, hc0,
        hc1, h0, h1])⟩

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
    · exact ⟨.intNegOp, rfl, rfl, rfl, by (dsimp only [checkOpTypingB]; simp [hc0Lt, hs0])⟩
    · exact ⟨.intAbs, rfl, rfl, rfl, by (dsimp only [checkOpTypingB]; simp [hc0Lt, hs0])⟩
    · exact ⟨.intPow2, rfl, rfl, rfl, by (dsimp only [checkOpTypingB]; simp [hc0Lt, hs0])⟩
    · exact ⟨.intLog2, rfl, rfl, rfl, by (dsimp only [checkOpTypingB]; simp [hc0Lt, hs0])⟩
    · exact ⟨.intDivByZero, rfl, rfl, rfl, by (dsimp only [checkOpTypingB]; simp [hc0Lt, hs0])⟩
    · exact ⟨.modByZero, rfl, rfl, rfl, by (dsimp only [checkOpTypingB]; simp [hc0Lt, hs0])⟩
  · have hd := (phase1SortPack_eq_bool_iff (hdPack (nonArr4_of_eq hdB (by decide)))).mp hdB
    have hc0Lt := hchLt c0 (List.mem_cons_self ..); have hs0 := hcInt hc0Lt hsp0
    rw [hd]; exact ⟨.intIsPow2, rfl, rfl, rfl, by (dsimp only [checkOpTypingB]; simp [hc0Lt, hs0])⟩
  · have hd := (phase1SortPack_eq_int_iff (hdPack (nonArr4_of_eq hdI (by decide)))).mp hdI
    have hallI : allEqSort .int
        (children.map fun c => if h : c < acc.size then acc[c].sort else .bool) = true := by
      rw [allEqSort_eq_true_iff]; intro s hs; rw [List.mem_map] at hs
      rcases hs with ⟨c, hcMem, rfl⟩; have hcLt := hchLt c hcMem; simp only [hcLt, ↓reduceDIte]
      exact hcInt hcLt (hall c hcMem)
    rw [hd]; rcases hAM with rfl | rfl
    · exact ⟨.intAdd, rfl, rfl, rfl, by (dsimp only [checkOpTypingB]; simp [hlen2, decide_true,
        hallI])⟩
    · exact ⟨.intMul, rfl, rfl, rfl, by (dsimp only [checkOpTypingB]; simp [hlen2, decide_true,
        hallI])⟩
  · have hd := (phase1SortPack_eq_int_iff (hdPack (nonArr4_of_eq hdI (by decide)))).mp hdI
    have hc0Lt := hchLt c0 (List.mem_cons_self ..)
    have hc1Lt := hchLt c1 (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have hs0 := hcInt hc0Lt hsp0; have hs1 := hcInt hc1Lt hsp1; rw [hd]
    rcases (show op.toNat = 0x23 ∨ op.toNat = 0x24 ∨ op.toNat = 0x25 ∨
        op.toNat = 0x26 ∨ op.toNat = 0x27 ∨ op.toNat = 0x28 by omega) with
      h1 | h1 | h1 | h1 | h1 | h1
    · rw [h1]; exact ⟨.intSub, rfl, rfl, rfl, by (dsimp only [checkOpTypingB]; simp [hc0Lt, hc1Lt,
        hs0, hs1])⟩
    · rw [h1]; exact ⟨.intMul, rfl, rfl, rfl,
        by (dsimp only [checkOpTypingB]; simp [allEqSort, List.length_cons, List.length_nil,
          decide_true, hc0Lt, hc1Lt, hs0, hs1])⟩
    · rw [h1]; exact ⟨.intDiv, rfl, rfl, rfl, by (dsimp only [checkOpTypingB]; simp [hc0Lt, hc1Lt,
        hs0, hs1])⟩
    · rw [h1]; exact ⟨.intMod, rfl, rfl, rfl, by (dsimp only [checkOpTypingB]; simp [hc0Lt, hc1Lt,
        hs0, hs1])⟩
    · rw [h1]; exact ⟨.intDivTotal, rfl, rfl, rfl, by (dsimp only [checkOpTypingB]; simp [hc0Lt,
        hc1Lt, hs0, hs1])⟩
    · rw [h1]; exact ⟨.intModTotal, rfl, rfl, rfl, by (dsimp only [checkOpTypingB]; simp [hc0Lt,
        hc1Lt, hs0, hs1])⟩
  · have hd := (phase1SortPack_eq_bool_iff (hdPack (nonArr4_of_eq hdB (by decide)))).mp hdB
    have hc0Lt := hchLt c0 (List.mem_cons_self ..)
    have hc1Lt := hchLt c1 (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have hs0 := hcInt hc0Lt hsp0; have hs1 := hcInt hc1Lt hsp1; rw [hd]
    rcases (show op.toNat = 0x29 ∨ op.toNat = 0x2A ∨ op.toNat = 0x2B ∨ op.toNat = 0x2C
        by omega) with h1 | h1 | h1 | h1
    · rw [h1]; exact ⟨.intLe, rfl, rfl, rfl, by (dsimp only [checkOpTypingB]; simp [hc0Lt, hc1Lt,
        hs0, hs1])⟩
    · rw [h1]; exact ⟨.intLt, rfl, rfl, rfl, by (dsimp only [checkOpTypingB]; simp [hc0Lt, hc1Lt,
        hs0, hs1])⟩
    · rw [h1]; exact ⟨.intGe, rfl, rfl, rfl, by (dsimp only [checkOpTypingB]; simp [hc0Lt, hc1Lt,
        hs0, hs1])⟩
    · rw [h1]; exact ⟨.intGt, rfl, rfl, rfl, by (dsimp only [checkOpTypingB]; simp [hc0Lt, hc1Lt,
        hs0, hs1])⟩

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
    · exact ⟨.bvnot, rfl, rfl, rfl, by (dsimp only [checkOpTypingB]; simp [hc0Lt, hs0])⟩
    · exact ⟨.bvneg, rfl, rfl, rfl, by (dsimp only [checkOpTypingB]; simp [hc0Lt, hs0])⟩
  · subst hcons
    have hd := (phase1SortPack_eq_bool_iff (hdPack (nonArr4_of_eq hdB (by decide)))).mp hdB
    rw [hd]; exact ⟨.bvnego, rfl, rfl, rfl, by (dsimp only [checkOpTypingB]; simp [hc0Lt, hs0])⟩
  · subst hcons
    have hd := (phase1SortPack_eq_int_iff (hdPack (nonArr4_of_eq hdI (by decide)))).mp hdI
    rw [hd]; rcases hG3 with rfl | rfl | rfl
    · exact ⟨.ubvToInt, rfl, rfl, rfl, by (dsimp only [checkOpTypingB]; simp [hc0Lt, hs0])⟩
    · exact ⟨.sbvToInt, rfl, rfl, rfl, by (dsimp only [checkOpTypingB]; simp [hc0Lt, hs0])⟩
    · exact ⟨.bvSize, rfl, rfl, rfl, by (dsimp only [checkOpTypingB]; simp [hc0Lt, hs0])⟩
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
      · exact ⟨.bvand, rfl, rfl, rfl, by (dsimp only [checkOpTypingB]; simp [hc0Lt, hc1Lt, hs0,
          hallS])⟩
      · exact ⟨.bvor, rfl, rfl, rfl, by (dsimp only [checkOpTypingB]; simp [hc0Lt, hc1Lt, hs0,
          hallS])⟩
      · exact ⟨.bvxor, rfl, rfl, rfl, by (dsimp only [checkOpTypingB]; simp [hc0Lt, hc1Lt, hs0,
          hallS])⟩
      · exact ⟨.bvadd, rfl, rfl, rfl, by (dsimp only [checkOpTypingB]; simp [hc0Lt, hc1Lt, hs0,
          hallS])⟩
      · exact ⟨.bvmul, rfl, rfl, rfl, by (dsimp only [checkOpTypingB]; simp [hc0Lt, hc1Lt, hs0,
          hallS])⟩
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
    · rw [h1]; exact ⟨.bvnand, rfl, rfl, rfl, by (dsimp only [checkOpTypingB]; simp [hc0Lt, hc1Lt,
        hs0, hs1])⟩
    · rw [h1]; exact ⟨.bvnor, rfl, rfl, rfl, by (dsimp only [checkOpTypingB]; simp [hc0Lt, hc1Lt,
        hs0, hs1])⟩
    · rw [h1]; exact ⟨.bvxnor, rfl, rfl, rfl, by (dsimp only [checkOpTypingB]; simp [hc0Lt, hc1Lt,
        hs0, hs1])⟩
    · rw [h1]; exact ⟨.bvsub, rfl, rfl, rfl, by (dsimp only [checkOpTypingB]; simp [hc0Lt, hc1Lt,
        hs0, hs1])⟩
    · rw [h1]; exact ⟨.bvudiv, rfl, rfl, rfl, by (dsimp only [checkOpTypingB]; simp [hc0Lt, hc1Lt,
        hs0, hs1])⟩
    · rw [h1]; exact ⟨.bvurem, rfl, rfl, rfl, by (dsimp only [checkOpTypingB]; simp [hc0Lt, hc1Lt,
        hs0, hs1])⟩
    · rw [h1]; exact ⟨.bvsdiv, rfl, rfl, rfl, by (dsimp only [checkOpTypingB]; simp [hc0Lt, hc1Lt,
        hs0, hs1])⟩
    · rw [h1]; exact ⟨.bvsrem, rfl, rfl, rfl, by (dsimp only [checkOpTypingB]; simp [hc0Lt, hc1Lt,
        hs0, hs1])⟩
    · rw [h1]; exact ⟨.bvsmod, rfl, rfl, rfl, by (dsimp only [checkOpTypingB]; simp [hc0Lt, hc1Lt,
        hs0, hs1])⟩
    · rw [h1]; exact ⟨.bvshl, rfl, rfl, rfl, by (dsimp only [checkOpTypingB]; simp [hc0Lt, hc1Lt,
        hs0, hs1])⟩
    · rw [h1]; exact ⟨.bvlshr, rfl, rfl, rfl, by (dsimp only [checkOpTypingB]; simp [hc0Lt, hc1Lt,
        hs0, hs1])⟩
    · rw [h1]; exact ⟨.bvashr, rfl, rfl, rfl, by (dsimp only [checkOpTypingB]; simp [hc0Lt, hc1Lt,
        hs0, hs1])⟩
  · subst hcons
    have hc1Lt := hchLt c1 (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have hd : sorts[selfSid]'hselfLt = .bv 1 :=
      phase1SortPack_inj (by have h := hdPack (nonArr4_of_eq hd1 (by decide)); rwa [hd1] at h)
        (phase1SortPack_mkBv (by decide) (by decide))
    have hs1 : acc[c1].sort = .bv w0 :=
      phase1SortPack_inj
        (by have h := hcPack hc1Lt (by rw [hsp1]; exact hc0Ne4); rwa [hsp1] at h)
        (by rwa [← hs0])
    rw [hd]; exact ⟨.bvcomp, rfl, rfl, rfl, by (dsimp only [checkOpTypingB]; simp [hc0Lt, hc1Lt,
      hs0, hs1])⟩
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
    · rw [h1]; exact ⟨.bvult, rfl, rfl, rfl, by (dsimp only [checkOpTypingB]; simp [hc0Lt, hc1Lt,
        hs0, hs1])⟩
    · rw [h1]; exact ⟨.bvule, rfl, rfl, rfl, by (dsimp only [checkOpTypingB]; simp [hc0Lt, hc1Lt,
        hs0, hs1])⟩
    · rw [h1]; exact ⟨.bvugt, rfl, rfl, rfl, by (dsimp only [checkOpTypingB]; simp [hc0Lt, hc1Lt,
        hs0, hs1])⟩
    · rw [h1]; exact ⟨.bvuge, rfl, rfl, rfl, by (dsimp only [checkOpTypingB]; simp [hc0Lt, hc1Lt,
        hs0, hs1])⟩
    · rw [h1]; exact ⟨.bvslt, rfl, rfl, rfl, by (dsimp only [checkOpTypingB]; simp [hc0Lt, hc1Lt,
        hs0, hs1])⟩
    · rw [h1]; exact ⟨.bvsle, rfl, rfl, rfl, by (dsimp only [checkOpTypingB]; simp [hc0Lt, hc1Lt,
        hs0, hs1])⟩
    · rw [h1]; exact ⟨.bvsgt, rfl, rfl, rfl, by (dsimp only [checkOpTypingB]; simp [hc0Lt, hc1Lt,
        hs0, hs1])⟩
    · rw [h1]; exact ⟨.bvsge, rfl, rfl, rfl, by (dsimp only [checkOpTypingB]; simp [hc0Lt, hc1Lt,
        hs0, hs1])⟩
    · rw [h1]; exact ⟨.bvuaddo, rfl, rfl, rfl, by (dsimp only [checkOpTypingB]; simp [hc0Lt,
        hc1Lt, hs0, hs1])⟩
    · rw [h1]; exact ⟨.bvsaddo, rfl, rfl, rfl, by (dsimp only [checkOpTypingB]; simp [hc0Lt,
        hc1Lt, hs0, hs1])⟩
    · rw [h1]; exact ⟨.bvumulo, rfl, rfl, rfl, by (dsimp only [checkOpTypingB]; simp [hc0Lt,
        hc1Lt, hs0, hs1])⟩
    · rw [h1]; exact ⟨.bvsmulo, rfl, rfl, rfl, by (dsimp only [checkOpTypingB]; simp [hc0Lt,
        hc1Lt, hs0, hs1])⟩
    · rw [h1]; exact ⟨.bvusubo, rfl, rfl, rfl, by (dsimp only [checkOpTypingB]; simp [hc0Lt,
        hc1Lt, hs0, hs1])⟩
    · rw [h1]; exact ⟨.bvssubo, rfl, rfl, rfl, by (dsimp only [checkOpTypingB]; simp [hc0Lt,
        hc1Lt, hs0, hs1])⟩
    · rw [h1]; exact ⟨.bvsdivo, rfl, rfl, rfl, by (dsimp only [checkOpTypingB]; simp [hc0Lt,
        hc1Lt, hs0, hs1])⟩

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
      by (dsimp only [checkOpTypingB]; simp [hHiLt, hLoLt, hBvLt, hsHi, hsLo, hsBv, hnHi, hnLo,
        hloLeHi, hhiLtW,
        decide_true])⟩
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
      by (dsimp only [checkOpTypingB]; simp [hWLt, hILt, hsW, hsI, hnW, hw1, hwM, decide_true])⟩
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
        by (dsimp only [checkOpTypingB]; simp [hKLt, hBvLt, hsK, hsBv, hnK, hwkM, decide_true])⟩
    · exact ⟨.bvSignExtend, rfl, rfl, rfl,
        by (dsimp only [checkOpTypingB]; simp [hKLt, hBvLt, hsK, hsBv, hnK, hwkM, decide_true])⟩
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
      by (dsimp only [checkOpTypingB]; simp [hKLt, hBvLt, hsK, hsBv, hnK, hk1, hwkM, decide_true])⟩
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
    · exact ⟨.bvRotateLeft, rfl, rfl, rfl, by (dsimp only [checkOpTypingB]; simp [hKLt, hBvLt,
        hsK, hsBv, hnSome])⟩
    · exact ⟨.bvRotateRight, rfl, rfl, rfl, by (dsimp only [checkOpTypingB]; simp [hKLt, hBvLt,
        hsK, hsBv, hnSome])⟩

end LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate
