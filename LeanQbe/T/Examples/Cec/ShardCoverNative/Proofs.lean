/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.ShardCoverNative.Program
public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Examples.Cec.NativeWpProofKit
meta import LeanQbe.T.Examples.Cec.NativeWpProofKit
import LeanQbe.T.Logic.BytesUnaligned
import LeanQbe.T.Logic.FrameCalc.Tactic
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Rules
import LeanQbe.T.WfLemmas
import LeanQbe.T.WPGenLemmas
import LeanQbe.T.FlatLemmas
import LeanQbe.T.OpsLemmas

/-!
# Separation-Logic WP & `ModuleOk` Proofs for Native `ShardCover` (`Cec.ShardCoverNative.Proofs`)

Proves `ModuleOk shardCoverEnv shardCoverMod` and packages `shardCoverUnit : QbeUnit` (`<= std3`):
- `shardLiftLit_wp`: `O(1)` literal lifting equals `(liftLitRaw nPi witBs lit).toBitVec`.
- `shardCheckGates_wp`: `rc = 1#64` certifies topological WF + lifted gate agreement for all
  `0 ≤ i < nSubG`.
- `shardCheckOuts_wp`: `rc = 1#64` certifies boundedness + lifted output agreement for all
  `0 ≤ k < nSubO`.
- `checkTrimWitness_wp`: `rc = 1#64` certifies `TrimWitnessOk origBs subBs witBs`.
- `checkMaskCover_wp`: `rc = 1#64` certifies `MaskCoverOk bufBs`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.ShardCoverNative

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.ProofUtil LeanQbe.T.Native
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.NativeWpProofKit

/-! ## 1. Unaligned `u32` Load Helpers over `Eq (bs.At base)` -/

private theorem rdU32At_toBitVec_eq {bs : List UInt8} {off : Nat} (hoff : off + 4 ≤ bs.length) :
    (rdU32At bs off).toBitVec =
      BitVec.ofNat 32 (bs[off]'(by omega)).toNat |||
      (BitVec.ofNat 32 (bs[off + 1]'(by omega)).toNat <<< 8) |||
      (BitVec.ofNat 32 (bs[off + 2]'(by omega)).toNat <<< 16) |||
      (BitVec.ofNat 32 (bs[off + 3]'(by omega)).toNat <<< 24) := by
  unfold rdU32At; simp only [hoff, ↓reduceDIte]; exact u32LE_toBitVec_eq _ _ _ _

private theorem loadVal_u32_At {base : BitVec 64} {bs : List UInt8} {off : Nat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hoff : off + 4 ≤ bs.length) (hlen : bs.length ≤ 2 ^ 64)
    (hm : (Eq (bs.At base) ⋆ R) m) :
    loadVal m i32 (base + BitVec.ofNat 64 off) = some (rdU32At bs off).toBitVec := by
  rw [rdU32At_toBitVec_eq hoff]; exact loadVal_bytes_u32 hoff hlen hm

private theorem loadVal_u32_At_zero {base : BitVec 64} {bs : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hoff : 4 ≤ bs.length) (hlen : bs.length ≤ 2 ^ 64)
    (hm : (Eq (bs.At base) ⋆ R) m) :
    loadVal m i32 base = some (rdU32At bs 0).toBitVec := by
  simpa using loadVal_u32_At (off := 0) hoff hlen hm

/-! ## 2. `shard_lift_lit` Specification & WP Proof -/

private def shardLiftLitSpec : Spec [i64, i64, i32] [i32] :=
  fun (nPi, wit, lit, ()) m Q _ =>
    ∃ (witBs : List UInt8) (R : Mem 64 → Prop),
      nPi.toNat < cecMaxNodes ∧
      witBs.length ≤ 2 ^ 64 ∧
      (nPi.toNat < (UInt32.ofBitVec lit >>> 1).toNat →
        4 * ((UInt32.ofBitVec lit >>> 1).toNat - (nPi.toNat + 1)) + 4 ≤ witBs.length) ∧
      (Eq (witBs.At wit) ⋆ R) m ∧
      Q ((liftLitRaw nPi.toNat witBs (UInt32.ofBitVec lit)).toBitVec, ()) m

private theorem shardLiftLit_wp (Γ : Env) :
    ∀ xs m Q X, shardLiftLitSpec xs m Q X → Func.wp Γ shardLiftLitBody xs m Q X := by
  rintro ⟨nPi, wit, lit, ⟨⟩⟩ m Q X ⟨witBs, R, hnPi, hwLen, hwFit, hm, hQ⟩
  let l : UInt32 := UInt32.ofBitVec lit
  have hlEq : l.toBitVec = lit := rfl
  dsimp only [Func.wp, shardLiftLitBody]; qbe_dsimp
  have hvEq : (lit >>> (1 : Nat)) = (l >>> 1).toBitVec := by
    rw [← hlEq]; exact bv32_ushr1_eq l
  rw [hvEq, extuw_toBitVec (l >>> 1)]
  have hvLt : (l >>> 1).toNat < 2 ^ 32 := (l >>> 1).toNat_lt
  refine ⟨fun hle => ?_, fun hgt => ?_⟩
  · have hle' : (l >>> 1).toNat ≤ nPi.toNat := by
      rw [BitVec.ule, bv64_word_toNat hvLt] at hle; exact of_decide_eq_true hle
    have hlEqLift : l.toBitVec = (liftLitRaw nPi.toNat witBs l).toBitVec := by
      unfold liftLitRaw liftNodeRaw
      simp only [hle', ↓reduceIte]
      apply BitVec.eq_of_toNat_eq
      rw [UInt32.toNat_toBitVec, UInt32.toNat_toBitVec, UInt32.toNat_or]
      have h2lt : 2 * (l >>> 1).toNat < 2 ^ 32 := by
        rw [u32_lsr1_toNat]; have := l.toNat_lt; omega
      rw [u32_ofNat_toNat_lt h2lt, u32_and1_toNat]
      have hl1 : l.toNat % 2 < 2 ^ 1 := Nat.mod_lt l.toNat (by decide)
      have hsh : 2 * (l >>> 1).toNat = (l >>> 1).toNat <<< 1 := by rw [Nat.shiftLeft_eq]; omega
      rw [hsh, ← Nat.shiftLeft_add_eq_or_of_lt hl1, Nat.shiftLeft_eq, u32_lsr1_toNat]; omega
    rw [← hlEq, hlEqLift]; exact hQ
  · have hgt' : nPi.toNat < (l >>> 1).toNat := by
      rw [BitVec.ule, bv64_word_toNat hvLt] at hgt
      exact Nat.lt_of_not_ge (of_decide_eq_false hgt)
    unfold cecMaxNodes at hnPi
    let idx := (l >>> 1).toNat - (nPi.toNat + 1)
    have hBnd : nPi.toNat + 1 < 2 ^ 64 ∧ idx < 2 ^ 64 ∧ 4 * idx < 2 ^ 64 := by
      dsimp only [idx]; omega
    have hbase : nPi + 1 = BitVec.ofNat 64 (nPi.toNat + 1) :=
      BitVec.eq_of_toNat_eq (by rw [bv64_add1 nPi hBnd.1, bv64_ofNat_toNat_lt hBnd.1])
    have hsub : BitVec.ofNat 64 (l >>> 1).toNat - BitVec.ofNat 64 (nPi.toNat + 1) =
        BitVec.ofNat 64 idx := by
      apply BitVec.eq_of_toNat_eq
      rw [bv64_sub_toNat (by rw [bv64_word_toNat hvLt, bv64_ofNat_toNat_lt hBnd.1]; omega),
          bv64_word_toNat hvLt, bv64_ofNat_toNat_lt hBnd.1, bv64_ofNat_toNat_lt hBnd.2.1]
    have hoff : (BitVec.ofNat 64 idx <<< (2 : Nat)) =
        BitVec.ofNat 64 (4 * idx) := by
      simpa [Nat.mul_comm] using bv64_shl_nat (n := idx) (s := 2) (by omega)
    rw [hbase, hsub, hoff]
    refine wp_load_val (loadVal_u32_At (off := 4 * idx) (hwFit hgt') hwLen hm) ?_; qbe_dsimp
    rw [extuw_toBitVec]
    let oi := (rdU32At witBs (4 * idx)).toNat
    have hoiLt : oi < 2 ^ 32 := (rdU32At witBs (4 * idx)).toNat_lt
    have hFit2 : 2 * (nPi.toNat + 1 + oi) < 2 ^ 64 := by omega
    rw [bv64_ofNat_add (by omega : nPi.toNat + 1 + oi < 2 ^ 64)]
    have hnd2 : (BitVec.ofNat 64 (nPi.toNat + 1 + oi) <<< (1 : Nat)) =
        BitVec.ofNat 64 (2 * (nPi.toNat + 1 + oi)) := by
      simpa [Nat.mul_comm] using bv64_shl_nat (n := nPi.toNat + 1 + oi) (s := 1) (by omega)
    rw [hnd2]
    have hres : (BitVec.setWidth 32 (BitVec.ofNat 64 (2 * (nPi.toNat + 1 + oi))) |||
        (lit &&& 1)) = (liftLitRaw nPi.toNat witBs l).toBitVec := by
      rw [← hlEq]
      unfold liftLitRaw liftNodeRaw
      have hnotLe : ¬ (l >>> 1).toNat ≤ nPi.toNat := Nat.not_le_of_gt hgt'
      simp only [hnotLe, ↓reduceIte, UInt32.toBitVec_or, UInt32.toBitVec_and]
      congr 1; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth, bv64_ofNat_toNat_lt hFit2, UInt32.toNat_toBitVec]; rfl
    rw [hres]; exact hQ

/-! ## 3. `shard_check_gates` Specification & WP Proof -/

private def shardCheckGatesSpec : Spec [i64, i64, i64] [i64] :=
  fun (orig, sub, wit, ()) m Q _ =>
    ∃ (origBs subBs witBs : List UInt8) (nPi nOrigG nOrigO nSubG nSubO : Nat) (R : Mem 64 → Prop),
      (rdU32At origBs 8).toNat = nPi ∧
      (rdU32At origBs 12).toNat = nOrigG ∧
      (rdU32At origBs 16).toNat = nOrigO ∧
      (rdU32At subBs 12).toNat = nSubG ∧
      (rdU32At subBs 16).toNat = nSubO ∧
      nPi + 1 + nOrigG < cecMaxNodes ∧
      nPi + 1 + nSubG < cecMaxNodes ∧
      origBs.length = 20 + 8 * nOrigG + 8 * nOrigO ∧
      subBs.length = 20 + 8 * nSubG + 8 * nSubO ∧
      witBs.length = 4 * nSubG + 4 * nSubO ∧
      origBs.length ≤ 2 ^ 64 ∧ subBs.length ≤ 2 ^ 64 ∧ witBs.length ≤ 2 ^ 64 ∧
      (Eq (origBs.At orig) ⋆ Eq (subBs.At sub) ⋆ Eq (witBs.At wit) ⋆ R) m ∧
      (∀ r : BitVec 64, (r = 0#64 ∨ r = 1#64) →
        (r = 1#64 → ∀ i < nSubG,
          let oi := (rdU32At witBs (4 * i)).toNat
          let sl := rdU32At subBs (20 + 8 * i)
          let sr := rdU32At subBs (20 + 8 * i + 4)
          oi < nOrigG ∧
          (sl >>> 1).toNat < nPi + 1 + i ∧ (sr >>> 1).toNat < nPi + 1 + i ∧
          liftLitRaw nPi witBs sl = rdU32At origBs (20 + 8 * oi) ∧
          liftLitRaw nPi witBs sr = rdU32At origBs (20 + 8 * oi + 4)) →
        Q (r, ()) m)

private theorem shardCheckGates_wp (Γ : Env)
    (hLift : ∀ xs m Q X, shardLiftLitSpec xs m Q X →
      Γ "shard_lift_lit" [i64, i64, i32] [i32] xs m Q X) :
    ∀ xs m Q X, shardCheckGatesSpec xs m Q X → Func.wp Γ shardCheckGatesBody xs m Q X := by
  rintro ⟨orig, sub, wit, ⟨⟩⟩ m Q X
    ⟨origBs, subBs, witBs, nPi, nOrigG, nOrigO, nSubG, nSubO, R,
      hPi, hOG, hOO, hSG, hSO, hONodes, hSNodes, hOLen, hSLen, hWLen,
      hOFit, hSFit, hWFit, hm, hQ⟩
  have hmOrig := sep_rot3_1 hm
  have hmSub := sep_rot3_2 hm
  have hmWit := sep_rot3_3 hm
  dsimp only [Func.wp, shardCheckGatesBody]; qbe_dsimp
  refine wp_load_val (loadVal_u32_At (off := 8) (by omega) hOFit hmOrig) ?_
  refine wp_load_val (loadVal_u32_At (off := 12) (by omega) hOFit hmOrig) ?_
  refine wp_load_val (loadVal_u32_At (off := 12) (by omega) hSFit hmSub) ?_; qbe_dsimp
  simp only [extuw_toBitVec, hPi, hOG, hSG]
  have hSNodes64 : nPi + 1 + nSubG < 2 ^ 64 := by unfold cecMaxNodes at hSNodes; omega
  have hONodes64 : nPi + 1 + nOrigG < 2 ^ 64 := by unfold cecMaxNodes at hONodes; omega
  by_cases hZero : nSubG = 0
  · subst hZero
    exact ⟨fun _ => hQ 1#64 (Or.inr rfl) (fun _ i hi => absurd hi (Nat.not_lt_zero i)),
      fun hne => absurd rfl (of_decide_eq_false hne)⟩
  · have hSGpos : 0 < nSubG := Nat.pos_of_ne_zero hZero
    have hSG32 : nSubG < 2 ^ 32 := hSG ▸ (rdU32At subBs 12).toNat_lt
    refine ⟨fun heq => absurd
      (bv64_word_eq_lit hSG32 (by decide) (of_decide_eq_true heq)) hZero, fun _ => ?_⟩
    rw [bv64_ofNat_add_lit nPi 1 (by omega)]
    let invProp (k : Nat) : Prop :=
      ∀ i < k,
        let oi := (rdU32At witBs (4 * i)).toNat
        let sl := rdU32At subBs (20 + 8 * i)
        let sr := rdU32At subBs (20 + 8 * i + 4)
        oi < nOrigG ∧
        (sl >>> 1).toNat < nPi + 1 + i ∧ (sr >>> 1).toNat < nPi + 1 + i ∧
        liftLitRaw nPi witBs sl = rdU32At origBs (20 + 8 * oi) ∧
        liftLitRaw nPi witBs sr = rdU32At origBs (20 + 8 * oi + 4)
    refine wp_loop_break_group
      (fun () mEnd => mEnd = m ∧ invProp nSubG)
      (fun rem (iv, ()) mL => ∃ i : Nat, i < nSubG ∧ rem = nSubG - i ∧
        iv = BitVec.ofNat 64 i ∧ m = mL ∧ invProp i)
      (fun _ () mEnd ⟨hmEnd, hAll⟩ => by
        subst hmEnd; qbe_dsimp; exact hQ 1#64 (Or.inr rfl) (fun _ => hAll))
      ?_
      (fun _ L _ hL => by
        qbe_dsimp
        exact hL nSubG (0, ()) m ⟨0, hSGpos, Nat.sub_zero _, rfl, rfl,
          fun i hi => absurd hi (Nat.not_lt_zero i)⟩)
    rintro B L rem ⟨iv, ⟨⟩⟩ mL hB hL ⟨i, hilt, rfl, rfl, rfl, hInv⟩
    qbe_dsimp
    have hIBnds : 4 * i + 4 ≤ witBs.length ∧ 20 + 8 * i + 8 ≤ subBs.length ∧
        nPi + 1 + i < 2 ^ 64 ∧ i + 1 < 2 ^ 64 ∧ nSubG < 2 ^ 64 ∧ nPi < cecMaxNodes ∧
        nSubG - (i + 1) < nSubG - i := by
      clear hInv hB hL hQ; unfold cecMaxNodes at hONodes ⊢; omega
    have h4i : (BitVec.ofNat 64 i <<< (2 : Nat)) = BitVec.ofNat 64 (4 * i) := by
      simpa [Nat.mul_comm] using bv64_shl_nat (n := i) (s := 2) (by clear hInv hB hL hQ; omega)
    rw [h4i]
    refine wp_load_val (loadVal_u32_At (off := 4 * i) hIBnds.1 hWFit hmWit) ?_; qbe_dsimp
    rw [extuw_toBitVec]
    let oi := (rdU32At witBs (4 * i)).toNat
    have hoiLt64 : oi < 2 ^ 64 := Nat.lt_trans (rdU32At witBs (4 * i)).toNat_lt (by decide)
    rw [bv64_ult_ofNat hoiLt64 (by clear hInv hB hL hQ; omega : nOrigG < 2 ^ 64)]
    refine ⟨fun hoiOk => ?_, fun _ => hQ 0#64 (Or.inl rfl) (fun h => by cases h)⟩
    have hoiLt : oi < nOrigG := of_decide_eq_true hoiOk
    have h8i : (BitVec.ofNat 64 i <<< (3 : Nat)) = BitVec.ofNat 64 (8 * i) := by
      simpa [Nat.mul_comm] using bv64_shl_nat (n := i) (s := 3) (by clear hInv hB hL hQ; omega)
    rw [h8i, bv64_lit_add sub 20 (8 * i) (by clear hInv hB hL hQ; omega)]
    refine wp_load_val (loadVal_u32_At (off := 20 + 8 * i) (Nat.le_trans (by omega) hIBnds.2.1)
      hSFit hmSub) ?_; qbe_dsimp
    rw [bv64_add_lit sub (20 + 8 * i) 4 (by clear hInv hB hL hQ; omega)]
    refine wp_load_val (loadVal_u32_At (off := 20 + 8 * i + 4) hIBnds.2.1 hSFit hmSub) ?_; qbe_dsimp
    let sl := rdU32At subBs (20 + 8 * i)
    let sr := rdU32At subBs (20 + 8 * i + 4)
    have hShSl : sl.toBitVec >>> (1 : Nat) = (sl >>> 1).toBitVec :=
      bv32_ushr1_eq sl
    have hShSr : sr.toBitVec >>> (1 : Nat) = (sr >>> 1).toBitVec :=
      bv32_ushr1_eq sr
    rw [bv64_ofNat_add hIBnds.2.2.1, hShSl, extuw_toBitVec, hShSr, extuw_toBitVec,
        bv64_ult_ofNat (Nat.lt_trans (sl >>> 1).toNat_lt (by decide)) hIBnds.2.2.1]
    refine ⟨fun hlOk => ?_, fun _ => hQ 0#64 (Or.inl rfl) (fun h => by cases h)⟩
    have hlLt : (sl >>> 1).toNat < nPi + 1 + i := of_decide_eq_true hlOk
    rw [bv64_ult_ofNat (Nat.lt_trans (sr >>> 1).toNat_lt (by decide)) hIBnds.2.2.1]
    refine ⟨fun hrOk => ?_, fun _ => hQ 0#64 (Or.inl rfl) (fun h => by cases h)⟩
    have hrLt : (sr >>> 1).toNat < nPi + 1 + i := of_decide_eq_true hrOk
    have hnPiBv : (BitVec.ofNat 64 nPi).toNat = nPi :=
      bv64_ofNat_toNat_lt (Nat.lt_trans hIBnds.2.2.2.2.2.1 (by decide))
    refine stepCall (fun (lsl, ()) m1 => m = m1 ∧ lsl = (liftLitRaw nPi witBs sl).toBitVec)
      (hLift (BitVec.ofNat 64 nPi, wit, sl.toBitVec, ()) m _ X
        ⟨witBs, _, by rw [hnPiBv]; exact hIBnds.2.2.2.2.2.1, hWFit,
          fun _ => by
            change 4 * ((sl >>> 1).toNat - ((BitVec.ofNat 64 nPi).toNat + 1)) + 4 ≤ witBs.length
            rw [hnPiBv]; clear hInv hB hL hQ; omega,
          hmWit, ⟨rfl, by rw [hnPiBv]⟩⟩) fun ⟨lsl, ⟨⟩⟩ m1 ⟨hm1, hlsl⟩ => ?_
    rcases hm1 with rfl; rcases hlsl with rfl
    refine stepCall (fun (lsr, ()) m2 => m = m2 ∧ lsr = (liftLitRaw nPi witBs sr).toBitVec)
      (hLift (BitVec.ofNat 64 nPi, wit, sr.toBitVec, ()) m _ X
        ⟨witBs, _, by rw [hnPiBv]; exact hIBnds.2.2.2.2.2.1, hWFit,
          fun _ => by
            change 4 * ((sr >>> 1).toNat - ((BitVec.ofNat 64 nPi).toNat + 1)) + 4 ≤ witBs.length
            rw [hnPiBv]; clear hInv hB hL hQ; omega,
          hmWit, ⟨rfl, by rw [hnPiBv]⟩⟩) fun ⟨lsr, ⟨⟩⟩ m2 ⟨hm2, hlsr⟩ => ?_
    rcases hm2 with rfl; rcases hlsr with rfl
    qbe_dsimp
    have hOBnds : 20 + 8 * oi + 8 ≤ origBs.length ∧ 20 + 8 * oi + 4 < 2 ^ 64 := by
      clear hInv hB hL hQ; omega
    have h8oi : (BitVec.ofNat 64 oi <<< (3 : Nat)) =
        BitVec.ofNat 64 (8 * oi) := by
      simpa [Nat.mul_comm] using bv64_shl_nat (n := oi) (s := 3) (by omega)
    rw [h8oi, bv64_lit_add orig 20 (8 * oi) (by omega)]
    refine wp_load_val (loadVal_u32_At (off := 20 + 8 * oi) (by omega) hOFit hmOrig) ?_; qbe_dsimp
    rw [bv64_add_lit orig (20 + 8 * oi) 4 hOBnds.2]
    refine wp_load_val (loadVal_u32_At (off := 20 + 8 * oi + 4) hOBnds.1 hOFit hmOrig) ?_; qbe_dsimp
    refine ⟨fun heqL => ?_, fun _ => hQ 0#64 (Or.inl rfl) (fun h => by cases h)⟩
    refine ⟨fun heqR => ?_, fun _ => hQ 0#64 (Or.inl rfl) (fun h => by cases h)⟩
    have hInvNext : invProp (i + 1) :=
      extend_lt_succ hInv ⟨hoiLt, hlLt, hrLt,
        UInt32.toBitVec_inj.mp (of_decide_eq_true heqL),
        UInt32.toBitVec_inj.mp (of_decide_eq_true heqR)⟩
    rw [bv64_ofNat_add_lit i 1 hIBnds.2.2.2.1, bv64_ult_ofNat hIBnds.2.2.2.1 hIBnds.2.2.2.2.1]
    refine ⟨fun hlt => hL (nSubG - (i + 1)) _ _ hIBnds.2.2.2.2.2.2
        ⟨i + 1, of_decide_eq_true hlt, rfl, rfl, rfl, hInvNext⟩,
      fun hge => ?_⟩
    have heq : i + 1 = nSubG :=
      Nat.le_antisymm hilt (of_decide_eq_false hge |> Nat.le_of_not_lt)
    exact hB () _ ⟨rfl, heq ▸ hInvNext⟩

/-! ## 4. `shard_check_outs` Specification & WP Proof -/

private def shardCheckOutsSpec : Spec [i64, i64, i64] [i64] :=
  fun (orig, sub, wit, ()) m Q _ =>
    ∃ (origBs subBs witBs : List UInt8) (nPi nOrigG nOrigO nSubG nSubO : Nat) (R : Mem 64 → Prop),
      (rdU32At origBs 8).toNat = nPi ∧
      (rdU32At origBs 12).toNat = nOrigG ∧
      (rdU32At origBs 16).toNat = nOrigO ∧
      (rdU32At subBs 12).toNat = nSubG ∧
      (rdU32At subBs 16).toNat = nSubO ∧
      nPi + 1 + nOrigG < cecMaxNodes ∧
      nPi + 1 + nSubG < cecMaxNodes ∧
      1 ≤ nSubO ∧ nSubO ≤ cecMaxOut ∧ nOrigO ≤ cecMaxOut ∧
      origBs.length = 20 + 8 * nOrigG + 8 * nOrigO ∧
      subBs.length = 20 + 8 * nSubG + 8 * nSubO ∧
      witBs.length = 4 * nSubG + 4 * nSubO ∧
      origBs.length ≤ 2 ^ 64 ∧ subBs.length ≤ 2 ^ 64 ∧ witBs.length ≤ 2 ^ 64 ∧
      (Eq (origBs.At orig) ⋆ Eq (subBs.At sub) ⋆ Eq (witBs.At wit) ⋆ R) m ∧
      (∀ r : BitVec 64, (r = 0#64 ∨ r = 1#64) →
        (r = 1#64 → ∀ k < nSubO,
          let ok := (rdU32At witBs (4 * nSubG + 4 * k)).toNat
          let ql := rdU32At subBs (20 + 8 * nSubG + 8 * k)
          let qr := rdU32At subBs (20 + 8 * nSubG + 8 * k + 4)
          ok < nOrigO ∧
          (ql >>> 1).toNat < nPi + 1 + nSubG ∧ (qr >>> 1).toNat < nPi + 1 + nSubG ∧
          liftLitRaw nPi witBs ql = rdU32At origBs (20 + 8 * nOrigG + 8 * ok) ∧
          liftLitRaw nPi witBs qr = rdU32At origBs (20 + 8 * nOrigG + 8 * ok + 4)) →
        Q (r, ()) m)

private theorem shardCheckOuts_wp (Γ : Env)
    (hLift : ∀ xs m Q X, shardLiftLitSpec xs m Q X →
      Γ "shard_lift_lit" [i64, i64, i32] [i32] xs m Q X) :
    ∀ xs m Q X, shardCheckOutsSpec xs m Q X → Func.wp Γ shardCheckOutsBody xs m Q X := by
  rintro ⟨orig, sub, wit, ⟨⟩⟩ m Q X
    ⟨origBs, subBs, witBs, nPi, nOrigG, nOrigO, nSubG, nSubO, R,
      hPi, hOG, hOO, hSG, hSO, hONodes, hSNodes, hSONe, hSOLe, hOOLe,
      hOLen, hSLen, hWLen, hOFit, hSFit, hWFit, hm, hQ⟩
  have hONodes64 : nPi + 1 + nOrigG < 2 ^ 64 := by unfold cecMaxNodes at hONodes; omega
  have hSNodes64 : nPi + 1 + nSubG < 2 ^ 64 := by unfold cecMaxNodes at hSNodes; omega
  have hmOrig := sep_rot3_1 hm
  have hmSub := sep_rot3_2 hm
  have hmWit := sep_rot3_3 hm
  dsimp only [Func.wp, shardCheckOutsBody]; qbe_dsimp
  refine wp_load_val (loadVal_u32_At (off := 8) (by omega) hOFit hmOrig) ?_
  refine wp_load_val (loadVal_u32_At (off := 12) (by omega) hOFit hmOrig) ?_
  refine wp_load_val (loadVal_u32_At (off := 16) (by omega) hOFit hmOrig) ?_
  refine wp_load_val (loadVal_u32_At (off := 12) (by omega) hSFit hmSub) ?_
  refine wp_load_val (loadVal_u32_At (off := 16) (by omega) hSFit hmSub) ?_; qbe_dsimp
  simp only [extuw_toBitVec, hPi, hOG, hOO, hSG, hSO]
  have hogB : (BitVec.ofNat 64 nOrigG <<< (3 : Nat)) =
      BitVec.ofNat 64 (8 * nOrigG) := by
    simpa [Nat.mul_comm] using bv64_shl_nat (n := nOrigG) (s := 3) (by omega)
  have hsgB : (BitVec.ofNat 64 nSubG <<< (3 : Nat)) =
      BitVec.ofNat 64 (8 * nSubG) := by
    simpa [Nat.mul_comm] using bv64_shl_nat (n := nSubG) (s := 3) (by omega)
  have hwgB : (BitVec.ofNat 64 nSubG <<< (2 : Nat)) =
      BitVec.ofNat 64 (4 * nSubG) := by
    simpa [Nat.mul_comm] using bv64_shl_nat (n := nSubG) (s := 2) (by omega)
  simp only [hogB, bv64_lit_add_ofNat 20 (8 * nOrigG) (by omega),
      hsgB, bv64_lit_add_ofNat 20 (8 * nSubG) (by omega),
      hwgB, bv64_ofNat_add_lit nPi 1 (by omega), bv64_ofNat_add hSNodes64]
  let invProp (mK : Nat) : Prop :=
    ∀ k < mK,
      let ok := (rdU32At witBs (4 * nSubG + 4 * k)).toNat
      let ql := rdU32At subBs (20 + 8 * nSubG + 8 * k)
      let qr := rdU32At subBs (20 + 8 * nSubG + 8 * k + 4)
      ok < nOrigO ∧
      (ql >>> 1).toNat < nPi + 1 + nSubG ∧ (qr >>> 1).toNat < nPi + 1 + nSubG ∧
      liftLitRaw nPi witBs ql = rdU32At origBs (20 + 8 * nOrigG + 8 * ok) ∧
      liftLitRaw nPi witBs qr = rdU32At origBs (20 + 8 * nOrigG + 8 * ok + 4)
  refine wp_loop_break_group
    (fun () mEnd => mEnd = m ∧ invProp nSubO)
    (fun rem (kv, ()) mL => ∃ k : Nat, k < nSubO ∧ rem = nSubO - k ∧
      kv = BitVec.ofNat 64 k ∧ m = mL ∧ invProp k)
    (fun _ () mEnd ⟨hmEnd, hAll⟩ => by
      subst hmEnd; qbe_dsimp; exact hQ 1#64 (Or.inr rfl) (fun _ => hAll))
    ?_
    (fun _ L _ hL => by
      qbe_dsimp
      exact hL nSubO (0, ()) m ⟨0, hSONe, Nat.sub_zero _, rfl, rfl,
        fun k hk => absurd hk (Nat.not_lt_zero k)⟩)
  rintro B L rem ⟨kv, ⟨⟩⟩ mL hB hL ⟨k, hklt, rfl, rfl, rfl, hInv⟩
  qbe_dsimp
  have hKBnds : 4 * nSubG + 4 * k + 4 ≤ witBs.length ∧
      20 + 8 * nSubG + 8 * k + 8 ≤ subBs.length ∧
      20 + 8 * nSubG + 8 * k + 4 < 2 ^ 64 ∧ 4 * nSubG + 4 * k < 2 ^ 64 ∧
      k + 1 < 2 ^ 64 ∧ nSubO < 2 ^ 64 ∧ nOrigO < 2 ^ 64 ∧ nPi < cecMaxNodes ∧
      nSubO - (k + 1) < nSubO - k := by
    clear hInv hB hL hQ; unfold cecMaxOut at hSOLe hOOLe; unfold cecMaxNodes at hONodes ⊢; omega
  have h4k : (BitVec.ofNat 64 k <<< (2 : Nat)) = BitVec.ofNat 64 (4 * k) := by
    simpa [Nat.mul_comm] using bv64_shl_nat (n := k) (s := 2) (by omega)
  rw [h4k, bv64_add_ofNat wit hKBnds.2.2.2.1]
  refine wp_load_val (loadVal_u32_At (off := 4 * nSubG + 4 * k) hKBnds.1 hWFit hmWit) ?_; qbe_dsimp
  rw [extuw_toBitVec]
  let ok := (rdU32At witBs (4 * nSubG + 4 * k)).toNat
  have hokLt64 : ok < 2 ^ 64 :=
    Nat.lt_trans (rdU32At witBs (4 * nSubG + 4 * k)).toNat_lt (by decide)
  rw [bv64_ult_ofNat hokLt64 hKBnds.2.2.2.2.2.2.1]
  refine ⟨fun hokOk => ?_, fun _ => hQ 0#64 (Or.inl rfl) (fun h => by cases h)⟩
  have hokLt : ok < nOrigO := of_decide_eq_true hokOk
  have h8k : (BitVec.ofNat 64 k <<< (3 : Nat)) = BitVec.ofNat 64 (8 * k) := by
    simpa [Nat.mul_comm] using bv64_shl_nat (n := k) (s := 3) (by omega)
  rw [h8k, bv64_add_ofNat sub (by omega)]
  refine wp_load_val (loadVal_u32_At (off := 20 + 8 * nSubG + 8 * k) (by omega) hSFit hmSub) ?_
  qbe_dsimp; rw [bv64_add_lit sub (20 + 8 * nSubG + 8 * k) 4 hKBnds.2.2.1]
  refine wp_load_val (loadVal_u32_At (off := 20 + 8 * nSubG + 8 * k + 4) hKBnds.2.1 hSFit hmSub) ?_
  qbe_dsimp
  let ql := rdU32At subBs (20 + 8 * nSubG + 8 * k)
  let qr := rdU32At subBs (20 + 8 * nSubG + 8 * k + 4)
  have hShQl : ql.toBitVec >>> (1 : Nat) = (ql >>> 1).toBitVec :=
    bv32_ushr1_eq ql
  have hShQr : qr.toBitVec >>> (1 : Nat) = (qr >>> 1).toBitVec :=
    bv32_ushr1_eq qr
  rw [hShQl, extuw_toBitVec, hShQr, extuw_toBitVec,
      bv64_ult_ofNat (Nat.lt_trans (ql >>> 1).toNat_lt (by decide)) hSNodes64]
  refine ⟨fun hlOk => ?_, fun _ => hQ 0#64 (Or.inl rfl) (fun h => by cases h)⟩
  have hlLt : (ql >>> 1).toNat < nPi + 1 + nSubG := of_decide_eq_true hlOk
  rw [bv64_ult_ofNat (Nat.lt_trans (qr >>> 1).toNat_lt (by decide)) hSNodes64]
  refine ⟨fun hrOk => ?_, fun _ => hQ 0#64 (Or.inl rfl) (fun h => by cases h)⟩
  have hrLt : (qr >>> 1).toNat < nPi + 1 + nSubG := of_decide_eq_true hrOk
  have hnPiBv : (BitVec.ofNat 64 nPi).toNat = nPi :=
    bv64_ofNat_toNat_lt (Nat.lt_trans hKBnds.2.2.2.2.2.2.2.1 (by decide))
  refine stepCall (fun (lql, ()) m1 => m = m1 ∧ lql = (liftLitRaw nPi witBs ql).toBitVec)
    (hLift (BitVec.ofNat 64 nPi, wit, ql.toBitVec, ()) m _ X
      ⟨witBs, _, by rw [hnPiBv]; exact hKBnds.2.2.2.2.2.2.2.1, hWFit,
        fun _ => by
          change 4 * ((ql >>> 1).toNat - ((BitVec.ofNat 64 nPi).toNat + 1)) + 4 ≤ witBs.length
          rw [hnPiBv]; clear hInv hB hL hQ; omega,
        hmWit, ⟨rfl, by rw [hnPiBv]⟩⟩) fun ⟨lql, ⟨⟩⟩ m1 ⟨hm1, hlql⟩ => ?_
  rcases hm1 with rfl; rcases hlql with rfl
  refine stepCall (fun (lqr, ()) m2 => m = m2 ∧ lqr = (liftLitRaw nPi witBs qr).toBitVec)
    (hLift (BitVec.ofNat 64 nPi, wit, qr.toBitVec, ()) m _ X
      ⟨witBs, _, by rw [hnPiBv]; exact hKBnds.2.2.2.2.2.2.2.1, hWFit,
        fun _ => by
          change 4 * ((qr >>> 1).toNat - ((BitVec.ofNat 64 nPi).toNat + 1)) + 4 ≤ witBs.length
          rw [hnPiBv]; clear hInv hB hL hQ; omega,
        hmWit, ⟨rfl, by rw [hnPiBv]⟩⟩) fun ⟨lqr, ⟨⟩⟩ m2 ⟨hm2, hlqr⟩ => ?_
  rcases hm2 with rfl; rcases hlqr with rfl
  qbe_dsimp
  have hOBnds : 20 + 8 * nOrigG + 8 * ok + 8 ≤ origBs.length ∧
      20 + 8 * nOrigG + 8 * ok + 4 < 2 ^ 64 := by
    clear hInv hB hL hQ; unfold cecMaxOut at hOOLe; omega
  have h8ok : (BitVec.ofNat 64 ok <<< (3 : Nat)) =
      BitVec.ofNat 64 (8 * ok) := by
    simpa [Nat.mul_comm] using bv64_shl_nat (n := ok) (s := 3) (by omega)
  rw [h8ok, bv64_add_ofNat orig (by omega)]
  refine wp_load_val (loadVal_u32_At (off := 20 + 8 * nOrigG + 8 * ok) (by omega) hOFit hmOrig) ?_
  qbe_dsimp; rw [bv64_add_lit orig (20 + 8 * nOrigG + 8 * ok) 4 hOBnds.2]
  refine wp_load_val (loadVal_u32_At (off := 20 + 8 * nOrigG + 8 * ok + 4) hOBnds.1 hOFit hmOrig) ?_
  qbe_dsimp
  refine ⟨fun heqL => ?_, fun _ => hQ 0#64 (Or.inl rfl) (fun h => by cases h)⟩
  refine ⟨fun heqR => ?_, fun _ => hQ 0#64 (Or.inl rfl) (fun h => by cases h)⟩
  have hInvNext : invProp (k + 1) :=
    extend_lt_succ hInv ⟨hokLt, hlLt, hrLt,
      UInt32.toBitVec_inj.mp (of_decide_eq_true heqL),
      UInt32.toBitVec_inj.mp (of_decide_eq_true heqR)⟩
  rw [bv64_ofNat_add_lit k 1 hKBnds.2.2.2.2.1,
      bv64_ult_ofNat hKBnds.2.2.2.2.1 hKBnds.2.2.2.2.2.1]
  refine ⟨fun hlt => hL (nSubO - (k + 1)) _ _ hKBnds.2.2.2.2.2.2.2.2
      ⟨k + 1, of_decide_eq_true hlt, rfl, rfl, rfl, hInvNext⟩,
    fun hge => ?_⟩
  have heq : k + 1 = nSubO :=
    Nat.le_antisymm hklt (of_decide_eq_false hge |> Nat.le_of_not_lt)
  exact hB () _ ⟨rfl, heq ▸ hInvNext⟩

/-! ## 5. `check_trim_witness` Specification & WP Proof -/

@[expose] public def checkTrimWitnessSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (orig, origLen, sub, subLen, wit, witLen, ()) m Q _ =>
    ∃ (origBs subBs witBs : List UInt8) (R : Mem 64 → Prop),
      origLen.toNat = origBs.length ∧ subLen.toNat = subBs.length ∧ witLen.toNat = witBs.length ∧
      origBs.length ≤ 2 ^ 64 ∧ subBs.length ≤ 2 ^ 64 ∧ witBs.length ≤ 2 ^ 64 ∧
      (Eq (origBs.At orig) ⋆ Eq (subBs.At sub) ⋆ Eq (witBs.At wit) ⋆ R) m ∧
      ∀ r : BitVec 64, (r = 0#64 ∨ r = 1#64) →
        (r = 1#64 → TrimWitnessOk origBs subBs witBs) → Q (r, ()) m

private theorem checkTrimWitness_wp (Γ : Env)
    (hGates : ∀ xs m Q X, shardCheckGatesSpec xs m Q X →
      Γ "shard_check_gates" [i64, i64, i64] [i64] xs m Q X)
    (hOuts : ∀ xs m Q X, shardCheckOutsSpec xs m Q X →
      Γ "shard_check_outs" [i64, i64, i64] [i64] xs m Q X) :
    ∀ xs m Q X, checkTrimWitnessSpec xs m Q X → Func.wp Γ checkTrimWitnessBody xs m Q X := by
  rintro ⟨orig, origLen, sub, subLen, wit, witLen, ⟨⟩⟩ m Q X
    ⟨origBs, subBs, witBs, R, hOL, hSL, hWL, hOFit, hSFit, hWFit, hm, hQ⟩
  have hmOrig := sep_rot3_1 hm
  have hmSub := sep_rot3_2 hm
  let rej := hQ 0#64 (Or.inl rfl) (fun h => by cases h)
  dsimp only [Func.wp, checkTrimWitnessBody]; qbe_dsimp
  refine ⟨fun _ => rej, fun hOge => ?_⟩
  have hO20 : 20 ≤ origBs.length := by
    rw [BitVec.ult, hOL] at hOge; exact Nat.le_of_not_lt (of_decide_eq_false hOge)
  refine ⟨fun _ => rej, fun hSge => ?_⟩
  have hS20 : 20 ≤ subBs.length := by
    rw [BitVec.ult, hSL] at hSge; exact Nat.le_of_not_lt (of_decide_eq_false hSge)
  refine wp_load_val (loadVal_u32_At_zero (by omega) hOFit hmOrig) ?_; qbe_dsimp
  refine ⟨fun _ => ?_, fun _ => rej⟩
  refine wp_load_val (loadVal_u32_At (off := 4) (by omega) hOFit hmOrig) ?_; qbe_dsimp
  refine ⟨fun _ => ?_, fun _ => rej⟩
  refine wp_load_val (loadVal_u32_At_zero (by omega) hSFit hmSub) ?_; qbe_dsimp
  refine ⟨fun hSMag => ?_, fun _ => rej⟩
  have hSMag' : rdU32At subBs 0 = cec2Magic := UInt32.toBitVec_inj.mp (of_decide_eq_true hSMag)
  refine wp_load_val (loadVal_u32_At (off := 4) (by omega) hSFit hmSub) ?_; qbe_dsimp
  refine ⟨fun hSVer => ?_, fun _ => rej⟩
  have hSVer' : rdU32At subBs 4 = cec2Version := UInt32.toBitVec_inj.mp (of_decide_eq_true hSVer)
  refine wp_load_val (loadVal_u32_At (off := 8) (by omega) hOFit hmOrig) ?_
  refine wp_load_val (loadVal_u32_At (off := 8) (by omega) hSFit hmSub) ?_; qbe_dsimp
  refine ⟨fun hPiEq => ?_, fun _ => rej⟩
  have hPiEq' : (rdU32At origBs 8).toNat = (rdU32At subBs 8).toNat :=
    congrArg UInt32.toNat (UInt32.toBitVec_inj.mp (of_decide_eq_true hPiEq))
  refine wp_load_val (loadVal_u32_At (off := 12) (by omega) hOFit hmOrig) ?_
  refine wp_load_val (loadVal_u32_At (off := 16) (by omega) hOFit hmOrig) ?_
  refine wp_load_val (loadVal_u32_At (off := 12) (by omega) hSFit hmSub) ?_
  refine wp_load_val (loadVal_u32_At (off := 16) (by omega) hSFit hmSub) ?_; qbe_dsimp
  simp only [extuw_toBitVec]
  let nPi := (rdU32At origBs 8).toNat
  let nOrigG := (rdU32At origBs 12).toNat
  let nOrigO := (rdU32At origBs 16).toNat
  let nSubG := (rdU32At subBs 12).toNat
  let nSubO := (rdU32At subBs 16).toNat
  have h32 : nPi < 2 ^ 32 ∧ nOrigG < 2 ^ 32 ∧ nOrigO < 2 ^ 32 ∧
      nSubG < 2 ^ 32 ∧ nSubO < 2 ^ 32 :=
    ⟨(rdU32At origBs 8).toNat_lt, (rdU32At origBs 12).toNat_lt, (rdU32At origBs 16).toNat_lt,
     (rdU32At subBs 12).toNat_lt, (rdU32At subBs 16).toNat_lt⟩
  rw [bv64_ofNat_add_lit nPi 1 (by omega), bv64_ofNat_add (by omega),
      bv64_ult_lit (by omega) (by decide : 0x04000000 < 2 ^ 64)]
  refine ⟨fun hON => ?_, fun _ => rej⟩
  have hONodes : nPi + 1 + nOrigG < cecMaxNodes := of_decide_eq_true hON
  rw [bv64_ofNat_add (by omega), bv64_ult_lit (by omega) (by decide : 0x04000000 < 2 ^ 64)]
  refine ⟨fun hSN => ?_, fun _ => rej⟩
  have hSNodes : nPi + 1 + nSubG < cecMaxNodes := of_decide_eq_true hSN
  rw [bv64_lit_ule (by decide) (by omega : nOrigO < 2 ^ 64)]
  refine ⟨fun _ => ?_, fun _ => rej⟩
  rw [bv64_ule_lit (by omega : nOrigO < 2 ^ 64) (by decide : 1048576 < 2 ^ 64)]
  refine ⟨fun hOOLe_ => ?_, fun _ => rej⟩
  have hOOLe : nOrigO ≤ cecMaxOut := of_decide_eq_true hOOLe_
  rw [bv64_lit_ule (by decide) (by omega : nSubO < 2 ^ 64)]
  refine ⟨fun hSONe_ => ?_, fun _ => rej⟩
  have hSONe : 1 ≤ nSubO := of_decide_eq_true hSONe_
  rw [bv64_ule_lit (by omega : nSubO < 2 ^ 64) (by decide : 1048576 < 2 ^ 64)]
  refine ⟨fun hSOLe_ => ?_, fun _ => rej⟩
  have hSOLe : nSubO ≤ cecMaxOut := of_decide_eq_true hSOLe_
  have hoBody : (BitVec.ofNat 64 (nOrigG + nOrigO) <<< (3 : Nat)) =
      BitVec.ofNat 64 (8 * (nOrigG + nOrigO)) := by
    simpa [Nat.mul_comm] using bv64_shl_nat (n := nOrigG + nOrigO) (s := 3) (by omega)
  rw [bv64_ofNat_add (by omega : nOrigG + nOrigO < 2 ^ 64), hoBody,
      bv64_lit_add_ofNat 20 (8 * (nOrigG + nOrigO)) (by omega)]
  refine ⟨fun hOLEq => ?_, fun _ => rej⟩
  have hOLen : origBs.length = 20 + 8 * nOrigG + 8 * nOrigO := by
    have := congrArg BitVec.toNat (of_decide_eq_true hOLEq)
    rw [hOL, bv64_ofNat_toNat_lt (by omega)] at this; omega
  have hsBody : (BitVec.ofNat 64 (nSubG + nSubO) <<< (3 : Nat)) =
      BitVec.ofNat 64 (8 * (nSubG + nSubO)) := by
    simpa [Nat.mul_comm] using bv64_shl_nat (n := nSubG + nSubO) (s := 3) (by omega)
  rw [bv64_ofNat_add (by omega : nSubG + nSubO < 2 ^ 64), hsBody,
      bv64_lit_add_ofNat 20 (8 * (nSubG + nSubO)) (by omega)]
  refine ⟨fun hSLEq => ?_, fun _ => rej⟩
  have hSLen : subBs.length = 20 + 8 * nSubG + 8 * nSubO := by
    have := congrArg BitVec.toNat (of_decide_eq_true hSLEq)
    rw [hSL, bv64_ofNat_toNat_lt (by omega)] at this; omega
  have hexpWL : (BitVec.ofNat 64 (nSubG + nSubO) <<< (2 : Nat)) =
      BitVec.ofNat 64 (4 * nSubG + 4 * nSubO) := by
    simpa [Nat.mul_comm, Nat.mul_add] using bv64_shl_nat (n := nSubG + nSubO) (s := 2) (by omega)
  rw [hexpWL]
  refine ⟨fun hWLEq => ?_, fun _ => rej⟩
  have hWLen : witBs.length = 4 * nSubG + 4 * nSubO := by
    have := congrArg BitVec.toNat (of_decide_eq_true hWLEq)
    rwa [hWL, bv64_ofNat_toNat_lt (by omega)] at this
  refine stepCall (fun (rG, ()) m1 => m = m1 ∧ (rG = 0#64 ∨ rG = 1#64) ∧
      (rG = 1#64 → ∀ i < nSubG,
        let oi := (rdU32At witBs (4 * i)).toNat
        let sl := rdU32At subBs (20 + 8 * i)
        let sr := rdU32At subBs (20 + 8 * i + 4)
        oi < nOrigG ∧
        (sl >>> 1).toNat < nPi + 1 + i ∧ (sr >>> 1).toNat < nPi + 1 + i ∧
        liftLitRaw nPi witBs sl = rdU32At origBs (20 + 8 * oi) ∧
        liftLitRaw nPi witBs sr = rdU32At origBs (20 + 8 * oi + 4)))
    (hGates _ m _ X ⟨origBs, subBs, witBs, nPi, nOrigG, nOrigO, nSubG, nSubO, R,
      rfl, rfl, rfl, rfl, rfl, hONodes, hSNodes, hOLen, hSLen, hWLen,
      hOFit, hSFit, hWFit, hm, fun r hr hG => ⟨rfl, hr, hG⟩⟩)
    fun ⟨rG, ⟨⟩⟩ m1 ⟨hm1, hrG, hGProp⟩ => ?_
  rcases hm1 with rfl; qbe_dsimp
  refine ⟨fun _ => rej, fun hrGne => ?_⟩
  have hrG1 : rG = 1#64 := hrG.resolve_left (of_decide_eq_false hrGne)
  refine stepCall (fun (rO, ()) m2 => m = m2 ∧ (rO = 0#64 ∨ rO = 1#64) ∧
      (rO = 1#64 → ∀ k < nSubO,
        let ok := (rdU32At witBs (4 * nSubG + 4 * k)).toNat
        let ql := rdU32At subBs (20 + 8 * nSubG + 8 * k)
        let qr := rdU32At subBs (20 + 8 * nSubG + 8 * k + 4)
        ok < nOrigO ∧
        (ql >>> 1).toNat < nPi + 1 + nSubG ∧ (qr >>> 1).toNat < nPi + 1 + nSubG ∧
        liftLitRaw nPi witBs ql = rdU32At origBs (20 + 8 * nOrigG + 8 * ok) ∧
        liftLitRaw nPi witBs qr = rdU32At origBs (20 + 8 * nOrigG + 8 * ok + 4)))
    (hOuts _ m _ X ⟨origBs, subBs, witBs, nPi, nOrigG, nOrigO, nSubG, nSubO, R,
      rfl, rfl, rfl, rfl, rfl, hONodes, hSNodes, hSONe, hSOLe, hOOLe,
      hOLen, hSLen, hWLen, hOFit, hSFit, hWFit, hm, fun r hr hO => ⟨rfl, hr, hO⟩⟩)
    fun ⟨rO, ⟨⟩⟩ m2 ⟨hm2, hrO, hOProp⟩ => ?_
  rcases hm2 with rfl; qbe_dsimp
  exact hQ rO hrO fun hrO1 =>
    trimWitnessRaw_sound hS20 hSMag' hSVer' rfl hPiEq'.symm rfl rfl rfl rfl
      hONodes hSNodes hSONe hSOLe hSLen hWLen (hGProp hrG1) (hOProp hrO1)

/-! ## 6. `check_mask_cover` Specification & WP Proof -/

private theorem rep0_set_step (bs : List UInt8) (i : Nat) (hi : i < bs.length) :
    (List.replicate i (0 : UInt8) ++ bs.drop i).set i 0 =
      List.replicate (i + 1) (0 : UInt8) ++ bs.drop (i + 1) := by
  rw [List.set_append_right _ _ (by simp), List.length_replicate, Nat.sub_self,
      List.drop_eq_getElem_cons hi, List.set_cons_zero, List.replicate_succ', List.append_assoc]
  rfl

@[expose] public def checkMaskCoverSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (buf, bufLen, cov, covLen, ()) m Q _ =>
    ∃ (bufBs : List UInt8) (R : Mem 64 → Prop),
      bufLen.toNat = bufBs.length ∧ bufBs.length ≤ 2 ^ 64 ∧ covLen.toNat ≤ 2 ^ 64 ∧
      (Eq (bufBs.At buf) ⋆ region cov covLen.toNat ⋆ R) m ∧
      ∀ (r : BitVec 64) (m' : Mem 64),
        (r = 0#64 ∨ r = 1#64) →
        (r = 1#64 → MaskCoverOk bufBs) →
        (Eq (bufBs.At buf) ⋆ region cov covLen.toNat ⋆ R) m' →
        Q (r, ()) m'

private theorem checkMaskCover_wp (Γ : Env) :
    ∀ xs m Q X, checkMaskCoverSpec xs m Q X → Func.wp Γ checkMaskCoverBody xs m Q X := by
  rintro ⟨buf, bufLen, cov, covLen, ⟨⟩⟩ m Q X ⟨bufBs, R, hBL, hBFit, hCFit, hm, hQ⟩
  have hmBuf0 : (Eq (bufBs.At buf) ⋆ (region cov covLen.toNat ⋆ R)) m := by rwa [sep_assoc] at hm
  have rej : Q (0#64, ()) m := hQ 0#64 m (Or.inl rfl) (fun h => by cases h) hm
  dsimp only [Func.wp, checkMaskCoverBody]; qbe_dsimp
  refine ⟨fun _ => rej, fun hGe8 => ?_⟩
  have h8 : 8 ≤ bufBs.length := by
    rw [BitVec.ult, hBL] at hGe8; exact Nat.le_of_not_lt (of_decide_eq_false hGe8)
  refine wp_load_val (loadVal_u32_At_zero (by omega) hBFit hmBuf0) ?_
  refine wp_load_val (loadVal_u32_At (off := 4) (by omega) hBFit hmBuf0) ?_; qbe_dsimp
  simp only [extuw_toBitVec]
  let nOut := (rdU32At bufBs 0).toNat
  let nEnt := (rdU32At bufBs 4).toNat
  have hnOutLt32 : nOut < 2 ^ 32 := (rdU32At bufBs 0).toNat_lt
  have hnEntLt32 : nEnt < 2 ^ 32 := (rdU32At bufBs 4).toNat_lt
  rw [bv64_ule_lit (by omega) (by decide : 1048576 < 2 ^ 64)]
  refine ⟨fun hMax => ?_, fun _ => rej⟩
  have hMaxOut : nOut ≤ cecMaxOut := of_decide_eq_true hMax
  refine ⟨fun hCov => ?_, fun _ => rej⟩
  have hCovLe : nOut ≤ covLen.toNat := by
    rw [BitVec.ule, bv64_word_toNat hnOutLt32] at hCov; exact of_decide_eq_true hCov
  have heB : (BitVec.ofNat 64 nEnt <<< (2 : Nat)) =
      BitVec.ofNat 64 (4 * nEnt) := by
    simpa [Nat.mul_comm] using bv64_shl_nat (n := nEnt) (s := 2) (by omega)
  rw [heB, bv64_lit_add_ofNat 8 (4 * nEnt) (by omega)]
  refine ⟨fun hLenEq => ?_, fun _ => rej⟩
  have hBLen : bufBs.length = 8 + 4 * nEnt := by
    have := congrArg BitVec.toNat (of_decide_eq_true hLenEq)
    rwa [hBL, bv64_ofNat_toNat_lt (by omega)] at this
  by_cases hZeroOut : nOut = 0
  · exact ⟨fun _ => hQ 1#64 m (Or.inr rfl)
        (fun _ => ⟨h8, hMaxOut, hBLen, fun j hj => by change j < nOut at hj; omega⟩) hm,
      fun hne => absurd (by change BitVec.ofNat 64 nOut = 0; rw [hZeroOut]; rfl)
        (of_decide_eq_false hne)⟩
  · have hnOutPos : 0 < nOut := Nat.pos_of_ne_zero hZeroOut
    refine ⟨fun heq => absurd
      (bv64_word_eq_lit hnOutLt32 (by decide) (of_decide_eq_true heq)) hZeroOut, fun _ => ?_⟩
    let Rtail := region (cov + BitVec.ofNat 64 nOut) (covLen.toNat - nOut) ⋆ Eq (bufBs.At buf) ⋆ R
    have hspCov : region cov covLen.toNat =
        (region cov nOut ⋆ region (cov + BitVec.ofNat 64 nOut) (covLen.toNat - nOut)) := by
      conv => lhs; rw [show covLen.toNat = nOut + (covLen.toNat - nOut) by omega]
      exact region_split (by omega)
    have hmSplit : (region cov nOut ⋆ Rtail) m := by
      have hmC := sep_rot2 hm
      rw [hspCov] at hmC
      dsimp only [Rtail]; fperm hmC
    have hrejoin : ∀ (cbs : List UInt8) (m1 : Mem 64), cbs.length = nOut →
        (Eq (cbs.At cov) ⋆ Rtail) m1 →
        (Eq (bufBs.At buf) ⋆ region cov covLen.toNat ⋆ R) m1 := by
      intro cbs m1 hclen hm1
      have hreg : (region cov nOut ⋆ Rtail) m1 :=
        sep_mono (fun _ hf => ⟨cbs, hclen, hf.symm⟩) hm1
      dsimp only [Rtail] at hreg
      have h1 : ((region cov nOut ⋆ region (cov + BitVec.ofNat 64 nOut) (covLen.toNat - nOut)) ⋆
          Eq (bufBs.At buf) ⋆ R) m1 := by fperm hreg
      rw [← hspCov] at h1; have h2 := sep_rot2 h1; rwa [← sep_assoc] at h2
    obtain ⟨bs0, hbs0Len, hm0⟩ := region_sep_elim hmSplit
    refine wp_loop_break_group
      (fun () m1 => (Eq ((List.replicate nOut (0 : UInt8)).At cov) ⋆ Rtail) m1)
      (fun rem (jv, ()) mL => ∃ j : Nat, j < nOut ∧ rem = nOut - j ∧
        jv = BitVec.ofNat 64 j ∧
        (Eq ((List.replicate j (0 : UInt8) ++ bs0.drop j).At cov) ⋆ Rtail) mL)
      (fun _ () m1 hm1 => ?_)
      ?_
      (fun _ L _ hL => by
        qbe_dsimp
        exact hL nOut (0, ()) m ⟨0, hnOutPos, Nat.sub_zero _, rfl, by simpa using hm0⟩)
    · qbe_dsimp
      by_cases hZeroEnt : nEnt = 0
      · exact ⟨fun _ => hQ 0#64 m1 (Or.inl rfl) (fun h => by cases h)
            (hrejoin _ m1 List.length_replicate hm1),
          fun hne => absurd (by change BitVec.ofNat 64 nEnt = 0; rw [hZeroEnt]; rfl)
            (of_decide_eq_false hne)⟩
      · have hnEntPos : 0 < nEnt := Nat.pos_of_ne_zero hZeroEnt
        refine ⟨fun heq => absurd
          (bv64_word_eq_lit hnEntLt32 (by decide) (of_decide_eq_true heq)) hZeroEnt, fun _ => ?_⟩
        let markInv (tCur : Nat) (cbs : List UInt8) : Prop :=
          cbs.length = nOut ∧
          ∀ j (hj : j < cbs.length), cbs[j]'hj ≠ 0 →
            ∃ t < tCur, (rdU32At bufBs (8 + 4 * t)).toNat = j
        refine wp_loop_break_group
          (fun () m2 => ∃ cbs : List UInt8, markInv nEnt cbs ∧ (Eq (cbs.At cov) ⋆ Rtail) m2)
          (fun rem (tv, ()) mL => ∃ (t : Nat) (cbs : List UInt8),
            t < nEnt ∧ rem = nEnt - t ∧ tv = BitVec.ofNat 64 t ∧
            markInv t cbs ∧ (Eq (cbs.At cov) ⋆ Rtail) mL)
          (fun _ () m2 ⟨cbs, hMark, hm2⟩ => ?_)
          ?_
          (fun _ L _ hL => by
            qbe_dsimp
            exact hL nEnt (0, ()) m1 ⟨0, List.replicate nOut 0, hnEntPos, Nat.sub_zero _, rfl,
              ⟨List.length_replicate, fun j hj hne => by
                rw [List.getElem_replicate] at hne; exact absurd rfl hne⟩, hm1⟩)
        · dsimp only [Blocks.get_here]
          refine wp_loop_break_group
            (fun () m3 => m2 = m3 ∧ ∀ j (hj : j < cbs.length), cbs[j]'hj ≠ 0)
            (fun rem (jv, ()) mL => ∃ (j : Nat) (hj : j < nOut), rem = nOut - j ∧
              jv = BitVec.ofNat 64 j ∧ m2 = mL ∧
              ∀ i (hi : i < j), cbs[i]'(by rw [hMark.1]; omega) ≠ 0)
            (fun _ () m3 ⟨hm3, hAllNz⟩ => by
              rcases hm3 with rfl; qbe_dsimp
              refine hQ 1#64 m2 (Or.inr rfl) (fun _ => ?_) (hrejoin cbs m2 hMark.1 hm2)
              refine ⟨h8, hMaxOut, hBLen, fun j hj => ?_⟩
              have hjc : j < cbs.length := hMark.1.symm ▸ hj
              obtain ⟨t, ht, htj⟩ := hMark.2 j hjc (hAllNz j hjc)
              have htLen : t < (parseU32List (bufBs.drop 8)).length := by
                rw [parseU32List_length, List.length_drop, hBLen]; omega
              rw [← htj, ← show (parseU32List (bufBs.drop 8))[t]'htLen =
                  (rdU32At bufBs (8 + 4 * t)).toNat by
                rw [parseU32List_getElem, rdU32At_drop (by omega)]]
              exact List.getElem_mem htLen)
            ?_
            (fun _ L _ hL => by
              qbe_dsimp
              exact hL nOut (0, ()) m2 ⟨0, hnOutPos, Nat.sub_zero _, rfl, rfl,
                fun i hi => absurd hi (Nat.not_lt_zero i)⟩)
          rintro B L rem ⟨jv, ⟨⟩⟩ mL hB hL ⟨j, hjlt, rfl, rfl, rfl, hPrev⟩
          qbe_dsimp
          have hJB : j + 1 < 2 ^ 64 ∧ nOut < 2 ^ 64 ∧ nOut - (j + 1) < nOut - j := by
            clear hPrev hMark hB hL hQ; omega
          refine wp_load_val (loadu8_At (i := j) (hMark.1.symm ▸ hjlt)
            (by rw [hMark.1]; exact Nat.le_of_lt hJB.2.1) hm2) ?_; qbe_dsimp
          let b := cbs[j]'(hMark.1.symm ▸ hjlt)
          refine ⟨fun _ => hQ 0#64 m2 (Or.inl rfl) (fun h => by cases h)
              (hrejoin cbs m2 hMark.1 hm2),
            fun hnz => ?_⟩
          have hbnz : b ≠ 0 := fun h => of_decide_eq_false hnz (by dsimp [b] at h; rw [h]; rfl)
          have hPrevNext : ∀ i (hi : i < j + 1), cbs[i]'(by rw [hMark.1]; omega) ≠ 0 :=
            fun i hi => match Nat.lt_succ_iff_lt_or_eq.mp hi with
              | Or.inl h => hPrev i h
              | Or.inr h => by subst h; exact hbnz
          rw [bv64_ofNat_add_lit j 1 hJB.1, bv64_ult_ofNat hJB.1 hJB.2.1]
          refine ⟨fun hlt => hL (nOut - (j + 1)) _ _ hJB.2.2
              ⟨j + 1, of_decide_eq_true hlt, rfl, rfl, rfl, hPrevNext⟩,
            fun hge => ?_⟩
          have heq : j + 1 = nOut :=
            Nat.le_antisymm hjlt (of_decide_eq_false hge |> Nat.le_of_not_lt)
          exact hB () _ ⟨rfl, fun i hi => hPrevNext i (by rw [hMark.1] at hi; omega)⟩
        · rintro B L rem ⟨tv, ⟨⟩⟩ mL hB hL ⟨t, cbs, htlt, rfl, rfl, hMark, hmL⟩
          qbe_dsimp
          have hTB : 8 + 4 * t + 4 ≤ bufBs.length ∧ 8 + 4 * t < 2 ^ 64 ∧
              t + 1 < 2 ^ 64 ∧ nEnt < 2 ^ 64 ∧ nOut < 2 ^ 64 ∧ nEnt - (t + 1) < nEnt - t := by
            clear hMark hB hL hQ; omega
          have h4t : (BitVec.ofNat 64 t <<< (2 : Nat)) =
              BitVec.ofNat 64 (4 * t) := by
            simpa [Nat.mul_comm] using bv64_shl_nat (n := t) (s := 2) (by omega)
          have hmBuf : (Eq (bufBs.At buf) ⋆
              (Eq (cbs.At cov) ⋆ region (cov + BitVec.ofNat 64 nOut) (covLen.toNat - nOut) ⋆ R))
              mL := by dsimp only [Rtail] at hmL; fperm hmL
          rw [h4t, bv64_lit_add buf 8 (4 * t) hTB.2.1]
          refine wp_load_val (loadVal_u32_At (off := 8 + 4 * t) hTB.1 hBFit hmBuf) ?_; qbe_dsimp
          rw [extuw_toBitVec]
          let idx := (rdU32At bufBs (8 + 4 * t)).toNat
          have hidxLt64 : idx < 2 ^ 64 :=
            Nat.lt_trans (rdU32At bufBs (8 + 4 * t)).toNat_lt (by decide)
          rw [bv64_ult_ofNat hidxLt64 hTB.2.2.2.2.1]
          refine ⟨fun hIn => ?_, fun _ => ?_⟩
          · have hidxLt : idx < nOut := of_decide_eq_true hIn
            obtain ⟨hok, hmNext⟩ := store_u8_At (i := idx) (1 : BitVec 8)
              (hMark.1.symm ▸ hidxLt) (by rw [hMark.1]; exact Nat.le_of_lt hTB.2.2.2.2.1) hmL
            have hMarkNext : markInv (t + 1) (cbs.set idx (UInt8.ofBitVec (1 : BitVec 8))) := by
              refine ⟨by simp [hMark.1], fun j hj hne => ?_⟩
              by_cases hjIdx : j = idx
              · subst hjIdx; exact ⟨t, Nat.lt_succ_self t, rfl⟩
              · rw [List.getElem_set_ne (Ne.symm hjIdx)] at hne
                obtain ⟨t', ht', hteq⟩ := hMark.2 j (by simpa using hj) hne
                exact ⟨t', Nat.lt_succ_of_lt ht', hteq⟩
            refine wp_store_val hok ?_; qbe_dsimp
            rw [bv64_ofNat_add_lit t 1 hTB.2.2.1, bv64_ult_ofNat hTB.2.2.1 hTB.2.2.2.1]
            refine ⟨fun hlt => hL (nEnt - (t + 1)) _ _ hTB.2.2.2.2.2
                ⟨t + 1, _, of_decide_eq_true hlt, rfl, rfl, hMarkNext, hmNext⟩,
              fun hge => ?_⟩
            have heq : t + 1 = nEnt :=
              Nat.le_antisymm htlt (of_decide_eq_false hge |> Nat.le_of_not_lt)
            exact hB () _ ⟨_, heq ▸ hMarkNext, hmNext⟩
          · have hMarkNext : markInv (t + 1) cbs :=
              ⟨hMark.1, fun j hj hne =>
                let ⟨t', ht', hteq⟩ := hMark.2 j hj hne; ⟨t', Nat.lt_succ_of_lt ht', hteq⟩⟩
            rw [bv64_ofNat_add_lit t 1 hTB.2.2.1, bv64_ult_ofNat hTB.2.2.1 hTB.2.2.2.1]
            refine ⟨fun hlt => hL (nEnt - (t + 1)) _ _ hTB.2.2.2.2.2
                ⟨t + 1, cbs, of_decide_eq_true hlt, rfl, rfl, hMarkNext, hmL⟩,
              fun hge => ?_⟩
            have heq : t + 1 = nEnt :=
              Nat.le_antisymm htlt (of_decide_eq_false hge |> Nat.le_of_not_lt)
            exact hB () _ ⟨cbs, heq ▸ hMarkNext, hmL⟩
    · rintro B L rem ⟨jv, ⟨⟩⟩ mL hB hL ⟨j, hjlt, rfl, rfl, hmL⟩
      qbe_dsimp
      have hJB : j + 1 < 2 ^ 64 ∧ nOut < 2 ^ 64 ∧ nOut - (j + 1) < nOut - j ∧ j < bs0.length := by
        clear hB hL hQ; omega
      have hcurLen : (List.replicate j (0 : UInt8) ++ bs0.drop j).length = nOut := by
        simp [hbs0Len]; omega
      obtain ⟨hok, hmNext⟩ := store_u8_At (i := j) (0 : BitVec 8) (hcurLen.symm ▸ hjlt)
        (by rw [hcurLen]; exact Nat.le_of_lt hJB.2.1) hmL
      rw [show UInt8.ofBitVec (0 : BitVec 8) = (0 : UInt8) from rfl,
          rep0_set_step bs0 j hJB.2.2.2] at hmNext
      refine wp_store_val hok ?_; qbe_dsimp
      rw [bv64_ofNat_add_lit j 1 hJB.1, bv64_ult_ofNat hJB.1 hJB.2.1]
      refine ⟨fun hlt => hL (nOut - (j + 1)) _ _ hJB.2.2.1
          ⟨j + 1, of_decide_eq_true hlt, rfl, rfl, hmNext⟩,
        fun hge => ?_⟩
      have heq : j + 1 = nOut :=
        Nat.le_antisymm hjlt (of_decide_eq_false hge |> Nat.le_of_not_lt)
      rw [heq, List.drop_of_length_le (Nat.le_of_eq hbs0Len), List.append_nil] at hmNext
      exact hB () _ hmNext

/-! ## 7. Verified `Env`, `ModuleOk`, and Arch-Free `QbeUnit` (`<= std3`) -/

public def shardCoverEnv : Env :=
  fun f as bs => match f, as, bs with
    | "shard_lift_lit", [.bits 64, .bits 64, .bits 32], [.bits 32] => shardLiftLitSpec
    | "shard_check_gates", [.bits 64, .bits 64, .bits 64], [.bits 64] => shardCheckGatesSpec
    | "shard_check_outs", [.bits 64, .bits 64, .bits 64], [.bits 64] => shardCheckOutsSpec
    | "check_trim_witness",
        [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
        checkTrimWitnessSpec
    | "check_mask_cover", [.bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
        checkMaskCoverSpec
    | _, _, _ => fun _ _ _ _ => False

public theorem shardCoverEnv_trim :
    shardCoverEnv "check_trim_witness" [i64, i64, i64, i64, i64, i64] [i64] =
      checkTrimWitnessSpec := by
  unfold shardCoverEnv; rfl

public theorem shardCoverEnv_cover :
    shardCoverEnv "check_mask_cover" [i64, i64, i64, i64] [i64] =
      checkMaskCoverSpec := by
  unfold shardCoverEnv; rfl

public theorem shardCoverMod_acyclic : shardCoverMod.checkAcyclic = true := by
  t_kernel_rfl

private theorem shardLiftLit_wf : Fn.Wf shardLiftLitFn := by t_wf_reify
private theorem shardCheckGates_wf : Fn.Wf shardCheckGatesFn := by t_wf_reify
private theorem shardCheckOuts_wf : Fn.Wf shardCheckOutsFn := by t_wf_reify
private theorem checkTrimWitness_wf : Fn.Wf checkTrimWitnessFn := by t_wf_reify
private theorem checkMaskCover_wf : Fn.Wf checkMaskCoverFn := by t_wf_reify

private theorem shardCoverMod_fn_wf : ∀ fn ∈ shardCoverMod.fns, fn.Wf := by
  intro fn hfn
  simp only [shardCoverMod, shardCoverFns, List.mem_cons, List.not_mem_nil, or_false] at hfn
  rcases hfn with rfl | rfl | rfl | rfl | rfl
  · exact shardLiftLit_wf
  · exact shardCheckGates_wf
  · exact shardCheckOuts_wf
  · exact checkTrimWitness_wf
  · exact checkMaskCover_wf

public theorem shardCoverMod_ok : ModuleOk shardCoverEnv shardCoverMod :=
  Module.moduleOk_of_checkAcyclic shardCoverMod_acyclic shardCoverMod_fn_wf
    (fun _ h xs m Q X hc => by
      simp only [shardCoverMod, shardCoverFns, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl
      · exact shardLiftLit_wp shardCoverEnv xs m Q X hc
      · exact shardCheckGates_wp shardCoverEnv (fun _ _ _ _ h => h) xs m Q X hc
      · exact shardCheckOuts_wp shardCoverEnv (fun _ _ _ _ h => h) xs m Q X hc
      · exact checkTrimWitness_wp shardCoverEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
          xs m Q X hc
      · exact checkMaskCover_wp shardCoverEnv xs m Q X hc)

/-- Arch-free verified `QbeUnit` for native `ShardCover` witness & coverage checking. -/
@[expose] public def shardCoverUnit : QbeUnit :=
  ⟨shardCoverMod, shardCoverEnv, shardCoverMod_ok⟩

end LeanQbe.T.Examples.Cec.ShardCoverNative
