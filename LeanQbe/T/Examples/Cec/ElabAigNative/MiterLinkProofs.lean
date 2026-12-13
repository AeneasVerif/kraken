/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.ElabAigNative.Proofs
import LeanQbe.T.Examples.Cec.NativeWpProofKit
meta import LeanQbe.T.Examples.Cec.NativeWpProofKit
import LeanQbe.T.Logic.Rules
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.FlatLemmas

/-!
# Soundness Proofs for `elab_to_miter_check` & Full `17`-Function `elabAigMod_ok`
(`Cec.ElabAigNative.MiterLinkProofs`)

Proves WP soundness for the `8` `EMAP` v1 / `CEC2` miter-linkage functions and assembles the closed
`17`-function module soundness certificate **`elabAigMod_ok : ModuleOk elabAigEnv elabAigMod`**
(`<= std3`, `0` `sorry`, `0` warnings).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.ElabAigNative

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.NativeWpProofKit

/-! ## 1. Remap Bound & Shared `EMAP` Header-Offset Helpers -/

private theorem remapElabLitWords_lt_pow64 (mapBs : List UInt8)
    (nPi nFlop oGate nAnd l : Nat) :
    remapElabLitWords mapBs nPi nFlop oGate nAnd l < 2 ^ 64 := by
  unfold remapElabLitWords
  by_cases h2 : l < 2
  · rw [ite_eq_left h2]; omega
  · rw [ite_eq_right h2]
    let base :=
      if l >>> 1 ≤ nPi then rdWord mapBs (offEmapPi + (l >>> 1 - 1))
      else if l >>> 1 ≤ nPi + nFlop then rdWord mapBs (offEmapFlop nPi + (l >>> 1 - nPi - 1))
      else if l >>> 1 - (nPi + nFlop + 1) < nAnd then
        rdWord mapBs (oGate + (l >>> 1 - (nPi + nFlop + 1)))
      else emapDead
    change (if base == emapDead then emapDead else base ^^^ (l &&& 1)) < 2 ^ 64
    by_cases hD : (base == emapDead) = true
    · rw [ite_eq_left hD]; unfold emapDead; decide
    · rw [ite_eq_right hD]
      have hBase32 : base < 2 ^ 32 := by
        dsimp only [base]
        split
        · exact rdWord_lt_pow32 _ _
        · split
          · exact rdWord_lt_pow32 _ _
          · split
            · exact rdWord_lt_pow32 _ _
            · unfold emapDead; decide
      exact Nat.lt_trans (Nat.xor_lt_two_pow hBase32 (by rw [Nat.and_one_is_mod]; omega))
        (by decide)

private theorem emapHeaderOffsets_eq (mapBs : List UInt8) :
    let nPi     := BitVec.ofNat 64 (rdWord mapBs 2)
    let nFlop   := BitVec.ofNat 64 (rdWord mapBs 3)
    let nConnPo := BitVec.ofNat 64 (rdWord mapBs 4)
    let nAnd    := BitVec.ofNat 64 (rdWord mapBs 5)
    (nPi + 6).toNat = offEmapFlop (rdWord mapBs 2) ∧
    (nPi + 6 + nFlop).toNat = offEmapPo (rdWord mapBs 2) (rdWord mapBs 3) ∧
    (nPi + 6 + nFlop + nConnPo).toNat =
      offEmapGate (rdWord mapBs 2) (rdWord mapBs 3) (rdWord mapBs 4) ∧
    (nPi + 6 + nFlop + nConnPo + nAnd).toNat =
      emapTotalWords (rdWord mapBs 2) (rdWord mapBs 3) (rdWord mapBs 4) (rdWord mapBs 5) ∧
    ((nPi + 6 + nFlop + nConnPo + nAnd) <<< (2 : Nat)).toNat =
      4 * emapTotalWords (rdWord mapBs 2) (rdWord mapBs 3) (rdWord mapBs 4) (rdWord mapBs 5) := by
  have b2 := rdWord_lt_pow32 mapBs 2; have b3 := rdWord_lt_pow32 mapBs 3
  have b4 := rdWord_lt_pow32 mapBs 4; have b5 := rdWord_lt_pow32 mapBs 5
  have t2 := bv64_ofNat_rdWord_toNat mapBs 2; have t3 := bv64_ofNat_rdWord_toNat mapBs 3
  have t4 := bv64_ofNat_rdWord_toNat mapBs 4; have t5 := bv64_ofNat_rdWord_toNat mapBs 5
  dsimp only
  have h1 : (BitVec.ofNat 64 (rdWord mapBs 2) + 6).toNat = offEmapFlop (rdWord mapBs 2) := by
    rw [bv64_add6 _ (by omega), t2]; unfold offEmapFlop; omega
  have h2 : (BitVec.ofNat 64 (rdWord mapBs 2) + 6 + BitVec.ofNat 64 (rdWord mapBs 3)).toNat =
      offEmapPo (rdWord mapBs 2) (rdWord mapBs 3) := by
    rw [bv64_add_toNat _ _ (by unfold offEmapFlop at h1; omega), h1, t3]
    unfold offEmapPo offEmapFlop; omega
  have h3 : (BitVec.ofNat 64 (rdWord mapBs 2) + 6 + BitVec.ofNat 64 (rdWord mapBs 3) +
      BitVec.ofNat 64 (rdWord mapBs 4)).toNat =
      offEmapGate (rdWord mapBs 2) (rdWord mapBs 3) (rdWord mapBs 4) := by
    rw [bv64_add_toNat _ _ (by unfold offEmapPo at h2; omega), h2, t4]
    unfold offEmapGate offEmapPo; omega
  have h4 : (BitVec.ofNat 64 (rdWord mapBs 2) + 6 + BitVec.ofNat 64 (rdWord mapBs 3) +
      BitVec.ofNat 64 (rdWord mapBs 4) + BitVec.ofNat 64 (rdWord mapBs 5)).toNat =
      emapTotalWords (rdWord mapBs 2) (rdWord mapBs 3) (rdWord mapBs 4) (rdWord mapBs 5) := by
    rw [bv64_add_toNat _ _ (by unfold offEmapGate at h3; omega), h3, t5]
    unfold emapTotalWords offEmapGate; omega
  have h5 : ((BitVec.ofNat 64 (rdWord mapBs 2) + 6 + BitVec.ofNat 64 (rdWord mapBs 3) +
      BitVec.ofNat 64 (rdWord mapBs 4) + BitVec.ofNat 64 (rdWord mapBs 5)) <<< (2 : Nat)).toNat =
      4 * emapTotalWords (rdWord mapBs 2) (rdWord mapBs 3) (rdWord mapBs 4) (rdWord mapBs 5) := by
    rw [bv64_shl2 _ (by unfold emapTotalWords at h4; omega), h4]
  exact ⟨h1, h2, h3, h4, h5⟩

/-! ## 2. Well-Formedness & Acyclicity (`<= std3`) -/

private theorem cec2CheckAndFold_wf : Fn.Wf cec2CheckAndFoldFn := by t_wf_reify
private theorem cec2CheckAnd_wf : Fn.Wf cec2CheckAndFn := by t_wf_reify
private theorem emapRemapLit_wf : Fn.Wf emapRemapLitFn := by t_wf_reify
private theorem emapCheckPis_wf : Fn.Wf emapCheckPisFn := by t_wf_reify
private theorem emapCheckGates_wf : Fn.Wf emapCheckGatesFn := by t_wf_reify
private theorem emapCheckPos_wf : Fn.Wf emapCheckPosFn := by t_wf_reify
private theorem emapCheckNexts_wf : Fn.Wf emapCheckNextsFn := by t_wf_reify
private theorem elabToMiterCheck_wf : Fn.Wf elabToMiterCheckFn := by t_wf_reify
private theorem elabAigMod_acyclic : elabAigMod.checkAcyclic = true := by t_kernel_rfl

/-! ## 3. Per-Function WP Proofs (`<= std3`) -/

private theorem cec2CheckAndFold_wp (outLit la lb : BitVec 64) (m : Mem 64)
    (Q : Post [i64]) (X : XPost) (hQ : cec2CheckAndFoldSpec (outLit, la, lb, ()) m Q X) :
    Func.wp elabAigEnv cec2CheckAndFoldFn.body (outLit, la, lb, ()) m Q X := by
  dsimp only [Func.wp, cec2CheckAndFoldFn]; qbe_dsimp
  refine ⟨fun hla0 => hQ _ fun hrc => ?_, fun hla0 => ?_⟩
  · have h0 : la.toNat = 0 := congrArg BitVec.toNat (of_decide_eq_true hla0)
    have ho : outLit.toNat = 0 := congrArg BitVec.toNat (of_decide_eq_true (sel_ne0 hrc))
    simp [h0, ho]
  refine ⟨fun hlb0 => hQ _ fun hrc => ?_, fun hlb0 => ?_⟩
  · have h0 : lb.toNat = 0 := congrArg BitVec.toNat (of_decide_eq_true hlb0)
    have ho : outLit.toNat = 0 := congrArg BitVec.toNat (of_decide_eq_true (sel_ne0 hrc))
    simp [h0, ho]
  refine ⟨fun hcomp => hQ _ fun hrc => ?_, fun hcomp => ?_⟩
  · have hc : la.toNat = lb.toNat ^^^ 1 := by
      have := congrArg BitVec.toNat (of_decide_eq_true hcomp); rwa [BitVec.toNat_xor] at this
    have ho : outLit.toNat = 0 := congrArg BitVec.toNat (of_decide_eq_true (sel_ne0 hrc))
    simp [hc, ho]
  have hNotZero : (la.toNat == 0 || lb.toNat == 0 || la.toNat == (lb.toNat ^^^ 1)) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    exact ⟨⟨fun h => of_decide_eq_false hla0 (BitVec.eq_of_toNat_eq h),
            fun h => of_decide_eq_false hlb0 (BitVec.eq_of_toNat_eq h)⟩,
           fun h => of_decide_eq_false hcomp
             (BitVec.eq_of_toNat_eq (by simpa [BitVec.toNat_xor] using h))⟩
  refine ⟨fun hla1 => hQ _ fun hrc => ?_, fun hla1 => ?_⟩
  · have h1 : la.toNat = 1 := congrArg BitVec.toNat (of_decide_eq_true hla1)
    have ho : outLit.toNat = lb.toNat := congrArg BitVec.toNat (of_decide_eq_true (sel_ne0 hrc))
    rw [hNotZero]; simp [h1, ho]
  have hNotLa1 : (la.toNat == 1) = false :=
    beq_eq_false_iff_ne.mpr fun h => of_decide_eq_false hla1 (BitVec.eq_of_toNat_eq h)
  refine ⟨fun hlb1 => hQ _ fun hrc => ?_, fun _ => ?_⟩
  · have h1 : lb.toNat = 1 := congrArg BitVec.toNat (of_decide_eq_true hlb1)
    have ho : outLit.toNat = la.toNat := congrArg BitVec.toNat (of_decide_eq_true (sel_ne0 hrc))
    rw [hNotZero, hNotLa1]; simp [h1, ho]
  refine ⟨fun hsame => hQ _ fun hrc => ?_, fun _ => hQ 0#64 (fun h => absurd rfl h)⟩
  · have hs : la.toNat = lb.toNat := congrArg BitVec.toNat (of_decide_eq_true hsame)
    have ho : outLit.toNat = la.toNat := congrArg BitVec.toNat (of_decide_eq_true (sel_ne0 hrc))
    rw [hNotZero, hNotLa1]; simp [hs, ho]

private theorem cec2CheckAnd_wp (origBuf origBase origNGates outLit la lb : BitVec 64)
    (m : Mem 64) (Q : Post [i64]) (X : XPost)
    (h : cec2CheckAndSpec (origBuf, origBase, origNGates, outLit, la, lb, ()) m Q X) :
    Func.wp elabAigEnv cec2CheckAndFn.body
      (origBuf, origBase, origNGates, outLit, la, lb, ()) m Q X := by
  obtain ⟨origBs, R, hnw, hGLen, hm, hQ⟩ := h
  have hRd := rd32Bound_elab hnw hm
  have hFoldRet :
      wp elabAigEnv Q X
        (.call (as := [i64, i64, i64]) (bs := [i64]) "cec2_check_and_fold"
          (.var outLit, .var la, .var lb, ()) (fun r => .ret (.var r.1, ()))) m := by
    apply wp_call_elab; dsimp only [vals, Arg.val]; rw [elabAigEnv_fold]
    intro rc hrc; qbe_dsimp
    refine hQ rc fun hnz => ?_
    unfold checkCec2AndEqWords; dsimp only
    split
    · exact hrc hnz
    · by_cases hD :
        (if (outLit.toNat - origBase.toNat) >>> 1 ≥ origNGates.toNat then false
         else
           rdWord origBs (offCec2Gates + 2 * ((outLit.toNat - origBase.toNat) >>> 1)) == la.toNat &&
             rdWord origBs (offCec2Gates + 2 * ((outLit.toNat - origBase.toNat) >>> 1) + 1) ==
               lb.toNat ||
           rdWord origBs (offCec2Gates + 2 * ((outLit.toNat - origBase.toNat) >>> 1)) == lb.toNat &&
             rdWord origBs (offCec2Gates + 2 * ((outLit.toNat - origBase.toNat) >>> 1) + 1) ==
               la.toNat) = true
      · rw [ite_eq_left hD]
      · rw [ite_eq_right hD]; exact hrc hnz
  dsimp only [Func.wp, cec2CheckAndFn]; qbe_dsimp
  refine ⟨fun _ => hFoldRet, fun hGeBase => ?_⟩
  have hGeB : origBase.toNat ≤ outLit.toNat := ult_false_iff.mp hGeBase
  refine ⟨fun _ => hFoldRet, fun hEven => ?_⟩
  have hEvenNat : (outLit.toNat &&& 1) = 0 := by
    have := congrArg BitVec.toNat (eq_of_ne_false hEven)
    simpa [BitVec.toNat_and] using this
  have hGIdx : ((outLit - origBase) >>> (1 : Nat)).toNat =
      (outLit.toNat - origBase.toNat) >>> 1 := by
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_sub_of_le hGeB]
  refine ⟨fun hInB => ?_, fun _ => hFoldRet⟩
  have hGIdxLt : (outLit.toNat - origBase.toNat) >>> 1 < origNGates.toNat := by
    have := ult_true_iff.mp hInB; rwa [hGIdx] at this
  have hBnd : 4 * (offCec2Gates + 2 * ((outLit.toNat - origBase.toNat) >>> 1) + 2) ≤ origBs.length ∧
      origBs.length ≤ 2 ^ 64 := by unfold offCec2Gates at hGLen ⊢; omega
  have hI0 : ((((outLit - origBase) >>> (1 : Nat)) <<< (1 : Nat)) + 5).toNat =
      offCec2Gates + 2 * ((outLit.toNat - origBase.toNat) >>> 1) := by
    have hSh : (((outLit - origBase) >>> (1 : Nat)) <<< (1 : Nat)).toNat =
        2 * ((outLit.toNat - origBase.toNat) >>> 1) := by
      rw [bv64_shl1 _ (by rw [hGIdx]; omega), hGIdx]
    rw [bv64_add5 _ (by rw [hSh]; omega), hSh]; unfold offCec2Gates; omega
  refine hRd.pair hBnd.2 hI0 hBnd.1 ?_; qbe_dsimp
  have hDirOk :
      ((rdWord origBs (offCec2Gates + 2 * ((outLit.toNat - origBase.toNat) >>> 1)) == la.toNat &&
        rdWord origBs (offCec2Gates + 2 * ((outLit.toNat - origBase.toNat) >>> 1) + 1)
          == lb.toNat) ||
       (rdWord origBs (offCec2Gates + 2 * ((outLit.toNat - origBase.toNat) >>> 1)) == lb.toNat &&
        rdWord origBs (offCec2Gates + 2 * ((outLit.toNat - origBase.toNat) >>> 1) + 1)
          == la.toNat)) = true →
      checkCec2AndEqWords origBs origBase.toNat origNGates.toNat
        outLit.toNat la.toNat lb.toNat = true := by
    intro hM
    unfold checkCec2AndEqWords; dsimp only
    have hNL : (decide (outLit.toNat < origBase.toNat) || (outLit.toNat &&& 1) != 0) = false := by
      simp [Nat.not_lt.mpr hGeB, hEvenNat]
    rw [hNL]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.not_le.mpr hGIdxLt, hM]
  refine ⟨fun hm00 => ⟨fun hm01 => hQ 1#64 (fun _ => ?_), fun _ =>
      ⟨fun hm10a => ⟨fun hm11a => hQ 1#64 (fun _ => ?_), fun _ => hFoldRet⟩, fun _ => hFoldRet⟩⟩,
    fun _ => ⟨fun hm10 => ⟨fun hm11 => hQ 1#64 (fun _ => ?_), fun _ => hFoldRet⟩,
      fun _ => hFoldRet⟩⟩
  · have h0 := congrArg BitVec.toNat (of_decide_eq_true hm00)
    have h1 := congrArg BitVec.toNat (of_decide_eq_true hm01)
    rw [bv64_ofNat_rdWord_toNat] at h0 h1; exact hDirOk (by simp [h0, h1])
  · have h0 := congrArg BitVec.toNat (of_decide_eq_true hm10a)
    have h1 := congrArg BitVec.toNat (of_decide_eq_true hm11a)
    rw [bv64_ofNat_rdWord_toNat] at h0 h1; exact hDirOk (by simp [h0, h1])
  · have h0 := congrArg BitVec.toNat (of_decide_eq_true hm10)
    have h1 := congrArg BitVec.toNat (of_decide_eq_true hm11)
    rw [bv64_ofNat_rdWord_toNat] at h0 h1; exact hDirOk (by simp [h0, h1])

private theorem emapRemapLit_wp (mapBuf nPi nFlop oGate nAnd lit : BitVec 64) (m : Mem 64)
    (Q : Post [i64]) (X : XPost)
    (h : emapRemapLitSpec (mapBuf, nPi, nFlop, oGate, nAnd, lit, ()) m Q X) :
    Func.wp elabAigEnv emapRemapLitFn.body (mapBuf, nPi, nFlop, oGate, nAnd, lit, ()) m Q X := by
  obtain ⟨mapBs, R, hnw, hFlLen, hGLen, hm, hQ⟩ := h
  have hRd := rd32Bound_elab hnw hm
  dsimp only [Func.wp, emapRemapLitFn]; qbe_dsimp
  refine ⟨fun hLt2 => ?_, fun hGe2 => ?_⟩
  · have h2 : lit.toNat < 2 := ult_true_iff.mp hLt2
    have hEq : lit = BitVec.ofNat 64
        (remapElabLitWords mapBs nPi.toNat nFlop.toNat oGate.toNat nAnd.toNat lit.toNat) := by
      apply BitVec.eq_of_toNat_eq; simp [remapElabLitWords, h2]
    rwa [hEq]
  · have hNotLt2 : ¬ (lit.toNat < 2) := Nat.not_lt.mpr (ult_false_iff.mp hGe2)
    have hV : (lit >>> (1 : Nat)).toNat = lit.toNat >>> 1 := BitVec.toNat_ushiftRight lit 1
    have hPol : (lit &&& 1).toNat = lit.toNat &&& 1 := by rw [BitVec.toNat_and]; rfl
    have hVPos : 1 ≤ lit.toNat >>> 1 := by rw [Nat.shiftRight_eq_div_pow]; omega
    refine ⟨fun hInPi => ?_, fun hNotPi => ?_⟩
    · have hVLePi : lit.toNat >>> 1 ≤ nPi.toNat := by
        have := ule_true_iff.mp hInPi; rwa [hV] at this
      have hIdxP : ((lit >>> (1 : Nat)) - 1 + 6).toNat = offEmapPi + (lit.toNat >>> 1 - 1) := by
        have hs : ((lit >>> (1 : Nat)) - 1).toNat = lit.toNat >>> 1 - 1 := by
          rw [bv64_sub_c1 _ (by rw [hV]; exact hVPos), hV]
        rw [bv64_add6 _ (by rw [hs]; unfold offEmapFlop at hFlLen; omega), hs]
        unfold offEmapPi; omega
      refine hRd.step (idx := .var _) hIdxP
        (by unfold offEmapPi; unfold offEmapFlop at hFlLen; omega) ?_; qbe_dsimp
      refine ⟨fun hDead => ?_, fun hAlive => ?_⟩
      · have hD := bv64_word_eq_lit (rdWord_lt_pow32 _ _) (by decide) (of_decide_eq_true hDead)
        have hEq : (4294967295 : BitVec 64) = BitVec.ofNat 64
            (remapElabLitWords mapBs nPi.toNat nFlop.toNat oGate.toNat nAnd.toNat lit.toNat) := by
          apply BitVec.eq_of_toNat_eq; simp [remapElabLitWords, hNotLt2, hVLePi, hD, emapDead]
        rwa [hEq]
      · have hND : rdWord mapBs (offEmapPi + (lit.toNat >>> 1 - 1)) ≠ emapDead :=
          bv64_word_ne_lit (rdWord_lt_pow32 _ _) (by decide) (of_decide_eq_false hAlive)
        have hEq : (BitVec.ofNat 64 (rdWord mapBs (offEmapPi + (lit.toNat >>> 1 - 1))) ^^^
              (lit &&& 1)) = BitVec.ofNat 64
            (remapElabLitWords mapBs nPi.toNat nFlop.toNat oGate.toNat nAnd.toNat lit.toNat) := by
          apply BitVec.eq_of_toNat_eq
          rw [bv64_xor_toNat, bv64_ofNat_rdWord_toNat, hPol,
              bv64_ofNat_toNat_lt (remapElabLitWords_lt_pow64 _ _ _ _ _ _)]
          simp [remapElabLitWords, hNotLt2, hVLePi, hND]
        rwa [hEq]
    · have hVGtPi : ¬ (lit.toNat >>> 1 ≤ nPi.toNat) := by
        have := ule_false_iff.mp hNotPi; rw [hV] at this; exact Nat.not_le_of_gt this
      have hPiFl : (nPi + nFlop).toNat = nPi.toNat + nFlop.toNat :=
        bv64_add_toNat _ _ (by unfold offEmapFlop at hFlLen; omega)
      refine ⟨fun hInFl => ?_, fun hNotFl => ?_⟩
      · have hVLeFl : lit.toNat >>> 1 ≤ nPi.toNat + nFlop.toNat := by
          have := ule_true_iff.mp hInFl; rwa [hV, hPiFl] at this
        have hIdxF : ((nPi + 6) + ((lit >>> (1 : Nat)) - nPi - 1)).toNat =
            offEmapFlop nPi.toNat + (lit.toNat >>> 1 - nPi.toNat - 1) := by
          have h1 : ((lit >>> (1 : Nat)) - nPi).toNat = lit.toNat >>> 1 - nPi.toNat :=
            bv64_sub_toNat (by rw [hV]; omega) |>.trans (by rw [hV])
          have h2 : ((lit >>> (1 : Nat)) - nPi - 1).toNat = lit.toNat >>> 1 - nPi.toNat - 1 :=
            bv64_sub_c1 _ (by rw [h1]; omega) |>.trans (by rw [h1])
          have h3 : (nPi + 6).toNat = offEmapFlop nPi.toNat := by
            rw [bv64_add6 _ (by unfold offEmapFlop at hFlLen; omega)]; unfold offEmapFlop; omega
          rw [bv64_add_toNat _ _ (by rw [h3, h2]; omega), h3, h2]
        refine hRd.step (idx := .var _) hIdxF (by omega) ?_; qbe_dsimp
        refine ⟨fun hDead => ?_, fun hAlive => ?_⟩
        · have hD := bv64_word_eq_lit (rdWord_lt_pow32 _ _) (by decide) (of_decide_eq_true hDead)
          have hEq : (4294967295 : BitVec 64) = BitVec.ofNat 64
              (remapElabLitWords mapBs nPi.toNat nFlop.toNat oGate.toNat nAnd.toNat lit.toNat) := by
            apply BitVec.eq_of_toNat_eq
            simp [remapElabLitWords, hNotLt2, hVGtPi, hVLeFl, hD, emapDead]
          rwa [hEq]
        · have hND : rdWord mapBs
              (offEmapFlop nPi.toNat + (lit.toNat >>> 1 - nPi.toNat - 1)) ≠ emapDead :=
            bv64_word_ne_lit (rdWord_lt_pow32 _ _) (by decide) (of_decide_eq_false hAlive)
          have hEq : (BitVec.ofNat 64
                (rdWord mapBs (offEmapFlop nPi.toNat + (lit.toNat >>> 1 - nPi.toNat - 1))) ^^^
                (lit &&& 1)) = BitVec.ofNat 64
              (remapElabLitWords mapBs nPi.toNat nFlop.toNat oGate.toNat nAnd.toNat lit.toNat) := by
            apply BitVec.eq_of_toNat_eq
            rw [bv64_xor_toNat, bv64_ofNat_rdWord_toNat, hPol,
                bv64_ofNat_toNat_lt (remapElabLitWords_lt_pow64 _ _ _ _ _ _)]
            simp [remapElabLitWords, hNotLt2, hVGtPi, hVLeFl, hND]
          rwa [hEq]
      · have hVGtFl : ¬ (lit.toNat >>> 1 ≤ nPi.toNat + nFlop.toNat) := by
          have := ule_false_iff.mp hNotFl; rw [hV, hPiFl] at this; exact Nat.not_le_of_gt this
        have hBaseV : (nPi + nFlop + 1).toNat = nPi.toNat + nFlop.toNat + 1 :=
          bv64_add1 _ (by rw [hPiFl]; unfold offEmapFlop at hFlLen; omega) |>.trans (by rw [hPiFl])
        have hGIdx : ((lit >>> (1 : Nat)) - (nPi + nFlop + 1)).toNat =
            lit.toNat >>> 1 - (nPi.toNat + nFlop.toNat + 1) :=
          bv64_sub_toNat (by rw [hV, hBaseV]; omega) |>.trans (by rw [hV, hBaseV])
        refine ⟨fun hInG => ?_, fun hOutG => ?_⟩
        · have hGLt : lit.toNat >>> 1 - (nPi.toNat + nFlop.toNat + 1) < nAnd.toNat := by
            have := ult_true_iff.mp hInG; rwa [hGIdx] at this
          have hIdxG : (oGate + ((lit >>> (1 : Nat)) - (nPi + nFlop + 1))).toNat =
              oGate.toNat + (lit.toNat >>> 1 - (nPi.toNat + nFlop.toNat + 1)) := by
            rw [bv64_add_toNat _ _ (by rw [hGIdx]; omega), hGIdx]
          refine hRd.step (idx := .var _) hIdxG (by omega) ?_; qbe_dsimp
          refine ⟨fun hDead => ?_, fun hAlive => ?_⟩
          · have hD := bv64_word_eq_lit (rdWord_lt_pow32 _ _) (by decide) (of_decide_eq_true hDead)
            have hEq : (4294967295 : BitVec 64) = BitVec.ofNat 64
                (remapElabLitWords mapBs nPi.toNat nFlop.toNat oGate.toNat
                  nAnd.toNat lit.toNat) := by
              apply BitVec.eq_of_toNat_eq
              simp [remapElabLitWords, hNotLt2, hVGtPi, hVGtFl, hGLt, hD, emapDead]
            rwa [hEq]
          · have hND : rdWord mapBs
                (oGate.toNat + (lit.toNat >>> 1 - (nPi.toNat + nFlop.toNat + 1))) ≠ emapDead :=
              bv64_word_ne_lit (rdWord_lt_pow32 _ _) (by decide) (of_decide_eq_false hAlive)
            have hEq : (BitVec.ofNat 64
                  (rdWord mapBs (oGate.toNat + (lit.toNat >>> 1 - (nPi.toNat + nFlop.toNat + 1))))
                  ^^^ (lit &&& 1)) = BitVec.ofNat 64
                (remapElabLitWords mapBs nPi.toNat nFlop.toNat oGate.toNat
                  nAnd.toNat lit.toNat) := by
              apply BitVec.eq_of_toNat_eq
              rw [bv64_xor_toNat, bv64_ofNat_rdWord_toNat, hPol,
                  bv64_ofNat_toNat_lt (remapElabLitWords_lt_pow64 _ _ _ _ _ _)]
              simp [remapElabLitWords, hNotLt2, hVGtPi, hVGtFl, hGLt, hND]
            rwa [hEq]
        · have hGGe : ¬ (lit.toNat >>> 1 - (nPi.toNat + nFlop.toNat + 1) < nAnd.toNat) := by
            have := ult_false_iff.mp hOutG; rw [hGIdx] at this; exact Nat.not_lt.mpr this
          have hEq : (4294967295 : BitVec 64) = BitVec.ofNat 64
              (remapElabLitWords mapBs nPi.toNat nFlop.toNat oGate.toNat nAnd.toNat lit.toNat) := by
            apply BitVec.eq_of_toNat_eq
            simp [remapElabLitWords, hNotLt2, hVGtPi, hVGtFl, hGGe, emapDead]
          rwa [hEq]

private theorem emapCheckPis_wp (mapBuf nPi maxOrigLit : BitVec 64) (m : Mem 64)
    (Q : Post [i64]) (X : XPost) (h : emapCheckPisSpec (mapBuf, nPi, maxOrigLit, ()) m Q X) :
    Func.wp elabAigEnv emapCheckPisFn.body (mapBuf, nPi, maxOrigLit, ()) m Q X := by
  obtain ⟨mapBs, R, hnw, hPiLen, hm, hQ⟩ := h
  have hRd := rd32Bound_elab hnw hm
  let P := fun i =>
    decide (rdWord mapBs (offEmapPi + i) < maxOrigLit.toNat) ||
    (rdWord mapBs (offEmapPi + i) == emapDead)
  dsimp only [Func.wp, emapCheckPisFn]
  refine wp_loop_group (fun rem xs m' => m' = m ∧ xs.1.toNat ≤ nPi.toNat ∧
      rem = nPi.toNat - xs.1.toNat ∧ allRange xs.1.toNat P = true) ?_
    (fun J hJ => by qbe_dsimp; exact hJ nPi.toNat (0#64, ()) m ⟨rfl, Nat.zero_le _, by simp, rfl⟩)
  intro J rem ⟨i, ⟨⟩⟩ m' hlt ⟨hm', hiLe, hrem, hPref⟩
  subst m'; subst hrem; qbe_dsimp
  refine ⟨fun hDone => hQ 1#64 fun _ => ?_, fun hMore => ?_⟩
  · have hiEq : i.toNat = nPi.toNat := Nat.le_antisymm hiLe (ule_true_iff.mp hDone)
    rwa [hiEq] at hPref
  · have hiLt : i.toNat < nPi.toNat := ule_false_iff.mp hMore
    have hB : 4 * (offEmapPi + i.toNat) + 4 ≤ mapBs.length ∧ i.toNat + 1 < 2 ^ 64 ∧
        nPi.toNat - (i.toNat + 1) < nPi.toNat - i.toNat := by
      clear hPref hlt hQ; unfold offEmapPi at hPiLen ⊢; omega
    have hIdx : (i + 6).toNat = offEmapPi + i.toNat := by
      rw [bv64_add6 _ (by unfold offEmapPi at hB; omega)]; unfold offEmapPi; omega
    have hI1 : (i + 1).toNat = i.toNat + 1 := bv64_add1 _ hB.2.1
    refine hRd.step (idx := .var _) hIdx hB.1 ?_; qbe_dsimp
    refine ⟨fun hInB => ?_, fun _ => ⟨fun hIsD => ?_, fun _ => hQ 0#64 (fun h => absurd rfl h)⟩⟩
    · have hLt : rdWord mapBs (offEmapPi + i.toNat) < maxOrigLit.toNat := by
        have := ult_true_iff.mp hInB; rwa [bv64_ofNat_rdWord_toNat] at this
      refine hlt (nPi.toNat - (i.toNat + 1)) (i + 1, ()) m hB.2.2
        ⟨rfl, by dsimp only; rw [hI1]; exact hiLt, by dsimp only; rw [hI1], ?_⟩
      dsimp only; rw [hI1, allRange, hPref, Bool.true_and]; simp [P, hLt]
    · have hD : rdWord mapBs (offEmapPi + i.toNat) = emapDead :=
        bv64_word_eq_lit (rdWord_lt_pow32 _ _) (by decide) (of_decide_eq_true hIsD)
      refine hlt (nPi.toNat - (i.toNat + 1)) (i + 1, ()) m hB.2.2
        ⟨rfl, by dsimp only; rw [hI1]; exact hiLt, by dsimp only; rw [hI1], ?_⟩
      dsimp only; rw [hI1, allRange, hPref, Bool.true_and]; simp [P, hD]

private theorem emapCheckGates_wp
    (elabBuf origBuf mapBuf origBase origNGates maxOrigLit : BitVec 64) (m : Mem 64)
    (Q : Post [i64]) (X : XPost)
    (h : emapCheckGatesSpec (elabBuf, origBuf, mapBuf, origBase, origNGates, maxOrigLit, ())
      m Q X) :
    Func.wp elabAigEnv emapCheckGatesFn.body
      (elabBuf, origBuf, mapBuf, origBase, origNGates, maxOrigLit, ()) m Q X := by
  obtain ⟨elabBs, origBs, mapBs, R, hnwE, hnwO, hnwM, hM24, hMLen, hELen, hOLen, hm, hQ⟩ := h
  have hmE := sep_rot3_1 hm
  have hmO := sep_rot3_2 hm
  have hmM := sep_rot3_3 hm
  have hRdE := rd32Bound_elab hnwE hmE
  have hRdM := rd32Bound_elab hnwM hmM
  dsimp only [Func.wp, emapCheckGatesFn]
  refine hRdM.hdr4_from2 hM24 ?_; qbe_dsimp
  obtain ⟨hOFl, _, hOG, _, _⟩ := emapHeaderOffsets_eq mapBs
  have hT2 := bv64_ofNat_rdWord_toNat mapBs 2; have hT3 := bv64_ofNat_rdWord_toNat mapBs 3
  have hT5 := bv64_ofNat_rdWord_toNat mapBs 5
  let oG := offEmapGate (rdWord mapBs 2) (rdWord mapBs 3) (rdWord mapBs 4)
  let P := fun k =>
    let mLit := rdWord mapBs (oG + k)
    if mLit == emapDead then true
    else if mLit >= maxOrigLit.toNat then false
    else
      let a  := rdWord elabBs (offAnds + 2 * k)
      let b  := rdWord elabBs (offAnds + 2 * k + 1)
      let la := remapElabLitWords mapBs (rdWord mapBs 2) (rdWord mapBs 3) oG (rdWord mapBs 5) a
      let lb := remapElabLitWords mapBs (rdWord mapBs 2) (rdWord mapBs 3) oG (rdWord mapBs 5) b
      decide (la < maxOrigLit.toNat) && decide (lb < maxOrigLit.toNat) &&
      checkCec2AndEqWords origBs origBase.toNat origNGates.toNat mLit la lb
  refine wp_loop_group (fun rem xs m' => m' = m ∧ xs.1.toNat ≤ rdWord mapBs 5 ∧
      rem = rdWord mapBs 5 - xs.1.toNat ∧ allRange xs.1.toNat P = true) ?_
    (fun J hJ => by
      qbe_dsimp; exact hJ (rdWord mapBs 5) (0#64, ()) m ⟨rfl, Nat.zero_le _, by simp, rfl⟩)
  intro J rem ⟨k, ⟨⟩⟩ m' hlt ⟨hm', hkLe, hrem, hPref⟩
  subst m'; subst hrem; qbe_dsimp
  refine ⟨fun hDone => hQ 1#64 fun _ => ?_, fun hMore => ?_⟩
  · have hkEq : k.toNat = rdWord mapBs 5 :=
      Nat.le_antisymm hkLe (by have := ule_true_iff.mp hDone; rwa [hT5] at this)
    rwa [hkEq] at hPref
  · have hkLt : k.toNat < rdWord mapBs 5 := by have := ule_false_iff.mp hMore; rwa [hT5] at this
    have hB : 4 * (oG + k.toNat) + 4 ≤ mapBs.length ∧
        4 * (offAnds + 2 * k.toNat + 2) ≤ elabBs.length ∧ elabBs.length ≤ 2 ^ 64 ∧
        4 * (offEmapFlop (rdWord mapBs 2) + rdWord mapBs 3) ≤ mapBs.length ∧
        4 * (oG + rdWord mapBs 5) ≤ mapBs.length ∧ k.toNat + 1 < 2 ^ 64 ∧
        rdWord mapBs 5 - (k.toNat + 1) < rdWord mapBs 5 - k.toNat := by
      clear hPref hlt hQ; unfold oG offEmapGate offEmapFlop offAnds emapTotalWords at *; omega
    have hK1 : (k + 1).toNat = k.toNat + 1 := bv64_add1 _ hB.2.2.2.2.2.1
    have hGIdx : (BitVec.ofNat 64 (rdWord mapBs 2) + 6 + BitVec.ofNat 64 (rdWord mapBs 3) +
        BitVec.ofNat 64 (rdWord mapBs 4) + k).toNat = oG + k.toNat := by
      rw [bv64_add_toNat _ _ (by rw [hOG]; omega), hOG]
    refine hRdM.step (idx := .var _) hGIdx hB.1 ?_; qbe_dsimp
    refine ⟨fun hDead => ?_, fun _ => ?_⟩
    · have hD : rdWord mapBs (oG + k.toNat) = emapDead :=
        bv64_word_eq_lit (rdWord_lt_pow32 _ _) (by decide) (of_decide_eq_true hDead)
      refine hlt (rdWord mapBs 5 - (k.toNat + 1)) (k + 1, ()) m hB.2.2.2.2.2.2
        ⟨rfl, by dsimp only; rw [hK1]; exact hkLt, by dsimp only; rw [hK1], ?_⟩
      dsimp only; rw [hK1, allRange, hPref, Bool.true_and]; simp [P, hD]
    · refine ⟨fun hMOk => ?_, fun _ => hQ 0#64 (fun h => absurd rfl h)⟩
      have hMLt : rdWord mapBs (oG + k.toNat) < maxOrigLit.toNat := by
        have := ult_true_iff.mp hMOk; rwa [bv64_ofNat_rdWord_toNat] at this
      have hK2 : (k <<< (1 : Nat)).toNat = 2 * k.toNat := bv64_shl1 _ (by omega)
      have hI0 : ((k <<< (1 : Nat)) + 8).toNat = offAnds + 2 * k.toNat := by
        rw [bv64_add8 _ (by rw [hK2]; omega), hK2]; unfold offAnds; omega
      refine hRdE.pair hB.2.2.1 hI0 hB.2.1 ?_
      apply wp_call_elab; dsimp only [vals, Arg.val]; rw [elabAigEnv_remap]
      refine ⟨mapBs, _, hnwM, by rw [hT2, hT3]; exact hB.2.2.2.1,
        by rw [hOG, hT5]; exact hB.2.2.2.2.1, hmM, ?_⟩
      qbe_dsimp; refine ⟨fun hLaOk => ?_, fun _ => hQ 0#64 (fun h => absurd rfl h)⟩
      apply wp_call_elab; dsimp only [vals, Arg.val]; rw [elabAigEnv_remap]
      refine ⟨mapBs, _, hnwM, by rw [hT2, hT3]; exact hB.2.2.2.1,
        by rw [hOG, hT5]; exact hB.2.2.2.2.1, hmM, ?_⟩
      qbe_dsimp; refine ⟨fun hLbOk => ?_, fun _ => hQ 0#64 (fun h => absurd rfl h)⟩
      have hLaToNat : (BitVec.ofNat 64 (remapElabLitWords mapBs
          (BitVec.ofNat 64 (rdWord mapBs 2)).toNat (BitVec.ofNat 64 (rdWord mapBs 3)).toNat
          (BitVec.ofNat 64 (rdWord mapBs 2) + 6 + BitVec.ofNat 64 (rdWord mapBs 3) +
            BitVec.ofNat 64 (rdWord mapBs 4)).toNat
          (BitVec.ofNat 64 (rdWord mapBs 5)).toNat
          (BitVec.ofNat 64 (rdWord elabBs (offAnds + 2 * k.toNat))).toNat)).toNat =
          remapElabLitWords mapBs (rdWord mapBs 2) (rdWord mapBs 3) oG (rdWord mapBs 5)
            (rdWord elabBs (offAnds + 2 * k.toNat)) := by
        rw [hT2, hT3, hOG, hT5, bv64_ofNat_rdWord_toNat,
            bv64_ofNat_toNat_lt (remapElabLitWords_lt_pow64 _ _ _ _ _ _)]
      have hLbToNat : (BitVec.ofNat 64 (remapElabLitWords mapBs
          (BitVec.ofNat 64 (rdWord mapBs 2)).toNat (BitVec.ofNat 64 (rdWord mapBs 3)).toNat
          (BitVec.ofNat 64 (rdWord mapBs 2) + 6 + BitVec.ofNat 64 (rdWord mapBs 3) +
            BitVec.ofNat 64 (rdWord mapBs 4)).toNat
          (BitVec.ofNat 64 (rdWord mapBs 5)).toNat
          (BitVec.ofNat 64 (rdWord elabBs (offAnds + 2 * k.toNat + 1))).toNat)).toNat =
          remapElabLitWords mapBs (rdWord mapBs 2) (rdWord mapBs 3) oG (rdWord mapBs 5)
            (rdWord elabBs (offAnds + 2 * k.toNat + 1)) := by
        rw [hT2, hT3, hOG, hT5, bv64_ofNat_rdWord_toNat,
            bv64_ofNat_toNat_lt (remapElabLitWords_lt_pow64 _ _ _ _ _ _)]
      have hLaLt : remapElabLitWords mapBs (rdWord mapBs 2) (rdWord mapBs 3) oG (rdWord mapBs 5)
          (rdWord elabBs (offAnds + 2 * k.toNat)) < maxOrigLit.toNat := by
        have := ult_true_iff.mp hLaOk; rwa [hLaToNat] at this
      have hLbLt : remapElabLitWords mapBs (rdWord mapBs 2) (rdWord mapBs 3) oG (rdWord mapBs 5)
          (rdWord elabBs (offAnds + 2 * k.toNat + 1)) < maxOrigLit.toNat := by
        have := ult_true_iff.mp hLbOk; rwa [hLbToNat] at this
      apply wp_call_elab; dsimp only [vals, Arg.val]; rw [elabAigEnv_cec2And]
      refine ⟨origBs, _, hnwO, hOLen, hmO, fun rc hrc => ?_⟩
      qbe_dsimp; refine ⟨fun hOk => ?_, fun _ => hQ 0#64 (fun h => absurd rfl h)⟩
      have hAndOk := hrc (of_decide_eq_true hOk)
      rw [bv64_ofNat_rdWord_toNat, hLaToNat, hLbToNat] at hAndOk
      refine hlt (rdWord mapBs 5 - (k.toNat + 1)) (k + 1, ()) m hB.2.2.2.2.2.2
        ⟨rfl, by dsimp only; rw [hK1]; exact hkLt, by dsimp only; rw [hK1], ?_⟩
      dsimp only; rw [hK1, allRange, hPref, Bool.true_and]
      simp [P, Nat.not_le.mpr hMLt, hLaLt, hLbLt, hAndOk]

private theorem emapCheckPos_wp
    (elabBuf origBuf mapBuf offElabPo offOrigOuts maxOrigLit : BitVec 64) (m : Mem 64)
    (Q : Post [i64]) (X : XPost)
    (h : emapCheckPosSpec (elabBuf, origBuf, mapBuf, offElabPo, offOrigOuts, maxOrigLit, ())
      m Q X) :
    Func.wp elabAigEnv emapCheckPosFn.body
      (elabBuf, origBuf, mapBuf, offElabPo, offOrigOuts, maxOrigLit, ()) m Q X := by
  obtain ⟨elabBs, origBs, mapBs, wNPo, R, hnwE, hnwO, hnwM, hM24, hMLen, hELen, hOLen, hPoB,
          hm, hQ⟩ := h
  have hmE := sep_rot3_1 hm
  have hmO := sep_rot3_2 hm
  have hmM := sep_rot3_3 hm
  have hRdE := rd32Bound_elab hnwE hmE
  have hRdO := rd32Bound_elab hnwO hmO
  have hRdM := rd32Bound_elab hnwM hmM
  dsimp only [Func.wp, emapCheckPosFn]
  refine hRdM.hdr4_from2 hM24 ?_; qbe_dsimp
  obtain ⟨_, hOPo, hOG, _, _⟩ := emapHeaderOffsets_eq mapBs
  have hT2 := bv64_ofNat_rdWord_toNat mapBs 2; have hT3 := bv64_ofNat_rdWord_toNat mapBs 3
  have hT4 := bv64_ofNat_rdWord_toNat mapBs 4; have hT5 := bv64_ofNat_rdWord_toNat mapBs 5
  let oPo := offEmapPo (rdWord mapBs 2) (rdWord mapBs 3)
  let oG  := offEmapGate (rdWord mapBs 2) (rdWord mapBs 3) (rdWord mapBs 4)
  let P := fun j =>
    let poIdx := rdWord mapBs (oPo + j)
    let wLit  := rdWord elabBs (offElabPo.toNat + 2 * poIdx + 1)
    let rLit  := remapElabLitWords mapBs (rdWord mapBs 2) (rdWord mapBs 3) oG (rdWord mapBs 5) wLit
    let oLit  := rdWord origBs (offOrigOuts.toNat + 2 * j + 1)
    decide (rLit < maxOrigLit.toNat) && (rLit == oLit)
  refine wp_loop_group (fun rem xs m' => m' = m ∧ xs.1.toNat ≤ rdWord mapBs 4 ∧
      rem = rdWord mapBs 4 - xs.1.toNat ∧ allRange xs.1.toNat P = true) ?_
    (fun J hJ => by
      qbe_dsimp; exact hJ (rdWord mapBs 4) (0#64, ()) m ⟨rfl, Nat.zero_le _, by simp, rfl⟩)
  intro J rem ⟨j, ⟨⟩⟩ m' hlt ⟨hm', hjLe, hrem, hPref⟩
  subst m'; subst hrem; qbe_dsimp
  refine ⟨fun hDone => hQ 1#64 fun _ => ?_, fun hMore => ?_⟩
  · have hjEq : j.toNat = rdWord mapBs 4 :=
      Nat.le_antisymm hjLe (by have := ule_true_iff.mp hDone; rwa [hT4] at this)
    rwa [hjEq] at hPref
  · have hjLt : j.toNat < rdWord mapBs 4 := by have := ule_false_iff.mp hMore; rwa [hT4] at this
    have hPoIdxLt : rdWord mapBs (oPo + j.toNat) < wNPo := by
      have := allRange_iff.mp hPoB j.toNat hjLt; simpa [oPo] using this
    have hB : 4 * (oPo + j.toNat) + 4 ≤ mapBs.length ∧
        4 * (offElabPo.toNat + 2 * rdWord mapBs (oPo + j.toNat) + 1) + 4 ≤ elabBs.length ∧
        4 * (offOrigOuts.toNat + 2 * j.toNat + 1) + 4 ≤ origBs.length ∧
        4 * (offEmapFlop (rdWord mapBs 2) + rdWord mapBs 3) ≤ mapBs.length ∧
        4 * (oG + rdWord mapBs 5) ≤ mapBs.length ∧ j.toNat + 1 < 2 ^ 64 ∧
        rdWord mapBs 4 - (j.toNat + 1) < rdWord mapBs 4 - j.toNat := by
      clear hPref hlt hQ; unfold oPo oG offEmapPo offEmapGate offEmapFlop emapTotalWords at *; omega
    have hJ1 : (j + 1).toNat = j.toNat + 1 := bv64_add1 _ hB.2.2.2.2.2.1
    have hPPos : (BitVec.ofNat 64 (rdWord mapBs 2) + 6 + BitVec.ofNat 64 (rdWord mapBs 3) +
        j).toNat = oPo + j.toNat := by
      rw [bv64_add_toNat _ _ (by rw [hOPo]; omega), hOPo]
    refine hRdM.step (idx := .var _) hPPos hB.1 ?_; qbe_dsimp
    have hPoIdx2 : (BitVec.ofNat 64 (rdWord mapBs (oPo + j.toNat)) <<< (1 : Nat)).toNat =
        2 * rdWord mapBs (oPo + j.toNat) := by
      rw [bv64_shl1 _ (by rw [bv64_ofNat_rdWord_toNat]; omega), bv64_ofNat_rdWord_toNat]
    have hEp0 : (offElabPo + (BitVec.ofNat 64
        (rdWord mapBs (oPo + j.toNat)) <<< (1 : Nat))).toNat =
        offElabPo.toNat + 2 * rdWord mapBs (oPo + j.toNat) := by
      rw [bv64_add_toNat _ _ (by rw [hPoIdx2]; omega), hPoIdx2]
    have hEp1 : (offElabPo + (BitVec.ofNat 64
        (rdWord mapBs (oPo + j.toNat)) <<< (1 : Nat)) + 1).toNat =
        offElabPo.toNat + 2 * rdWord mapBs (oPo + j.toNat) + 1 := by
      rw [bv64_add1 _ (by rw [hEp0]; omega), hEp0]
    refine hRdE.step (idx := .var _) hEp1 hB.2.1 ?_
    apply wp_call_elab; dsimp only [vals, Arg.val]; rw [elabAigEnv_remap]
    refine ⟨mapBs, _, hnwM, by rw [hT2, hT3]; exact hB.2.2.2.1,
      by rw [hOG, hT5]; exact hB.2.2.2.2.1, hmM, ?_⟩
    qbe_dsimp; refine ⟨fun hROk => ?_, fun _ => hQ 0#64 (fun h => absurd rfl h)⟩
    have hJ2 : (j <<< (1 : Nat)).toNat = 2 * j.toNat := bv64_shl1 _ (by omega)
    have hOo0 : (offOrigOuts + (j <<< (1 : Nat))).toNat = offOrigOuts.toNat + 2 * j.toNat := by
      rw [bv64_add_toNat _ _ (by rw [hJ2]; omega), hJ2]
    have hOo1 : (offOrigOuts + (j <<< (1 : Nat)) + 1).toNat =
        offOrigOuts.toNat + 2 * j.toNat + 1 := by
      rw [bv64_add1 _ (by rw [hOo0]; omega), hOo0]
    refine hRdO.step (idx := .var _) hOo1 hB.2.2.1 ?_; qbe_dsimp
    refine ⟨fun hEq => ?_, fun _ => hQ 0#64 (fun h => absurd rfl h)⟩
    have hRToNat : (BitVec.ofNat 64 (remapElabLitWords mapBs
        (BitVec.ofNat 64 (rdWord mapBs 2)).toNat (BitVec.ofNat 64 (rdWord mapBs 3)).toNat
        (BitVec.ofNat 64 (rdWord mapBs 2) + 6 + BitVec.ofNat 64 (rdWord mapBs 3) +
          BitVec.ofNat 64 (rdWord mapBs 4)).toNat
        (BitVec.ofNat 64 (rdWord mapBs 5)).toNat
        (BitVec.ofNat 64 (rdWord elabBs
          (offElabPo.toNat + 2 * rdWord mapBs (oPo + j.toNat) + 1))).toNat)).toNat =
        remapElabLitWords mapBs (rdWord mapBs 2) (rdWord mapBs 3) oG (rdWord mapBs 5)
          (rdWord elabBs (offElabPo.toNat + 2 * rdWord mapBs (oPo + j.toNat) + 1)) := by
      rw [hT2, hT3, hOG, hT5, bv64_ofNat_rdWord_toNat,
          bv64_ofNat_toNat_lt (remapElabLitWords_lt_pow64 _ _ _ _ _ _)]
    have hRLt : remapElabLitWords mapBs (rdWord mapBs 2) (rdWord mapBs 3) oG (rdWord mapBs 5)
        (rdWord elabBs (offElabPo.toNat + 2 * rdWord mapBs (oPo + j.toNat) + 1)) <
        maxOrigLit.toNat := by
      have := ult_true_iff.mp hROk; rwa [hRToNat] at this
    have hREq : remapElabLitWords mapBs (rdWord mapBs 2) (rdWord mapBs 3) oG (rdWord mapBs 5)
        (rdWord elabBs (offElabPo.toNat + 2 * rdWord mapBs (oPo + j.toNat) + 1)) =
        rdWord origBs (offOrigOuts.toNat + 2 * j.toNat + 1) := by
      have := congrArg BitVec.toNat (of_decide_eq_true hEq)
      rwa [hRToNat, bv64_ofNat_rdWord_toNat] at this
    refine hlt (rdWord mapBs 4 - (j.toNat + 1)) (j + 1, ()) m hB.2.2.2.2.2.2
      ⟨rfl, by dsimp only; rw [hJ1]; exact hjLt, by dsimp only; rw [hJ1], ?_⟩
    dsimp only; rw [hJ1, allRange, hPref, Bool.true_and]
    dsimp only [P]; rw [hREq] at hRLt ⊢; simp [hRLt]

private theorem emapCheckNexts_wp
    (elabBuf origBuf mapBuf offElabFlop offOrigLatchOuts maxOrigLit : BitVec 64) (m : Mem 64)
    (Q : Post [i64]) (X : XPost)
    (h : emapCheckNextsSpec
      (elabBuf, origBuf, mapBuf, offElabFlop, offOrigLatchOuts, maxOrigLit, ()) m Q X) :
    Func.wp elabAigEnv emapCheckNextsFn.body
      (elabBuf, origBuf, mapBuf, offElabFlop, offOrigLatchOuts, maxOrigLit, ()) m Q X := by
  obtain ⟨elabBs, origBs, mapBs, R, hnwE, hnwO, hnwM, hM24, hMLen, hELen, hOLen, hm, hQ⟩ := h
  have hmE := sep_rot3_1 hm
  have hmO := sep_rot3_2 hm
  have hmM := sep_rot3_3 hm
  have hRdE := rd32Bound_elab hnwE hmE
  have hRdO := rd32Bound_elab hnwO hmO
  have hRdM := rd32Bound_elab hnwM hmM
  dsimp only [Func.wp, emapCheckNextsFn]
  refine hRdM.hdr4_from2 hM24 ?_; qbe_dsimp
  obtain ⟨_, _, hOG, _, _⟩ := emapHeaderOffsets_eq mapBs
  have hT2 := bv64_ofNat_rdWord_toNat mapBs 2; have hT3 := bv64_ofNat_rdWord_toNat mapBs 3
  have hT5 := bv64_ofNat_rdWord_toNat mapBs 5
  let oG := offEmapGate (rdWord mapBs 2) (rdWord mapBs 3) (rdWord mapBs 4)
  let P := fun u =>
    let wLit := rdWord elabBs (offElabFlop.toNat + 3 * u + 2)
    let rLit := remapElabLitWords mapBs (rdWord mapBs 2) (rdWord mapBs 3) oG (rdWord mapBs 5) wLit
    let oLit := rdWord origBs (offOrigLatchOuts.toNat + 2 * u + 1)
    decide (rLit < maxOrigLit.toNat) && (rLit == oLit)
  refine wp_loop_group (fun rem xs m' => m' = m ∧ xs.1.toNat ≤ rdWord mapBs 3 ∧
      rem = rdWord mapBs 3 - xs.1.toNat ∧ allRange xs.1.toNat P = true) ?_
    (fun J hJ => by
      qbe_dsimp; exact hJ (rdWord mapBs 3) (0#64, ()) m ⟨rfl, Nat.zero_le _, by simp, rfl⟩)
  intro J rem ⟨u, ⟨⟩⟩ m' hlt ⟨hm', huLe, hrem, hPref⟩
  subst m'; subst hrem; qbe_dsimp
  refine ⟨fun hDone => hQ 1#64 fun _ => ?_, fun hMore => ?_⟩
  · have huEq : u.toNat = rdWord mapBs 3 :=
      Nat.le_antisymm huLe (by have := ule_true_iff.mp hDone; rwa [hT3] at this)
    rwa [huEq] at hPref
  · have huLt : u.toNat < rdWord mapBs 3 := by have := ule_false_iff.mp hMore; rwa [hT3] at this
    have hB : 4 * (offElabFlop.toNat + 3 * u.toNat + 2) + 4 ≤ elabBs.length ∧
        4 * (offOrigLatchOuts.toNat + 2 * u.toNat + 1) + 4 ≤ origBs.length ∧
        4 * (offEmapFlop (rdWord mapBs 2) + rdWord mapBs 3) ≤ mapBs.length ∧
        4 * (oG + rdWord mapBs 5) ≤ mapBs.length ∧ u.toNat + 1 < 2 ^ 64 ∧
        rdWord mapBs 3 - (u.toNat + 1) < rdWord mapBs 3 - u.toNat := by
      clear hPref hlt hQ; unfold oG offEmapGate offEmapFlop emapTotalWords at *; omega
    have hU1 : (u + 1).toNat = u.toNat + 1 := bv64_add1 _ hB.2.2.2.2.1
    have hU3 : (u * 3).toNat = 3 * u.toNat := bv64_mul3 _ (by omega)
    have hEf0 : (offElabFlop + u * 3).toNat = offElabFlop.toNat + 3 * u.toNat := by
      rw [bv64_add_toNat _ _ (by rw [hU3]; omega), hU3]
    have hEf2 : (offElabFlop + u * 3 + 2).toNat = offElabFlop.toNat + 3 * u.toNat + 2 := by
      rw [bv64_add2 _ (by rw [hEf0]; omega), hEf0]
    refine hRdE.step (idx := .var _) hEf2 hB.1 ?_
    apply wp_call_elab; dsimp only [vals, Arg.val]; rw [elabAigEnv_remap]
    refine ⟨mapBs, _, hnwM, by rw [hT2, hT3]; exact hB.2.2.1,
      by rw [hOG, hT5]; exact hB.2.2.2.1, hmM, ?_⟩
    qbe_dsimp; refine ⟨fun hROk => ?_, fun _ => hQ 0#64 (fun h => absurd rfl h)⟩
    have hU2 : (u <<< (1 : Nat)).toNat = 2 * u.toNat := bv64_shl1 _ (by omega)
    have hOl0 : (offOrigLatchOuts + (u <<< (1 : Nat))).toNat =
        offOrigLatchOuts.toNat + 2 * u.toNat := by
      rw [bv64_add_toNat _ _ (by rw [hU2]; omega), hU2]
    have hOl1 : (offOrigLatchOuts + (u <<< (1 : Nat)) + 1).toNat =
        offOrigLatchOuts.toNat + 2 * u.toNat + 1 := by
      rw [bv64_add1 _ (by rw [hOl0]; omega), hOl0]
    refine hRdO.step (idx := .var _) hOl1 hB.2.1 ?_; qbe_dsimp
    refine ⟨fun hEq => ?_, fun _ => hQ 0#64 (fun h => absurd rfl h)⟩
    have hRToNat : (BitVec.ofNat 64 (remapElabLitWords mapBs
        (BitVec.ofNat 64 (rdWord mapBs 2)).toNat (BitVec.ofNat 64 (rdWord mapBs 3)).toNat
        (BitVec.ofNat 64 (rdWord mapBs 2) + 6 + BitVec.ofNat 64 (rdWord mapBs 3) +
          BitVec.ofNat 64 (rdWord mapBs 4)).toNat
        (BitVec.ofNat 64 (rdWord mapBs 5)).toNat
        (BitVec.ofNat 64 (rdWord elabBs (offElabFlop.toNat + 3 * u.toNat + 2))).toNat)).toNat =
        remapElabLitWords mapBs (rdWord mapBs 2) (rdWord mapBs 3) oG (rdWord mapBs 5)
          (rdWord elabBs (offElabFlop.toNat + 3 * u.toNat + 2)) := by
      rw [hT2, hT3, hOG, hT5, bv64_ofNat_rdWord_toNat,
          bv64_ofNat_toNat_lt (remapElabLitWords_lt_pow64 _ _ _ _ _ _)]
    have hRLt : remapElabLitWords mapBs (rdWord mapBs 2) (rdWord mapBs 3) oG (rdWord mapBs 5)
        (rdWord elabBs (offElabFlop.toNat + 3 * u.toNat + 2)) < maxOrigLit.toNat := by
      have := ult_true_iff.mp hROk; rwa [hRToNat] at this
    have hREq : remapElabLitWords mapBs (rdWord mapBs 2) (rdWord mapBs 3) oG (rdWord mapBs 5)
        (rdWord elabBs (offElabFlop.toNat + 3 * u.toNat + 2)) =
        rdWord origBs (offOrigLatchOuts.toNat + 2 * u.toNat + 1) := by
      have := congrArg BitVec.toNat (of_decide_eq_true hEq)
      rwa [hRToNat, bv64_ofNat_rdWord_toNat] at this
    refine hlt (rdWord mapBs 3 - (u.toNat + 1)) (u + 1, ()) m hB.2.2.2.2.2
      ⟨rfl, by dsimp only; rw [hU1]; exact huLt, by dsimp only; rw [hU1], ?_⟩
    dsimp only; rw [hU1, allRange, hPref, Bool.true_and]
    dsimp only [P]; rw [hREq] at hRLt ⊢; simp [hRLt]

private theorem elabToMiterCheck_wp
    (elabBuf elabLen origBuf origLen mapBuf mapLen : BitVec 64) (m : Mem 64)
    (Q : Post [i64]) (X : XPost)
    (h : elabToMiterCheckSpec (elabBuf, elabLen, origBuf, origLen, mapBuf, mapLen, ()) m Q X) :
    Func.wp elabAigEnv elabToMiterCheckFn.body
      (elabBuf, elabLen, origBuf, origLen, mapBuf, mapLen, ()) m Q X := by
  obtain ⟨elabBs, origBs, mapBs, R, hELen, hOLen, hMLen, hnwE, hnwO, hnwM, hm, hQ⟩ := h
  have hmE := sep_rot3_1 hm
  have hmO := sep_rot3_2 hm
  have hmM := sep_rot3_3 hm
  have hRdE := rd32Bound_elab hnwE hmE
  have hRdO := rd32Bound_elab hnwO hmO
  have hRdM := rd32Bound_elab hnwM hmM
  dsimp only [Func.wp, elabToMiterCheckFn]; qbe_dsimp
  refine ⟨fun _ => hQ 0#64 (fun h => by cases h), fun hE32 => ?_⟩
  have hELen32 : 32 ≤ elabBs.length := by have := ult_false_iff.mp hE32; rwa [hELen] at this
  refine ⟨fun _ => hQ 0#64 (fun h => by cases h), fun hO20 => ?_⟩
  have hOLen20 : 20 ≤ origBs.length := by have := ult_false_iff.mp hO20; rwa [hOLen] at this
  refine ⟨fun _ => hQ 0#64 (fun h => by cases h), fun hM24 => ?_⟩
  have hMLen24 : 24 ≤ mapBs.length := by have := ult_false_iff.mp hM24; rwa [hMLen] at this
  refine hRdE.imm 0 (by decide) (by omega) ?_; qbe_dsimp
  refine ⟨fun hEMag => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
  have hEMagEq := bv64_word_eq_lit (rdWord_lt_pow32 elabBs 0) (by decide) (of_decide_eq_true hEMag)
  refine hRdE.imm 1 (by decide) (by omega) ?_; qbe_dsimp
  refine ⟨fun hEVer => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
  have hEVerEq := bv64_word_eq_lit (rdWord_lt_pow32 elabBs 1) (by decide) (of_decide_eq_true hEVer)
  refine hRdO.imm 0 (by decide) (by omega) ?_; qbe_dsimp
  refine ⟨fun hOMag => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
  have hOMagEq : rdWord origBs 0 = cec2Magic.toNat :=
    bv64_word_eq_lit (rdWord_lt_pow32 origBs 0) (by decide) (of_decide_eq_true hOMag)
  refine hRdO.imm 1 (by decide) (by omega) ?_; qbe_dsimp
  refine ⟨fun hOVer => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
  have hOVerEq : rdWord origBs 1 = cec2Version.toNat :=
    bv64_word_eq_lit (rdWord_lt_pow32 origBs 1) (by decide) (of_decide_eq_true hOVer)
  refine hRdM.imm 0 (by decide) (by omega) ?_; qbe_dsimp
  refine ⟨fun hMMag => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
  have hMMagEq := bv64_word_eq_lit (rdWord_lt_pow32 mapBs 0) (by decide) (of_decide_eq_true hMMag)
  refine hRdM.imm 1 (by decide) (by omega) ?_; qbe_dsimp
  refine ⟨fun hMVer => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
  have hMVerEq := bv64_word_eq_lit (rdWord_lt_pow32 mapBs 1) (by decide) (of_decide_eq_true hMVer)
  refine hRdE.hdr6_from2 hELen32 ?_
  refine hRdO.imm 2 (by decide) (by omega) ?_
  refine hRdO.imm 3 (by decide) (by omega) ?_
  refine hRdO.imm 4 (by decide) (by omega) ?_
  refine hRdM.hdr4_from2 hMLen24 ?_; qbe_dsimp
  obtain ⟨hVTot, _, _, _, _, hOF, hOO, _, hETotB⟩ := elabHeaderOffsets_eq elabBs
  have hET3 := bv64_ofNat_rdWord_toNat elabBs 3; have hET4 := bv64_ofNat_rdWord_toNat elabBs 4
  have hET5 := bv64_ofNat_rdWord_toNat elabBs 5; have hET6 := bv64_ofNat_rdWord_toNat elabBs 6
  have hOT2 := bv64_ofNat_rdWord_toNat origBs 2; have hOT3 := bv64_ofNat_rdWord_toNat origBs 3
  have hOT4 := bv64_ofNat_rdWord_toNat origBs 4
  have hMT2 := bv64_ofNat_rdWord_toNat mapBs 2;  have hMT3 := bv64_ofNat_rdWord_toNat mapBs 3
  have hMT4 := bv64_ofNat_rdWord_toNat mapBs 4;  have hMT5 := bv64_ofNat_rdWord_toNat mapBs 5
  have hOB2 := rdWord_lt_pow32 origBs 2; have hOB3 := rdWord_lt_pow32 origBs 3
  have hOB4 := rdWord_lt_pow32 origBs 4
  have hEB4 := rdWord_lt_pow32 elabBs 4; have hMB4 := rdWord_lt_pow32 mapBs 4
  refine ⟨fun _ => hQ 0#64 (fun h => by cases h), fun hVOk => ?_⟩
  have hMaxVar : rdWord elabBs 3 + rdWord elabBs 4 + 1 + rdWord elabBs 6 ≤ elabAigMaxVar := by
    have := ult_false_iff.mp hVOk; rwa [hVTot] at this
  refine ⟨fun hELenEq => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
  have hElabBsLen : elabBs.length = 4 * elabAigTotalWords (rdWord elabBs 2) (rdWord elabBs 3)
      (rdWord elabBs 4) (rdWord elabBs 5) (rdWord elabBs 6) (rdWord elabBs 7) := by
    have := congrArg BitVec.toNat (of_decide_eq_true hELenEq); rwa [hELen, hETotB] at this
  have hONd0 : (BitVec.ofNat 64 (rdWord origBs 2) + 1).toNat = rdWord origBs 2 + 1 := by
    rw [bv64_add1 _ (by omega), hOT2]
  have hONdTot : (BitVec.ofNat 64 (rdWord origBs 2) + 1 +
      BitVec.ofNat 64 (rdWord origBs 3)).toNat = rdWord origBs 2 + 1 + rdWord origBs 3 := by
    rw [bv64_add_toNat _ _ (by omega), hONd0, hOT3]
  refine ⟨fun _ => hQ 0#64 (fun h => by cases h), fun hONdOk => ?_⟩
  have hONdLt : rdWord origBs 2 + 1 + rdWord origBs 3 < cecMaxNodes := by
    have := ule_false_iff.mp hONdOk; rwa [hONdTot] at this
  refine ⟨fun _ => hQ 0#64 (fun h => by cases h), fun hOOutGe1 => ?_⟩
  have hOOut1 : 1 ≤ rdWord origBs 4 := by have := ult_false_iff.mp hOOutGe1; rwa [hOT4] at this
  refine ⟨fun _ => hQ 0#64 (fun h => by cases h), fun hOOutLe => ?_⟩
  have hOOutMax : rdWord origBs 4 ≤ cecMaxOut := by
    have := ult_false_iff.mp hOOutLe; rwa [hOT4] at this
  have hOG2 : (BitVec.ofNat 64 (rdWord origBs 3) <<< (1 : Nat)).toNat = 2 * rdWord origBs 3 := by
    rw [bv64_shl1 _ (by omega), hOT3]
  have hOffOrigOuts : ((BitVec.ofNat 64 (rdWord origBs 3) <<< (1 : Nat)) + 5).toNat =
      offCec2Outs (rdWord origBs 3) := by
    rw [bv64_add5 _ (by omega), hOG2]; unfold offCec2Outs; omega
  have hOOut2 : (BitVec.ofNat 64 (rdWord origBs 4) <<< (1 : Nat)).toNat = 2 * rdWord origBs 4 := by
    rw [bv64_shl1 _ (by omega), hOT4]
  have hOTotW : (((BitVec.ofNat 64 (rdWord origBs 3) <<< (1 : Nat)) + 5) +
      (BitVec.ofNat 64 (rdWord origBs 4) <<< (1 : Nat))).toNat =
      offCec2Outs (rdWord origBs 3) + 2 * rdWord origBs 4 := by
    rw [bv64_add_toNat _ _ (by unfold offCec2Outs at hOffOrigOuts; omega), hOffOrigOuts, hOOut2]
  have hOTotB : ((((BitVec.ofNat 64 (rdWord origBs 3) <<< (1 : Nat)) + 5) +
      (BitVec.ofNat 64 (rdWord origBs 4) <<< (1 : Nat))) <<< (2 : Nat)).toNat =
      4 * (offCec2Outs (rdWord origBs 3) + 2 * rdWord origBs 4) := by
    rw [bv64_shl2 _ (by unfold offCec2Outs at hOTotW; omega), hOTotW]
  refine ⟨fun hOLenEq => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
  have hOrigBsLen : origBs.length = 4 * (offCec2Outs (rdWord origBs 3) + 2 * rdWord origBs 4) := by
    have := congrArg BitVec.toNat (of_decide_eq_true hOLenEq); rwa [hOLen, hOTotB] at this
  refine ⟨fun hPiEq => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
  have hMPiEq := bv64_word_eq_word (rdWord_lt_pow32 mapBs 2) (rdWord_lt_pow32 elabBs 3)
    (of_decide_eq_true hPiEq)
  refine ⟨fun hFlEq => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
  have hMFlEq := bv64_word_eq_word (rdWord_lt_pow32 mapBs 3) hEB4 (of_decide_eq_true hFlEq)
  refine ⟨fun hAndEq => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
  have hMAndEq := bv64_word_eq_word (rdWord_lt_pow32 mapBs 5) (rdWord_lt_pow32 elabBs 6)
    (of_decide_eq_true hAndEq)
  have hOutSum : (BitVec.ofNat 64 (rdWord mapBs 4) + BitVec.ofNat 64 (rdWord elabBs 4)).toNat =
      rdWord mapBs 4 + rdWord elabBs 4 := by rw [bv64_add_toNat _ _ (by omega), hMT4, hET4]
  refine ⟨fun hOutEq => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
  have hMOutEq : rdWord mapBs 4 + rdWord elabBs 4 = rdWord origBs 4 := by
    have := congrArg BitVec.toNat (of_decide_eq_true hOutEq); rwa [hOutSum, hOT4] at this
  obtain ⟨hMFlOff, hMPoOff, _, _, hMTotB⟩ := emapHeaderOffsets_eq mapBs
  rw [hMPiEq] at hMFlOff hMPoOff hMTotB
  rw [hMFlEq] at hMPoOff hMTotB
  rw [hMAndEq] at hMTotB
  refine ⟨fun hMLenEq => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
  have hMapBsLen : mapBs.length =
      4 * emapTotalWords (rdWord mapBs 2) (rdWord mapBs 3) (rdWord mapBs 4) (rdWord mapBs 5) := by
    have := congrArg BitVec.toNat (of_decide_eq_true hMLenEq)
    rwa [hMLen, hMTotB, ← hMPiEq, ← hMFlEq, ← hMAndEq] at this
  have hOrigBase : ((BitVec.ofNat 64 (rdWord origBs 2) + 1) <<< (1 : Nat)).toNat =
      2 * (rdWord origBs 2 + 1) := by rw [bv64_shl1 _ (by omega), hONd0]
  have hMaxOrigLit : (((BitVec.ofNat 64 (rdWord origBs 2) + 1) <<< (1 : Nat)) +
      (BitVec.ofNat 64 (rdWord origBs 3) <<< (1 : Nat))).toNat =
      2 * (rdWord origBs 2 + 1) + 2 * rdWord origBs 3 := by
    rw [bv64_add_toNat _ _ (by omega), hOrigBase, hOG2]
  have hCPo2 : (BitVec.ofNat 64 (rdWord mapBs 4) <<< (1 : Nat)).toNat = 2 * rdWord mapBs 4 := by
    rw [bv64_shl1 _ (by omega), hMT4]
  have hOffOrigLatch : (((BitVec.ofNat 64 (rdWord origBs 3) <<< (1 : Nat)) + 5) +
      (BitVec.ofNat 64 (rdWord mapBs 4) <<< (1 : Nat))).toNat =
      offCec2Outs (rdWord origBs 3) + 2 * rdWord mapBs 4 := by
    rw [bv64_add_toNat _ _ (by unfold offCec2Outs at hOffOrigOuts; omega), hOffOrigOuts, hCPo2]
  -- Call 1..6
  apply wp_call_elab; dsimp only [vals, Arg.val]; rw [elabAigEnv_emapPis]
  refine ⟨mapBs, _, hnwM,
    by rw [hET3, hMapBsLen]; unfold offEmapPi emapTotalWords; omega, hmM, fun r1 hr1 => ?_⟩
  qbe_dsimp; refine ⟨fun hb1 => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
  have hS1 : allRange (rdWord elabBs 3) (fun i =>
      let e := rdWord mapBs (offEmapPi + i)
      e < 2 * (rdWord origBs 2 + 1) + 2 * rdWord origBs 3 || e == emapDead) = true := by
    have := hr1 (of_decide_eq_true hb1)
    rwa [hET3, hMaxOrigLit] at this
  apply wp_call_elab; dsimp only [vals, Arg.val]; rw [elabAigEnv_checkNets]
  refine ⟨mapBs, _, hnwM,
    by rw [hMFlOff, hET4, hMapBsLen]; unfold offEmapFlop emapTotalWords; omega, hmM,
    fun r2 hr2 => ?_⟩
  qbe_dsimp; refine ⟨fun hb2 => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
  have hS2 : allRange (rdWord elabBs 4) (fun u =>
      rdWord mapBs (offEmapFlop (rdWord elabBs 3) + u) <
        2 * (rdWord origBs 2 + 1) + 2 * rdWord origBs 3) = true := by
    have := hr2 (of_decide_eq_true hb2)
    rwa [hMFlOff, hET4, hMaxOrigLit] at this
  apply wp_call_elab; dsimp only [vals, Arg.val]; rw [elabAigEnv_checkNets]
  refine ⟨mapBs, _, hnwM,
    by rw [hMPoOff, hMT4, hMapBsLen]; unfold offEmapPo emapTotalWords; omega, hmM,
    fun r3 hr3 => ?_⟩
  qbe_dsimp; refine ⟨fun hb3 => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
  have hS3 : allRange (rdWord mapBs 4) (fun j =>
      rdWord mapBs (offEmapPo (rdWord elabBs 3) (rdWord elabBs 4) + j) <
        rdWord elabBs 5) = true := by
    have := hr3 (of_decide_eq_true hb3)
    rwa [hMPoOff, hMT4, hET5] at this
  apply wp_call_elab; dsimp only [vals, Arg.val]; rw [elabAigEnv_emapGates]
  refine ⟨elabBs, origBs, mapBs, R, hnwE, hnwO, hnwM, hMLen24, Nat.le_of_eq hMapBsLen.symm,
    by rw [hElabBsLen]; unfold offAnds elabAigTotalWords; omega,
    by rw [hOT3, hOrigBsLen]; unfold offCec2Gates offCec2Outs; omega, hm, fun r4 hr4 => ?_⟩
  qbe_dsimp; refine ⟨fun hb4 => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
  have hS4 : checkEmapGatesSection elabBs origBs mapBs
      (rdWord elabBs 3) (rdWord elabBs 4)
      (offEmapGate (rdWord elabBs 3) (rdWord elabBs 4) (rdWord mapBs 4))
      (rdWord elabBs 6) (2 * (rdWord origBs 2 + 1)) (rdWord origBs 3)
      (2 * (rdWord origBs 2 + 1) + 2 * rdWord origBs 3) = true := by
    have := hr4 (of_decide_eq_true hb4)
    rwa [hMPiEq, hMFlEq, hMAndEq, hOrigBase, hOT3, hMaxOrigLit] at this
  apply wp_call_elab; dsimp only [vals, Arg.val]; rw [elabAigEnv_emapPos]
  refine ⟨elabBs, origBs, mapBs, rdWord elabBs 5, R, hnwE, hnwO, hnwM, hMLen24,
    Nat.le_of_eq hMapBsLen.symm,
    by rw [hOO, hElabBsLen]; unfold offPo offFlop offPi offNet elabAigTotalWords; omega,
    by rw [hOffOrigOuts, hOrigBsLen]; unfold offCec2Outs; omega,
    by rwa [hMPiEq, hMFlEq], hm, fun r5 hr5 => ?_⟩
  qbe_dsimp; refine ⟨fun hb5 => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
  have hS5 : checkEmapPosSection elabBs origBs mapBs
      (rdWord elabBs 3) (rdWord elabBs 4) (rdWord mapBs 4) (rdWord elabBs 6)
      (offPo (rdWord elabBs 6) (rdWord elabBs 2) (rdWord elabBs 3) (rdWord elabBs 4))
      (offCec2Outs (rdWord origBs 3))
      (2 * (rdWord origBs 2 + 1) + 2 * rdWord origBs 3) = true := by
    have := hr5 (of_decide_eq_true hb5)
    rwa [hMPiEq, hMFlEq, hMAndEq, hOO, hOffOrigOuts, hMaxOrigLit] at this
  apply wp_call_elab; dsimp only [vals, Arg.val]; rw [elabAigEnv_emapNexts]
  refine ⟨elabBs, origBs, mapBs, R, hnwE, hnwO, hnwM, hMLen24, Nat.le_of_eq hMapBsLen.symm,
    by rw [hOF, hElabBsLen]; unfold offFlop offPi offNet elabAigTotalWords; omega,
    by rw [hOffOrigLatch, hOrigBsLen]; unfold offCec2Outs; omega, hm, fun r6 hr6 => ?_⟩
  qbe_dsimp; refine hQ r6 fun h1 => ?_
  have hS6 : checkEmapNextsSection elabBs origBs mapBs
      (rdWord elabBs 3) (rdWord elabBs 4) (rdWord mapBs 4) (rdWord elabBs 6)
      (offFlop (rdWord elabBs 6) (rdWord elabBs 2) (rdWord elabBs 3))
      (offCec2Outs (rdWord origBs 3) + 2 * rdWord mapBs 4)
      (2 * (rdWord origBs 2 + 1) + 2 * rdWord origBs 3) = true := by
    have := hr6 (by rw [h1]; decide)
    rwa [hMPiEq, hMFlEq, hMAndEq, hOF, hOffOrigLatch, hMaxOrigLit] at this
  unfold checkElabToMiterWire checkEmapBoundsSection
    elabAigMagic elabAigVersion emapMagic emapVersion
  rw [ite_eq_right (by simp [Nat.not_lt.mpr hELen32, Nat.not_lt.mpr hOLen20,
                             Nat.not_lt.mpr hMLen24])]
  simp [hEMagEq, hEVerEq, hOMagEq, hOVerEq, hMMagEq, hMVerEq,
        hElabBsLen, Nat.not_lt.mpr hMaxVar, hOrigBsLen, hONdLt, Nat.ne_of_gt hOOut1, hOOutMax,
        hMapBsLen, hMPiEq, hMFlEq, hMAndEq, hMOutEq, hS1, hS2, hS3, hS4, hS5, hS6]

/-! ## 4. Closed `17`-Function Module Soundness (`ModuleOk elabAigEnv elabAigMod`) -/

/-- Closed QBE-IR module soundness certificate for all `17` functions of `elabAigMod` (`<= std3`).
-/
public theorem elabAigMod_ok : ModuleOk elabAigEnv elabAigMod :=
  Module.moduleOk_of_checkAcyclic elabAigMod_acyclic
    (fun f hf => by
      simp only [elabAigMod, List.mem_append] at hf
      rcases hf with hBase | hExt
      · exact elabAigBase_wf f hBase
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hExt
        rcases hExt with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact cec2CheckAndFold_wf
        · exact cec2CheckAnd_wf
        · exact emapRemapLit_wf
        · exact emapCheckPis_wf
        · exact emapCheckGates_wf
        · exact emapCheckPos_wf
        · exact emapCheckNexts_wf
        · exact elabToMiterCheck_wf)
    (fun f hf xs m Q X hc => by
      simp only [elabAigMod, List.mem_append] at hf
      rcases hf with hBase | hExt
      · exact elabAigBase_wp f hBase xs m Q X hc
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hExt
        rcases hExt with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · dsimp only [cec2CheckAndFoldFn] at hc ⊢
          rcases xs with ⟨a, b, c, ⟨⟩⟩; rw [elabAigEnv_fold] at hc
          exact cec2CheckAndFold_wp a b c m Q X hc
        · dsimp only [cec2CheckAndFn] at hc ⊢
          rcases xs with ⟨a, b, c, d, e, g, ⟨⟩⟩; rw [elabAigEnv_cec2And] at hc
          exact cec2CheckAnd_wp a b c d e g m Q X hc
        · dsimp only [emapRemapLitFn] at hc ⊢
          rcases xs with ⟨a, b, c, d, e, g, ⟨⟩⟩; rw [elabAigEnv_remap] at hc
          exact emapRemapLit_wp a b c d e g m Q X hc
        · dsimp only [emapCheckPisFn] at hc ⊢
          rcases xs with ⟨a, b, c, ⟨⟩⟩; rw [elabAigEnv_emapPis] at hc
          exact emapCheckPis_wp a b c m Q X hc
        · dsimp only [emapCheckGatesFn] at hc ⊢
          rcases xs with ⟨a, b, c, d, e, g, ⟨⟩⟩; rw [elabAigEnv_emapGates] at hc
          exact emapCheckGates_wp a b c d e g m Q X hc
        · dsimp only [emapCheckPosFn] at hc ⊢
          rcases xs with ⟨a, b, c, d, e, g, ⟨⟩⟩; rw [elabAigEnv_emapPos] at hc
          exact emapCheckPos_wp a b c d e g m Q X hc
        · dsimp only [emapCheckNextsFn] at hc ⊢
          rcases xs with ⟨a, b, c, d, e, g, ⟨⟩⟩; rw [elabAigEnv_emapNexts] at hc
          exact emapCheckNexts_wp a b c d e g m Q X hc
        · dsimp only [elabToMiterCheckFn] at hc ⊢
          rcases xs with ⟨a, b, c, d, e, g, ⟨⟩⟩; rw [elabAigEnv_toMiter] at hc
          exact elabToMiterCheck_wp a b c d e g m Q X hc)

end LeanQbe.T.Examples.Cec.ElabAigNative
