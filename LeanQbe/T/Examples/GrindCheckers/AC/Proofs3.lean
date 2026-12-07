/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.AC.Proofs2
import LeanQbe.T.Examples.GrindCheckers.Common.ProofKit
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.C0

/-!
# `GrindCheckers.AC.Proofs3`: WP proofs for `ac_check_mode1`, `ac_check_bytes`, & `ModuleOk`

Completes the WP verification (`set_option framecalc.check true`, `<= std3`) of `ac_module`:
`ac_check_mode1`, `ac_check_bytes`, `acEnv`, and `acModule_ok : ModuleOk acEnv ac_module`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.GrindCheckers.AC

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC

private theorem toNat_shr2 (x : BitVec 64) : (x >>> (2 : BitVec 64)).toNat = x.toNat / 4 := by
  change x.toNat >>> 2 = x.toNat / 4
  rw [Nat.shiftRight_eq_div_pow]

private theorem toNat_shr4 (x : BitVec 64) : (x >>> (4 : BitVec 64)).toNat = x.toNat / 16 := by
  change x.toNat >>> 4 = x.toNat / 16
  rw [Nat.shiftRight_eq_div_pow]

private theorem toNat_mod4_of_and3 (x : BitVec 64) (h : x &&& 3 = 0) : x.toNat % 4 = 0 := by
  have h1 := congrArg BitVec.toNat h
  change x.toNat &&& (2 ^ 2 - 1) = 0 at h1
  rwa [Nat.and_two_pow_sub_one_eq_mod] at h1

private theorem toNat_mod16_of_and15 (x : BitVec 64) (h : x &&& 15 = 0) : x.toNat % 16 = 0 := by
  have h1 := congrArg BitVec.toNat h
  change x.toNat &&& (2 ^ 4 - 1) = 0 at h1
  rwa [Nat.and_two_pow_sub_one_eq_mod] at h1

private theorem mode1_finish_valid {ps : List (BitVec 32)} {pwords : BitVec 64}
    {va vb cur0 curF nb offs1 : List (BitVec 32)} {posEnd : Nat}
    (hps5 : 5 ≤ ps.length) (hpsLt : ps.length < 2 ^ 32)
    (hpwords : pwords.toNat = ps.length)
    (hp0 : ps[0]? = some (BitVec.ofNat 32 acMagic))
    (hp1 : ps[1]? = some 1#32)
    (hb1 : ¬ pwords.toNat ≤ ((5 : BitVec 64).toNat + (ps[16 / 4]'(by omega)).toNat) % 2 ^ 64)
    (hb2 : ¬ pwords.toNat <
      ((5 : BitVec 64).toNat + (ps[16 / 4]'(by omega)).toNat + (1 : BitVec 64).toNat +
        (ps[(5 + (ps[4]'(by omega)).toNat) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4]'(by
          have := BitVec.isLt (ps[4]'(by omega))
          have hb1' : ¬ pwords.toNat ≤ (5 + (ps[4]'(by omega)).toNat) % 2 ^ 64 := hb1
          rw [Nat.mod_eq_of_lt (by omega)] at hb1'; omega)).toNat) % 2 ^ 64)
    (hflA : rpnFlatRun (slice32 ps (5 : BitVec 64).toNat
      (BitVec.setWidth 64 (ps[16 / 4]'(by omega))).toNat) = some (1, va))
    (hflB : rpnFlatRun (slice32 ps
      ((5 : BitVec 64) + BitVec.setWidth 64 (ps[16 / 4]'(by omega)) + (1 : BitVec 64)).toNat
      (BitVec.setWidth 64
        (ps[((5#64 + BitVec.setWidth 64 (ps[4]'(by omega))) * 4#64).toNat / 4]'(by
          have := BitVec.isLt (ps[4]'(by omega))
          have hb1' : ¬ pwords.toNat ≤ (5 + (ps[4]'(by omega)).toNat) % 2 ^ 64 := hb1
          rw [Nat.mod_eq_of_lt (by omega)] at hb1'
          rw [BitVec.toNat_mul, BitVec.toNat_add, setWidth64_toNat_32]
          simp only [BitVec.toNat_ofNat]; omega))).toNat) = some (1, vb))
    (hscanRel : ScanHypsRel ps
      ((5 : BitVec 64) + BitVec.setWidth 64 (ps[16 / 4]'(by omega)) + (1 : BitVec 64) +
        BitVec.setWidth 64
          (ps[((5#64 + BitVec.setWidth 64 (ps[4]'(by omega))) * 4#64).toNat / 4]'(by
            have := BitVec.isLt (ps[4]'(by omega))
            have hb1' : ¬ pwords.toNat ≤ (5 + (ps[4]'(by omega)).toNat) % 2 ^ 64 := hb1
            rw [Nat.mod_eq_of_lt (by omega)] at hb1'
            rw [BitVec.toNat_mul, BitVec.toNat_add, setWidth64_toNat_32]
            simp only [BitVec.toNat_ofNat]; omega))).toNat
      posEnd (offs1.take (ps.getD 3 0#32).toNat))
    (hnHypsOffs : (ps.getD 3 0#32).toNat ≤ offs1.length)
    (hnCur0 : NormRel (ps[8 / 4]'(by omega)) cur0 va)
    (hchain : ChainStepsRel ps (ps.getD 2 0#32) (offs1.take (ps.getD 3 0#32).toNat) cur0 curF)
    (hnB : NormRel (ps[8 / 4]'(by omega)) nb vb)
    (heqFinal : curF = nb) :
    AcMode1Valid ps := by
  have hps2Get : ps.getD 2 0#32 = ps[2] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
  have hps3Get : ps.getD 3 0#32 = ps[3] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
  have hposR_lt : 5 + ps[4].toNat < ps.length := by
    have := BitVec.isLt ps[4]
    have hb1' : ¬ pwords.toNat ≤ (5 + ps[4].toNat) % 2 ^ 64 := hb1
    rw [Nat.mod_eq_of_lt (by omega)] at hb1'; omega
  have hrhsNatIdx :
      (5 + ps[4].toNat) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4 = 5 + ps[4].toNat := by omega
  have hendB_le : 5 + ps[4].toNat + 1 + ps[5 + ps[4].toNat].toNat ≤ ps.length := by
    have := BitVec.isLt ps[4]
    have := BitVec.isLt ps[5 + ps[4].toNat]
    rw [getElem_eq_idx2 ps _ hposR_lt hrhsNatIdx] at hb2
    change ¬ pwords.toNat < (5 + ps[4].toNat + 1 + ps[5 + ps[4].toNat].toNat) % 2 ^ 64 at hb2
    rw [Nat.mod_eq_of_lt (by omega)] at hb2; omega
  have hrhsPos : (5#64 + BitVec.setWidth 64 ps[4]).toNat = 5 + ps[4].toNat := by
    have := BitVec.isLt ps[4]
    rw [BitVec.toNat_add, setWidth64_toNat_32]; simp only [BitVec.toNat_ofNat]; omega
  have hrhsIdx : ((5#64 + BitVec.setWidth 64 ps[4]) * 4#64).toNat / 4 = 5 + ps[4].toNat := by
    rw [BitVec.toNat_mul, hrhsPos]; simp only [BitVec.toNat_ofNat]; omega
  have hflA' : ExprFlattensAt ps 4 va := by
    refine ⟨by omega, by omega, ?_⟩
    change rpnFlatRun (slice32 ps 5 (BitVec.setWidth 64 ps[4]).toNat) = _ at hflA
    rw [setWidth64_toNat_32] at hflA; exact hflA
  have hp1Pos :
      ((5 : BitVec 64) + BitVec.setWidth 64 ps[16 / 4] + (1 : BitVec 64)).toNat =
      5 + ps[4].toNat + 1 := by
    have := BitVec.isLt ps[4]
    change ((5#64 + BitVec.setWidth 64 ps[4]) + 1#64).toNat = _
    rw [BitVec.toNat_add, hrhsPos]; simp only [BitVec.toNat_ofNat]; omega
  have hflB' : ExprFlattensAt ps (5 + ps[4].toNat) vb := by
    refine ⟨hposR_lt, hendB_le, ?_⟩
    rw [hp1Pos, getElem_eq_idx2 ps _ hposR_lt hrhsIdx, setWidth64_toNat_32] at hflB
    exact hflB
  have hhypsStart :
      ((5 : BitVec 64) + BitVec.setWidth 64 ps[16 / 4] + (1 : BitVec 64) +
        BitVec.setWidth 64
          (ps[((5#64 + BitVec.setWidth 64 ps[4]) * 4#64).toNat / 4]'(by
            rw [hrhsIdx]; exact hposR_lt))).toNat =
      5 + ps[4].toNat + 1 + ps[5 + ps[4].toNat].toNat := by
    rw [getElem_eq_idx2 ps _ hposR_lt hrhsIdx]
    have := BitVec.isLt ps[4]
    have := BitVec.isLt ps[5 + ps[4].toNat]
    change (((5 : BitVec 64) + BitVec.setWidth 64 ps[16 / 4] + (1 : BitVec 64)) +
      BitVec.setWidth 64 ps[5 + ps[4].toNat]).toNat = _
    rw [BitVec.toNat_add, hp1Pos, setWidth64_toNat_32, Nat.mod_eq_of_lt (by omega)]
  rw [hhypsStart] at hscanRel
  rw [hps2Get, hps3Get] at hchain
  rw [hps3Get] at hscanRel hnHypsOffs
  have hp0g : ps[0]?.getD 0#32 = BitVec.ofNat 32 acMagic := by simp [hp0]
  have hp1g : ps[1]?.getD 0#32 = 1#32 := by simp [hp1]
  exact ⟨hpsLt, hps5, hp0g, hp1g, ps[2], ps[3], va, vb, cur0, curF, nb,
    offs1.take ps[3].toNat, posEnd,
    List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega),
    hflA', ⟨by omega, hflB', hposR_lt, hscanRel⟩,
    List.length_take_of_le hnHypsOffs, hnCur0, hchain, hnB, heqFinal⟩

/-- `ac_check_mode1` satisfies `mode1Spec`. -/
public theorem ac_check_mode1_wp (Γ : Env)
    (hScan : Γ.Has "ac_scan_hyps" scanHypsSpec)
    (hFlat : Γ.Has "ac_flatten_rpn" flattenRpnSpec)
    (hNorm : Γ.Has "ac_norm_seq" normSeqSpec)
    (hStep : Γ.Has "ac_step_mode1" stepMode1Spec)
    (hSeqEq : Γ.Has "ac_seq_eq" seqEqSpec) :
    ∀ xs m Q X, mode1Spec xs m Q X → Func.wp Γ ac_check_mode1_body xs m Q X := by
  rintro ⟨prob, pwords, cert, cwords, work, cap, ⟨⟩⟩ mem Q X
    ⟨ps, cs, s0, s1, s2, s3, R, hm, hpwords, hcwords, hps5, hpsLt, hcsLt,
      hs0, hs1, hs2, hs3, hcapLt, hp0, hp1, hQ⟩
  rw [← ptr_b_eq work cap hcapLt, ← ptr_tmp_eq work cap hcapLt,
    ← ptr_offs_eq work cap hcapLt] at hm
  have herr : ∀ (a' b' t' o' : List (BitVec 32)) (m' : Mem 64),
      a'.length = cap.toNat → b'.length = cap.toNat →
      t'.length = cap.toNat → o'.length = cap.toNat →
      (array (t := i32) prob ps ⋆ array (t := i32) cert cs ⋆
        array (t := i32) work a' ⋆
        array (t := i32) (work + cap * 4#64) b' ⋆
        array (t := i32) (work + 2#64 * cap * 4#64) t' ⋆
        array (t := i32) (work + 3#64 * cap * 4#64) o' ⋆ R) m' →
      Q (0#64, ()) m' := by
    intro a' b' t' o' m' ha hb ht ho hm'
    rw [ptr_b_eq work cap hcapLt, ptr_tmp_eq work cap hcapLt, ptr_offs_eq work cap hcapLt] at hm'
    exact hQ 0#64 a' b' t' o' m' ha hb ht ho (Or.inl rfl) hm' (fun h => absurd h (by decide))
  have hps2Get : ps.getD 2 0#32 = ps[2] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
  have hps3Get : ps.getD 3 0#32 = ps[3] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
  unfold Func.wp ac_check_mode1_body
  sym =>
    fsteps
    · tactic => exact herr s0 s1 s2 s3 mem hs0 hs1 hs2 hs3 hm
    · tactic => exact herr s0 s1 s2 s3 mem hs0 hs1 hs2 hs3 hm
    · tactic => exact herr s0 s1 s2 s3 mem hs0 hs1 hs2 hs3 hm
    · tactic => exact herr s0 s1 s2 s3 mem hs0 hs1 hs2 hs3 hm
    · tactic => exact herr s0 s1 s2 s3 mem hs0 hs1 hs2 hs3 hm
    · fcall hScan
      rename_i rScan offs1 ml1 hoffs1 hrScan01 hscanOk
      fsteps_nogrp
      · tactic =>
          exact herr s0 s1 s2 offs1 ml1 hs0 hs1 hs2 (hoffs1.trans hs3) (by framecalc using hm)
      · fcall hFlat
        rename_i curLen0 cur0 ml2 hcur0 hcur0Res
        fsteps_nogrp
        · tactic =>
            exact herr cur0 s1 s2 offs1 ml2 (hcur0.trans hs0) hs1 hs2 (hoffs1.trans hs3)
              (by framecalc using hm)
        · ftactic =>
            have hcsPos : 0 < cs.length := by
              have h1 := ‹¬ cwords.toNat < (1 : BitVec 64).toNat›
              change ¬ cwords.toNat < 1 at h1; omega
            have hrScan1 : rScan = 1#64 := by
              have hne0 : ¬ rScan = 0 := by assumption
              rcases hrScan01 with rfl | rfl
              · exact absurd rfl hne0
              · rfl
            obtain ⟨hnHypsCap, posEnd, hscanRel⟩ := hscanOk hrScan1
            obtain ⟨va, hcur0Gt, hcur0Le, hflA, hcur0Tk⟩ := hcur0Res hc
            change cur0.take curLen0.toNat = va at hcur0Tk
            sym =>
              fcall hNorm
              rename_i curLen1 cur1 tmp1 ml3 hcur1 htmp1 hcur1Ge hcur1Le hnCur0
              fsteps_nogrp
              ftactic =>
                rw [hcur0Tk] at hnCur0
                have hnHypsNat :
                    (BitVec.setWidth 64 ps[12 / 4]).toNat = (ps.getD 3 0#32).toNat := by
                  rw [hps3Get]; exact setWidth64_toNat_32 ps[3]
                rw [hnHypsNat] at hnHypsCap hscanRel
                have hnHypsOffs : (ps.getD 3 0#32).toNat ≤ offs1.length := by
                  rw [hoffs1]; exact hnHypsCap
                refine wp_loop_inv (ts := [i64, i64, i64])
                  (fun (curLen, cpos, s, ()) mlL => ∃ (curL candL tmpL : List (BitVec 32)),
                    curL.length = cap.toNat ∧ candL.length = cap.toNat ∧ tmpL.length = cap.toNat ∧
                    1 ≤ curLen.toNat ∧ curLen.toNat ≤ cap.toNat ∧
                    ChainStepsRel ps (ps.getD 2 0#32) (offs1.take (ps.getD 3 0#32).toNat)
                      (cur1.take curLen1.toNat) (curL.take curLen.toNat) ∧
                    (array (t := i32) prob ps ⋆ array (t := i32) cert cs ⋆
                      array (t := i32) work curL ⋆
                      array (t := i32) (work + BitVec.ofNat 64 (4 * cap.toNat)) candL ⋆
                      array (t := i32) (work + BitVec.ofNat 64 (8 * cap.toNat)) tmpL ⋆
                      array (t := i32) (work + BitVec.ofNat 64 (12 * cap.toNat)) offs1 ⋆ R) mlL)
                  (fun (_, _, s, ()) _ => (BitVec.setWidth 64 cs[0]).toNat - s.toNat)
                  (fun JL hJL => ?_) (fun JL (curLen, cpos, s, ()) mlL hiL ihL => ?_)
                · sym =>
                    fsteps
                    tactic =>
                      refine ⟨cur1, s1, tmp1, hcur1.trans (hcur0.trans hs0), hs1,
                        htmp1.trans hs2, hcur1Ge, by omega, ChainStepsRel.refl, ?_⟩
                      rw [← ptr_b_eq work cap hcapLt, ← ptr_tmp_eq work cap hcapLt,
                        ← ptr_offs_eq work cap hcapLt]
                      framecalc using hm
                · clear hm
                  rcases hiL with ⟨curL, candL, tmpL, hcurL, hcandL, htmpL, hcurGe, hcurLe,
                    hchain, hmlL⟩
                  rw [← ptr_b_eq work cap hcapLt, ← ptr_tmp_eq work cap hcapLt,
                    ← ptr_offs_eq work cap hcapLt] at hmlL
                  sym =>
                    fsteps
                    · tactic =>
                        exact herr curL candL tmpL offs1 mlL hcurL hcandL htmpL
                          (hoffs1.trans hs3) hmlL
                    · tactic =>
                        exact herr curL candL tmpL offs1 mlL hcurL hcandL htmpL
                          (hoffs1.trans hs3) hmlL
                    · tactic =>
                        exact herr curL candL tmpL offs1 mlL hcurL hcandL htmpL
                          (hoffs1.trans hs3) hmlL
                    · tactic =>
                        exact herr curL candL tmpL offs1 mlL hcurL hcandL htmpL
                          (hoffs1.trans hs3) hmlL
                    · tactic =>
                        exact herr curL candL tmpL offs1 mlL hcurL hcandL htmpL
                          (hoffs1.trans hs3) hmlL
                    · ftactic =>
                        have hsLt := ‹s.toNat < cs[0 / 4].toNat % 2 ^ 64›
                        have hcposLe := ‹¬ cwords.toNat < cpos.toNat›
                        have hcposRem4 :=
                          ‹¬ (2 ^ 64 - cpos.toNat + cwords.toNat) % 2 ^ 64 < (4 : BitVec 64).toNat›
                        have hcpos3 : cpos.toNat + 3 < cs.length := by
                          have hsub : (2 ^ 64 - cpos.toNat + cwords.toNat) % 2 ^ 64 =
                              cwords.toNat - cpos.toNat := by omega
                          change ¬ (2 ^ 64 - cpos.toNat + cwords.toNat) % 2 ^ 64 < 4 at hcposRem4
                          rw [hsub] at hcposRem4; omega
                        have hc2NatIdx :
                            (cpos.toNat + 2) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4 =
                            cpos.toNat + 2 := by omega
                        have hc3NatIdx :
                            (cpos.toNat + 3) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4 =
                            cpos.toNat + 3 := by omega
                        rw [getElem_eq_idx2 cs _ (by omega) hc2NatIdx] at hc
                        rw [getElem_eq_idx2 cs _ (by omega) hc3NatIdx] at hc
                        have hcEnd :
                            cpos.toNat + 4 + cs[cpos.toNat + 2].toNat +
                              cs[cpos.toNat + 3].toNat ≤ cs.length := by
                          have := BitVec.isLt cs[cpos.toNat + 2]
                          have := BitVec.isLt cs[cpos.toNat + 3]
                          change ¬ cwords.toNat <
                            (cpos.toNat + 4 + cs[cpos.toNat + 2].toNat +
                              cs[cpos.toNat + 3].toNat) % 2 ^ 64 at hc
                          rw [Nat.mod_eq_of_lt (by omega)] at hc; omega
                        have hcEndD :
                            cpos.toNat + 4 + (cs.getD (cpos.toNat + 2) 0#32).toNat +
                              (cs.getD (cpos.toNat + 3) 0#32).toNat ≤ cs.length := by
                          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
                            List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
                          exact hcEnd
                        rw [ptr_b_eq work cap hcapLt, ptr_tmp_eq work cap hcapLt,
                          ptr_offs_eq work cap hcapLt] at hmlL
                        sym =>
                          fcall hStep using hmlL
                          rename_i curNext cur2 cand2 tmp2 mlS hcur2 hcand2 htmp2 hstepRes
                          fsteps
                          · tactic =>
                              rw [← ptr_b_eq work cap hcapLt, ← ptr_tmp_eq work cap hcapLt,
                                ← ptr_offs_eq work cap hcapLt] at hm
                              exact herr cur2 cand2 tmp2 offs1 mlS hcur2 hcand2 htmp2
                                (hoffs1.trans hs3) (by framecalc using hm)
                          · tactic =>
                              have := BitVec.isLt cs[0]
                              change s.toNat < cs[0].toNat % 2 ^ 64 at hsLt
                              rw [setWidth64_toNat_32]
                              have hs1 : (s + 1).toNat = s.toNat + 1 := by bv_omega
                              omega
                          · tactic =>
                              obtain ⟨hcn1, hcnCap, hchStep⟩ := hstepRes hc
                              exact ⟨cur2, cand2, tmp2, hcur2, hcand2, htmp2, hcn1, hcnCap,
                                hchStep _ hchain, by framecalc using hm⟩
                    · fcall hFlat
                      rename_i rlen0 candF1 mlF1 hcandF1 hrlen0Res
                      fsteps_nogrp
                      · tactic =>
                          exact herr curL candF1 tmpL offs1 mlF1 hcurL
                            (hcandF1.trans hcandL) htmpL (hoffs1.trans hs3) (by framecalc using hm)
                      · ftactic =>
                          obtain ⟨vb, _, _, hflB, hcandF1Tk⟩ := hrlen0Res hc
                          change candF1.take rlen0.toNat = vb at hcandF1Tk
                          sym =>
                            fcall hNorm
                            rename_i rlen1 candF2 tmpF mlF2 hcandF2 htmpF _ _ hnB
                            fsteps
                            fcall hSeqEq
                            rename_i rFinal hrF01 hrFinalEq
                            fsteps
                            tactic =>
                              have hmFinal : (array (t := i32) prob ps ⋆ array (t := i32) cert cs ⋆
                                  array (t := i32) work curL ⋆
                                  array (t := i32) (work + BitVec.ofNat 64 (4 * cap.toNat)) candF2 ⋆
                                  array (t := i32) (work + BitVec.ofNat 64 (8 * cap.toNat)) tmpF ⋆
                                  array (t := i32) (work + BitVec.ofNat 64 (12 * cap.toNat)) offs1 ⋆
                                  R) mlF2 := by
                                rw [← ptr_b_eq work cap hcapLt, ← ptr_tmp_eq work cap hcapLt,
                                  ← ptr_offs_eq work cap hcapLt]
                                framecalc using hm
                              refine hQ rFinal curL candF2 tmpF offs1 mlF2 hcurL
                                (hcandF2.trans (hcandF1.trans hcandL)) (htmpF.trans htmpL)
                                (hoffs1.trans hs3) hrF01 hmFinal (fun hr1 => ?_)
                              rw [hcandF1Tk] at hnB
                              exact mode1_finish_valid hps5 hpsLt hpwords hp0 hp1
                                (by assumption) (by assumption) hflA hflB hscanRel hnHypsOffs
                                hnCur0 hchain hnB (hrFinalEq hr1)

/-! ## `ac_check_bytes` WP Proof & `ModuleOk` -/

private theorem check_bytes_setup {prob cert work plen clen wlen : BitVec 64}
    {pb cb wb : List UInt8} {R : Mem 64 → Prop} {mem : Mem 64}
    (hm : (bytes prob pb ⋆ bytes cert cb ⋆ bytes work wb ⋆ R) mem)
    (hplen : plen.toNat = pb.length) (hclen : clen.toNat = cb.length)
    (hwlen : wlen.toNat = wb.length)
    (hpbLt : pb.length < 2 ^ 60) (hcbLt : cb.length < 2 ^ 60) (hwbLt : wb.length < 2 ^ 60)
    (hpAlign : plen &&& 3 = 0) (hcAlign : clen &&& 3 = 0) (hwAlign : wlen &&& 15 = 0) :
    ∃ (ps cs s0 s1 s2 s3 : List (BitVec 32)),
      ps.length = (plen >>> (2 : BitVec 64)).toNat ∧ bytesOf (t := i32) ps = pb ∧
      cs.length = (clen >>> (2 : BitVec 64)).toNat ∧ bytesOf (t := i32) cs = cb ∧
      s0.length = (wlen >>> (4 : BitVec 64)).toNat ∧
      s1.length = (wlen >>> (4 : BitVec 64)).toNat ∧
      s2.length = (wlen >>> (4 : BitVec 64)).toNat ∧
      s3.length = (wlen >>> (4 : BitVec 64)).toNat ∧
      (array (t := i32) prob ps ⋆ array (t := i32) cert cs ⋆
        array (t := i32) work s0 ⋆
        array (t := i32) (work + BitVec.ofNat 64 (4 * (wlen >>> (4 : BitVec 64)).toNat)) s1 ⋆
        array (t := i32) (work + BitVec.ofNat 64 (8 * (wlen >>> (4 : BitVec 64)).toNat)) s2 ⋆
        array (t := i32) (work + BitVec.ofNat 64 (12 * (wlen >>> (4 : BitVec 64)).toNat)) s3 ⋆
        R) mem := by
  have hpMod := toNat_mod4_of_and3 plen hpAlign
  have hcMod := toNat_mod4_of_and3 clen hcAlign
  have hwMod := toNat_mod16_of_and15 wlen hwAlign
  have hpShr := toNat_shr2 plen
  have hcShr := toNat_shr2 clen
  have hwShr := toNat_shr4 wlen
  have hpDiv : pb.length = 4 * (plen >>> (2 : BitVec 64)).toNat := by omega
  have hcDiv : cb.length = 4 * (clen >>> (2 : BitVec 64)).toNat := by omega
  have hwDiv : wb.length = 4 * (4 * (wlen >>> (4 : BitVec 64)).toNat) := by omega
  obtain ⟨ps, hpsLen, hpsBytes⟩ := exists_words32 _ pb hpDiv
  obtain ⟨cs, hcsLen, hcsBytes⟩ := exists_words32 _ cb hcDiv
  obtain ⟨ws, hwsLen, hwsBytes⟩ := exists_words32 _ wb hwDiv
  obtain ⟨s0, s1, s2, s3, hs0, hs1, hs2, hs3, hsplit⟩ :=
    array32_split4 work ws (wlen >>> (4 : BitVec 64)).toNat hwsLen (by omega)
  rw [← hpsBytes, ← array32_eq_bytes prob ps (by omega),
    ← hcsBytes, ← array32_eq_bytes cert cs (by omega),
    ← hwsBytes, ← array32_eq_bytes work ws (by omega), hsplit] at hm
  exact ⟨ps, cs, s0, s1, s2, s3, hpsLen, hpsBytes, hcsLen, hcsBytes, hs0, hs1, hs2, hs3,
    by framecalc using hm⟩

/-- `ac_check_bytes` satisfies `checkBytesSpec`. -/
public theorem ac_check_bytes_wp (Γ : Env)
    (hMode0 : Γ.Has "ac_check_mode0" mode0Spec)
    (hMode1 : Γ.Has "ac_check_mode1" mode1Spec) :
    ∀ xs m Q X, checkBytesSpec xs m Q X → Func.wp Γ ac_check_bytes_body xs m Q X := by
  rintro ⟨prob, plen, cert, clen, work, wlen, ⟨⟩⟩ mem Q X
    ⟨pb, cb, wb, R, hm, hplen, hclen, hwlen, hpbLt, hcbLt, hwbLt, hQ⟩
  have herr0 : Q (0#64, ()) mem :=
    hQ 0#64 wb mem rfl (Or.inl rfl) hm (fun h => absurd h (by decide))
  by_cases hpAn : plen &&& 3#64 ≠ 0#64
  · unfold Func.wp ac_check_bytes_body
    sym =>
      fsteps
      tactic => exact herr0
  have hpA : plen &&& 3#64 = 0#64 := Classical.not_not.mp hpAn
  by_cases hcAn : clen &&& 3#64 ≠ 0#64
  · unfold Func.wp ac_check_bytes_body
    sym =>
      fsteps
      tactic => exact herr0
  have hcA : clen &&& 3#64 = 0#64 := Classical.not_not.mp hcAn
  by_cases hwAn : wlen &&& 15#64 ≠ 0#64
  · unfold Func.wp ac_check_bytes_body
    sym =>
      fsteps
      tactic => exact herr0
  have hwA : wlen &&& 15#64 = 0#64 := Classical.not_not.mp hwAn
  have hwMod := toNat_mod16_of_and15 wlen hwA
  have hwShr := toNat_shr4 wlen
  obtain ⟨ps, cs, s0, s1, s2, s3, hpsLen, hpsBytes, hcsLen, hcsBytes,
    hs0, hs1, hs2, hs3, hmSplit⟩ :=
    check_bytes_setup hm hplen hclen hwlen hpbLt hcbLt hwbLt hpA hcA hwA
  clear hm
  let capNat := (wlen >>> (4 : BitVec 64)).toNat
  have hcLt58 : cs.length < 2 ^ 58 := by
    have hd : cb.length = 4 * cs.length := by
      have hb := congrArg List.length hcsBytes
      have hbl : (bytesOf (t := i32) cs).length = 4 * cs.length := by
        simpa [Ty.bytes, Ty.size, i32] using bytesOf_length (t := i32) cs
      omega
    omega
  have hcapLt58 : capNat < 2 ^ 58 := by dsimp only [capNat]; omega
  have hw16Eq : 16 * capNat = wb.length := by dsimp only [capNat]; omega
  unfold Func.wp ac_check_bytes_body
  sym =>
    fsteps
    · tactic => exact herr0
    · tactic => exact herr0
    · tactic => exact herr0
    · tactic => exact herr0
    · tactic => exact herr0
    · tactic => exact herr0
    · tactic => exact herr0
    · ftactic =>
        have hp5 : 5 ≤ ps.length := by
          have h1 := ‹¬ (plen >>> 2).toNat < (5 : BitVec 64).toNat›
          change ¬ (plen >>> (2 : BitVec 64)).toNat < 5 at h1; omega
        have hpLt32 : ps.length < 2 ^ 32 := by
          have h1 := ‹¬ (1073741823 : BitVec 64).toNat < (plen >>> 2).toNat›
          change ¬ 1073741823 < (plen >>> (2 : BitVec 64)).toNat at h1; omega
        have hp0Opt : ps[0]? = some (BitVec.ofNat 32 acMagic) := by
          rw [List.getElem?_eq_getElem (by omega)]
          exact congrArg some ‹ps[0 / 4] = _›
        have hp1Opt0 : ps[1]? = some 0#32 := by
          rw [List.getElem?_eq_getElem (by omega)]
          exact congrArg some ‹ps[4 / 4] = _›
        have hp2Opt : ps[2]? = some ps[8 / 4] :=
          List.getElem?_eq_getElem (by omega)
        have hp3Opt0 : ps[3]? = some 0#32 := by
          rw [List.getElem?_eq_getElem (by omega)]
          exact congrArg some ‹ps[12 / 4] = _›
        sym =>
          fcall hMode0 using hmSplit
          rename_i r0 s0' s1' s2' s3' ml0 hs0' hs1' hs2' hs3' hr0_01 hvalid0
          fsteps
          tactic =>
            have hmJoin : (array (t := i32) work s0' ⋆
                array (t := i32) (work + BitVec.ofNat 64 (4 * capNat)) s1' ⋆
                array (t := i32) (work + BitVec.ofNat 64 (8 * capNat)) s2' ⋆
                array (t := i32) (work + BitVec.ofNat 64 (12 * capNat)) s3' ⋆
                (bytes prob pb ⋆ bytes cert cb ⋆ R)) ml0 := by
              rw [← hpsBytes, ← array32_eq_bytes prob ps (by omega),
                ← hcsBytes, ← array32_eq_bytes cert cs (by omega)]
              framecalc using hm
            obtain ⟨wb', hwb'Len, hmBytes⟩ :=
              array32_join4_to_bytes work s0' s1' s2' s3' capNat
                hs0' hs1' hs2' hs3' (by omega) hmJoin
            exact hQ r0 wb' ml0 (hwb'Len.trans hw16Eq) hr0_01 (by framecalc using hmBytes)
              (fun hr1 => ⟨ps, hpsBytes, Or.inl (hvalid0 hr1)⟩)
    · ftactic =>
        have hp5 : 5 ≤ ps.length := by
          have h1 := ‹¬ (plen >>> 2).toNat < (5 : BitVec 64).toNat›
          change ¬ (plen >>> (2 : BitVec 64)).toNat < 5 at h1; omega
        have hpLt32 : ps.length < 2 ^ 32 := by
          have h1 := ‹¬ (1073741823 : BitVec 64).toNat < (plen >>> 2).toNat›
          change ¬ 1073741823 < (plen >>> (2 : BitVec 64)).toNat at h1; omega
        have hp0Opt : ps[0]? = some (BitVec.ofNat 32 acMagic) := by
          rw [List.getElem?_eq_getElem (by omega)]
          exact congrArg some ‹ps[0 / 4] = _›
        have hp1Opt1 : ps[1]? = some 1#32 := by
          rw [List.getElem?_eq_getElem (by omega)]
          exact congrArg some ‹ps[4 / 4] = _›
        sym =>
          fcall hMode1 using hmSplit
          rename_i r1 s0' s1' s2' s3' ml1 hs0' hs1' hs2' hs3' hr1_01 hvalid1
          fsteps
          tactic =>
            have hmJoin : (array (t := i32) work s0' ⋆
                array (t := i32) (work + BitVec.ofNat 64 (4 * capNat)) s1' ⋆
                array (t := i32) (work + BitVec.ofNat 64 (8 * capNat)) s2' ⋆
                array (t := i32) (work + BitVec.ofNat 64 (12 * capNat)) s3' ⋆
                (bytes prob pb ⋆ bytes cert cb ⋆ R)) ml1 := by
              rw [← hpsBytes, ← array32_eq_bytes prob ps (by omega),
                ← hcsBytes, ← array32_eq_bytes cert cs (by omega)]
              framecalc using hm
            obtain ⟨wb', hwb'Len, hmBytes⟩ :=
              array32_join4_to_bytes work s0' s1' s2' s3' capNat
                hs0' hs1' hs2' hs3' (by omega) hmJoin
            exact hQ r1 wb' ml1 (hwb'Len.trans hw16Eq) hr1_01 (by framecalc using hmBytes)
              (fun hr1 => ⟨ps, hpsBytes, Or.inr (hvalid1 hr1)⟩)
    · tactic => exact herr0

/-- Contract environment binding all 15 functions of `ac_module`. -/
@[expose] public def acEnv : Env
  | "ac_copy_u32", [.bits 64, .bits 64, .bits 64], [.bits 64] => copySpec
  | "ac_flatten_rpn",
      [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] => flattenRpnSpec
  | "ac_erase0", [.bits 64, .bits 64], [.bits 64] => erase0Spec
  | "ac_merge_run",
      [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] => mergeRunSpec
  | "ac_merge_pass", [.bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] => mergePassSpec
  | "ac_sort_u32", [.bits 64, .bits 64, .bits 64], [.bits 64] => sortSpec
  | "ac_erase_dup", [.bits 64, .bits 64], [.bits 64] => eraseDupSpec
  | "ac_norm_seq", [.bits 64, .bits 64, .bits 64, .bits 32], [.bits 64] => normSeqSpec
  | "ac_seq_eq", [.bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] => seqEqSpec
  | "ac_scan_hyps",
      [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] => scanHypsSpec
  | "ac_build_framed",
      [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] => buildFramedSpec
  | "ac_check_mode0",
      [.bits 64, .bits 64, .bits 32, .bits 64, .bits 64], [.bits 64] => mode0Spec
  | "ac_step_mode1",
      [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] => stepMode1Spec
  | "ac_check_mode1",
      [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] => mode1Spec
  | "ac_check_bytes",
      [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] => checkBytesSpec
  | _, _, _ => fun _ _ _ _ => False

private theorem ac_module_acyclic : ac_module.checkAcyclic = true := by t_kernel_rfl

/-- Every function of `ac_module` is well formed and satisfies its contract. -/
public theorem acModule_ok : ModuleOk acEnv ac_module := by
  refine Module.moduleOk_of_checkAcyclic ac_module_acyclic (fun fn hfn => ?_)
    (fun fn hfn => ?_)
  · simp only [ac_module, ac_fns, List.mem_cons, List.not_mem_nil, or_false] at hfn
    rcases hfn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl
    · exact ac_copy_u32_wf
    · exact ac_flatten_rpn_wf
    · exact ac_erase0_wf
    · exact ac_merge_run_wf
    · exact ac_merge_pass_wf
    · exact ac_sort_u32_wf
    · exact ac_erase_dup_wf
    · exact ac_norm_seq_wf
    · exact ac_seq_eq_wf
    · exact ac_scan_hyps_wf
    · exact ac_build_framed_wf
    · exact ac_check_mode0_wf
    · exact ac_step_mode1_wf
    · exact ac_check_mode1_wf
    · exact ac_check_bytes_wf
  · simp only [ac_module, ac_fns, List.mem_cons, List.not_mem_nil, or_false] at hfn
    rcases hfn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl
    · exact ac_copy_u32_wp acEnv
    · exact ac_flatten_rpn_wp acEnv
    · exact ac_erase0_wp acEnv
    · exact ac_merge_run_wp acEnv
    · exact ac_merge_pass_wp acEnv (fun _ _ _ _ h => h)
    · exact ac_sort_u32_wp acEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
    · exact ac_erase_dup_wp acEnv
    · exact ac_norm_seq_wp acEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
    · exact ac_seq_eq_wp acEnv
    · exact ac_scan_hyps_wp acEnv
    · exact ac_build_framed_wp acEnv (fun _ _ _ _ h => h)
    · exact ac_check_mode0_wp acEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
    · exact ac_step_mode1_wp acEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
    · exact ac_check_mode1_wp acEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
        (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
    · exact ac_check_bytes_wp acEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)

end LeanQbe.T.Examples.GrindCheckers.AC
