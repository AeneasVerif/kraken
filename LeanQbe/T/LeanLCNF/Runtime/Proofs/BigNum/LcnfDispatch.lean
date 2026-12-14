/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
-- c0-scc: lcnf_nat_arith lcnf_nat_bits lcnf_nat_slow lcnf_int_op

public import LeanQbe.T.LeanLCNF.LcnfC0BigNum
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.LimbHelpers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.L2cHelpers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.L2dHelpers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.L2dHelpersBits
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.lcnf_nat_arith_ops
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNum
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNumMath
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.GrindAttr
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.RtHeap
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.HeadCore
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import Kraken.Mem
import Kraken.Separation

/-!
# LCNF Nat/Int Top-Level Dispatcher WP Proofs (`LcnfDispatch`)

Coalesces the 4 top-level `Nat` and `Int` runtime opcode dispatcher WP proofs (`lcnf_nat_arith`,
`lcnf_nat_bits`, `lcnf_nat_slow`, `lcnf_int_op`).

Zero `public section`, zero `public meta import`, zero legacy/hub imports, `framecalc.check = true`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum

open Std Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.C0Step
open LeanQbe.T.FC
open LeanQbe.T.ProofUtil
open scoped LeanQbe.T.FC
open LeanQbe.T.LeanLCNF
open LeanQbe.T.LeanLCNF.Runtime.Ref
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib

/-! ## 1. `lcnf_nat_arith` -/

/-- `Γ`-parametric WP soundness proof for `lcnf_nat_arith` against `lcnfNatArithSpec`. -/
public theorem lcnf_nat_arith_wp (Γ : Env)
    (hLen : Γ.Has "bn_nat_len" bnNatLenSpec)
    (hReq : Γ.Has "bn_require_scratch" bnRequireScratchSpec)
    (hLoad : Γ.Has "bn_load_nat" bnLoadNatSpec)
    (hAdd : Γ.Has "bn_add" bnAddSpec)
    (hCmp : Γ.Has "bn_cmp" bnCmpSpec)
    (hSub : Γ.Has "bn_sub" bnSubSpec)
    (hSubOne : Γ.Has "bn_sub_one" bnSubOneSpec)
    (hMul : Γ.Has "bn_mul" bnMulSpec)
    (hDivMod : Γ.Has "bn_divmod" bnDivModSpec)
    (hFrom : Γ.Has "bn_nat_from_limbs" bnNatFromLimbsSpec)
    (xs : Tup Val [i64, i64, i64, i64]) (m : Mem 64)
    (Q : Post [i64]) (X : XPost) (h : lcnfNatArithSpec xs m Q X) :
    Func.wp Γ lcnf_nat_arith.body xs m Q X := by
  rcases xs with ⟨rt, op, a, b, ⟨⟩⟩
  rcases h with ⟨st, scr, scrLimbs, objs, aVal, bVal, R, hwf, ha, hb_opt, hok, hm, hQ⟩
  dsimp only [Func.wp, lcnf_nat_arith, lcnf_nat_arith_body]
  c0_hsteps_nogrp
  · subst ‹op = 17#64›
    have ha_sm : aVal < 2 ^ 63 := by
      by_cases h : aVal < 2 ^ 63
      · exact h
      · exact absurd ((natRep_and_one_eq_zero_iff ha).mpr (by omega)) ‹¬ a &&& 1#64 = 0#64›
    have h0 : aVal = 0 := by
      have h := ‹a >>> 1 = 0#64›; rw [natRep_small_shr1_nat ha ha_sm] at h
      have hto := congrArg BitVec.toNat h
      rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hto
    subst h0
    exact hQ 1#64 st scrLimbs objs m (preservesMeta_refl _) (Nat.le_refl _) hwf
      ⟨rfl, fun _ ho => ho⟩ hm
  · subst ‹op = 17#64›
    have ha_sm : aVal < 2 ^ 63 := by
      by_cases h : aVal < 2 ^ 63
      · exact h
      · exact absurd ((natRep_and_one_eq_zero_iff ha).mpr (by omega)) ‹¬ a &&& 1#64 = 0#64›
    have ha0 : aVal ≠ 0 := fun h0 => by
      have h := ‹¬ a >>> 1 = 0#64›; rw [natRep_small_shr1_nat ha ha_sm, h0] at h; exact h rfl
    rw [natRep_small_shr1_nat ha ha_sm]
    have hsub : BitVec.ofNat 64 aVal - (1 : BitVec 64) = BitVec.ofNat 64 (aVal - 1) :=
      bv64_ofNat_sub_one (Nat.pos_of_ne_zero ha0) (by omega)
    have henc : ((BitVec.ofNat 64 (aVal - 1) <<< (1 : Nat)) ||| (1 : BitVec 64)) =
        BitVec.ofNat 64 (2 * (aVal - 1) + 1) := bv64_encodeNat (by omega)
    rw [hsub, henc]
    refine hQ _ st scrLimbs objs m (preservesMeta_refl _) (Nat.le_refl _) hwf
      ⟨?_, fun _ ho => ho⟩ hm
    simp [natArithRes, natRep, show aVal - 1 < 2 ^ 63 by omega]
  · subst ‹op = 17#64›
    have ha_big : 2 ^ 63 ≤ aVal := (natRep_and_one_eq_zero_iff ha).mp ‹a &&& 1#64 = 0#64›
    change aVal < 2 ^ 63 ∨ _ at hok
    rcases hok with hlt | ⟨hscr_need, halloc⟩
    · exact absurd hlt (by omega)
    rcases hwf with ⟨hb48, hrt64, hscr0, hscra, hscrlen, hscr64⟩
    have hna_max : limbLenNat aVal ≤ mpzMaxLimbs := limbLenNat_le_max_of_natRep ha
    have hna_lt64 : limbLenNat aVal < 2 ^ 64 := by unfold mpzMaxLimbs at hna_max; omega
    have hna_pos : 0 < limbLenNat aVal := limbLenNat_pos_iff.mpr (by omega)
    have hwf' : BigNumRtWf rt st scr scrLimbs := ⟨hb48, hrt64, hscr0, hscra, hscrlen, hscr64⟩
    apply bn_nat_len_rt_call_wp Γ hLen ha hm
    apply wp_join_group (fun _ _ => False) (fun _ _ _ hf => False.elim hf)
    intro _ _
    c0_hsteps_nogrp
    · rw [Nat.mod_eq_of_lt hna_lt64,
          show (33554429 : BitVec 64).toNat = 33554429 from rfl] at hc
      unfold mpzMaxLimbs at hna_max; omega
    · have hneed_nat : ((2 : BitVec 64) * BitVec.ofNat 64 (limbLenNat aVal)).toNat =
          2 * limbLenNat aVal := by
        rw [BitVec.toNat_mul, show (2 : BitVec 64).toNat = 2 from rfl, BitVec.toNat_ofNat]
        unfold mpzMaxLimbs at hna_max; omega
      apply bn_require_scratch_rt_call_wp Γ hReq hwf' (by rw [hneed_nat]; exact hscr_need) hm
      have hna_le_scr : limbLenNat aVal ≤ scrLimbs.length := by omega
      have hm_split := hm
      dsimp only [bigNumRtInv] at hm_split
      rw [array64_split_len (k := limbLenNat aVal) hna_le_scr] at hm_split
      apply bn_load_nat_call_wp Γ hLoad (dstXs := scrLimbs.take (limbLenNat aVal))
        (R := rtC0Inv rt st ⋆ cell64 (rt + 33672#64) scr ⋆
          cell64 (rt + 33680#64) (BitVec.ofNat 64 scrLimbs.length) ⋆
          array64 (scr + BitVec.ofNat 64 (8 * limbLenNat aVal))
            (scrLimbs.drop (limbLenNat aVal)) ⋆ R)
        ha (by rw [List.length_take_of_le hna_le_scr]; exact Nat.le_refl _)
        (by fperm hm_split)
      intro scrA' m1 hlenA hvalA _ hm1
      c0_hsteps_nogrp
      have hna_bv : (BitVec.ofNat 64 (limbLenNat aVal)).toNat = limbLenNat aVal := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hna_lt64]
      have hna_leA' : (BitVec.ofNat 64 (limbLenNat aVal)).toNat ≤ scrA'.length := by
        rw [hna_bv, hlenA, List.length_take_of_le hna_le_scr]; exact Nat.le_refl _
      have hna_leOut : (BitVec.ofNat 64 (limbLenNat aVal)).toNat ≤
          (scrLimbs.drop (limbLenNat aVal)).length := by
        rw [List.length_drop, hna_bv]; omega
      have haVal_take : limbsVal (scrA'.take (BitVec.ofNat 64 (limbLenNat aVal)).toNat) = aVal := by
        rwa [hna_bv]
      have h8mul := bv64_mul8_of_lt (limbLenNat aVal) (by unfold mpzMaxLimbs at hna_max; omega)
      rw [h8mul]
      apply bn_sub_one_call_wp Γ hSubOne (aXs := scrA') (outXs := scrLimbs.drop (limbLenNat aVal))
        (R := rtC0Inv rt st ⋆ cell64 (rt + 33672#64) scr ⋆
          cell64 (rt + 33680#64) (BitVec.ofNat 64 scrLimbs.length) ⋆ lcnfHeap objs ⋆ R)
        hna_leA' hna_leOut (Or.inr (by rw [haVal_take]; omega)) (by fperm hm1)
      intro outXs' m2
      dsimp only
      intro hlenOut htlOut hvalOut hm2
      c0_hsteps_nogrp
      rw [haVal_take] at htlOut hvalOut ⊢
      have htl_max : limbLenNat (aVal - 1) ≤ mpzMaxLimbs :=
        Nat.le_trans (limbLenNat_mono (Nat.sub_le aVal 1)) hna_max
      have htl_bv : (BitVec.ofNat 64 (limbLenNat (aVal - 1))).toNat = limbLenNat (aVal - 1) := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold mpzMaxLimbs at htl_max; omega)]
      have hvalOut' : limbsVal (outXs'.take (BitVec.ofNat 64 (limbLenNat (aVal - 1))).toNat) =
          aVal - 1 := by rwa [htl_bv]
      have htrimOut :
          trimLenLoop outXs' (BitVec.ofNat 64 (limbLenNat (aVal - 1))).toNat =
            limbLenNat (aVal - 1) := by
        rw [htl_bv, ← limbLenNat_trimLenLoop (by rw [hlenOut]; exact htlOut), hvalOut]
      have htl_leOut : (BitVec.ofNat 64 (limbLenNat (aVal - 1))).toNat ≤ outXs'.length := by
        rw [htl_bv, hlenOut]; exact htlOut
      have h8mul_r : BitVec.ofNat 64 (limbLenNat aVal) * (8 : BitVec 64) =
          BitVec.ofNat 64 (limbLenNat aVal * 8) := by
        rw [BitVec.mul_comm, h8mul, Nat.mul_comm]
      try rw [Nat.mul_comm 8 (limbLenNat aVal)] at hm2
      try rw [← h8mul_r] at hm2
      apply bn_nat_from_limbs_call_wp Γ hFrom (bufXs := outXs') (objs := objs)
        (R := cell64 (rt + 33672#64) scr ⋆
          cell64 (rt + 33680#64) (BitVec.ofNat 64 scrLimbs.length) ⋆ array64 scr scrA' ⋆ R)
        htl_leOut (by rw [htl_bv]; exact htl_max) hb48
        (fun hge => by rw [hvalOut'] at hge; rw [htrimOut]; exact halloc hge)
        (by framecalc using hm2)
      intro p st' objs' m3 hmst hrem hb' hrep hsm hbg hm3
      rw [wp_ret]
      have hlenA' : scrA'.length = limbLenNat aVal := by
        rw [hlenA, List.length_take_of_le hna_le_scr]
      have hlenTot : (scrA' ++ outXs').length = scrLimbs.length := by
        rw [List.length_append, hlenA', hlenOut, List.length_drop]; omega
      have hm3' : (bigNumRtInv rt st' scr (scrA' ++ outXs') ⋆ lcnfHeap objs' ⋆ R) m3 := by
        dsimp only [bigNumRtInv]
        rw [h8mul, Nat.mul_comm 8 (limbLenNat aVal)] at hm3
        rw [hlenTot, array64_append, hlenA']
        framecalc using hm3
      rw [hvalOut'] at hrep hsm hbg
      exact hQ p st' (scrA' ++ outXs') objs' m3 hmst hrem
        (BigNumRtWf.with_state_len hwf' hb' hlenTot)
        ⟨hrep, objs_mem_of_from_limbs hsm hbg⟩ hm3'
  · have h17 : op ≠ 17#64 := ‹_›
    have h17n : op.toNat ≠ 17 := fun h => h17 (BitVec.eq_of_toNat_eq (by simpa using h))
    have hb : natRep b bVal objs := hb_opt.elim (fun h => absurd h h17n) id
    have hneed : 2 * (limbLenNat aVal + limbLenNat bVal) + 2 ≤ scrLimbs.length := by
      have hok' := hok
      dsimp only [natArithOk] at hok'
      simp only [h17n, ↓reduceIte] at hok'
      split at hok'
      · exact hok'.1
      · split at hok'
        · exact hok'
        · exact False.elim hok'
    have hop18 : op.toNat ∈ [1, 2, 3, 4, 5, 6, 7, 8] := by
      have hok' := hok
      dsimp only [natArithOk] at hok'
      simp only [h17n, ↓reduceIte] at hok'
      split at hok' <;> rename_i h15
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h15 ⊢; omega
      · split at hok' <;> rename_i h68
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h68 ⊢; omega
        · exact False.elim hok'
    rcases hwf with ⟨hb48, hrt64, hscr0, hscra, hscrlen, hscr64⟩
    have hwf' : BigNumRtWf rt st scr scrLimbs := ⟨hb48, hrt64, hscr0, hscra, hscrlen, hscr64⟩
    have hna_max : limbLenNat aVal ≤ mpzMaxLimbs := limbLenNat_le_max_of_natRep ha
    have hnb_max : limbLenNat bVal ≤ mpzMaxLimbs := limbLenNat_le_max_of_natRep hb
    apply bn_nat_len_rt_call_wp Γ hLen ha hm
    apply bn_nat_len_rt_call_wp Γ hLen hb hm
    apply wp_join_group (fun _ _ => False) (fun _ _ _ hf => False.elim hf)
    intro _ _
    c0_hsteps_nogrp
    · rw [Nat.mod_eq_of_lt (by unfold mpzMaxLimbs at hna_max; omega : limbLenNat aVal < 2 ^ 64),
          show (33554429 : BitVec 64).toNat = 33554429 from rfl] at hc
      unfold mpzMaxLimbs at hna_max; omega
    · rw [Nat.mod_eq_of_lt (by unfold mpzMaxLimbs at hnb_max; omega : limbLenNat bVal < 2 ^ 64),
          show (33554429 : BitVec 64).toNat = 33554429 from rfl] at hc
      unfold mpzMaxLimbs at hnb_max; omega
    · apply wp_join_group (fun _ m' => m' = m)
      · intro _ _ m' hm'
        subst hm'
        simp only [Blocks.get_here]
        c0_hsteps_nogrp
        have hna_bv : (BitVec.ofNat 64 (limbLenNat aVal)).toNat = limbLenNat aVal := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold mpzMaxLimbs at hna_max; omega)]
        have hnb_bv : (BitVec.ofNat 64 (limbLenNat bVal)).toNat = limbLenNat bVal := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold mpzMaxLimbs at hnb_max; omega)]
        have hneed_bv :
            ((2 : BitVec 64) * (BitVec.ofNat 64 (limbLenNat aVal) +
              BitVec.ofNat 64 (limbLenNat bVal)) + (2 : BitVec 64)).toNat =
            2 * (limbLenNat aVal + limbLenNat bVal) + 2 := by
          rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_add, hna_bv, hnb_bv]
          have hlt : 2 * (limbLenNat aVal + limbLenNat bVal) + 2 < 2 ^ 64 := by
            unfold mpzMaxLimbs at hna_max hnb_max; omega
          simp [Nat.mod_eq_of_lt (by omega : 2 * (limbLenNat aVal + limbLenNat bVal) < 2 ^ 64),
            Nat.mod_eq_of_lt hlt]
        apply bn_require_scratch_rt_call_wp Γ hReq hwf' (by rw [hneed_bv]; exact hneed) hm
        c0_hsteps_nogrp
        have h8a := bv64_mul8_of_lt (limbLenNat aVal) (by unfold mpzMaxLimbs at hna_max; omega)
        have hadd_ab : BitVec.ofNat 64 (limbLenNat aVal) + BitVec.ofNat 64 (limbLenNat bVal) =
            BitVec.ofNat 64 (limbLenNat aVal + limbLenNat bVal) :=
          (BitVec.ofNat_add (limbLenNat aVal) (limbLenNat bVal)).symm
        have h8ab := bv64_mul8_of_lt (limbLenNat aVal + limbLenNat bVal)
          (by unfold mpzMaxLimbs at hna_max hnb_max; omega)
        rw [h8a, hadd_ab, h8ab]
        have hna_le_scr : limbLenNat aVal ≤ scrLimbs.length := by omega
        have hnb_le_rest : limbLenNat bVal ≤ (scrLimbs.drop (limbLenNat aVal)).length := by
          rw [List.length_drop]; omega
        have hm_split := hm
        dsimp only [bigNumRtInv] at hm_split
        rw [array64_split_len hna_le_scr,
          array64_split_len (a := scr + BitVec.ofNat 64 (8 * limbLenNat aVal)) hnb_le_rest,
          List.drop_drop, BitVec.add_assoc, ← BitVec.ofNat_add, ← Nat.mul_add] at hm_split
        apply bn_load_nat_call_wp Γ hLoad (dstXs := scrLimbs.take (limbLenNat aVal))
          (R := rtC0Inv rt st ⋆ cell64 (rt + 33672#64) scr ⋆
            cell64 (rt + 33680#64) (BitVec.ofNat 64 scrLimbs.length) ⋆
            array64 (scr + BitVec.ofNat 64 (8 * limbLenNat aVal))
              ((scrLimbs.drop (limbLenNat aVal)).take (limbLenNat bVal)) ⋆
            array64 (scr + BitVec.ofNat 64 (8 * (limbLenNat aVal + limbLenNat bVal)))
              (scrLimbs.drop (limbLenNat aVal + limbLenNat bVal)) ⋆ R)
          ha (by rw [List.length_take_of_le hna_le_scr]; exact Nat.le_refl _)
          (by fperm hm_split)
        intro scrA' m1 hlenA hvalA _ hm1
        apply bn_load_nat_call_wp Γ hLoad
          (dstXs := (scrLimbs.drop (limbLenNat aVal)).take (limbLenNat bVal))
          (R := rtC0Inv rt st ⋆ cell64 (rt + 33672#64) scr ⋆
            cell64 (rt + 33680#64) (BitVec.ofNat 64 scrLimbs.length) ⋆ array64 scr scrA' ⋆
            array64 (scr + BitVec.ofNat 64 (8 * (limbLenNat aVal + limbLenNat bVal)))
              (scrLimbs.drop (limbLenNat aVal + limbLenNat bVal)) ⋆ R)
          hb (by rw [List.length_take_of_le hnb_le_rest]; exact Nat.le_refl _)
          (by fperm hm1)
        intro scrB' m2 hlenB hvalB _ hm2
        have hlenA' : scrA'.length = limbLenNat aVal := by
          rw [hlenA, List.length_take_of_le hna_le_scr]
        have hlenB' : scrB'.length = limbLenNat bVal := by
          rw [hlenB, List.length_take_of_le hnb_le_rest]
        have hlenTot : scrA'.length + scrB'.length +
            (scrLimbs.drop (limbLenNat aVal + limbLenNat bVal)).length = scrLimbs.length := by
          rw [hlenA', hlenB', List.length_drop]; omega
        exact lcnf_nat_arith_op123_wp hAdd hCmp hSub hMul hDivMod hFrom rt op aVal bVal st scr
          scrLimbs scrA' scrB' (scrLimbs.drop (limbLenNat aVal + limbLenNat bVal)) objs R m2 Q X
          hwf' hop18 hlenA' hlenB' hvalA hvalB hlenTot hneed hna_max hnb_max hok
          (by fperm hm2) hQ
      · intro _ hJs
        c0_hsteps_nogrp
        · exact hJs (BitVec.ofNat 64 (limbLenNat aVal), ()) m rfl
        · exact hJs (BitVec.ofNat 64 (limbLenNat bVal), ()) m rfl

/-! ## 2. `lcnf_nat_bits` -/

private theorem lcnfNatBits_bw_helper (Γ : Env)
    (hRequireScratch : Γ.Has "bn_require_scratch" bnRequireScratchSpec)
    (hNatFromLimbs : Γ.Has "bn_nat_from_limbs" bnNatFromLimbsSpec)
    (hNatLen : Γ.Has "bn_nat_len" bnNatLenSpec)
    (hLoadNat : Γ.Has "bn_load_nat" bnLoadNatSpec)
    (hBitwise : Γ.Has "bn_bitwise" bnBitwiseSpec)
    (rt op a b : Val i64) (m : Mem 64)
    (Q : Post [i64]) (X : XPost) (st : RtC0State) (scr : BitVec 64)
    (scrLimbs : List (BitVec 64)) (objs : List LcnfObj) (aVal : Nat) (R : Mem 64 → Prop)
    (hop : op.toNat = 10 ∨ op.toNat = 11 ∨ op.toNat = 12)
    (hWf : BigNumRtWf rt st scr scrLimbs)
    (ha : natRep a aVal objs) (hOk : natBitsOk op.toNat aVal b objs scrLimbs.length st)
    (hm : (bigNumRtInv rt st scr scrLimbs ⋆ lcnfHeap objs ⋆ R) m)
    (hPost : ∀ (res : BitVec 64) (st' : RtC0State) (scrLimbs' : List (BitVec 64))
        (objs' : List LcnfObj) (m' : Mem 64),
        st'.PreservesMeta st → st'.rem ≤ st.rem → BigNumRtWf rt st' scr scrLimbs' →
        natBitsPost op.toNat aVal b res objs objs' →
        (bigNumRtInv rt st' scr scrLimbs' ⋆ lcnfHeap objs' ⋆ R) m' → Q (res, ()) m') :
    Func.wp Γ lcnf_nat_bits.body (rt, op, a, b, ()) m Q X := by
  have hopNe : op ≠ 13#64 ∧ op ≠ 14#64 ∧ op ≠ 19#64 ∧ op ≠ 9#64 ∧ op ≠ 15#64 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;>
      (have hv := congrArg BitVec.toNat h
       simp [BitVec.toNat_ofNat] at hv
       rcases hop with hop' | hop' | hop' <;> omega)
  let resVal (bVal : Nat) : Nat :=
    if op.toNat = 10 then aVal.land bVal else if op.toNat = 11 then aVal.lor bVal else
      aVal.xor bVal
  dsimp only [natBitsOk] at hOk
  have hOk' : ∃ bVal, natRep b bVal objs ∧
      limbLenNat aVal + limbLenNat bVal + max (limbLenNat aVal) (limbLenNat bVal) + 1 ≤
        scrLimbs.length ∧
      (2 ^ 63 ≤ resVal bVal → canAllocBytes st (16 + 8 * limbLenNat (resVal bVal))) := by
    rcases hop with h | h | h <;> rw [h] at hOk <;> simpa [resVal, h] using hOk
  rcases hOk' with ⟨bVal, hb, hscrLe, hcanAlloc⟩
  have hnaMax : limbLenNat aVal ≤ mpzMaxLimbs := limbLenNat_le_max_of_natRep ha
  have hnbMax : limbLenNat bVal ≤ mpzMaxLimbs := limbLenNat_le_max_of_natRep hb
  have hmpz : mpzMaxLimbs = 33554429 := rfl
  have hbwOp : op - 10 = 0#64 ∨ op - 10 = 1#64 ∨ op - 10 = 2#64 := by
    rcases hop with h | h | h
    · left; have hOp : op = 10#64 := BitVec.eq_of_toNat_eq (by simpa using h); rw [hOp]; decide
    · right; left
      have hOp : op = 11#64 := BitVec.eq_of_toNat_eq (by simpa using h); rw [hOp]; decide
    · right; right
      have hOp : op = 12#64 := BitVec.eq_of_toNat_eq (by simpa using h); rw [hOp]; decide
  have hresEq : (if op - 10 = 0#64 then aVal.land bVal
      else if op - 10 = 1#64 then aVal.lor bVal else aVal.xor bVal) = resVal bVal := by
    rcases hop with h | h | h
    · have hOp : op = 10#64 := BitVec.eq_of_toNat_eq (by simpa using h); simp [resVal, hOp]
    · have hOp : op = 11#64 := BitVec.eq_of_toNat_eq (by simpa using h); simp [resVal, hOp]
    · have hOp : op = 12#64 := BitVec.eq_of_toNat_eq (by simpa using h); simp [resVal, hOp]
  have htnMax : limbLenNat (resVal bVal) ≤ mpzMaxLimbs := by
    rcases hop with h | h | h
    · have h10 : resVal bVal = aVal.land bVal := by simp [resVal, h]
      rw [h10]; have := limbLenNat_land_le aVal bVal; omega
    · have h11 : resVal bVal = aVal.lor bVal := by simp [resVal, h]
      rw [h11]; have := limbLenNat_lor_le aVal bVal; omega
    · have h12 : resVal bVal = aVal.xor bVal := by simp [resVal, h]
      rw [h12]; have := limbLenNat_xor_le aVal bVal; omega
  dsimp only [Func.wp, lcnf_nat_bits, lcnf_nat_bits_body]
  sym =>
    fsteps_nogrp
    fcall hNatLen
    fsteps_nogrp
    fcall hNatLen
    fsteps_nogrp
    ftactic =>
      apply wp_join_group (P := fun (_ : PUnit) m1 => m1 = m ∧ False) (fun _ _ _ ⟨_, hf⟩ => hf.elim)
      intro _ _
      sym =>
        fsteps_nogrp
        ftactic =>
          apply wp_join_group (P := fun (mx : BitVec 64 × PUnit) m1 =>
            m1 = m ∧ mx.1 = BitVec.ofNat 64 (max (limbLenNat aVal) (limbLenNat bVal)))
          · rintro _ ⟨mx, ⟨⟩⟩ m1 ⟨hmEq, hmx⟩
            rw [hmEq]; dsimp only at hmx; subst hmx
            have hneedEq : (BitVec.ofNat 64 (limbLenNat aVal) +
                BitVec.ofNat 64 (limbLenNat bVal) +
                BitVec.ofNat 64 (max (limbLenNat aVal) (limbLenNat bVal)) + 1).toNat =
                limbLenNat aVal + limbLenNat bVal +
                  max (limbLenNat aVal) (limbLenNat bVal) + 1 := by
              simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
                show (1 : BitVec 64).toNat = 1 by decide]
              rw [Nat.mod_eq_of_lt (by omega : limbLenNat aVal < 2 ^ 64),
                Nat.mod_eq_of_lt (by omega : limbLenNat bVal < 2 ^ 64),
                Nat.mod_eq_of_lt (by omega : max (limbLenNat aVal) (limbLenNat bVal) < 2 ^ 64),
                Nat.mod_eq_of_lt (by omega : limbLenNat aVal + limbLenNat bVal < 2 ^ 64),
                Nat.mod_eq_of_lt (by omega : limbLenNat aVal + limbLenNat bVal +
                  max (limbLenNat aVal) (limbLenNat bVal) < 2 ^ 64),
                Nat.mod_eq_of_lt (by omega : limbLenNat aVal + limbLenNat bVal +
                  max (limbLenNat aVal) (limbLenNat bVal) + 1 < 2 ^ 64)]
            rw [bigNumRtInv_eq] at hm
            have hscrNe : scr ≠ 0#64 := hWf.2.2.1
            have hcapToNat : (BitVec.ofNat 64 scrLimbs.length).toNat = scrLimbs.length := by
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hWf.2.2.2.2.1]
            sym =>
              fsteps_nogrp
              fcall hRequireScratch
              ftactic =>
                have hsplit := array64_split3 scr scrLimbs
                  (limbLenNat aVal) (limbLenNat bVal) (by omega)
                let xs1 := scrLimbs.take (limbLenNat aVal)
                let xs2 := (scrLimbs.drop (limbLenNat aVal)).take (limbLenNat bVal)
                let xs3 := scrLimbs.drop (limbLenNat aVal + limbLenNat bVal)
                have hlen1 : xs1.length = limbLenNat aVal := by
                  simp only [xs1, List.length_take]; omega
                have hlen2 : xs2.length = limbLenNat bVal := by
                  simp only [xs2, List.length_take, List.length_drop]; omega
                have hlen3 : xs3.length =
                    scrLimbs.length - (limbLenNat aVal + limbLenNat bVal) := List.length_drop
                replace hm : (lcnfHeap objs ⋆ array64 scr xs1 ⋆
                    (rtC0Inv rt st ⋆ cell64 (rt + 33672#64) scr ⋆
                      cell64 (rt + 33680#64) (BitVec.ofNat 64 scrLimbs.length) ⋆
                      array64 (scr + BitVec.ofNat 64 (8 * limbLenNat aVal)) xs2 ⋆
                      array64 (scr + BitVec.ofNat 64
                        (8 * (limbLenNat aVal + limbLenNat bVal))) xs3 ⋆ R)) m := by
                  rw [hsplit] at hm; framecalc using hm
                sym =>
                  fsteps_nogrp
                  fcall hLoadNat
                  fsteps_nogrp
                  ftactic =>
                    rename_i xs1' m1 hxs1Len hloadValA _
                    have hptr2 : scr + 8#64 * BitVec.ofNat 64 (limbLenNat aVal) =
                        scr + BitVec.ofNat 64 (8 * limbLenNat aVal) :=
                      bv64_add_8_mul scr (limbLenNat aVal)
                    have h8 : (8#64 : BitVec 64) = 8 := rfl
                    replace hm : (lcnfHeap objs ⋆
                        array64 (scr + 8#64 * BitVec.ofNat 64 (limbLenNat aVal)) xs2 ⋆
                        (array64 scr xs1' ⋆ rtC0Inv rt st ⋆ cell64 (rt + 33672#64) scr ⋆
                          cell64 (rt + 33680#64) (BitVec.ofNat 64 scrLimbs.length) ⋆
                          array64 (scr + BitVec.ofNat 64
                            (8 * (limbLenNat aVal + limbLenNat bVal))) xs3 ⋆ R)) m1 := by
                      rw [hptr2]; framecalc using hm
                    sym =>
                      fcall hLoadNat
                      fsteps_nogrp
                      ftactic =>
                        rename_i xs2' m2 hxs2Len hloadValB _
                        have hptr3 : scr + 8#64 * (BitVec.ofNat 64 (limbLenNat aVal) +
                            BitVec.ofNat 64 (limbLenNat bVal)) =
                            scr + BitVec.ofNat 64 (8 * (limbLenNat aVal + limbLenNat bVal)) := by
                          rw [(BitVec.ofNat_add (limbLenNat aVal) (limbLenNat bVal)).symm]
                          exact bv64_add_8_mul scr (limbLenNat aVal + limbLenNat bVal)
                        replace hm : (array64 scr xs1' ⋆
                            array64 (scr + 8#64 * BitVec.ofNat 64 (limbLenNat aVal)) xs2' ⋆
                            array64 (scr + 8#64 * (BitVec.ofNat 64 (limbLenNat aVal) +
                              BitVec.ofNat 64 (limbLenNat bVal))) xs3 ⋆
                            (lcnfHeap objs ⋆ rtC0Inv rt st ⋆ cell64 (rt + 33672#64) scr ⋆
                              cell64 (rt + 33680#64) (BitVec.ofNat 64 scrLimbs.length) ⋆ R)) m2 :=
                          by rw [hptr3]; framecalc using hm
                        rw [h8] at hm
                        apply wp_call_of
                        apply hBitwise
                        dsimp only [vals, Arg.val]
                        refine ⟨xs1', xs2', xs3,
                          (lcnfHeap objs ⋆ rtC0Inv rt st ⋆ cell64 (rt + 33672#64) scr ⋆
                            cell64 (rt + 33680#64) (BitVec.ofNat 64 scrLimbs.length) ⋆ R),
                          hbwOp, ?_, ?_, ?_, hm, ?_⟩
                        · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
                        · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
                        · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
                            BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                          by_cases h0 : op - 10 = 0#64 <;>
                            simp only [h0, ↓reduceIte] <;> omega
                        · intro xs3' m3 hxs3Len htnLe hbwVal hm3
                          have hnaToNat : (BitVec.ofNat 64 (limbLenNat aVal)).toNat =
                              limbLenNat aVal := by
                            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                          have hnbToNat : (BitVec.ofNat 64 (limbLenNat bVal)).toNat =
                              limbLenNat bVal := by
                            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                          have hvalBw : (if op - 10 = 0#64 then
                                (limbsVal (List.take
                                  (BitVec.ofNat 64 (limbLenNat aVal)).toNat xs1')).land
                                  (limbsVal (List.take
                                    (BitVec.ofNat 64 (limbLenNat bVal)).toNat xs2'))
                              else if op - 10 = 1#64 then
                                (limbsVal (List.take
                                  (BitVec.ofNat 64 (limbLenNat aVal)).toNat xs1')).lor
                                  (limbsVal (List.take
                                    (BitVec.ofNat 64 (limbLenNat bVal)).toNat xs2'))
                              else
                                (limbsVal (List.take
                                  (BitVec.ofNat 64 (limbLenNat aVal)).toNat xs1')).xor
                                  (limbsVal (List.take
                                    (BitVec.ofNat 64 (limbLenNat bVal)).toNat xs2'))) =
                              resVal bVal := by
                            rw [hnaToNat, hnbToNat, hloadValA, hloadValB]; exact hresEq
                          have hm3' : (rtC0Inv rt st ⋆
                              array64 (scr + 8 * (BitVec.ofNat 64 (limbLenNat aVal) +
                                BitVec.ofNat 64 (limbLenNat bVal))) xs3' ⋆
                              lcnfHeap objs ⋆
                              (array64 scr xs1' ⋆
                                array64 (scr + 8 * BitVec.ofNat 64 (limbLenNat aVal)) xs2' ⋆
                                cell64 (rt + 33672#64) scr ⋆
                                cell64 (rt + 33680#64) (BitVec.ofNat 64 scrLimbs.length) ⋆
                                R)) m3 := by framecalc using hm3
                          rw [hvalBw]
                          apply wp_call_of
                          apply hNatFromLimbs
                          dsimp only [vals, Arg.val]
                          refine ⟨st, xs3', objs,
                            (array64 scr xs1' ⋆
                              array64 (scr + 8 * BitVec.ofNat 64 (limbLenNat aVal)) xs2' ⋆
                              cell64 (rt + 33672#64) scr ⋆
                              cell64 (rt + 33680#64) (BitVec.ofNat 64 scrLimbs.length) ⋆ R),
                            ?_, ?_, hWf.1, ?_, hm3', ?_⟩
                          · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                            rw [hvalBw] at htnLe; exact hxs3Len.symm ▸ htnLe
                          · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact htnMax
                          · intro hge
                            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hge ⊢
                            rw [hvalBw] at hbwVal htnLe; rw [hbwVal] at hge
                            rw [trimLenLoop_eq_limbLenNat xs3' (resVal bVal) hbwVal
                              (hxs3Len.symm ▸ htnLe)]
                            exact hcanAlloc hge
                          · intro res st' objs' m' hPres hRem hBnd' hrepRes hSmallEq hNew hm'
                            rw [wp_ret]
                            rw [BitVec.toNat_ofNat,
                              Nat.mod_eq_of_lt (by omega)] at hrepRes hSmallEq hNew
                            rw [hvalBw] at hbwVal
                            rw [hbwVal] at hrepRes hSmallEq hNew
                            have hlenJoin : (xs1' ++ xs2' ++ xs3').length = scrLimbs.length := by
                              simp only [List.length_append]; omega
                            have hjoin : (array64 scr xs1' ⋆
                                array64 (scr + 8#64 * BitVec.ofNat 64 (limbLenNat aVal)) xs2' ⋆
                                array64 (scr + 8#64 * (BitVec.ofNat 64 (limbLenNat aVal) +
                                  BitVec.ofNat 64 (limbLenNat bVal))) xs3') =
                                array64 scr (xs1' ++ xs2' ++ xs3') := by
                              rw [hptr2, hptr3, ← hlen1, ← hxs1Len, ← hlen2, ← hxs2Len]
                              exact array64_append3 scr xs1' xs2' xs3'
                            have hsubObjs : ∀ o ∈ objs, o ∈ objs' :=
                              objs_mem_of_from_limbs hSmallEq hNew
                            have hpost : natBitsPost op.toNat aVal b res objs objs' := by
                              rcases hop with h | h | h <;>
                                (rw [h]; exact ⟨bVal, hb, hsubObjs,
                                  by simpa [resVal, h] using hrepRes⟩)
                            refine hPost res st' (xs1' ++ xs2' ++ xs3') objs' m' hPres hRem
                              (BigNumRtWf.with_state_len hWf hBnd' hlenJoin) hpost ?_
                            rw [bigNumRtInv_eq, hlenJoin, ← hjoin, h8]
                            framecalc using hm'
          · intro _ _
            have hna64 : limbLenNat aVal < 2 ^ 64 := by omega
            have hnb64 : limbLenNat bVal < 2 ^ 64 := by omega
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hlt : limbLenNat aVal > limbLenNat bVal := by wnf_omega
                  exact ⟨rfl, by rw [Nat.max_eq_left (by omega)]⟩
              · ftactic =>
                  have hnot : limbLenNat aVal ≤ limbLenNat bVal := by wnf_omega
                  exact ⟨rfl, by rw [Nat.max_eq_right hnot]⟩

/-- `Γ`-parametric WP soundness proof for `lcnf_nat_bits` against `lcnfNatBitsSpec`. -/
public theorem lcnf_nat_bits_wp (Γ : Env)
    (hNatAlloc : Γ.Has "lcnf_nat_alloc" lcnfNatAllocSpec)
    (hRequireScratch : Γ.Has "bn_require_scratch" bnRequireScratchSpec)
    (hTrim : Γ.Has "bn_trim" bnTrimSpec)
    (hNatFromLimbs : Γ.Has "bn_nat_from_limbs" bnNatFromLimbsSpec)
    (hNatLen : Γ.Has "bn_nat_len" bnNatLenSpec)
    (hLoadNat : Γ.Has "bn_load_nat" bnLoadNatSpec)
    (hBitwise : Γ.Has "bn_bitwise" bnBitwiseSpec)
    (hShl : Γ.Has "bn_shl" bnShlSpec)
    (hShr : Γ.Has "bn_shr" bnShrSpec) :
    ∀ xs m Q X, lcnfNatBitsSpec xs m Q X → Func.wp Γ lcnf_nat_bits.body xs m Q X := by
  rintro ⟨rt, op, a, b, ⟨⟩⟩ m Q X ⟨st, scr, scrLimbs, objs, aVal, R, hWf, ha, hOk, hm, hPost⟩
  by_cases hop13 : op.toNat = 13
  · simp only [show op.toNat ≠ 14 by omega, ite_false] at ha
    exact lcnfNatBits_tonat_helper Γ rt op a b m Q X st scr scrLimbs objs aVal R
      hop13 hWf ha hm fun res st' scrLimbs' objs' m' h1 h2 h3 h4 =>
        hPost res st' scrLimbs' objs' m' h1 h2 h3 (by simpa [natBitsPost, hop13] using h4)
  · by_cases hop14 : op.toNat = 14
    · simp only [hop14, ite_true] at ha
      exact lcnfNatBits_ofnat_helper Γ hNatAlloc rt op a b m Q X st scr scrLimbs objs aVal R
        hop14 hWf ha (by simpa [natBitsOk, hop14] using hOk) hm
        fun res st' scrLimbs' objs' m' h1 h2 h3 h4 =>
          hPost res st' scrLimbs' objs' m' h1 h2 h3 (by simpa [natBitsPost, hop14] using h4)
    · simp only [hop14, ite_false] at ha
      by_cases hop19 : op.toNat = 19
      · exact lcnfNatBits_log2_helper Γ hTrim rt op a b m Q X st scr scrLimbs objs aVal R
          hop19 hWf ha hm fun res st' scrLimbs' objs' m' h1 h2 h3 h4 =>
            hPost res st' scrLimbs' objs' m' h1 h2 h3 (by simpa [natBitsPost, hop19] using h4)
      · by_cases hop9 : op.toNat = 9
        · exact lcnfNatBits_shr_helper Γ hRequireScratch hNatFromLimbs hNatLen hLoadNat hShr
            rt op a b m Q X st scr scrLimbs objs aVal R
            hop9 hWf ha (by simpa [natBitsOk, hop9] using hOk) hm
            fun res st' scrLimbs' objs' m' h1 h2 h3 h4 =>
              hPost res st' scrLimbs' objs' m' h1 h2 h3 (by simpa [natBitsPost, hop9] using h4)
        · by_cases hop15 : op.toNat = 15
          · exact lcnfNatBits_shl_helper Γ hRequireScratch hNatFromLimbs hNatLen hLoadNat hShl
              rt op a b m Q X st scr scrLimbs objs aVal R
              hop15 hWf ha (by simpa [natBitsOk, hop15] using hOk) hm
              fun res st' scrLimbs' objs' m' h1 h2 h3 h4 =>
                hPost res st' scrLimbs' objs' m' h1 h2 h3 (by simpa [natBitsPost, hop15] using h4)
          · by_cases hopBw : op.toNat = 10 ∨ op.toNat = 11 ∨ op.toNat = 12
            · exact lcnfNatBits_bw_helper Γ hRequireScratch hNatFromLimbs hNatLen hLoadNat
                hBitwise rt op a b m Q X st scr scrLimbs objs aVal R
                hopBw hWf ha hOk hm hPost
            · exfalso
              dsimp only [natBitsOk] at hOk
              simp [hop13, hop14, hop19, hop9, hop15] at hOk
              rcases hOk with ⟨_, _, hbw, _⟩
              exact hopBw hbw

/-! ## 3. Shared Opcode Set Helpers & `lcnf_nat_slow` / `lcnf_int_op` -/

private theorem bv_toNat_eq_of_eq {op : BitVec 64} {k : Nat} (hk : k < 2 ^ 64 := by decide)
    (h : op = BitVec.ofNat 64 k) : op.toNat = k := by
  subst h; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]

private theorem bv_toNat_ne_of_ne {op : BitVec 64} {k : Nat}
    (h : op ≠ BitVec.ofNat 64 k) : op.toNat ≠ k :=
  fun e => h (by rw [← e]; simp)

private theorem mem_of_bv (k : Nat) {op : BitVec 64} {xs : List Nat}
    (heq : op = BitVec.ofNat 64 k) (hk : k < 2 ^ 64 := by decide)
    (h : xs.contains k = true := by rfl) : op.toNat ∈ xs :=
  bv_toNat_eq_of_eq hk heq ▸ List.contains_iff_mem.mp h

private def AllNe (op : BitVec 64) : List Nat → Prop
  | [] => True
  | k :: xs => op ≠ BitVec.ofNat 64 k ∧ AllNe op xs

private theorem not_mem_of_allNe {op : BitVec 64} :
    ∀ {xs : List Nat}, AllNe op xs → op.toNat ∉ xs
  | [], _, h => List.not_mem_nil h
  | _ :: _, ⟨h0, htl⟩, h => (List.mem_cons.mp h).elim
      (bv_toNat_ne_of_ne h0) (not_mem_of_allNe htl)

private theorem mem_1_8 {n : Nat} (h1 : 1 ≤ n) (h8 : n ≤ 8) :
    n ∈ [1, 2, 3, 4, 5, 6, 7, 8, 17] := by simp; omega

private theorem not_mem_1_8 {n : Nat} (h : ¬ n ≤ 8 ∨ ¬ 1 ≤ n) :
    n ∉ [1, 2, 3, 4, 5, 6, 7, 8] := by simp; omega

private theorem not_mem_arith {n : Nat} (h18 : n ∉ [1, 2, 3, 4, 5, 6, 7, 8]) (h17 : n ≠ 17) :
    n ∉ [1, 2, 3, 4, 5, 6, 7, 8, 17] := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h18 ⊢
  rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> first | exact h17 rfl | omega

private theorem mem_9_15 {n : Nat} (h9 : 9 ≤ n) (h15 : n ≤ 15) :
    n ∈ [9, 10, 11, 12, 13, 14, 15, 19] := by simp; omega

private theorem not_mem_9_15 {n : Nat} (h : ¬ n ≤ 15 ∨ ¬ 9 ≤ n) :
    n ∉ [9, 10, 11, 12, 13, 14, 15] := by simp; omega

/-- `Γ`-parametric WP soundness proof for `lcnf_nat_slow` against `lcnfNatSlowSpec`. -/
public theorem lcnf_nat_slow_wp (Γ : Env)
    (hNatPow : Γ.Has "bn_nat_pow" bnNatPowSpec)
    (hNatGcd : Γ.Has "bn_nat_gcd" bnNatGcdSpec)
    (hNatArith : Γ.Has "lcnf_nat_arith" lcnfNatArithSpec)
    (hNatBits : Γ.Has "lcnf_nat_bits" lcnfNatBitsSpec) :
    ∀ xs m Q X, lcnfNatSlowSpec xs m Q X → Func.wp Γ lcnf_nat_slow.body xs m Q X := by
  rintro ⟨rt, op, a, b, ⟨⟩⟩ m Q X ⟨st, scr, scrLimbs, objs, R, hWf, hm, hOp⟩
  dsimp only [Func.wp, lcnf_nat_slow, lcnf_nat_slow_body]
  fjoin0 (fun (m' : Mem 64) => m' = m ∧ op.toNat ∈ [1, 2, 3, 4, 5, 6, 7, 8, 17])
  · rename_i m' hmEq hop; subst m'
    simp only [hop, ↓reduceIte] at hOp
    rcases hOp with ⟨aVal, bVal, ha, hb, hOk, hPost⟩
    sym =>
      fcall hNatArith
      fstep
      ftactic => exact hPost _ _ _ _ _ ‹_› ‹_› ‹_› ‹_› (by framecalc)
  · fjoin0 (fun (m' : Mem 64) => m' = m ∧ op.toNat ∉ [1, 2, 3, 4, 5, 6, 7, 8])
    · rename_i m1 hmEq hop18; subst m1
      sym =>
        fsteps_nogrp
        · ftactic => exact ⟨rfl, mem_of_bv 17 ‹_›⟩
        · ftactic =>
            have hnotArith := not_mem_arith hop18 (bv_toNat_ne_of_ne (k := 17) ‹_›)
            simp only [hnotArith, ↓reduceIte] at hOp
            fjoin0 (fun (m' : Mem 64) =>
                m' = m ∧ op.toNat ∈ [9, 10, 11, 12, 13, 14, 15, 19])
            · rename_i m2 hmEq hopB; subst m2
              simp only [hopB, ↓reduceIte] at hOp
              rcases hOp with ⟨aVal, ha, hOk, hPost⟩
              sym =>
                fcall hNatBits
                fstep
                ftactic => exact hPost _ _ _ _ _ ‹_› ‹_› ‹_› ‹_› (by framecalc)
            · fjoin0 (fun (m' : Mem 64) =>
                  m' = m ∧ op.toNat ∉ [9, 10, 11, 12, 13, 14, 15])
              · rename_i m2 hmEq hnotB; subst m2
                sym =>
                  fsteps_nogrp
                  · ftactic => exact ⟨rfl, mem_of_bv 19 ‹_›⟩
                  · ftactic =>
                      simp only [bv_toNat_eq_of_eq (h := ‹_›) (k := 16)] at hOp
                      rcases hOp with ⟨aVal, bVal, ha, hb, hOk, hPost⟩
                      sym =>
                        fcall hNatPow
                        fstep
                        ftactic => exact hPost _ _ _ _ _ ‹_› ‹_› ‹_› ‹_› ‹_› (by framecalc)
                  · ftactic =>
                      simp only [bv_toNat_eq_of_eq (h := ‹_›) (k := 18)] at hOp
                      rcases hOp with ⟨aVal, bVal, ha, hb, hOk, hPost⟩
                      sym =>
                        fcall hNatGcd
                        fstep
                        ftactic => exact hPost _ _ _ _ _ ‹_› ‹_› ‹_› ‹_› ‹_› (by framecalc)
                  · ftactic =>
                      have hne19 := bv_toNat_ne_of_ne (k := 19) ‹_›
                      have hne16 := bv_toNat_ne_of_ne (k := 16) ‹_›
                      have hne18 := bv_toNat_ne_of_ne (k := 18) ‹_›
                      simp only [List.mem_cons, List.not_mem_nil, or_false] at hnotB
                      simp only [List.mem_cons, List.not_mem_nil, or_false, hne19, hne16, hne18,
                        hnotB, ↓reduceIte] at hOp
              · sym =>
                  fsteps_nogrp
                  · ftactic => exact ⟨rfl, mem_9_15 ‹_› ‹_›⟩
                  · ftactic => exact ⟨rfl, not_mem_9_15 (Or.inl ‹_›)⟩
                  · ftactic => exact ⟨rfl, not_mem_9_15 (Or.inr ‹_›)⟩
    · sym =>
        fsteps_nogrp
        · ftactic => exact ⟨rfl, mem_1_8 ‹_› ‹_›⟩
        · ftactic => exact ⟨rfl, not_mem_1_8 (Or.inl ‹_›)⟩
        · ftactic => exact ⟨rfl, not_mem_1_8 (Or.inr ‹_›)⟩

private theorem mem_addsub {n : Nat} (h10 : 10 ≤ n) (h12 : n ≤ 12) :
    n ∈ [4, 5, 10, 11, 12] := by simp; omega

private theorem not_mem_addsub {op : BitVec 64} (h4 : op ≠ 4#64) (h5 : op ≠ 5#64)
    (h : ¬ op.toNat ≤ 12 ∨ ¬ 10 ≤ op.toNat) : op.toNat ∉ [4, 5, 10, 11, 12] := by
  have hn4 := bv_toNat_ne_of_ne (k := 4) h4
  have hn5 := bv_toNat_ne_of_ne (k := 5) h5
  simp [hn4, hn5]; omega

/-- `Γ`-parametric WP soundness proof for `lcnf_int_op` against `lcnfIntOpSpec`. -/
public theorem lcnf_int_op_wp (Γ : Env)
    (hConv : Γ.Has "lcnf_int_conv" lcnfIntConvSpec)
    (hAddSub : Γ.Has "lcnf_int_addsub_cmp" lcnfIntAddSubCmpSpec)
    (hMulDiv : Γ.Has "lcnf_int_muldiv" lcnfIntMulDivSpec) :
    ∀ xs m Q X, lcnfIntOpSpec xs m Q X → Func.wp Γ lcnf_int_op.body xs m Q X := by
  rintro ⟨rt, op, a, b, ⟨⟩⟩ m Q X ⟨st, scr, scrLimbs, objs, R, hWf, hm, hOp⟩
  have hQeq : (fun (p : Tup Val [i64]) (m' : Mem 64) =>
      wp Γ Q X (Expr.ret (Arg.var p.fst, ())) m') = Q := by
    funext ⟨res, ⟨⟩⟩ m'; rw [wp_ret]; rfl
  dsimp only [Func.wp, lcnf_int_op, lcnf_int_op_body]
  fjoin0 (fun (m' : Mem 64) => m' = m ∧ op.toNat ∈ [1, 2, 3, 9, 13, 16])
  · rename_i m' hmEq hop; subst m'
    simp only [hop, ↓reduceIte] at hOp
    refine wp_call_of_spec (Arg.var rt, Arg.var op, Arg.var a, ()) _ (hConv _ _ _ _ ?_)
    dsimp only [vals, Arg.val]; rw [hQeq]
    exact lcnfIntConvSpec_xfree _ _ _ _ _ hOp
  · sym =>
      fsteps_nogrp
      · ftactic => exact ⟨rfl, mem_of_bv 1 ‹_›⟩
      · ftactic => exact ⟨rfl, mem_of_bv 2 ‹_›⟩
      · ftactic => exact ⟨rfl, mem_of_bv 3 ‹_›⟩
      · ftactic => exact ⟨rfl, mem_of_bv 9 ‹_›⟩
      · ftactic => exact ⟨rfl, mem_of_bv 13 ‹_›⟩
      · ftactic => exact ⟨rfl, mem_of_bv 16 ‹_›⟩
      · ftactic =>
          have hnotConv : op.toNat ∉ [1, 2, 3, 9, 13, 16] :=
            not_mem_of_allNe ⟨‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, trivial⟩
          simp only [hnotConv, ↓reduceIte] at hOp
          fjoin0 (fun (m' : Mem 64) => m' = m ∧ op.toNat ∈ [4, 5, 10, 11, 12])
          · rename_i m' hmEq hop; subst m'
            simp only [hop, ↓reduceIte] at hOp
            refine wp_call_of_spec (as := [i64, i64, i64, i64])
              (Arg.var rt, Arg.var op, Arg.var a, Arg.var b, ()) _ ?_
            dsimp only [vals, Arg.val]; rw [hQeq]
            exact hAddSub _ _ _ _ (lcnfIntAddSubCmpSpec_xfree _ _ _ _ _ hOp)
          · sym =>
              fsteps_nogrp
              · ftactic => exact ⟨rfl, mem_of_bv 4 ‹_›⟩
              · ftactic => exact ⟨rfl, mem_of_bv 5 ‹_›⟩
              · ftactic =>
                  fjoin0 (fun (m' : Mem 64) => m' = m ∧ op.toNat ∉ [4, 5, 10, 11, 12])
                  · rename_i m1 hmEq hnotAdd; subst m1
                    simp only [hnotAdd, ↓reduceIte] at hOp
                    fjoin0 (fun (m' : Mem 64) => m' = m ∧ op.toNat ∈ [6, 7, 8, 14, 15])
                    · rename_i m2 hmEq hop; subst m2
                      simp only [hop, ↓reduceIte] at hOp
                      refine wp_call_of_spec (as := [i64, i64, i64, i64])
                        (Arg.var rt, Arg.var op, Arg.var a, Arg.var b, ()) _ ?_
                      dsimp only [vals, Arg.val]; rw [hQeq]
                      exact hMulDiv _ _ _ _ (lcnfIntMulDivSpec_xfree _ _ _ _ _ hOp)
                    · sym =>
                        fsteps_nogrp
                        · ftactic => exact ⟨rfl, mem_of_bv 6 ‹_›⟩
                        · ftactic => exact ⟨rfl, mem_of_bv 7 ‹_›⟩
                        · ftactic => exact ⟨rfl, mem_of_bv 8 ‹_›⟩
                        · ftactic => exact ⟨rfl, mem_of_bv 14 ‹_›⟩
                        · ftactic => exact ⟨rfl, mem_of_bv 15 ‹_›⟩
                        · ftactic =>
                            have hnotMul : op.toNat ∉ [6, 7, 8, 14, 15] :=
                              not_mem_of_allNe ⟨‹_›, ‹_›, ‹_›, ‹_›, ‹_›, trivial⟩
                            simp only [hnotMul, ↓reduceIte] at hOp
                  · sym =>
                      fsteps_nogrp
                      · ftactic => exact ⟨rfl, mem_addsub ‹_› ‹_›⟩
                      · ftactic => exact ⟨rfl, not_mem_addsub ‹_› ‹_› (Or.inl ‹_›)⟩
                      · ftactic => exact ⟨rfl, not_mem_addsub ‹_› ‹_› (Or.inr ‹_›)⟩

end LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum
