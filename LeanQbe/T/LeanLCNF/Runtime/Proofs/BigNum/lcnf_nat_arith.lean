/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.LcnfC0BigNum
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.lcnf_nat_arith
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_nat_len
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_require_scratch
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_load_nat
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_add
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_cmp
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_sub
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_sub_one
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_mul
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_divmod
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_nat_from_limbs
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.LimbHelpers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.L2cHelpers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.lcnf_nat_arith_ops
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNum
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNumMath
import LeanQbe.T.Logic.ProofKit
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import Kraken.Mem
import Kraken.Separation
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalc.HeadCore
meta import LeanQbe.T.Logic.FrameCalc.HeadCore

/-!
# FrameCalc WP Proof for `lcnf_nat_arith` (`Runtime.Proofs.BigNum.lcnf_nat_arith`)

Migrated `Γ`-parametric proof of `lcnf_nat_arith` against `lcnfNatArithSpec`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum

open Std Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.C0Step
open LeanQbe.T.ProofKit
open LeanQbe.T.ProofUtil
open LeanQbe.T.LeanLCNF.Runtime.Ref
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib
open scoped LeanQbe.T.FC

private def natArithPredExpr (rt a : BitVec 64) : Expr Val Cont [i64] :=
  Expr.let_
    { sig := [i64, i64], code := OpCode.and i64, args := (Arg.var a, Arg.imm 1, ()) } fun p_2 =>
  Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool,
      args := (Arg.var p_2.fst, Arg.imm 0, ()) } fun p_3 =>
  Expr.jnz (Arg.var p_3.fst)
    (Expr.let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 1, ()) } fun p_4 =>
     Expr.let_ { sig := [i64, i64], code := OpCode.lshr i64,
                 args := (Arg.var a, Arg.var p_4.fst, ()) } fun p =>
     Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool,
                 args := (Arg.var p.fst, Arg.imm 0, ()) } fun p_5 =>
     Expr.jnz (Arg.var p_5.fst) (Expr.ret (Arg.imm 1, ()))
       (Expr.let_ { sig := [i64, i64], code := OpCode.sub i64,
                    args := (Arg.var p.fst, Arg.imm 1, ()) } fun p =>
        Expr.let_ { sig := [i32], code := OpCode.sext 32 64,
                    args := (Arg.imm 1, ()) } fun p_6 =>
        Expr.let_ { sig := [i64, i64], code := OpCode.shl i64,
                    args := (Arg.var p.fst, Arg.var p_6.fst, ()) } fun p =>
        Expr.let_ { sig := [i64, i64], code := OpCode.or i64,
                    args := (Arg.var p.fst, Arg.imm 1, ()) } fun p =>
        Expr.ret (Arg.var p.fst, ())))
    (Expr.call (as := [i64]) (bs := [i64]) "bn_nat_len" (Arg.var a, ()) fun p_4 =>
     Expr.group (sig := [[]])
       (fun _Js =>
         Blocks.cons
           (fun _p_5 =>
             Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool,
                         args := (Arg.var p_4.fst, Arg.imm 0, ()) } fun p_6 =>
             Expr.jnz (Arg.var p_6.fst) (Expr.ret (Arg.imm 1, ()))
               (Expr.exit (as := [i64, i64]) "lcnf_panic" (Arg.var rt, Arg.imm 2, ())))
           Blocks.nil)
       fun Js =>
       Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool,
                   args := (Arg.var p_4.fst, Arg.imm 0, ()) } fun p_5 =>
       Expr.jnz (Arg.var p_5.fst) (Expr.jump Js.fst ())
         (Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 Ty.bool,
                      args := (Arg.var p_4.fst, Arg.imm 33554429, ()) } fun p_6 =>
          Expr.jnz (Arg.var p_6.fst) (Expr.jump Js.fst ())
            (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                         args := (Arg.imm 2, Arg.var p_4.fst, ()) } fun p_7 =>
             Expr.call (as := [i64, i64]) (bs := [i64]) "bn_require_scratch"
               (Arg.var rt, Arg.var p_7.fst, ()) fun p_8 =>
             Expr.call (as := [i64, i64]) (bs := [i64]) "bn_load_nat"
               (Arg.var a, Arg.var p_8.fst, ()) fun p_9 =>
             Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                         args := (Arg.imm 8, Arg.var p_9.fst, ()) } fun p_10 =>
             Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var p_8.fst, Arg.var p_10.fst, ()) } fun p_11 =>
             Expr.call (as := [i64, i64, i64]) (bs := [i64]) "bn_sub_one"
               (Arg.var p_8.fst, Arg.var p_9.fst, Arg.var p_11.fst, ()) fun p_12 =>
             Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                         args := (Arg.imm 8, Arg.var p_9.fst, ()) } fun p_13 =>
             Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var p_8.fst, Arg.var p_13.fst, ()) } fun p_14 =>
             Expr.call (as := [i64, i64, i64]) (bs := [i64]) "bn_nat_from_limbs"
               (Arg.var rt, Arg.var p_14.fst, Arg.var p_12.fst, ()) fun p =>
             Expr.ret (Arg.var p.fst, ()))))

private theorem lcnf_nat_arith_pred_wp {Γ : Env}
    (hLen : Γ.Has "bn_nat_len" bnNatLenSpec)
    (hReq : Γ.Has "bn_require_scratch" bnRequireScratchSpec)
    (hLoad : Γ.Has "bn_load_nat" bnLoadNatSpec)
    (hSubOne : Γ.Has "bn_sub_one" bnSubOneSpec)
    (hFrom : Γ.Has "bn_nat_from_limbs" bnNatFromLimbsSpec)
    (rt a : BitVec 64) (aVal bVal : Nat) (st : RtC0State) (scr : BitVec 64)
    (scrLimbs : List (BitVec 64)) (objs : List LcnfObj) (R : Mem 64 → Prop) (m : Mem 64)
    (Q : Post [i64]) (X : XPost)
    (hwf : BigNumRtWf rt st scr scrLimbs) (ha : natRep a aVal objs)
    (hok : natArithOk 17 aVal bVal scrLimbs.length st)
    (hm : (bigNumRtInv rt st scr scrLimbs ⋆ lcnfHeap objs ⋆ R) m)
    (hQ : ∀ res st' scrLimbs' objs' m',
      st'.PreservesMeta st → st'.rem ≤ st.rem → BigNumRtWf rt st' scr scrLimbs' →
      natArithPost 17 aVal bVal res objs objs' →
      (bigNumRtInv rt st' scr scrLimbs' ⋆ lcnfHeap objs' ⋆ R) m' → Q (res, ()) m') :
    wp Γ Q X (natArithPredExpr rt a) m := by
  dsimp only [natArithPredExpr]
  c0_hstraight
  by_cases ha_sm : aVal < 2 ^ 63
  · have hbit0 : (a &&& 1#64) ≠ 0#64 := fun hz => by
      have := (natRep_and_one_eq_zero_iff ha).mp hz; omega
    apply l2c_wp_jnz_true Γ (by simp [hbit0])
    c0_hstraight
    rw [natRep_small_shr1_nat ha ha_sm]
    by_cases ha0 : aVal = 0
    · subst ha0
      apply l2c_wp_jnz_true Γ rfl
      c0_hstraight
      refine hQ 1#64 st scrLimbs objs m (preservesMeta_refl _) (Nat.le_refl _) hwf ?_ hm
      exact ⟨rfl, fun o ho => ho⟩
    · apply l2c_wp_jnz_false Γ (bv64_ne0_of_pos_lt (Nat.pos_of_ne_zero ha0) (by omega))
      c0_hstraight
      have hsub : BitVec.ofNat 64 aVal - (1 : BitVec 64) = BitVec.ofNat 64 (aVal - 1) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_sub_of_le]
        · rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
            show (1 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
        · change (1 : BitVec 64).toNat ≤ (BitVec.ofNat 64 aVal).toNat
          rw [show (1 : BitVec 64).toNat = 1 from rfl, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega)]
          omega
      have henc : ((BitVec.ofNat 64 (aVal - 1) <<< (1 : Nat)) ||| (1 : BitVec 64)) =
          BitVec.ofNat 64 (2 * (aVal - 1) + 1) := bv64_encodeNat (by omega)
      rw [hsub, henc]
      refine hQ _ st scrLimbs objs m (preservesMeta_refl _) (Nat.le_refl _) hwf ?_ hm
      refine ⟨?_, fun o ho => ho⟩
      simp [natArithRes, natRep, show aVal - 1 < 2 ^ 63 by omega]
  · have hbit0 : (a &&& 1#64) = 0#64 := (natRep_and_one_eq_zero_iff ha).mpr (by omega)
    dsimp only [natArithOk] at hok
    simp only [↓reduceIte] at hok
    rcases hok with hlt | ⟨hscr_need, halloc⟩
    · exact absurd hlt ha_sm
    apply l2c_wp_jnz_false Γ (by simp [hbit0])
    rcases hwf with ⟨hb, hrt64, hscr0, hscra, hscrlen, hscr64⟩
    have hna_max : limbLenNat aVal ≤ mpzMaxLimbs := limbLenNat_le_max_of_natRep ha
    have hna_lt64 : limbLenNat aVal < 2 ^ 64 := by unfold mpzMaxLimbs at hna_max; omega
    have hna_pos : 0 < limbLenNat aVal := limbLenNat_pos_iff.mpr (by omega)
    have hwf' : BigNumRtWf rt st scr scrLimbs := ⟨hb, hrt64, hscr0, hscra, hscrlen, hscr64⟩
    apply bn_nat_len_rt_call_wp Γ hLen ha hm
    apply wp_join_group (fun _ _ => False)
    · intro _ _ _ hfalse; exact False.elim hfalse
    · intro _ _
      c0_hstraight
      apply l2c_wp_jnz_false Γ (bv64_ne0_of_pos_lt hna_pos hna_lt64)
      apply l2c_wp_jnz_false Γ (bv64_ult_max_false hna_max)
      c0_hstraight
      have hneed_nat : ((2 : BitVec 64) * BitVec.ofNat 64 (limbLenNat aVal)).toNat =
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
        ha (by rw [List.length_take_of_le hna_le_scr]; exact le_refl _)
        (by framecalc using hm_split)
      intro scrA' m1 hlenA hvalA _ hm1
      c0_hstraight
      have hna_bv : (BitVec.ofNat 64 (limbLenNat aVal)).toNat = limbLenNat aVal := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hna_lt64]
      have hna_leA' : (BitVec.ofNat 64 (limbLenNat aVal)).toNat ≤ scrA'.length := by
        rw [hna_bv, hlenA, List.length_take_of_le hna_le_scr]; exact le_refl _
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
        hna_leA' hna_leOut (Or.inr (by rw [haVal_take]; omega)) (by framecalc using hm1)
      intro outXs' m2
      dsimp only
      intro hlenOut htlOut hvalOut hm2
      c0_hstraight
      rw [haVal_take] at htlOut hvalOut ⊢
      have htl_max : limbLenNat (aVal - 1) ≤ mpzMaxLimbs :=
        Nat.le_trans (limbLenNat_mono (Nat.sub_le aVal 1)) hna_max
      have htl_bv : (BitVec.ofNat 64 (limbLenNat (aVal - 1))).toNat = limbLenNat (aVal - 1) := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold mpzMaxLimbs at htl_max; omega)]
      have hvalOut' : limbsVal (outXs'.take (BitVec.ofNat 64 (limbLenNat (aVal - 1))).toNat) =
          aVal - 1 := by
        rwa [htl_bv]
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
        htl_leOut (by rw [htl_bv]; exact htl_max) hb
        (fun hge => by rw [hvalOut'] at hge; rw [htrimOut]; exact halloc hge)
        (by framecalc using hm2)
      intro p st' objs' m3 hmst hrem hb' hrep hsm hbg hm3
      c0_hstraight
      have hlenA' : scrA'.length = limbLenNat aVal := by
        rw [hlenA, List.length_take_of_le hna_le_scr]
      have hlenTot : (scrA' ++ outXs').length = scrLimbs.length := by
        rw [List.length_append, hlenA', hlenOut, List.length_drop]; omega
      have hm3' : (bigNumRtInv rt st' scr (scrA' ++ outXs') ⋆ lcnfHeap objs' ⋆ R) m3 := by
        dsimp only [bigNumRtInv]
        rw [h8mul, Nat.mul_comm 8 (limbLenNat aVal)] at hm3
        rw [hlenTot, array64_append, hlenA']
        framecalc using hm3
      have hwf3 : BigNumRtWf rt st' scr (scrA' ++ outXs') :=
        BigNumRtWf.with_state_len hwf' hb' hlenTot
      refine hQ p st' (scrA' ++ outXs') objs' m3 hmst hrem hwf3 ?_ hm3'
      dsimp only [natArithPost, natArithRes]
      rw [hvalOut'] at hrep hsm hbg
      refine ⟨hrep, fun o ho => ?_⟩
      by_cases hsub : aVal - 1 < 2 ^ 63
      · rw [hsm hsub]; exact ho
      · rcases hbg (by omega) with ⟨newObj, _, _, rfl⟩
        exact List.mem_cons_of_mem _ ho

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
  c0_hstraight
  by_cases h17 : op = 17#64
  · subst h17
    apply l2c_wp_jnz_true Γ rfl
    exact lcnf_nat_arith_pred_wp hLen hReq hLoad hSubOne hFrom rt a aVal bVal st scr scrLimbs objs
      R m Q X hwf ha hok hm hQ
  · have h17n : op.toNat ≠ 17 := fun h => h17 (BitVec.eq_of_toNat_eq (by simpa using h))
    have hb : natRep b bVal objs := by
      rcases hb_opt with h | h
      · exact absurd h h17n
      · exact h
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
    apply l2c_wp_jnz_false Γ (beq_false_of_ne h17)
    rcases hwf with ⟨hb48, hrt64, hscr0, hscra, hscrlen, hscr64⟩
    have hwf' : BigNumRtWf rt st scr scrLimbs := ⟨hb48, hrt64, hscr0, hscra, hscrlen, hscr64⟩
    have hna_max : limbLenNat aVal ≤ mpzMaxLimbs := limbLenNat_le_max_of_natRep ha
    have hnb_max : limbLenNat bVal ≤ mpzMaxLimbs := limbLenNat_le_max_of_natRep hb
    apply bn_nat_len_rt_call_wp Γ hLen ha hm
    apply bn_nat_len_rt_call_wp Γ hLen hb hm
    apply wp_join_group (fun _ _ => False)
    · intro _ _ _ hf; exact False.elim hf
    · intro _ _
      c0_hstraight
      apply l2c_wp_jnz_false Γ (bv64_ult_max_false hna_max)
      apply l2c_wp_jnz_false Γ (bv64_ult_max_false hnb_max)
      apply wp_join_group (fun _ m' => m' = m)
      · intro _ _ m' hm'
        subst hm'
        simp only [Blocks.get]
        c0_hstraight
        have hna_bv : (BitVec.ofNat 64 (limbLenNat aVal)).toNat = limbLenNat aVal := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold mpzMaxLimbs at hna_max; omega)]
        have hnb_bv : (BitVec.ofNat 64 (limbLenNat bVal)).toNat = limbLenNat bVal := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold mpzMaxLimbs at hnb_max; omega)]
        have hneed_bv :
            ((2 : BitVec 64) * (BitVec.ofNat 64 (limbLenNat aVal) +
              BitVec.ofNat 64 (limbLenNat bVal)) +
              (2 : BitVec 64)).toNat = 2 * (limbLenNat aVal + limbLenNat bVal) + 2 := by
          rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_add, hna_bv, hnb_bv]
          have hlt : 2 * (limbLenNat aVal + limbLenNat bVal) + 2 < 2 ^ 64 := by
            unfold mpzMaxLimbs at hna_max hnb_max; omega
          simp [Nat.mod_eq_of_lt (by omega : 2 * (limbLenNat aVal + limbLenNat bVal) < 2 ^ 64),
            Nat.mod_eq_of_lt hlt]
        apply bn_require_scratch_rt_call_wp Γ hReq hwf' (by rw [hneed_bv]; exact hneed) hm
        c0_hstraight
        have h8a := bv64_mul8_of_lt (limbLenNat aVal) (by unfold mpzMaxLimbs at hna_max; omega)
        have hadd_ab : BitVec.ofNat 64 (limbLenNat aVal) + BitVec.ofNat 64 (limbLenNat bVal) =
            BitVec.ofNat 64 (limbLenNat aVal + limbLenNat bVal) := by
          apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, hna_bv, hnb_bv, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by unfold mpzMaxLimbs at hna_max hnb_max; omega)]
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
          ha (by rw [List.length_take_of_le hna_le_scr]; exact le_refl _)
          (by framecalc using hm_split)
        intro scrA' m1 hlenA hvalA _ hm1
        apply bn_load_nat_call_wp Γ hLoad
          (dstXs := (scrLimbs.drop (limbLenNat aVal)).take (limbLenNat bVal))
          (R := rtC0Inv rt st ⋆ cell64 (rt + 33672#64) scr ⋆
            cell64 (rt + 33680#64) (BitVec.ofNat 64 scrLimbs.length) ⋆ array64 scr scrA' ⋆
            array64 (scr + BitVec.ofNat 64 (8 * (limbLenNat aVal + limbLenNat bVal)))
              (scrLimbs.drop (limbLenNat aVal + limbLenNat bVal)) ⋆ R)
          hb (by rw [List.length_take_of_le hnb_le_rest]; exact le_refl _)
          (by framecalc using hm1)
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
          (by framecalc using hm2) hQ
      · intro _ hJs
        c0_hstraight
        by_cases hgt : (BitVec.ofNat 64 (limbLenNat bVal)).ult
            (BitVec.ofNat 64 (limbLenNat aVal)) = true
        · apply l2c_wp_jnz_true Γ hgt
          rw [wp_jump]; exact hJs (BitVec.ofNat 64 (limbLenNat aVal), ()) m rfl
        · have hgtf : (BitVec.ofNat 64 (limbLenNat bVal)).ult
              (BitVec.ofNat 64 (limbLenNat aVal)) = false :=
            Bool.eq_false_iff.mpr hgt
          apply l2c_wp_jnz_false Γ hgtf
          rw [wp_jump]; exact hJs (BitVec.ofNat 64 (limbLenNat bVal), ()) m rfl

end LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum
