/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.Rare.Dsl
public import LeanQbe.T.Examples.Cpc.Rare.Lib.BvLemmas
public import LeanQbe.T.Examples.Cpc.Rare.Lib.BvUnpack
import Init.Data.BitVec.Lemmas
import Init.Omega

/-!
# BitVec RARE Rewrite Library: Bitwise, Variadic Simplification & Concat Pullup (`BvBitwise`)

36 kernel-verified (`<= std3`, width-polymorphic) BitVec RARE rewrite rules covering:
- `bvnand`/`bvnor`/`bvxnor` eliminations, `bvnot` involution & constant complements (6 rules),
- Commutativity, idempotence, zero/allOnes identities, and `bv_xor_not` (12 rules),
- Variadic `bvand`/`bvor`/`bvxor` simplifications (`bv_not_xor`, `bv_xor_ones`,
  `bv_{and,or}_simplify_{1,2}`, `bv_xor_simplify_{1,2,3}`, 9 rules),
- Bitwise-over-concat pullups (`bv_{and,or,xor}_concat_pullup{,2,3}`, 9 rules).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cpc.Rare.Lib.BvBitwise

open LeanQbe.T.Examples.Cpc
open LeanQbe.T.Examples.Cpc.SmtLib2
open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Cpc.Rare
open LeanQbe.T.Examples.Cpc.Rare.Dsl
open LeanQbe.T.Examples.Cpc.Rare.Lib.BvLemmas
open LeanQbe.T.Examples.Cpc.Rare.Lib.BvUnpack

@[expose] public section

/-! ## 1. Bitwise Eliminations & Identities (18 Rules) -/

rare_rewrite bv_nand_eliminate :
  pBvNand (pvar 0) (pvar 1) ↦ pBvNot (pBvAnd2 (pvar 0) (pvar 1))
  by exact sound_bv_bin_elim_not (op1 := .bvnand) (op2 := .bvand) rfl rfl (fun _ _ => rfl)

rare_rewrite bv_nor_eliminate :
  pBvNor (pvar 0) (pvar 1) ↦ pBvNot (pBvOr2 (pvar 0) (pvar 1))
  by exact sound_bv_bin_elim_not (op1 := .bvnor) (op2 := .bvor) rfl rfl (fun _ _ => rfl)

rare_rewrite bv_xnor_eliminate :
  pBvXnor (pvar 0) (pvar 1) ↦ pBvNot (pBvXor2 (pvar 0) (pvar 1))
  by exact sound_bv_bin_elim_not (op1 := .bvxnor) (op2 := .bvxor) rfl rfl (fun _ _ => rfl)

rare_rewrite bv_not_idemp :
  pBvNot (pBvNot (pvar 0)) ↦ pvar 0
  by
    intro tm si _ _ vL vR hL hR _
    rcases den_bvnot hL with ⟨w, y, hy, rfl⟩
    rcases den_bvnot hy with ⟨w1, x, hx, hyEq⟩
    have hw : w = w1 := SmtSort.bv.inj (Sigma.mk.inj hyEq).1; subst hw
    have hyVal : y = Ops.Bv.bvnot x := dynVal_bv_inj hyEq; subst hyVal
    rw [den_var_eq hR hx]
    exact dynVal_eq_of_bv_eq (Ops.Bv.bvnot_not x)

rare_rewrite bv_not_zero :
  pBvNot (pbvlit 0 0) ↦ bvxOnes (eReg 0) with [gLitZero 0]
  by
    intro tm si hg _ vL vR hL hR _
    have hgz : SemGuardHolds tm si (gLitZero 0) := hg _ (List.mem_cons_self ..)
    rcases den_bvnot hL with ⟨w, x, hx, rfl⟩
    rcases den_bvlit hx with ⟨w1, z, _, _, _, _, hxEq, ht0, hn0⟩
    have hw1 : w = w1 := SmtSort.bv.inj (Sigma.mk.inj hxEq).1; subst hw1
    have hxVal : x = BitVec.ofNat w z.toNat := dynVal_bv_inj hxEq; subst hxVal
    rcases hgz with ⟨dv, w2, z2, ht0', hlit, hpred⟩
    have hdv := den_var_eq ht0' ht0
    have hz0 : z2 = 0 := by simpa [evalLitPred] using hpred
    subst hz0
    rcases hlit with ⟨_, h0⟩ | ⟨_, _, _, hbv⟩
    · rw [hdv] at h0; cases (Sigma.mk.inj h0).1
    · rw [hdv] at hbv
      have hw2 : w = w2 := SmtSort.bv.inj (Sigma.mk.inj hbv).1; subst hw2
      have hx0 : BitVec.ofNat w z.toNat = 0#w := dynVal_bv_inj hbv
      rcases den_bvx_ones hR with ⟨wR, heR, _, rfl⟩
      have hwR : wR = w := den_num_eq (evalExpr_eReg_mp heR).2.1 hn0; subst hwR
      rw [hx0]
      exact dynVal_eq_of_bv_eq (bvnot_zero_eq_allOnes wR)

rare_rewrite bv_not_ones :
  pBvNot (pbvlit 0 0) ↦ bvxZero (eReg 0) with [gLitOnes 0]
  by
    intro tm si hg _ vL vR hL hR _
    have hgo : SemGuardHolds tm si (gLitOnes 0) := hg _ (List.mem_cons_self ..)
    rcases den_bvnot hL with ⟨w, x, hx, rfl⟩
    rcases den_bvlit hx with ⟨w1, z, _, _, _, _, hxEq, ht0, hn0⟩
    have hw1 : w = w1 := SmtSort.bv.inj (Sigma.mk.inj hxEq).1; subst hw1
    have hxVal : x = BitVec.ofNat w z.toNat := dynVal_bv_inj hxEq; subst hxVal
    rcases hgo with ⟨dv, w2, z2, ht0', hlit, hpred⟩
    have hdv := den_var_eq ht0' ht0
    simp only [evalLitPred, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hpred
    rcases hpred with ⟨hw2Pos, hz2⟩
    subst hz2
    rcases hlit with ⟨hw0, _⟩ | ⟨_, _, _, hbv⟩
    · omega
    · rw [hdv] at hbv
      have hw2 : w = w2 := SmtSort.bv.inj (Sigma.mk.inj hbv).1; subst hw2
      have hones : BitVec.ofNat w (((2 : Int) ^ w - 1).toNat) = BitVec.allOnes w := by
        apply BitVec.eq_of_toNat_eq
        have h1 : (1 : Nat) ≤ 2 ^ w := Nat.one_le_two_pow
        have hc : (2 : Int) ^ w = ((2 ^ w : Nat) : Int) := by simp
        have hto : (((2 : Int) ^ w - 1 : Int).toNat) = 2 ^ w - 1 := by rw [hc]; omega
        rw [BitVec.toNat_ofNat, BitVec.toNat_allOnes, hto, Nat.mod_eq_of_lt (by omega)]
      have hx1 : BitVec.ofNat w z.toNat = BitVec.allOnes w := (dynVal_bv_inj hbv).trans hones
      rcases den_bvx_zero hR with ⟨wR, heR, _, rfl⟩
      have hwR : wR = w := den_num_eq (evalExpr_eReg_mp heR).2.1 hn0; subst hwR
      rw [hx1]
      exact dynVal_eq_of_bv_eq (bvnot_allOnes_eq_zero wR)

rare_rewrite bv_commutative_and :
  pBvAnd2 (pvar 0) (pvar 1) ↦ pBvAnd2 (pvar 1) (pvar 0)
  by exact sound_bv_nary2_comm (op := .bvand) rfl (fun x y => Ops.Bv.bvand_comm x y)

rare_rewrite bv_commutative_or :
  pBvOr2 (pvar 0) (pvar 1) ↦ pBvOr2 (pvar 1) (pvar 0)
  by exact sound_bv_nary2_comm (op := .bvor) rfl (fun x y => Ops.Bv.bvor_comm x y)

rare_rewrite bv_commutative_xor :
  pBvXor2 (pvar 0) (pvar 1) ↦ pBvXor2 (pvar 1) (pvar 0)
  by exact sound_bv_nary2_comm (op := .bvxor) rfl (fun x y => Ops.Bv.bvxor_comm x y)

rare_rewrite bv_and_self :
  pBvAnd2 (pvar 0) (pvar 0) ↦ pvar 0
  by exact sound_bv_nary2_idemp (op := .bvand) rfl (fun x => BitVec.and_self)

rare_rewrite bv_or_self :
  pBvOr2 (pvar 0) (pvar 0) ↦ pvar 0
  by exact sound_bv_nary2_idemp (op := .bvor) rfl (fun x => BitVec.or_self)

rare_rewrite bv_xor_duplicate :
  pBvXor2 (pvar 0) (pvar 0) ↦ withBvWidth 0 0 (bvxZero (eReg 0)) with [gWidth 0 0]
  by
    intro tm si _ _ vL vR hL hR _
    rcases den_bv_nary2 (op := .bvxor) rfl hL with ⟨w, x1, x2, hx1, hx2, rfl⟩
    have hxEq := den_var_bv_same hx1 hx2; subst hxEq
    rcases den_withBvWidth hR with ⟨⟨w0, x0, ht0, hn0, _, _⟩, hR'⟩
    rcases den_bvx_zero hR' with ⟨wR, heR, _, rfl⟩
    have hwR : wR = w0 := den_num_eq (evalExpr_eReg_mp heR).2.1 hn0; subst hwR
    rcases den_var_bv_eq hx1 ht0 with ⟨rfl, rfl⟩
    exact dynVal_eq_of_bv_eq (Ops.Bv.bvxor_self x1)

rare_rewrite bv_and_zero :
  pBvAnd2 (pvar 0) (withBvWidth 0 0 (bvxZero (eReg 0))) ↦ bvxZero (eReg 0) with [gWidth 0 0]
  by
    intro tm si _ _ vL vR hL hR _
    rcases den_bv_nary2 (op := .bvand) rfl hL with ⟨w, x, y, _, hy, rfl⟩
    rcases den_withBvWidth hy with ⟨⟨_, _, _, hn0, _, _⟩, hz⟩
    rcases den_bvx_zero hz with ⟨w0, he0, _, hyEq⟩
    have hw : w = w0 := SmtSort.bv.inj (Sigma.mk.inj hyEq).1; subst hw
    have hy0 : y = 0#w := dynVal_bv_inj hyEq; subst hy0
    have hw0 : w = _ := den_num_eq (evalExpr_eReg_mp he0).2.1 hn0
    rcases den_bvx_zero hR with ⟨wR, heR, _, rfl⟩
    have hwR : wR = w := (den_num_eq (evalExpr_eReg_mp heR).2.1 hn0).trans hw0.symm; subst hwR
    exact dynVal_eq_of_bv_eq (BitVec.and_zero)

rare_rewrite bv_and_ones :
  pBvAnd2 (pvar 0) (withBvWidth 0 0 (bvxOnes (eReg 0))) ↦ pvar 0 with [gWidth 0 0]
  by
    intro tm si _ _ vL vR hL hR _
    rcases den_bv_nary2 (op := .bvand) rfl hL with ⟨w, x, y, hx, hy, rfl⟩
    rcases den_withBvWidth hy with ⟨_, ho⟩
    rcases den_bvx_ones ho with ⟨w0, _, _, hyEq⟩
    have hw : w = w0 := SmtSort.bv.inj (Sigma.mk.inj hyEq).1; subst hw
    have hy1 : y = BitVec.allOnes w := dynVal_bv_inj hyEq; subst hy1
    rw [den_var_eq hR hx]
    exact dynVal_eq_of_bv_eq (Ops.Bv.bvand_allOnes x)

rare_rewrite bv_or_zero :
  pBvOr2 (pvar 0) (withBvWidth 0 0 (bvxZero (eReg 0))) ↦ pvar 0 with [gWidth 0 0]
  by
    intro tm si _ _ vL vR hL hR _
    rcases den_bv_nary2 (op := .bvor) rfl hL with ⟨w, x, y, hx, hy, rfl⟩
    rcases den_withBvWidth hy with ⟨_, hz⟩
    rcases den_bvx_zero hz with ⟨w0, _, _, hyEq⟩
    have hw : w = w0 := SmtSort.bv.inj (Sigma.mk.inj hyEq).1; subst hw
    have hy0 : y = 0#w := dynVal_bv_inj hyEq; subst hy0
    rw [den_var_eq hR hx]
    exact dynVal_eq_of_bv_eq (Ops.Bv.bvor_zero x)

rare_rewrite bv_or_ones :
  pBvOr2 (pvar 0) (withBvWidth 0 0 (bvxOnes (eReg 0))) ↦ bvxOnes (eReg 0) with [gWidth 0 0]
  by
    intro tm si _ _ vL vR hL hR _
    rcases den_bv_nary2 (op := .bvor) rfl hL with ⟨w, x, y, _, hy, rfl⟩
    rcases den_withBvWidth hy with ⟨⟨_, _, _, hn0, _, _⟩, ho⟩
    rcases den_bvx_ones ho with ⟨w0, he0, _, hyEq⟩
    have hw : w = w0 := SmtSort.bv.inj (Sigma.mk.inj hyEq).1; subst hw
    have hy1 : y = BitVec.allOnes w := dynVal_bv_inj hyEq; subst hy1
    have hw0 := den_num_eq (evalExpr_eReg_mp he0).2.1 hn0
    rcases den_bvx_ones hR with ⟨wR, heR, _, rfl⟩
    have hwR : wR = w := (den_num_eq (evalExpr_eReg_mp heR).2.1 hn0).trans hw0.symm; subst hwR
    exact dynVal_eq_of_bv_eq (BitVec.or_allOnes)

rare_rewrite bv_xor_zero :
  pBvXor2 (pvar 0) (withBvWidth 0 0 (bvxZero (eReg 0))) ↦ pvar 0 with [gWidth 0 0]
  by
    intro tm si _ _ vL vR hL hR _
    rcases den_bv_nary2 (op := .bvxor) rfl hL with ⟨w, x, y, hx, hy, rfl⟩
    rcases den_withBvWidth hy with ⟨_, hz⟩
    rcases den_bvx_zero hz with ⟨w0, _, _, hyEq⟩
    have hw : w = w0 := SmtSort.bv.inj (Sigma.mk.inj hyEq).1; subst hw
    have hy0 : y = 0#w := dynVal_bv_inj hyEq; subst hy0
    rw [den_var_eq hR hx]
    exact dynVal_eq_of_bv_eq (BitVec.xor_zero)

rare_rewrite bv_xor_not :
  pBvXor2 (pBvNot (pvar 0)) (pBvNot (pvar 1)) ↦ pBvXor2 (pvar 0) (pvar 1)
  by
    intro tm si _ _ vL vR hL hR _
    rcases den_bv_nary2 (op := .bvxor) rfl hL with ⟨w, nx, ny, hnx, hny, rfl⟩
    rcases den_bvnot hnx with ⟨w1, x, hx, hnxEq⟩
    have hw1 : w = w1 := SmtSort.bv.inj (Sigma.mk.inj hnxEq).1; subst hw1
    have hnxVal : nx = Ops.Bv.bvnot x := dynVal_bv_inj hnxEq; subst hnxVal
    rcases den_bvnot hny with ⟨w2, y, hy, hnyEq⟩
    have hw2 : w = w2 := SmtSort.bv.inj (Sigma.mk.inj hnyEq).1; subst hw2
    have hnyVal : ny = Ops.Bv.bvnot y := dynVal_bv_inj hnyEq; subst hnyVal
    rcases den_bv_nary2 (op := .bvxor) rfl hR with ⟨w3, x2, y2, hx2, hy2, rfl⟩
    rcases den_var_bv_eq hx hx2 with ⟨rfl, rfl⟩
    have hyEq := den_var_bv_same hy hy2; subst hyEq
    exact dynVal_eq_of_bv_eq (bvxor_not_not x y)

/-! ## 2. Variadic Bitwise Simplifications (9 Rules) -/

rare_rewrite bv_not_xor :
  pBvNot (pBvXorV [pvar 0, plist 0]) ↦ pBvXorV [pBvNot (pvar 0), plist 0]
  by
    intro tm si _ _ vL vR hL hR _
    rcases den_bvnot hL with ⟨w, z, hz, rfl⟩
    rcases den_appv_bv (op := .bvxor) rfl hz with ⟨dvsL, xsL, hItL, hMapL, _, hzEq⟩
    subst hzEq
    rcases hItL with ⟨dx, tailL, rfl, hdx, hTailL⟩
    rcases hTailL with ⟨slL, t0, rfl, hslL, ht0⟩
    have ht0Nil : t0 = [] := ht0; subst ht0Nil; rw [List.append_nil] at hMapL
    rcases list_cons_eq_map_bv hMapL with ⟨x, asL, rfl, rfl, hSlLMap⟩
    rcases den_appv_bv_any (op := .bvxor) rfl hR (.inl rfl) with
      ⟨wR, dvsR, xsR, hItR, hMapR, _, rfl⟩
    rcases hItR with ⟨dnx, tailR, rfl, hdnx, hTailR⟩
    rcases hTailR with ⟨slR, t1, rfl, hslR, ht1⟩
    have ht1Nil : t1 = [] := ht1; subst ht1Nil; rw [List.append_nil] at hMapR
    rcases list_cons_eq_map_bv hMapR with ⟨nx, asR, rfl, rfl, hSlRMap⟩
    rcases den_bvnot hdnx with ⟨wx, x2, hx2, hnxEq⟩
    have hwx : wR = wx := SmtSort.bv.inj (Sigma.mk.inj hnxEq).1; subst hwx
    have hnxVal : nx = Ops.Bv.bvnot x2 := dynVal_bv_inj hnxEq; subst hnxVal
    rcases den_var_bv_eq hdx hx2 with ⟨rfl, rfl⟩
    have hslEq := den_list_eq hslL hslR
    rw [hslEq, hSlRMap] at hSlLMap
    have hasEq : asL = asR := (map_bv_inj hSlLMap).symm; subst hasEq
    apply dynVal_eq_of_bv_eq
    rw [bvFold_cons (op := .bvxor) rfl, bvFold_cons (op := .bvxor) rfl]
    exact bvnot_bvxor_left x (bvVariadicFold .bvxor asL)

rare_rewrite bv_xor_ones :
  pBvXorV [plist 0, pbvlit 0 0, plist 1] ↦ pBvNot (pBvXorV [plist 0, plist 1] true)
    with [gLitOnes 0]
  by
    intro tm si hg _ vL vR hL hR _
    have hgo : SemGuardHolds tm si (gLitOnes 0) := hg _ (List.mem_cons_self ..)
    rcases den_appv_bv_any (op := .bvxor) rfl hL (.inl rfl) with
      ⟨w, dvsL, xsL, hItL, hMapL, _, rfl⟩
    rcases hItL with ⟨s0, t1, rfl, hs0, hIt1⟩
    rcases hIt1 with ⟨dlit, t2, rfl, hdlit, hIt2⟩
    rcases hIt2 with ⟨s1, t3, rfl, hs1, ht3⟩
    have ht3Nil : t3 = [] := ht3; subst ht3Nil; rw [List.append_nil] at hMapL
    rcases list_append_eq_map_bv hMapL with ⟨a0, rest1, rfl, hs0Map, hRest1⟩
    rcases list_cons_eq_map_bv hRest1 with ⟨onesV, a1, rfl, rfl, hs1Map⟩
    rcases den_bvlit hdlit with ⟨w1, z, _, _, _, _, hlitEq, ht0, _⟩
    have hw1 : w = w1 := SmtSort.bv.inj (Sigma.mk.inj hlitEq).1; subst hw1
    have honesVal : onesV = BitVec.ofNat w z.toNat := dynVal_bv_inj hlitEq; subst honesVal
    rcases hgo with ⟨dv, w2, z2, ht0', hlit, hpred⟩
    have hdv := den_var_eq ht0' ht0
    simp only [evalLitPred, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hpred
    rcases hpred with ⟨hw2Pos, hz2⟩; subst hz2
    rcases hlit with ⟨hw0, _⟩ | ⟨_, _, _, hbv⟩
    · omega
    · rw [hdv] at hbv
      have hw2 : w = w2 := SmtSort.bv.inj (Sigma.mk.inj hbv).1; subst hw2
      have hAll1 : BitVec.ofNat w z.toNat = BitVec.allOnes w := by
        have h1 : (1 : Nat) ≤ 2 ^ w := Nat.one_le_two_pow
        have hc : (2 : Int) ^ w = ((2 ^ w : Nat) : Int) := by simp
        have hto : (((2 : Int) ^ w - 1 : Int).toNat) = 2 ^ w - 1 := by rw [hc]; omega
        have heq := dynVal_bv_inj hbv
        rw [heq]; apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ofNat, BitVec.toNat_allOnes, hto, Nat.mod_eq_of_lt (by omega)]
      rcases den_bvnot hR with ⟨wR, rVal, hrDen, rfl⟩
      rcases den_appv_bv (op := .bvxor) rfl hrDen with ⟨dvsR, xsR, hItR, hMapR, _, hrEq⟩
      subst hrEq
      rcases hItR with ⟨s0R, tr1, rfl, hs0R, hItR1⟩
      rcases hItR1 with ⟨s1R, tr2, rfl, hs1R, htr2⟩
      have htr2Nil : tr2 = [] := htr2; subst htr2Nil; rw [List.append_nil] at hMapR
      rcases list_append_eq_map_bv hMapR with ⟨b0, b1, rfl, hb0Map, hb1Map⟩
      have hwEq : w = wR := by
        -- From `hsort` (actually wait: `vL.1 = vR.1`!)
        exact SmtSort.bv.inj (by assumption)
      subst hwEq
      have hs0Eq := den_list_eq hs0 hs0R
      have hs1Eq := den_list_eq hs1 hs1R
      rw [hs0Eq, hb0Map] at hs0Map
      rw [hs1Eq, hb1Map] at hs1Map
      have ha0 : a0 = b0 := (map_bv_inj hs0Map).symm; subst ha0
      have ha1 : a1 = b1 := (map_bv_inj hs1Map).symm; subst ha1
      apply dynVal_eq_of_bv_eq
      rw [hAll1, bvFold_append (op := .bvxor) rfl, bvFold_cons (op := .bvxor) rfl,
        bvFold_append (op := .bvxor) rfl]
      apply BitVec.eq_of_getLsbD_eq
      intro i hi; simp [Ops.Bv.bvxor, Ops.Bv.bvnot, hi]

rare_rewrite bv_and_simplify_1 :
  pBvAndV [plist 0, pBvNot (pvar 0), plist 1, pvar 0, plist 2] ↦
    withBvWidth 0 0 (bvxZero (eReg 0))
  by
    intro tm si _ _ vL vR hL hR _
    rcases den_appv_bv_any (op := .bvand) rfl hL (.inl rfl) with
      ⟨w, dvsL, xsL, hItL, hMapL, _, rfl⟩
    rcases hItL with ⟨s0, t1, rfl, _, hIt1⟩
    rcases hIt1 with ⟨dnx, t2, rfl, hdnx, hIt2⟩
    rcases hIt2 with ⟨s1, t3, rfl, _, hIt3⟩
    rcases hIt3 with ⟨dx, t4, rfl, hdx, hIt4⟩
    rcases hIt4 with ⟨s2, t5, rfl, _, ht5⟩
    have ht5Nil : t5 = [] := ht5; subst ht5Nil; rw [List.append_nil] at hMapL
    rcases list_append_eq_map_bv hMapL with ⟨a0, r1, rfl, _, hr1⟩
    rcases list_cons_eq_map_bv hr1 with ⟨nx, r2, rfl, rfl, hr2⟩
    rcases list_append_eq_map_bv hr2 with ⟨a1, r3, rfl, _, hr3⟩
    rcases list_cons_eq_map_bv hr3 with ⟨x, a2, rfl, rfl, _⟩
    rcases den_bvnot hdnx with ⟨w1, x1, hx1, hnxEq⟩
    have hw1 : w = w1 := SmtSort.bv.inj (Sigma.mk.inj hnxEq).1; subst hw1
    have hnxVal : nx = Ops.Bv.bvnot x1 := dynVal_bv_inj hnxEq; subst hnxVal
    have hxEq : x1 = x := den_var_bv_same hx1 hdx; subst hxEq
    rcases den_withBvWidth hR with ⟨⟨w0, x0, ht0, hn0, _, _⟩, hR'⟩
    rcases den_bvx_zero hR' with ⟨wR, heR, _, rfl⟩
    have hwR : wR = w0 := den_num_eq (evalExpr_eReg_mp heR).2.1 hn0; subst hwR
    rcases den_var_bv_eq hdx ht0 with ⟨rfl, rfl⟩
    apply dynVal_eq_of_bv_eq
    rw [bvFold_append (op := .bvand) rfl, bvFold_cons (op := .bvand) rfl,
      bvFold_append (op := .bvand) rfl, bvFold_cons (op := .bvand) rfl]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi; simp [Ops.Bv.bvand, Ops.Bv.bvnot, hi]
    cases x1[i] <;> simp

rare_rewrite bv_and_simplify_2 :
  pBvAndV [plist 0, pvar 0, plist 1, pBvNot (pvar 0), plist 2] ↦
    withBvWidth 0 0 (bvxZero (eReg 0))
  by
    intro tm si _ _ vL vR hL hR _
    rcases den_appv_bv_any (op := .bvand) rfl hL (.inl rfl) with
      ⟨w, dvsL, xsL, hItL, hMapL, _, rfl⟩
    rcases hItL with ⟨s0, t1, rfl, _, hIt1⟩
    rcases hIt1 with ⟨dx, t2, rfl, hdx, hIt2⟩
    rcases hIt2 with ⟨s1, t3, rfl, _, hIt3⟩
    rcases hIt3 with ⟨dnx, t4, rfl, hdnx, hIt4⟩
    rcases hIt4 with ⟨s2, t5, rfl, _, ht5⟩
    have ht5Nil : t5 = [] := ht5; subst ht5Nil; rw [List.append_nil] at hMapL
    rcases list_append_eq_map_bv hMapL with ⟨a0, r1, rfl, _, hr1⟩
    rcases list_cons_eq_map_bv hr1 with ⟨x, r2, rfl, rfl, hr2⟩
    rcases list_append_eq_map_bv hr2 with ⟨a1, r3, rfl, _, hr3⟩
    rcases list_cons_eq_map_bv hr3 with ⟨nx, a2, rfl, rfl, _⟩
    rcases den_bvnot hdnx with ⟨w1, x1, hx1, hnxEq⟩
    have hw1 : w = w1 := SmtSort.bv.inj (Sigma.mk.inj hnxEq).1; subst hw1
    have hnxVal : nx = Ops.Bv.bvnot x1 := dynVal_bv_inj hnxEq; subst hnxVal
    have hxEq : x1 = x := den_var_bv_same hx1 hdx; subst hxEq
    rcases den_withBvWidth hR with ⟨⟨w0, x0, ht0, hn0, _, _⟩, hR'⟩
    rcases den_bvx_zero hR' with ⟨wR, heR, _, rfl⟩
    have hwR : wR = w0 := den_num_eq (evalExpr_eReg_mp heR).2.1 hn0; subst hwR
    rcases den_var_bv_eq hdx ht0 with ⟨rfl, rfl⟩
    apply dynVal_eq_of_bv_eq
    rw [bvFold_append (op := .bvand) rfl, bvFold_cons (op := .bvand) rfl,
      bvFold_append (op := .bvand) rfl, bvFold_cons (op := .bvand) rfl]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi; simp [Ops.Bv.bvand, Ops.Bv.bvnot, hi]
    cases x1[i] <;> simp

rare_rewrite bv_or_simplify_1 :
  pBvOrV [plist 0, pBvNot (pvar 0), plist 1, pvar 0, plist 2] ↦
    pBvNot (withBvWidth 0 0 (bvxZero (eReg 0)))
  by
    intro tm si _ _ vL vR hL hR _
    rcases den_appv_bv_any (op := .bvor) rfl hL (.inl rfl) with
      ⟨w, dvsL, xsL, hItL, hMapL, _, rfl⟩
    rcases hItL with ⟨s0, t1, rfl, _, hIt1⟩
    rcases hIt1 with ⟨dnx, t2, rfl, hdnx, hIt2⟩
    rcases hIt2 with ⟨s1, t3, rfl, _, hIt3⟩
    rcases hIt3 with ⟨dx, t4, rfl, hdx, hIt4⟩
    rcases hIt4 with ⟨s2, t5, rfl, _, ht5⟩
    have ht5Nil : t5 = [] := ht5; subst ht5Nil; rw [List.append_nil] at hMapL
    rcases list_append_eq_map_bv hMapL with ⟨a0, r1, rfl, _, hr1⟩
    rcases list_cons_eq_map_bv hr1 with ⟨nx, r2, rfl, rfl, hr2⟩
    rcases list_append_eq_map_bv hr2 with ⟨a1, r3, rfl, _, hr3⟩
    rcases list_cons_eq_map_bv hr3 with ⟨x, a2, rfl, rfl, _⟩
    rcases den_bvnot hdnx with ⟨w1, x1, hx1, hnxEq⟩
    have hw1 : w = w1 := SmtSort.bv.inj (Sigma.mk.inj hnxEq).1; subst hw1
    have hnxVal : nx = Ops.Bv.bvnot x1 := dynVal_bv_inj hnxEq; subst hnxVal
    have hxEq : x1 = x := den_var_bv_same hx1 hdx; subst hxEq
    rcases den_bvnot hR with ⟨wR, zR, hzR, rfl⟩
    rcases den_withBvWidth hzR with ⟨⟨w0, x0, ht0, hn0, _, _⟩, hzR'⟩
    rcases den_bvx_zero hzR' with ⟨w2, he2, _, hzEq⟩
    have hw2 : wR = w2 := SmtSort.bv.inj (Sigma.mk.inj hzEq).1; subst hw2
    have hz0 : zR = 0#wR := dynVal_bv_inj hzEq; subst hz0
    have hw0 : wR = w0 := den_num_eq (evalExpr_eReg_mp he2).2.1 hn0; subst hw0
    rcases den_var_bv_eq hdx ht0 with ⟨rfl, rfl⟩
    apply dynVal_eq_of_bv_eq
    rw [bvFold_append (op := .bvor) rfl, bvFold_cons (op := .bvor) rfl,
      bvFold_append (op := .bvor) rfl, bvFold_cons (op := .bvor) rfl]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi; simp [Ops.Bv.bvor, Ops.Bv.bvnot, hi]
    cases x1[i] <;> simp

rare_rewrite bv_or_simplify_2 :
  pBvOrV [plist 0, pvar 0, plist 1, pBvNot (pvar 0), plist 2] ↦
    pBvNot (withBvWidth 0 0 (bvxZero (eReg 0)))
  by
    intro tm si _ _ vL vR hL hR _
    rcases den_appv_bv_any (op := .bvor) rfl hL (.inl rfl) with
      ⟨w, dvsL, xsL, hItL, hMapL, _, rfl⟩
    rcases hItL with ⟨s0, t1, rfl, _, hIt1⟩
    rcases hIt1 with ⟨dx, t2, rfl, hdx, hIt2⟩
    rcases hIt2 with ⟨s1, t3, rfl, _, hIt3⟩
    rcases hIt3 with ⟨dnx, t4, rfl, hdnx, hIt4⟩
    rcases hIt4 with ⟨s2, t5, rfl, _, ht5⟩
    have ht5Nil : t5 = [] := ht5; subst ht5Nil; rw [List.append_nil] at hMapL
    rcases list_append_eq_map_bv hMapL with ⟨a0, r1, rfl, _, hr1⟩
    rcases list_cons_eq_map_bv hr1 with ⟨x, r2, rfl, rfl, hr2⟩
    rcases list_append_eq_map_bv hr2 with ⟨a1, r3, rfl, _, hr3⟩
    rcases list_cons_eq_map_bv hr3 with ⟨nx, a2, rfl, rfl, _⟩
    rcases den_bvnot hdnx with ⟨w1, x1, hx1, hnxEq⟩
    have hw1 : w = w1 := SmtSort.bv.inj (Sigma.mk.inj hnxEq).1; subst hw1
    have hnxVal : nx = Ops.Bv.bvnot x1 := dynVal_bv_inj hnxEq; subst hnxVal
    have hxEq : x1 = x := den_var_bv_same hx1 hdx; subst hxEq
    rcases den_bvnot hR with ⟨wR, zR, hzR, rfl⟩
    rcases den_withBvWidth hzR with ⟨⟨w0, x0, ht0, hn0, _, _⟩, hzR'⟩
    rcases den_bvx_zero hzR' with ⟨w2, he2, _, hzEq⟩
    have hw2 : wR = w2 := SmtSort.bv.inj (Sigma.mk.inj hzEq).1; subst hw2
    have hz0 : zR = 0#wR := dynVal_bv_inj hzEq; subst hz0
    have hw0 : wR = w0 := den_num_eq (evalExpr_eReg_mp he2).2.1 hn0; subst hw0
    rcases den_var_bv_eq hdx ht0 with ⟨rfl, rfl⟩
    apply dynVal_eq_of_bv_eq
    rw [bvFold_append (op := .bvor) rfl, bvFold_cons (op := .bvor) rfl,
      bvFold_append (op := .bvor) rfl, bvFold_cons (op := .bvor) rfl]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi; simp [Ops.Bv.bvor, Ops.Bv.bvnot, hi]
    cases x1[i] <;> simp

rare_rewrite bv_xor_simplify_1 :
  pBvXorV [plist 0, pvar 0, plist 1, pvar 0, plist 2] ↦
    pBvXorV [plist 0, plist 1, plist 2] true
  by
    intro tm si _ _ vL vR hL hR hsort
    rcases den_appv_bv_any (op := .bvxor) rfl hL (.inl rfl) with
      ⟨w, dvsL, xsL, hItL, hMapL, _, rfl⟩
    rcases hItL with ⟨s0, t1, rfl, hs0, hIt1⟩
    rcases hIt1 with ⟨dx1, t2, rfl, hdx1, hIt2⟩
    rcases hIt2 with ⟨s1, t3, rfl, hs1, hIt3⟩
    rcases hIt3 with ⟨dx2, t4, rfl, hdx2, hIt4⟩
    rcases hIt4 with ⟨s2, t5, rfl, hs2, ht5⟩
    have ht5Nil : t5 = [] := ht5; subst ht5Nil; rw [List.append_nil] at hMapL
    rcases list_append_eq_map_bv hMapL with ⟨a0, r1, rfl, hs0Map, hr1⟩
    rcases list_cons_eq_map_bv hr1 with ⟨x1, r2, rfl, rfl, hr2⟩
    rcases list_append_eq_map_bv hr2 with ⟨a1, r3, rfl, hs1Map, hr3⟩
    rcases list_cons_eq_map_bv hr3 with ⟨x2, a2, rfl, rfl, hs2Map⟩
    have hxEq : x1 = x2 := den_var_bv_same hdx1 hdx2; subst hxEq
    rcases den_appv_bv_any (op := .bvxor) rfl hR (.inr ⟨w, hsort.symm⟩) with
      ⟨wR, dvsR, xsR, hItR, hMapR, _, rfl⟩
    have hwEq : w = wR := SmtSort.bv.inj hsort; subst hwEq
    rcases hItR with ⟨s0R, tr1, rfl, hs0R, hItR1⟩
    rcases hItR1 with ⟨s1R, tr2, rfl, hs1R, hItR2⟩
    rcases hItR2 with ⟨s2R, tr3, rfl, hs2R, htr3⟩
    have htr3Nil : tr3 = [] := htr3; subst htr3Nil; rw [List.append_nil] at hMapR
    rcases list_append_eq_map_bv hMapR with ⟨b0, br1, rfl, hb0Map, hbr1⟩
    rcases list_append_eq_map_bv hbr1 with ⟨b1, b2, rfl, hb1Map, hb2Map⟩
    rw [den_list_eq hs0 hs0R, hb0Map] at hs0Map
    rw [den_list_eq hs1 hs1R, hb1Map] at hs1Map
    rw [den_list_eq hs2 hs2R, hb2Map] at hs2Map
    have ha0 : a0 = b0 := (map_bv_inj hs0Map).symm; subst ha0
    have ha1 : a1 = b1 := (map_bv_inj hs1Map).symm; subst ha1
    have ha2 : a2 = b2 := (map_bv_inj hs2Map).symm; subst ha2
    apply dynVal_eq_of_bv_eq
    rw [bvFold_append (op := .bvxor) rfl, bvFold_cons (op := .bvxor) rfl,
      bvFold_append (op := .bvxor) rfl, bvFold_cons (op := .bvxor) rfl,
      bvFold_append (op := .bvxor) rfl, bvFold_append (op := .bvxor) rfl]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi; simp [Ops.Bv.bvxor, hi]
    cases x1[i] <;> cases (bvVariadicFold .bvxor a1)[i] <;>
      cases (bvVariadicFold .bvxor a2)[i] <;> rfl

rare_rewrite bv_xor_simplify_2 :
  pBvXorV [plist 0, pvar 0, plist 1, pBvNot (pvar 0), plist 2] ↦
    pBvNot (pBvXorV [plist 0, plist 1, plist 2] true)
  by
    intro tm si _ _ vL vR hL hR hsort
    rcases den_appv_bv_any (op := .bvxor) rfl hL (.inl rfl) with
      ⟨w, dvsL, xsL, hItL, hMapL, _, rfl⟩
    rcases hItL with ⟨s0, t1, rfl, hs0, hIt1⟩
    rcases hIt1 with ⟨dx, t2, rfl, hdx, hIt2⟩
    rcases hIt2 with ⟨s1, t3, rfl, hs1, hIt3⟩
    rcases hIt3 with ⟨dnx, t4, rfl, hdnx, hIt4⟩
    rcases hIt4 with ⟨s2, t5, rfl, hs2, ht5⟩
    have ht5Nil : t5 = [] := ht5; subst ht5Nil; rw [List.append_nil] at hMapL
    rcases list_append_eq_map_bv hMapL with ⟨a0, r1, rfl, hs0Map, hr1⟩
    rcases list_cons_eq_map_bv hr1 with ⟨x, r2, rfl, rfl, hr2⟩
    rcases list_append_eq_map_bv hr2 with ⟨a1, r3, rfl, hs1Map, hr3⟩
    rcases list_cons_eq_map_bv hr3 with ⟨nx, a2, rfl, rfl, hs2Map⟩
    rcases den_bvnot hdnx with ⟨w1, x1, hx1, hnxEq⟩
    have hw1 : w = w1 := SmtSort.bv.inj (Sigma.mk.inj hnxEq).1; subst hw1
    have hnxVal : nx = Ops.Bv.bvnot x1 := dynVal_bv_inj hnxEq; subst hnxVal
    have hxEq : x1 = x := den_var_bv_same hx1 hdx; subst hxEq
    rcases den_bvnot hR with ⟨wR, rVal, hrDen, rfl⟩
    have hwEq : w = wR := SmtSort.bv.inj hsort; subst hwEq
    rcases den_appv_bv (op := .bvxor) rfl hrDen with ⟨dvsR, xsR, hItR, hMapR, _, hrEq⟩
    subst hrEq
    rcases hItR with ⟨s0R, tr1, rfl, hs0R, hItR1⟩
    rcases hItR1 with ⟨s1R, tr2, rfl, hs1R, hItR2⟩
    rcases hItR2 with ⟨s2R, tr3, rfl, hs2R, htr3⟩
    have htr3Nil : tr3 = [] := htr3; subst htr3Nil; rw [List.append_nil] at hMapR
    rcases list_append_eq_map_bv hMapR with ⟨b0, br1, rfl, hb0Map, hbr1⟩
    rcases list_append_eq_map_bv hbr1 with ⟨b1, b2, rfl, hb1Map, hb2Map⟩
    rw [den_list_eq hs0 hs0R, hb0Map] at hs0Map
    rw [den_list_eq hs1 hs1R, hb1Map] at hs1Map
    rw [den_list_eq hs2 hs2R, hb2Map] at hs2Map
    have ha0 : a0 = b0 := (map_bv_inj hs0Map).symm; subst ha0
    have ha1 : a1 = b1 := (map_bv_inj hs1Map).symm; subst ha1
    have ha2 : a2 = b2 := (map_bv_inj hs2Map).symm; subst ha2
    apply dynVal_eq_of_bv_eq
    rw [bvFold_append (op := .bvxor) rfl, bvFold_cons (op := .bvxor) rfl,
      bvFold_append (op := .bvxor) rfl, bvFold_cons (op := .bvxor) rfl,
      bvFold_append (op := .bvxor) rfl, bvFold_append (op := .bvxor) rfl]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi; simp [Ops.Bv.bvxor, Ops.Bv.bvnot, hi]
    cases x1[i] <;> cases (bvVariadicFold .bvxor a1)[i] <;>
      cases (bvVariadicFold .bvxor a2)[i] <;> rfl

rare_rewrite bv_xor_simplify_3 :
  pBvXorV [plist 0, pBvNot (pvar 0), plist 1, pvar 0, plist 2] ↦
    pBvNot (pBvXorV [plist 0, plist 1, plist 2] true)
  by
    intro tm si _ _ vL vR hL hR hsort
    rcases den_appv_bv_any (op := .bvxor) rfl hL (.inl rfl) with
      ⟨w, dvsL, xsL, hItL, hMapL, _, rfl⟩
    rcases hItL with ⟨s0, t1, rfl, hs0, hIt1⟩
    rcases hIt1 with ⟨dnx, t2, rfl, hdnx, hIt2⟩
    rcases hIt2 with ⟨s1, t3, rfl, hs1, hIt3⟩
    rcases hIt3 with ⟨dx, t4, rfl, hdx, hIt4⟩
    rcases hIt4 with ⟨s2, t5, rfl, hs2, ht5⟩
    have ht5Nil : t5 = [] := ht5; subst ht5Nil; rw [List.append_nil] at hMapL
    rcases list_append_eq_map_bv hMapL with ⟨a0, r1, rfl, hs0Map, hr1⟩
    rcases list_cons_eq_map_bv hr1 with ⟨nx, r2, rfl, rfl, hr2⟩
    rcases list_append_eq_map_bv hr2 with ⟨a1, r3, rfl, hs1Map, hr3⟩
    rcases list_cons_eq_map_bv hr3 with ⟨x, a2, rfl, rfl, hs2Map⟩
    rcases den_bvnot hdnx with ⟨w1, x1, hx1, hnxEq⟩
    have hw1 : w = w1 := SmtSort.bv.inj (Sigma.mk.inj hnxEq).1; subst hw1
    have hnxVal : nx = Ops.Bv.bvnot x1 := dynVal_bv_inj hnxEq; subst hnxVal
    have hxEq : x1 = x := den_var_bv_same hx1 hdx; subst hxEq
    rcases den_bvnot hR with ⟨wR, rVal, hrDen, rfl⟩
    have hwEq : w = wR := SmtSort.bv.inj hsort; subst hwEq
    rcases den_appv_bv (op := .bvxor) rfl hrDen with ⟨dvsR, xsR, hItR, hMapR, _, hrEq⟩
    subst hrEq
    rcases hItR with ⟨s0R, tr1, rfl, hs0R, hItR1⟩
    rcases hItR1 with ⟨s1R, tr2, rfl, hs1R, hItR2⟩
    rcases hItR2 with ⟨s2R, tr3, rfl, hs2R, htr3⟩
    have htr3Nil : tr3 = [] := htr3; subst htr3Nil; rw [List.append_nil] at hMapR
    rcases list_append_eq_map_bv hMapR with ⟨b0, br1, rfl, hb0Map, hbr1⟩
    rcases list_append_eq_map_bv hbr1 with ⟨b1, b2, rfl, hb1Map, hb2Map⟩
    rw [den_list_eq hs0 hs0R, hb0Map] at hs0Map
    rw [den_list_eq hs1 hs1R, hb1Map] at hs1Map
    rw [den_list_eq hs2 hs2R, hb2Map] at hs2Map
    have ha0 : a0 = b0 := (map_bv_inj hs0Map).symm; subst ha0
    have ha1 : a1 = b1 := (map_bv_inj hs1Map).symm; subst ha1
    have ha2 : a2 = b2 := (map_bv_inj hs2Map).symm; subst ha2
    apply dynVal_eq_of_bv_eq
    rw [bvFold_append (op := .bvxor) rfl, bvFold_cons (op := .bvxor) rfl,
      bvFold_append (op := .bvxor) rfl, bvFold_cons (op := .bvxor) rfl,
      bvFold_append (op := .bvxor) rfl, bvFold_append (op := .bvxor) rfl]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi; simp [Ops.Bv.bvxor, Ops.Bv.bvnot, hi]
    cases x1[i] <;> cases (bvVariadicFold .bvxor a1)[i] <;>
      cases (bvVariadicFold .bvxor a2)[i] <;> rfl

/-! ## 3. Bitwise-over-Concat Pullup Schemas & Rules (9 Rules) -/

private theorem sound_concat_pullup1 {op : NodeOp} (hop : isBvVariadicOp op = true)
    (hdist : ∀ {w1 w2 : Nat} (x z : BitVec w1) (y u : BitVec w2),
      bvNary2Sem op (Ops.Bv.bvconcat x y) (Ops.Bv.bvconcat z u) =
        Ops.Bv.bvconcat (bvNary2Sem op x z) (bvNary2Sem op y u)) :
    (mkRewriteRule
      (papp op [pBvConcat (pvar 0) (pvar 1), pBvConcat (pvar 2) (pvar 3)])
      (pBvConcat (papp op [pvar 0, pvar 2]) (papp op [pvar 1, pvar 3]))).Sound := by
  intro tm si _ _ vL vR hL hR _
  rcases den_bv_nary2 hop hL with ⟨w, c1, c2, hc1, hc2, rfl⟩
  rcases den_bvconcat hc1 with ⟨wx, wy, x, y, hx, hy, hc1Eq⟩
  have hwc1 : w = wx + wy := SmtSort.bv.inj (Sigma.mk.inj hc1Eq).1; subst hwc1
  have hc1Val : c1 = Ops.Bv.bvconcat x y := dynVal_bv_inj hc1Eq; subst hc1Val
  rcases den_bvconcat hc2 with ⟨wz, wu, z, u, hz, hu, hc2Eq⟩
  rcases den_bvconcat hR with ⟨wr1, wr2, r1, r2, hr1, hr2, rfl⟩
  rcases den_bv_nary2 hop hr1 with ⟨wa, x', z', hx', hz', hr1Eq⟩
  have hwa : wr1 = wa := SmtSort.bv.inj (Sigma.mk.inj hr1Eq).1; subst hwa
  have hr1Val : r1 = bvNary2Sem op x' z' := dynVal_bv_inj hr1Eq; subst hr1Val
  rcases den_bv_nary2 hop hr2 with ⟨wb, y', u', hy', hu', hr2Eq⟩
  have hwb : wr2 = wb := SmtSort.bv.inj (Sigma.mk.inj hr2Eq).1; subst hwb
  have hr2Val : r2 = bvNary2Sem op y' u' := dynVal_bv_inj hr2Eq; subst hr2Val
  rcases den_var_bv_eq hx hx' with ⟨rfl, rfl⟩
  rcases den_var_bv_eq hy hy' with ⟨rfl, rfl⟩
  rcases den_var_bv_eq hz hz' with ⟨rfl, rfl⟩
  rcases den_var_bv_eq hu hu' with ⟨rfl, rfl⟩
  have hc2Val : c2 = Ops.Bv.bvconcat z u := dynVal_bv_inj hc2Eq; subst hc2Val
  exact dynVal_eq_of_bv_eq (hdist x z y u)

private theorem sound_concat_pullup2 {op : NodeOp} (hop : isBvVariadicOp op = true)
    (hpull : ∀ {R : Type} {U D : Nat → Type} {wy wz : Nat} (_hwy : 0 < wy) (_hwz : 0 < wz),
      ∀ (x : BitVec (wy + wz)) (y : BitVec wy) (z : BitVec wz),
        (⟨.bv (wy + wz), bvNary2Sem op x (Ops.Bv.bvconcat y z)⟩ : DynVal R U D) =
          ⟨.bv (((wy + wz - 1) - wz + 1) + ((wz - 1) - 0 + 1)),
            Ops.Bv.bvconcat
              (bvNary2Sem op (Ops.Bv.bvextract (wy + wz - 1) wz x) (y.cast (by omega)))
              (bvNary2Sem op (Ops.Bv.bvextract (wz - 1) 0 x) (z.cast (by omega)))⟩) :
    (mkRewriteRule
      (papp op [pvar 0, pBvConcat (pvar 1) (pvar 2)])
      (withBvWidth 0 0 (withBvWidth 1 2
        (pBvConcat
          (papp op [pBvExtract (pnumx (eSub (eReg 0) (eLit 1))) (pnumx (eReg 1)) (pvar 0), pvar 1])
          (papp op [pBvExtract (pnumx (eSub (eReg 1) (eLit 1))) (pnumx (eLit 0)) (pvar 0),
            pvar 2]))))
      [] [gWidth 2 1]).Sound := by
  intro tm si hg _ vL vR hL hR _
  have hgw1 : SemGuardHolds tm si (gWidth 2 1) := hg _ (List.mem_cons_self ..)
  rcases den_bv_nary2 hop hL with ⟨w, x, cyz, hx, hcyz, rfl⟩
  rcases den_bvconcat hcyz with ⟨wy, wz, y, z, hy, hz, hcyzEq⟩
  have hwEq : w = wy + wz := SmtSort.bv.inj (Sigma.mk.inj hcyzEq).1; subst hwEq
  have hcyzVal : cyz = Ops.Bv.bvconcat y z := dynVal_bv_inj hcyzEq; subst hcyzVal
  rcases hgw1 with ⟨wy', y', hy', _, hwyPos, _⟩
  rcases den_var_bv_eq hy hy' with ⟨rfl, rfl⟩
  rcases den_withBvWidth hR with ⟨⟨w0, x0, hx0, hn0, _, _⟩, hR1⟩
  rcases den_withBvWidth hR1 with ⟨⟨wz0, z0, hz0, hn1, hwzPos, _⟩, hR2⟩
  rcases den_var_bv_eq hx hx0 with ⟨rfl, rfl⟩
  rcases den_var_bv_eq hz hz0 with ⟨rfl, rfl⟩
  rcases den_bvconcat hR2 with ⟨wHi, wLo, rHi, rLo, hrHi, hrLo, rfl⟩
  rcases den_bv_nary2 hop hrHi with ⟨wa, eHi, y2, heHi, hy2, hrHiEq⟩
  have hwa : wHi = wa := SmtSort.bv.inj (Sigma.mk.inj hrHiEq).1; subst hwa
  have hrHiVal : rHi = bvNary2Sem op eHi y2 := dynVal_bv_inj hrHiEq; subst hrHiVal
  rcases den_bv_nary2 hop hrLo with ⟨wb, eLo, z2, heLo, hz2, hrLoEq⟩
  have hwb : wLo = wb := SmtSort.bv.inj (Sigma.mk.inj hrLoEq).1; subst hwb
  have hrLoVal : rLo = bvNary2Sem op eLo z2 := dynVal_bv_inj hrLoEq; subst hrLoVal
  rcases den_bvextract heHi with ⟨hi1, lo1, wx1, x1, hhi1, hlo1, hx1, heHiEq⟩
  rcases den_var_bv_eq hx hx1 with ⟨rfl, rfl⟩
  rcases den_numx hhi1 with ⟨hi1N, heSub1, hhi1Eq⟩
  have hhi1N : hi1 = hi1N := Int.ofNat.inj (eq_of_heq (Sigma.mk.inj hhi1Eq).2); subst hhi1N
  rcases evalExpr_sub_mp (exprPreserves_pushr 0) (exprPreserves_pushi _) heSub1 with
    ⟨sa1, sb1, hsa1, hsb1, _, rfl⟩
  have hsa1Eq : sa1 = wy + wz := den_num_eq (evalExpr_eReg_mp hsa1).2.1 hn0; subst hsa1Eq
  have hsb1Eq : sb1 = 1 := evalExpr_eLit_mp (by decide) hsb1; subst hsb1Eq
  rcases den_numx hlo1 with ⟨lo1N, heReg1, hlo1Eq⟩
  have hlo1N : lo1 = lo1N := Int.ofNat.inj (eq_of_heq (Sigma.mk.inj hlo1Eq).2); subst hlo1N
  have hlo1Eq' : lo1 = wz := den_num_eq (evalExpr_eReg_mp heReg1).2.1 hn1; subst lo1
  rcases den_bvextract heLo with ⟨hi2, lo2, wx2, x2, hhi2, hlo2, hx2, heLoEq⟩
  rcases den_var_bv_eq hx hx2 with ⟨rfl, rfl⟩
  rcases den_numx hhi2 with ⟨hi2N, heSub2, hhi2Eq⟩
  have hhi2N : hi2 = hi2N := Int.ofNat.inj (eq_of_heq (Sigma.mk.inj hhi2Eq).2); subst hhi2N
  rcases evalExpr_sub_mp (exprPreserves_pushr 1) (exprPreserves_pushi _) heSub2 with
    ⟨sa2, sb2, hsa2, hsb2, _, rfl⟩
  have hsa2Eq : sa2 = wz := den_num_eq (evalExpr_eReg_mp hsa2).2.1 hn1; subst sa2
  have hsb2Eq : sb2 = 1 := evalExpr_eLit_mp (by decide) hsb2; subst hsb2Eq
  have hlo2Eq : lo2 = 0 :=
    Int.ofNat.inj (eq_of_heq (Sigma.mk.inj (den_numx_lit (by decide) hlo2)).2); subst hlo2Eq
  have hwaEq : wHi = (wy + wz - 1) - wz + 1 := SmtSort.bv.inj (Sigma.mk.inj heHiEq).1
  have hwbEq : wLo = (wz - 1) - 0 + 1 := SmtSort.bv.inj (Sigma.mk.inj heLoEq).1
  subst hwaEq; subst hwbEq
  have heHiVal : eHi = Ops.Bv.bvextract (wy + wz - 1) wz x := dynVal_bv_inj heHiEq
  subst heHiVal
  have heLoVal : eLo = Ops.Bv.bvextract (wz - 1) 0 x := dynVal_bv_inj heLoEq
  subst heLoVal
  rcases den_var_bv_eq hy hy2 with ⟨hwyC, rfl⟩
  rcases den_var_bv_eq hz hz2 with ⟨hwzC, rfl⟩
  exact hpull hwyPos hwzPos x y z

private theorem sound_concat_pullup3 {op : NodeOp} (hop : isBvVariadicOp op = true)
    (hcomm : ∀ {w : Nat} (a b : BitVec w), bvNary2Sem op a b = bvNary2Sem op b a)
    (hpull : ∀ {R : Type} {U D : Nat → Type} {wy wz : Nat} (_hwy : 0 < wy) (_hwz : 0 < wz),
      ∀ (x : BitVec (wy + wz)) (y : BitVec wy) (z : BitVec wz),
        (⟨.bv (wy + wz), bvNary2Sem op x (Ops.Bv.bvconcat y z)⟩ : DynVal R U D) =
          ⟨.bv (((wy + wz - 1) - wz + 1) + ((wz - 1) - 0 + 1)),
            Ops.Bv.bvconcat
              (bvNary2Sem op (Ops.Bv.bvextract (wy + wz - 1) wz x) (y.cast (by omega)))
              (bvNary2Sem op (Ops.Bv.bvextract (wz - 1) 0 x) (z.cast (by omega)))⟩) :
    (mkRewriteRule
      (papp op [pBvConcat (pvar 1) (pvar 2), pvar 0])
      (withBvWidth 0 0 (withBvWidth 1 2
        (pBvConcat
          (papp op [pvar 1, pBvExtract (pnumx (eSub (eReg 0) (eLit 1))) (pnumx (eReg 1)) (pvar 0)])
          (papp op [pvar 2,
            pBvExtract (pnumx (eSub (eReg 1) (eLit 1))) (pnumx (eLit 0)) (pvar 0)]))))
      [] [gWidth 2 1]).Sound := by
  intro tm si hg _ vL vR hL hR _
  have hgw1 : SemGuardHolds tm si (gWidth 2 1) := hg _ (List.mem_cons_self ..)
  rcases den_bv_nary2 hop hL with ⟨w, cyz, x, hcyz, hx, rfl⟩
  rcases den_bvconcat hcyz with ⟨wy, wz, y, z, hy, hz, hcyzEq⟩
  have hwEq : w = wy + wz := SmtSort.bv.inj (Sigma.mk.inj hcyzEq).1; subst hwEq
  have hcyzVal : cyz = Ops.Bv.bvconcat y z := dynVal_bv_inj hcyzEq; subst hcyzVal
  rcases hgw1 with ⟨wy', y', hy', _, hwyPos, _⟩
  rcases den_var_bv_eq hy hy' with ⟨rfl, rfl⟩
  rcases den_withBvWidth hR with ⟨⟨w0, x0, hx0, hn0, _, _⟩, hR1⟩
  rcases den_withBvWidth hR1 with ⟨⟨wz0, z0, hz0, hn1, hwzPos, _⟩, hR2⟩
  rcases den_var_bv_eq hx hx0 with ⟨rfl, rfl⟩
  rcases den_var_bv_eq hz hz0 with ⟨rfl, rfl⟩
  rcases den_bvconcat hR2 with ⟨wHi, wLo, rHi, rLo, hrHi, hrLo, rfl⟩
  rcases den_bv_nary2 hop hrHi with ⟨wa, y2, eHi, hy2, heHi, hrHiEq⟩
  have hwa : wHi = wa := SmtSort.bv.inj (Sigma.mk.inj hrHiEq).1; subst hwa
  have hrHiVal : rHi = bvNary2Sem op y2 eHi := dynVal_bv_inj hrHiEq; subst hrHiVal
  rcases den_bv_nary2 hop hrLo with ⟨wb, z2, eLo, hz2, heLo, hrLoEq⟩
  have hwb : wLo = wb := SmtSort.bv.inj (Sigma.mk.inj hrLoEq).1; subst hwb
  have hrLoVal : rLo = bvNary2Sem op z2 eLo := dynVal_bv_inj hrLoEq; subst hrLoVal
  rcases den_bvextract heHi with ⟨hi1, lo1, wx1, x1, hhi1, hlo1, hx1, heHiEq⟩
  rcases den_var_bv_eq hx hx1 with ⟨rfl, rfl⟩
  rcases den_numx hhi1 with ⟨hi1N, heSub1, hhi1Eq⟩
  have hhi1N : hi1 = hi1N := Int.ofNat.inj (eq_of_heq (Sigma.mk.inj hhi1Eq).2); subst hhi1N
  rcases evalExpr_sub_mp (exprPreserves_pushr 0) (exprPreserves_pushi _) heSub1 with
    ⟨sa1, sb1, hsa1, hsb1, _, rfl⟩
  have hsa1Eq : sa1 = wy + wz := den_num_eq (evalExpr_eReg_mp hsa1).2.1 hn0; subst hsa1Eq
  have hsb1Eq : sb1 = 1 := evalExpr_eLit_mp (by decide) hsb1; subst hsb1Eq
  rcases den_numx hlo1 with ⟨lo1N, heReg1, hlo1Eq⟩
  have hlo1N : lo1 = lo1N := Int.ofNat.inj (eq_of_heq (Sigma.mk.inj hlo1Eq).2); subst hlo1N
  have hlo1Eq' : lo1 = wz := den_num_eq (evalExpr_eReg_mp heReg1).2.1 hn1; subst lo1
  rcases den_bvextract heLo with ⟨hi2, lo2, wx2, x2, hhi2, hlo2, hx2, heLoEq⟩
  rcases den_var_bv_eq hx hx2 with ⟨rfl, rfl⟩
  rcases den_numx hhi2 with ⟨hi2N, heSub2, hhi2Eq⟩
  have hhi2N : hi2 = hi2N := Int.ofNat.inj (eq_of_heq (Sigma.mk.inj hhi2Eq).2); subst hhi2N
  rcases evalExpr_sub_mp (exprPreserves_pushr 1) (exprPreserves_pushi _) heSub2 with
    ⟨sa2, sb2, hsa2, hsb2, _, rfl⟩
  have hsa2Eq : sa2 = wz := den_num_eq (evalExpr_eReg_mp hsa2).2.1 hn1; subst sa2
  have hsb2Eq : sb2 = 1 := evalExpr_eLit_mp (by decide) hsb2; subst hsb2Eq
  have hlo2Eq : lo2 = 0 :=
    Int.ofNat.inj (eq_of_heq (Sigma.mk.inj (den_numx_lit (by decide) hlo2)).2); subst hlo2Eq
  have hwaEq : wHi = (wy + wz - 1) - wz + 1 := SmtSort.bv.inj (Sigma.mk.inj heHiEq).1
  have hwbEq : wLo = (wz - 1) - 0 + 1 := SmtSort.bv.inj (Sigma.mk.inj heLoEq).1
  subst hwaEq; subst hwbEq
  have heHiVal : eHi = Ops.Bv.bvextract (wy + wz - 1) wz x := dynVal_bv_inj heHiEq
  subst heHiVal
  have heLoVal : eLo = Ops.Bv.bvextract (wz - 1) 0 x := dynVal_bv_inj heLoEq
  subst heLoVal
  rcases den_var_bv_eq hy hy2 with ⟨hwyC, rfl⟩
  rcases den_var_bv_eq hz hz2 with ⟨hwzC, rfl⟩
  rw [hcomm (Ops.Bv.bvconcat y z) x, hcomm (y.cast _) _, hcomm (z.cast _) _]
  exact hpull hwyPos hwzPos x y z

rare_rewrite bv_and_concat_pullup :
  pBvAnd2 (pBvConcat (pvar 0) (pvar 1)) (pBvConcat (pvar 2) (pvar 3)) ↦
    pBvConcat (pBvAnd2 (pvar 0) (pvar 2)) (pBvAnd2 (pvar 1) (pvar 3))
  by exact sound_concat_pullup1 (op := .bvand) rfl (fun x z y u => bvand_concat_distrib x z y u)

rare_rewrite bv_and_concat_pullup2 :
  pBvAnd2 (pvar 0) (pBvConcat (pvar 1) (pvar 2)) ↦
    withBvWidth 0 0 (withBvWidth 1 2
      (pBvConcat
        (pBvAnd2 (pBvExtract (pnumx (eSub (eReg 0) (eLit 1))) (pnumx (eReg 1)) (pvar 0)) (pvar 1))
        (pBvAnd2 (pBvExtract (pnumx (eSub (eReg 1) (eLit 1))) (pnumx (eLit 0)) (pvar 0))
          (pvar 2))))
    with [gWidth 2 1]
  by
    exact sound_concat_pullup2 (op := .bvand) rfl
      (fun h1 h2 x y z => bvand_concat_pullup2_dyn h1 h2 x y z)

rare_rewrite bv_and_concat_pullup3 :
  pBvAnd2 (pBvConcat (pvar 1) (pvar 2)) (pvar 0) ↦
    withBvWidth 0 0 (withBvWidth 1 2
      (pBvConcat
        (pBvAnd2 (pvar 1) (pBvExtract (pnumx (eSub (eReg 0) (eLit 1))) (pnumx (eReg 1)) (pvar 0)))
        (pBvAnd2 (pvar 2)
          (pBvExtract (pnumx (eSub (eReg 1) (eLit 1))) (pnumx (eLit 0)) (pvar 0)))))
    with [gWidth 2 1]
  by
    exact sound_concat_pullup3 (op := .bvand) rfl (fun a b => Ops.Bv.bvand_comm a b)
      (fun h1 h2 x y z => bvand_concat_pullup2_dyn h1 h2 x y z)

rare_rewrite bv_or_concat_pullup :
  pBvOr2 (pBvConcat (pvar 0) (pvar 1)) (pBvConcat (pvar 2) (pvar 3)) ↦
    pBvConcat (pBvOr2 (pvar 0) (pvar 2)) (pBvOr2 (pvar 1) (pvar 3))
  by exact sound_concat_pullup1 (op := .bvor) rfl (fun x z y u => bvor_concat_distrib x z y u)

rare_rewrite bv_or_concat_pullup2 :
  pBvOr2 (pvar 0) (pBvConcat (pvar 1) (pvar 2)) ↦
    withBvWidth 0 0 (withBvWidth 1 2
      (pBvConcat
        (pBvOr2 (pBvExtract (pnumx (eSub (eReg 0) (eLit 1))) (pnumx (eReg 1)) (pvar 0)) (pvar 1))
        (pBvOr2 (pBvExtract (pnumx (eSub (eReg 1) (eLit 1))) (pnumx (eLit 0)) (pvar 0))
          (pvar 2))))
    with [gWidth 2 1]
  by
    exact sound_concat_pullup2 (op := .bvor) rfl
      (fun h1 h2 x y z => bvor_concat_pullup2_dyn h1 h2 x y z)

rare_rewrite bv_or_concat_pullup3 :
  pBvOr2 (pBvConcat (pvar 1) (pvar 2)) (pvar 0) ↦
    withBvWidth 0 0 (withBvWidth 1 2
      (pBvConcat
        (pBvOr2 (pvar 1) (pBvExtract (pnumx (eSub (eReg 0) (eLit 1))) (pnumx (eReg 1)) (pvar 0)))
        (pBvOr2 (pvar 2)
          (pBvExtract (pnumx (eSub (eReg 1) (eLit 1))) (pnumx (eLit 0)) (pvar 0)))))
    with [gWidth 2 1]
  by
    exact sound_concat_pullup3 (op := .bvor) rfl (fun a b => Ops.Bv.bvor_comm a b)
      (fun h1 h2 x y z => bvor_concat_pullup2_dyn h1 h2 x y z)

rare_rewrite bv_xor_concat_pullup :
  pBvXor2 (pBvConcat (pvar 0) (pvar 1)) (pBvConcat (pvar 2) (pvar 3)) ↦
    pBvConcat (pBvXor2 (pvar 0) (pvar 2)) (pBvXor2 (pvar 1) (pvar 3))
  by exact sound_concat_pullup1 (op := .bvxor) rfl (fun x z y u => bvxor_concat_distrib x z y u)

rare_rewrite bv_xor_concat_pullup2 :
  pBvXor2 (pvar 0) (pBvConcat (pvar 1) (pvar 2)) ↦
    withBvWidth 0 0 (withBvWidth 1 2
      (pBvConcat
        (pBvXor2 (pBvExtract (pnumx (eSub (eReg 0) (eLit 1))) (pnumx (eReg 1)) (pvar 0)) (pvar 1))
        (pBvXor2 (pBvExtract (pnumx (eSub (eReg 1) (eLit 1))) (pnumx (eLit 0)) (pvar 0))
          (pvar 2))))
    with [gWidth 2 1]
  by
    exact sound_concat_pullup2 (op := .bvxor) rfl
      (fun h1 h2 x y z => bvxor_concat_pullup2_dyn h1 h2 x y z)

rare_rewrite bv_xor_concat_pullup3 :
  pBvXor2 (pBvConcat (pvar 1) (pvar 2)) (pvar 0) ↦
    withBvWidth 0 0 (withBvWidth 1 2
      (pBvConcat
        (pBvXor2 (pvar 1) (pBvExtract (pnumx (eSub (eReg 0) (eLit 1))) (pnumx (eReg 1)) (pvar 0)))
        (pBvXor2 (pvar 2)
          (pBvExtract (pnumx (eSub (eReg 1) (eLit 1))) (pnumx (eLit 0)) (pvar 0)))))
    with [gWidth 2 1]
  by
    exact sound_concat_pullup3 (op := .bvxor) rfl (fun a b => Ops.Bv.bvxor_comm a b)
      (fun h1 h2 x y z => bvxor_concat_pullup2_dyn h1 h2 x y z)

/-- All 36 named verified rules in `BvBitwise`. -/
def bvBitwiseNamedRules : List (String × VerifiedRule) :=
  [ ("bv_nand_eliminate", toVerifiedRule bv_nand_eliminate)
  , ("bv_nor_eliminate", toVerifiedRule bv_nor_eliminate)
  , ("bv_xnor_eliminate", toVerifiedRule bv_xnor_eliminate)
  , ("bv_not_idemp", toVerifiedRule bv_not_idemp)
  , ("bv_not_zero", toVerifiedRule bv_not_zero)
  , ("bv_not_ones", toVerifiedRule bv_not_ones)
  , ("bv_commutative_and", toVerifiedRule bv_commutative_and)
  , ("bv_commutative_or", toVerifiedRule bv_commutative_or)
  , ("bv_commutative_xor", toVerifiedRule bv_commutative_xor)
  , ("bv_and_self", toVerifiedRule bv_and_self)
  , ("bv_or_self", toVerifiedRule bv_or_self)
  , ("bv_xor_duplicate", toVerifiedRule bv_xor_duplicate)
  , ("bv_and_zero", toVerifiedRule bv_and_zero)
  , ("bv_and_ones", toVerifiedRule bv_and_ones)
  , ("bv_or_zero", toVerifiedRule bv_or_zero)
  , ("bv_or_ones", toVerifiedRule bv_or_ones)
  , ("bv_xor_zero", toVerifiedRule bv_xor_zero)
  , ("bv_xor_not", toVerifiedRule bv_xor_not)
  , ("bv_not_xor", toVerifiedRule bv_not_xor)
  , ("bv_xor_ones", toVerifiedRule bv_xor_ones)
  , ("bv_and_simplify_1", toVerifiedRule bv_and_simplify_1)
  , ("bv_and_simplify_2", toVerifiedRule bv_and_simplify_2)
  , ("bv_or_simplify_1", toVerifiedRule bv_or_simplify_1)
  , ("bv_or_simplify_2", toVerifiedRule bv_or_simplify_2)
  , ("bv_xor_simplify_1", toVerifiedRule bv_xor_simplify_1)
  , ("bv_xor_simplify_2", toVerifiedRule bv_xor_simplify_2)
  , ("bv_xor_simplify_3", toVerifiedRule bv_xor_simplify_3)
  , ("bv_and_concat_pullup", toVerifiedRule bv_and_concat_pullup)
  , ("bv_and_concat_pullup2", toVerifiedRule bv_and_concat_pullup2)
  , ("bv_and_concat_pullup3", toVerifiedRule bv_and_concat_pullup3)
  , ("bv_or_concat_pullup", toVerifiedRule bv_or_concat_pullup)
  , ("bv_or_concat_pullup2", toVerifiedRule bv_or_concat_pullup2)
  , ("bv_or_concat_pullup3", toVerifiedRule bv_or_concat_pullup3)
  , ("bv_xor_concat_pullup", toVerifiedRule bv_xor_concat_pullup)
  , ("bv_xor_concat_pullup2", toVerifiedRule bv_xor_concat_pullup2)
  , ("bv_xor_concat_pullup3", toVerifiedRule bv_xor_concat_pullup3)
  ]

end

end LeanQbe.T.Examples.Cpc.Rare.Lib.BvBitwise
