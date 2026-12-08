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
# BitVec RARE Rewrite Library: Shifts & Rotations (`BvShift`)

18 kernel-verified (`<= std3`, width-polymorphic) BitVec RARE rewrite rules covering:
- Shifting `0` (`bv_{shl,lshr,ashr}_zero`, 3 rules),
- Shifting by `0` (`bv_{shl,lshr,ashr}_by_const_0`, 3 rules),
- Constant shifts `< w` and `≥ w` (`bv_{shl,lshr,ashr}_by_const_{1,2}`, 6 rules),
- Zero rotations and general modular rotation eliminations (`bv_rotate_{left,right}_zero`,
  `bv_rotate_{left,right}_eliminate_{1,2}`, 6 rules).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cpc.Rare.Lib.BvShift

open LeanQbe.T.Examples.Cpc
open LeanQbe.T.Examples.Cpc.SmtLib2
open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Cpc.Rare
open LeanQbe.T.Examples.Cpc.Rare.Dsl
open LeanQbe.T.Examples.Cpc.Rare.Lib.BvLemmas
open LeanQbe.T.Examples.Cpc.Rare.Lib.BvUnpack

@[expose] public section

/-! ## 1. Shift-of-Zero & Shift-by-Zero Rules (6 Rules) -/

rare_rewrite bv_shl_zero :
  pBvShl (pbvlit 1 0) (pvar 0) ↦ bvxZero (eReg 0) with [gLitZero 1, gWidth 0 0]
  by exact sound_bv_bin_zero_left_zero (op := .bvshl) rfl (fun a => bvshl_zero_left a)

rare_rewrite bv_lshr_zero :
  pBvLshr (pbvlit 1 0) (pvar 0) ↦ bvxZero (eReg 0) with [gLitZero 1, gWidth 0 0]
  by exact sound_bv_bin_zero_left_zero (op := .bvlshr) rfl (fun a => bvlshr_zero_left a)

rare_rewrite bv_ashr_zero :
  pBvAshr (pbvlit 1 0) (pvar 0) ↦ bvxZero (eReg 0) with [gLitZero 1, gWidth 0 0]
  by exact sound_bv_bin_zero_left_zero (op := .bvashr) rfl (fun a => bvashr_zero_left a)

rare_rewrite bv_shl_by_const_0 :
  pBvShl (pvar 0) (withBvWidth 0 0 (bvxZero (eReg 0))) ↦ pvar 0 with [gWidth 0 0]
  by exact sound_bv_bin_zero_right_id (op := .bvshl) rfl (fun x => Ops.Bv.bvshl_zero x)

rare_rewrite bv_lshr_by_const_0 :
  pBvLshr (pvar 0) (withBvWidth 0 0 (bvxZero (eReg 0))) ↦ pvar 0 with [gWidth 0 0]
  by exact sound_bv_bin_zero_right_id (op := .bvlshr) rfl (fun x => Ops.Bv.bvlshr_zero x)

rare_rewrite bv_ashr_by_const_0 :
  pBvAshr (pvar 0) (withBvWidth 0 0 (bvxZero (eReg 0))) ↦ pvar 0 with [gWidth 0 0]
  by exact sound_bv_bin_zero_right_id (op := .bvashr) rfl (fun x => Ops.Bv.bvashr_zero x)

/-! ## 2. Constant Shift Eliminations `< w` and `≥ w` (6 Rules) -/

private theorem bvlit_numv_eq {tm : TheoryModel} {si : SemInst tm} {r rn w : Nat} {z : Int}
    (ht : si.terms r = some ⟨.bv w, BitVec.ofNat w z.toNat⟩)
    (_hz0 : 0 ≤ z) (_hzLt : z < 2 ^ w)
    (hgn : ∃ dv n, si.terms r = some dv ∧ si.nums rn = some n ∧ n < u64Limit ∧ SemNumVal n dv) :
    ∃ amt, si.nums rn = some amt ∧ amt < 2 ^ w ∧ BitVec.ofNat w z.toNat = BitVec.ofNat w amt := by
  rcases hgn with ⟨dv, amt, ht', hn, _, hsem⟩
  have hdv := den_var_eq ht' ht
  rcases hsem with hInt | ⟨w2, _, hamtLt, hBv⟩
  · rw [hdv] at hInt; cases (Sigma.mk.inj hInt).1
  · rw [hdv] at hBv
    have hw2 : w = w2 := SmtSort.bv.inj (Sigma.mk.inj hBv).1; subst hw2
    exact ⟨amt, hn, hamtLt, dynVal_bv_inj hBv⟩

rare_rewrite bv_shl_by_const_1 :
  pBvShl (pvar 0) (pbvlit 1 0) ↦
    withNumv 1 1 (pBvConcat
      (pBvExtract (pnumx (eSub (eSub (eReg 0) (eReg 1)) (eLit 1))) (pnumx (eLit 0)) (pvar 0))
      (bvxZero (eReg 1)))
    with [gWidth 0 0, gNumLt (eLit 0) (eReg 1), gNumLt (eReg 1) (eReg 0)]
  by
    intro tm si hg _ vL vR hL hR _
    have hposG : SemGuardHolds tm si (gNumLt (eLit 0) (eReg 1)) :=
      hg _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have hltG : SemGuardHolds tm si (gNumLt (eReg 1) (eReg 0)) :=
      hg _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    rcases den_bv_bin (op := .bvshl) rfl hL with ⟨w, x, y, hx, hy, rfl⟩
    rcases den_bvlit hy with ⟨w1, z1, _, _, hz0, hzLt, hyEq, ht1, hn0⟩
    have hw1 : w = w1 := SmtSort.bv.inj (Sigma.mk.inj hyEq).1; subst hw1
    have hyVal : y = BitVec.ofNat w z1.toNat := dynVal_bv_inj hyEq; subst hyVal
    rcases den_withNumv hR with ⟨hgn1, hR1⟩
    rcases bvlit_numv_eq ht1 hz0 hzLt hgn1 with ⟨amt, hn1, _, hyAmt⟩
    rcases hposG with ⟨v0, va, he0, hea, hrelP⟩
    have hv0 : v0 = 0 := evalExpr_eLit_mp (by decide) he0; subst hv0
    have hva : va = amt := den_num_eq (evalExpr_eReg_mp hea).2.1 hn1; subst va
    have hamtPos : 0 < amt := of_decide_eq_true hrelP
    rcases hltG with ⟨va2, vw2, hea2, hew2, hrelW⟩
    have hva2 : va2 = amt := den_num_eq (evalExpr_eReg_mp hea2).2.1 hn1; subst va2
    have hvw2 : vw2 = w := den_num_eq (evalExpr_eReg_mp hew2).2.1 hn0; subst vw2
    have hamtLt : amt < w := of_decide_eq_true hrelW
    rcases den_bvconcat hR1 with ⟨we, wa, ex, za, hex, hza, rfl⟩
    rcases den_bvx_zero hza with ⟨wa', hea', _, hzaEq⟩
    have hwa : wa = wa' := SmtSort.bv.inj (Sigma.mk.inj hzaEq).1; subst hwa
    have hza0 : za = 0#wa := dynVal_bv_inj hzaEq; subst hza0
    have hwaEq : wa = amt := den_num_eq (evalExpr_eReg_mp hea').2.1 hn1; subst wa
    rcases den_bvextract hex with ⟨hi, lo, wx, x2, hhi, hlo, hx2, hexEq⟩
    rcases den_var_bv_eq hx hx2 with ⟨rfl, rfl⟩
    have hwe : we = hi - lo + 1 := SmtSort.bv.inj (Sigma.mk.inj hexEq).1; subst hwe
    have hexVal : ex = Ops.Bv.bvextract hi lo x := dynVal_bv_inj hexEq; subst hexVal
    have hlo0 : lo = 0 :=
      Int.ofNat.inj (eq_of_heq (Sigma.mk.inj (den_numx_lit (by decide) hlo)).2); subst lo
    rcases den_numx hhi with ⟨hiN, heSub, hhiEq⟩
    have hhiN : hi = hiN := Int.ofNat.inj (eq_of_heq (Sigma.mk.inj hhiEq).2); subst hi
    have hPresSub : ExprPreserves (eSub (eReg 0) (eReg 1)) :=
      exprPreserves_bin (exprPreserves_pushr 0) (exprPreserves_pushr 1) (.inr (.inl rfl))
    rcases evalExpr_sub_mp hPresSub (exprPreserves_pushi _) heSub with ⟨sa, sb, hsa, hsb, _, rfl⟩
    rcases evalExpr_sub_mp (exprPreserves_pushr 0) (exprPreserves_pushr 1) hsa with
      ⟨sa1, sa2, hsa1, hsa2, _, rfl⟩
    have hsa1Eq : sa1 = w := den_num_eq (evalExpr_eReg_mp hsa1).2.1 hn0; subst sa1
    have hsa2Eq : sa2 = amt := den_num_eq (evalExpr_eReg_mp hsa2).2.1 hn1; subst sa2
    have hsbEq : sb = 1 := evalExpr_eLit_mp (by decide) hsb; subst sb
    rw [hyAmt]
    exact bvshl_const_lt hamtPos hamtLt x

rare_rewrite bv_shl_by_const_2 :
  pBvShl (pvar 0) (pbvlit 1 0) ↦ bvxZero (eReg 0)
    with [gWidth 0 0, gNumv 1 1, gNumLe (eReg 0) (eReg 1)]
  by
    intro tm si hg _ vL vR hL hR _
    have hgn1 : SemGuardHolds tm si (gNumv 1 1) :=
      hg _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have hleG : SemGuardHolds tm si (gNumLe (eReg 0) (eReg 1)) :=
      hg _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    rcases den_bv_bin (op := .bvshl) rfl hL with ⟨w, x, y, _, hy, rfl⟩
    rcases den_bvlit hy with ⟨w1, z1, _, _, hz0, hzLt, hyEq, ht1, hn0⟩
    have hw1 : w = w1 := SmtSort.bv.inj (Sigma.mk.inj hyEq).1; subst hw1
    have hyVal : y = BitVec.ofNat w z1.toNat := dynVal_bv_inj hyEq; subst hyVal
    rcases bvlit_numv_eq ht1 hz0 hzLt hgn1 with ⟨amt, hn1, hamtLt2, hyAmt⟩
    rcases hleG with ⟨vw, va, hew, hea, hrel⟩
    have hvw : vw = w := den_num_eq (evalExpr_eReg_mp hew).2.1 hn0; subst vw
    have hva : va = amt := den_num_eq (evalExpr_eReg_mp hea).2.1 hn1; subst va
    have hwLe : w ≤ amt := of_decide_eq_true hrel
    rcases den_bvx_zero hR with ⟨wR, heR, _, rfl⟩
    have hwR : wR = w := den_num_eq (evalExpr_eReg_mp heR).2.1 hn0; subst wR
    rw [hyAmt]
    exact dynVal_eq_of_bv_eq (bvshl_const_ge hwLe hamtLt2 x)

rare_rewrite bv_lshr_by_const_1 :
  pBvLshr (pvar 0) (pbvlit 1 0) ↦
    withNumv 1 1 (pBvConcat (bvxZero (eReg 1))
      (pBvExtract (pnumx (eSub (eReg 0) (eLit 1))) (pnumx (eReg 1)) (pvar 0)))
    with [gWidth 0 0, gNumLt (eLit 0) (eReg 1), gNumLt (eReg 1) (eReg 0)]
  by
    intro tm si hg _ vL vR hL hR _
    have hposG : SemGuardHolds tm si (gNumLt (eLit 0) (eReg 1)) :=
      hg _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have hltG : SemGuardHolds tm si (gNumLt (eReg 1) (eReg 0)) :=
      hg _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    rcases den_bv_bin (op := .bvlshr) rfl hL with ⟨w, x, y, hx, hy, rfl⟩
    rcases den_bvlit hy with ⟨w1, z1, _, _, hz0, hzLt, hyEq, ht1, hn0⟩
    have hw1 : w = w1 := SmtSort.bv.inj (Sigma.mk.inj hyEq).1; subst hw1
    have hyVal : y = BitVec.ofNat w z1.toNat := dynVal_bv_inj hyEq; subst hyVal
    rcases den_withNumv hR with ⟨hgn1, hR1⟩
    rcases bvlit_numv_eq ht1 hz0 hzLt hgn1 with ⟨amt, hn1, _, hyAmt⟩
    rcases hposG with ⟨v0, va, he0, hea, hrelP⟩
    have hv0 : v0 = 0 := evalExpr_eLit_mp (by decide) he0; subst hv0
    have hva : va = amt := den_num_eq (evalExpr_eReg_mp hea).2.1 hn1; subst va
    have hamtPos : 0 < amt := of_decide_eq_true hrelP
    rcases hltG with ⟨va2, vw2, hea2, hew2, hrelW⟩
    have hva2 : va2 = amt := den_num_eq (evalExpr_eReg_mp hea2).2.1 hn1; subst va2
    have hvw2 : vw2 = w := den_num_eq (evalExpr_eReg_mp hew2).2.1 hn0; subst vw2
    have hamtLt : amt < w := of_decide_eq_true hrelW
    rcases den_bvconcat hR1 with ⟨wa, we, za, ex, hza, hex, rfl⟩
    rcases den_bvx_zero hza with ⟨wa', hea', _, hzaEq⟩
    have hwa : wa = wa' := SmtSort.bv.inj (Sigma.mk.inj hzaEq).1; subst hwa
    have hza0 : za = 0#wa := dynVal_bv_inj hzaEq; subst hza0
    have hwaEq : wa = amt := den_num_eq (evalExpr_eReg_mp hea').2.1 hn1; subst wa
    rcases den_bvextract hex with ⟨hi, lo, wx, x2, hhi, hlo, hx2, hexEq⟩
    rcases den_var_bv_eq hx hx2 with ⟨rfl, rfl⟩
    have hwe : we = hi - lo + 1 := SmtSort.bv.inj (Sigma.mk.inj hexEq).1; subst hwe
    have hexVal : ex = Ops.Bv.bvextract hi lo x := dynVal_bv_inj hexEq; subst hexVal
    rcases den_numx hhi with ⟨hiN, heSub, hhiEq⟩
    have hhiN : hi = hiN := Int.ofNat.inj (eq_of_heq (Sigma.mk.inj hhiEq).2); subst hi
    rcases evalExpr_sub_mp (exprPreserves_pushr 0) (exprPreserves_pushi _) heSub with
      ⟨sa, sb, hsa, hsb, _, rfl⟩
    have hsaEq : sa = w := den_num_eq (evalExpr_eReg_mp hsa).2.1 hn0; subst sa
    have hsbEq : sb = 1 := evalExpr_eLit_mp (by decide) hsb; subst sb
    rcases den_numx hlo with ⟨loN, heLo, hloEq⟩
    have hloN : lo = loN := Int.ofNat.inj (eq_of_heq (Sigma.mk.inj hloEq).2); subst lo
    have hloEq' : loN = amt := den_num_eq (evalExpr_eReg_mp heLo).2.1 hn1; subst loN
    rw [hyAmt]
    exact bvlshr_const_lt hamtPos hamtLt x

rare_rewrite bv_lshr_by_const_2 :
  pBvLshr (pvar 0) (pbvlit 1 0) ↦ bvxZero (eReg 0)
    with [gWidth 0 0, gNumv 1 1, gNumLe (eReg 0) (eReg 1)]
  by
    intro tm si hg _ vL vR hL hR _
    have hgn1 : SemGuardHolds tm si (gNumv 1 1) :=
      hg _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have hleG : SemGuardHolds tm si (gNumLe (eReg 0) (eReg 1)) :=
      hg _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    rcases den_bv_bin (op := .bvlshr) rfl hL with ⟨w, x, y, _, hy, rfl⟩
    rcases den_bvlit hy with ⟨w1, z1, _, _, hz0, hzLt, hyEq, ht1, hn0⟩
    have hw1 : w = w1 := SmtSort.bv.inj (Sigma.mk.inj hyEq).1; subst hw1
    have hyVal : y = BitVec.ofNat w z1.toNat := dynVal_bv_inj hyEq; subst hyVal
    rcases bvlit_numv_eq ht1 hz0 hzLt hgn1 with ⟨amt, hn1, hamtLt2, hyAmt⟩
    rcases hleG with ⟨vw, va, hew, hea, hrel⟩
    have hvw : vw = w := den_num_eq (evalExpr_eReg_mp hew).2.1 hn0; subst vw
    have hva : va = amt := den_num_eq (evalExpr_eReg_mp hea).2.1 hn1; subst va
    have hwLe : w ≤ amt := of_decide_eq_true hrel
    rcases den_bvx_zero hR with ⟨wR, heR, _, rfl⟩
    have hwR : wR = w := den_num_eq (evalExpr_eReg_mp heR).2.1 hn0; subst wR
    rw [hyAmt]
    exact dynVal_eq_of_bv_eq (bvlshr_const_ge hwLe hamtLt2 x)

rare_rewrite bv_ashr_by_const_1 :
  pBvAshr (pvar 0) (pbvlit 1 0) ↦
    withNumv 1 1 (pBvConcat
      (pBvRepeat (pnumx (eReg 1))
        (pBvExtract (pnumx (eSub (eReg 0) (eLit 1))) (pnumx (eSub (eReg 0) (eLit 1))) (pvar 0)))
      (pBvExtract (pnumx (eSub (eReg 0) (eLit 1))) (pnumx (eReg 1)) (pvar 0)))
    with [gWidth 0 0, gNumLt (eLit 0) (eReg 1), gNumLt (eReg 1) (eReg 0)]
  by
    intro tm si hg _ vL vR hL hR _
    have hposG : SemGuardHolds tm si (gNumLt (eLit 0) (eReg 1)) :=
      hg _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have hltG : SemGuardHolds tm si (gNumLt (eReg 1) (eReg 0)) :=
      hg _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    rcases den_bv_bin (op := .bvashr) rfl hL with ⟨w, x, y, hx, hy, rfl⟩
    rcases den_bvlit hy with ⟨w1, z1, _, _, hz0, hzLt, hyEq, ht1, hn0⟩
    have hw1 : w = w1 := SmtSort.bv.inj (Sigma.mk.inj hyEq).1; subst hw1
    have hyVal : y = BitVec.ofNat w z1.toNat := dynVal_bv_inj hyEq; subst hyVal
    rcases den_withNumv hR with ⟨hgn1, hR1⟩
    rcases bvlit_numv_eq ht1 hz0 hzLt hgn1 with ⟨amt, hn1, _, hyAmt⟩
    rcases hposG with ⟨v0, va, he0, hea, hrelP⟩
    have hv0 : v0 = 0 := evalExpr_eLit_mp (by decide) he0; subst hv0
    have hva : va = amt := den_num_eq (evalExpr_eReg_mp hea).2.1 hn1; subst va
    have hamtPos : 0 < amt := of_decide_eq_true hrelP
    rcases hltG with ⟨va2, vw2, hea2, hew2, hrelW⟩
    have hva2 : va2 = amt := den_num_eq (evalExpr_eReg_mp hea2).2.1 hn1; subst va2
    have hvw2 : vw2 = w := den_num_eq (evalExpr_eReg_mp hew2).2.1 hn0; subst vw2
    have hamtLt : amt < w := of_decide_eq_true hrelW
    have hSub1 : ∀ {e : Nat}, evalExpr si.nums (eSub (eReg 0) (eLit 1)) = some e → e = w - 1 := by
      intro e he
      rcases evalExpr_sub_mp (exprPreserves_pushr 0) (exprPreserves_pushi _) he with
        ⟨sa, sb, hsa, hsb, _, rfl⟩
      have hsaEq : sa = w := den_num_eq (evalExpr_eReg_mp hsa).2.1 hn0; subst sa
      have hsbEq : sb = 1 := evalExpr_eLit_mp (by decide) hsb; subst sb; rfl
    rcases den_bvconcat hR1 with ⟨wr, we, repV, ex, hrep, hex, rfl⟩
    rcases den_bvRepeat hrep with ⟨k, wb, b, hk, hb, hrepEq⟩
    have hwr : wr = wb * k := SmtSort.bv.inj (Sigma.mk.inj hrepEq).1; subst hwr
    have hrepVal : repV = Ops.Bv.bvrepeat k b := dynVal_bv_inj hrepEq; subst hrepVal
    rcases den_numx hk with ⟨kN, hek, hkEq⟩
    have hkN : k = kN := Int.ofNat.inj (eq_of_heq (Sigma.mk.inj hkEq).2); subst k
    have hkAmt : kN = amt := den_num_eq (evalExpr_eReg_mp hek).2.1 hn1; subst kN
    rcases den_bvextract hb with ⟨hi1, lo1, wx1, x1, hhi1, hlo1, hx1, hbEq⟩
    rcases den_var_bv_eq hx hx1 with ⟨rfl, rfl⟩
    rcases den_numx hhi1 with ⟨hi1N, heHi1, hhi1Eq⟩
    have hhi1N : hi1 = hi1N := Int.ofNat.inj (eq_of_heq (Sigma.mk.inj hhi1Eq).2); subst hi1
    have hhi1W := hSub1 heHi1; subst hi1N
    rcases den_numx hlo1 with ⟨lo1N, heLo1, hlo1Eq⟩
    have hlo1N : lo1 = lo1N := Int.ofNat.inj (eq_of_heq (Sigma.mk.inj hlo1Eq).2); subst lo1
    have hlo1W := hSub1 heLo1; subst lo1N
    have hwb : wb = (w - 1) - (w - 1) + 1 := SmtSort.bv.inj (Sigma.mk.inj hbEq).1; subst hwb
    have hbVal : b = Ops.Bv.bvextract (w - 1) (w - 1) x := dynVal_bv_inj hbEq; subst hbVal
    rcases den_bvextract hex with ⟨hi2, lo2, wx2, x2, hhi2, hlo2, hx2, hexEq⟩
    rcases den_var_bv_eq hx hx2 with ⟨rfl, rfl⟩
    rcases den_numx hhi2 with ⟨hi2N, heHi2, hhi2Eq⟩
    have hhi2N : hi2 = hi2N := Int.ofNat.inj (eq_of_heq (Sigma.mk.inj hhi2Eq).2); subst hi2
    have hhi2W := hSub1 heHi2; subst hi2N
    rcases den_numx hlo2 with ⟨lo2N, heLo2, hlo2Eq⟩
    have hlo2N : lo2 = lo2N := Int.ofNat.inj (eq_of_heq (Sigma.mk.inj hlo2Eq).2); subst lo2
    have hlo2Amt : lo2N = amt := den_num_eq (evalExpr_eReg_mp heLo2).2.1 hn1; subst lo2N
    have hwe : we = (w - 1) - amt + 1 := SmtSort.bv.inj (Sigma.mk.inj hexEq).1; subst hwe
    have hexVal : ex = Ops.Bv.bvextract (w - 1) amt x := dynVal_bv_inj hexEq; subst hexVal
    rw [hyAmt]
    exact bvashr_const_lt hamtPos hamtLt x

rare_rewrite bv_ashr_by_const_2 :
  pBvAshr (pvar 0) (pbvlit 1 0) ↦
    pBvRepeat (pnumx (eReg 0))
      (pBvExtract (pnumx (eSub (eReg 0) (eLit 1))) (pnumx (eSub (eReg 0) (eLit 1))) (pvar 0))
    with [gWidth 0 0, gNumv 1 1, gNumLe (eReg 0) (eReg 1)]
  by
    intro tm si hg _ vL vR hL hR _
    have hgn1 : SemGuardHolds tm si (gNumv 1 1) :=
      hg _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have hleG : SemGuardHolds tm si (gNumLe (eReg 0) (eReg 1)) :=
      hg _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    rcases den_bv_bin (op := .bvashr) rfl hL with ⟨w, x, y, hx, hy, rfl⟩
    rcases den_bvlit hy with ⟨w1, z1, hwPos, _, hz0, hzLt, hyEq, ht1, hn0⟩
    have hw1 : w = w1 := SmtSort.bv.inj (Sigma.mk.inj hyEq).1; subst hw1
    have hyVal : y = BitVec.ofNat w z1.toNat := dynVal_bv_inj hyEq; subst hyVal
    rcases bvlit_numv_eq ht1 hz0 hzLt hgn1 with ⟨amt, hn1, hamtLt2, hyAmt⟩
    rcases hleG with ⟨vw, va, hew, hea, hrel⟩
    have hvw : vw = w := den_num_eq (evalExpr_eReg_mp hew).2.1 hn0; subst vw
    have hva : va = amt := den_num_eq (evalExpr_eReg_mp hea).2.1 hn1; subst va
    have hwLe : w ≤ amt := of_decide_eq_true hrel
    have hSub1 : ∀ {e : Nat}, evalExpr si.nums (eSub (eReg 0) (eLit 1)) = some e → e = w - 1 := by
      intro e he
      rcases evalExpr_sub_mp (exprPreserves_pushr 0) (exprPreserves_pushi _) he with
        ⟨sa, sb, hsa, hsb, _, rfl⟩
      have hsaEq : sa = w := den_num_eq (evalExpr_eReg_mp hsa).2.1 hn0; subst sa
      have hsbEq : sb = 1 := evalExpr_eLit_mp (by decide) hsb; subst sb; rfl
    rcases den_bvRepeat hR with ⟨k, wb, b, hk, hb, rfl⟩
    rcases den_numx hk with ⟨kN, hek, hkEq⟩
    have hkN : k = kN := Int.ofNat.inj (eq_of_heq (Sigma.mk.inj hkEq).2); subst k
    have hkW : kN = w := den_num_eq (evalExpr_eReg_mp hek).2.1 hn0; subst kN
    rcases den_bvextract hb with ⟨hi1, lo1, wx1, x1, hhi1, hlo1, hx1, hbEq⟩
    rcases den_var_bv_eq hx hx1 with ⟨rfl, rfl⟩
    rcases den_numx hhi1 with ⟨hi1N, heHi1, hhi1Eq⟩
    have hhi1N : hi1 = hi1N := Int.ofNat.inj (eq_of_heq (Sigma.mk.inj hhi1Eq).2); subst hi1
    have hhi1W := hSub1 heHi1; subst hi1N
    rcases den_numx hlo1 with ⟨lo1N, heLo1, hlo1Eq⟩
    have hlo1N : lo1 = lo1N := Int.ofNat.inj (eq_of_heq (Sigma.mk.inj hlo1Eq).2); subst lo1
    have hlo1W := hSub1 heLo1; subst lo1N
    have hwb : wb = (w - 1) - (w - 1) + 1 := SmtSort.bv.inj (Sigma.mk.inj hbEq).1; subst hwb
    have hbVal : b = Ops.Bv.bvextract (w - 1) (w - 1) x := dynVal_bv_inj hbEq; subst hbVal
    rw [hyAmt]
    exact bvashr_const_ge hwPos hwLe hamtLt2 x

/-! ## 3. Rotation Eliminations (6 Rules) -/

rare_rewrite bv_rotate_left_zero :
  pBvRotL (pnumx (eLit 0)) (pvar 0) ↦ pvar 0
  by
    intro tm si _ _ vL vR hL hR _
    rcases den_bvRotateLeft hL with ⟨k, w, x, hk, hx, rfl⟩
    have hk0 : k = 0 :=
      Int.ofNat.inj (eq_of_heq (Sigma.mk.inj (den_numx_lit (by decide) hk)).2); subst k
    rw [den_var_eq hR hx]
    exact dynVal_eq_of_bv_eq (Ops.Bv.bvrotateLeft_zero x)

rare_rewrite bv_rotate_right_zero :
  pBvRotR (pnumx (eLit 0)) (pvar 0) ↦ pvar 0
  by
    intro tm si _ _ vL vR hL hR _
    rcases den_bvRotateRight hL with ⟨k, w, x, hk, hx, rfl⟩
    have hk0 : k = 0 :=
      Int.ofNat.inj (eq_of_heq (Sigma.mk.inj (den_numx_lit (by decide) hk)).2); subst k
    rw [den_var_eq hR hx]
    exact dynVal_eq_of_bv_eq (Ops.Bv.bvrotateRight_zero x)

rare_rewrite bv_rotate_left_eliminate_1 :
  pBvRotL (pnum 1) (pvar 0) ↦
    withNumv 1 1 (withBvWidth 0 0 (pBvConcat
      (pBvExtract
        (pnumx (eSub (eSub (eReg 0) (eLit 1)) (eMod (eReg 1) (eReg 0))))
        (pnumx (eLit 0)) (pvar 0))
      (pBvExtract
        (pnumx (eSub (eReg 0) (eLit 1)))
        (pnumx (eSub (eReg 0) (eMod (eReg 1) (eReg 0)))) (pvar 0))))
    with [gNumNe (eMod (eReg 1) (eReg 0)) (eLit 0)]
  by
    intro tm si hg _ vL vR hL hR _
    have hneG : SemGuardHolds tm si (gNumNe (eMod (eReg 1) (eReg 0)) (eLit 0)) :=
      hg _ (List.mem_cons_self ..)
    rcases den_bvRotateLeft hL with ⟨amt, w, x, hamt, hx, rfl⟩
    rcases den_num hamt with ⟨z, hzEq, ht1⟩
    have hz : Int.ofNat amt = z := eq_of_heq (Sigma.mk.inj hzEq).2; subst z
    rcases den_withNumv hR with ⟨⟨dv1, n1, ht1', hn1, _, hsem1⟩, hR1⟩
    rcases den_withBvWidth hR1 with ⟨⟨w0, x0, hx0, hn0, hwPos, _⟩, hR2⟩
    rcases den_var_bv_eq hx hx0 with ⟨rfl, rfl⟩
    have hdv1 := den_var_eq ht1' ht1
    rcases hsem1 with hInt | ⟨_, _, _, hBv⟩
    · rw [hdv1] at hInt
      have hamtEq : amt = n1 := Int.ofNat.inj (eq_of_heq (Sigma.mk.inj hInt).2); subst n1
      have hMod : ∀ {e : Nat}, evalExpr si.nums (eMod (eReg 1) (eReg 0)) = some e →
          e = amt % w := by
        intro e he
        rcases evalExpr_mod_mp (exprPreserves_pushr 1) (exprPreserves_pushr 0) he with
          ⟨ma, mb, hma, hmb, _, rfl⟩
        have hmaEq : ma = amt := den_num_eq (evalExpr_eReg_mp hma).2.1 hn1; subst ma
        have hmbEq : mb = w := den_num_eq (evalExpr_eReg_mp hmb).2.1 hn0; subst mb; rfl
      have hSub1 : ∀ {e : Nat}, evalExpr si.nums (eSub (eReg 0) (eLit 1)) = some e →
          e = w - 1 := by
        intro e he
        rcases evalExpr_sub_mp (exprPreserves_pushr 0) (exprPreserves_pushi _) he with
          ⟨sa, sb, hsa, hsb, _, rfl⟩
        have hsaEq : sa = w := den_num_eq (evalExpr_eReg_mp hsa).2.1 hn0; subst sa
        have hsbEq : sb = 1 := evalExpr_eLit_mp (by decide) hsb; subst sb; rfl
      rcases hneG with ⟨vm, v0, hem, he0, hrel⟩
      have hvm := hMod hem; subst vm
      have hv0 : v0 = 0 := evalExpr_eLit_mp (by decide) he0; subst v0
      have hne : amt % w ≠ 0 := by simpa [evalNumRel] using hrel
      rcases den_bvconcat hR2 with ⟨w1, w2, e1, e2, he1, he2, rfl⟩
      rcases den_bvextract he1 with ⟨hi1, lo1, wx1, x1, hhi1, hlo1, hx1, he1Eq⟩
      rcases den_var_bv_eq hx hx1 with ⟨rfl, rfl⟩
      have hlo10 : lo1 = 0 :=
        Int.ofNat.inj (eq_of_heq (Sigma.mk.inj (den_numx_lit (by decide) hlo1)).2); subst lo1
      rcases den_numx hhi1 with ⟨hi1N, heHi1, hhi1Eq⟩
      have hhi1N : hi1 = hi1N := Int.ofNat.inj (eq_of_heq (Sigma.mk.inj hhi1Eq).2); subst hi1
      have hPres1 : ExprPreserves (eSub (eReg 0) (eLit 1)) :=
        exprPreserves_bin (exprPreserves_pushr 0) (exprPreserves_pushi _) (.inr (.inl rfl))
      have hPresM : ExprPreserves (eMod (eReg 1) (eReg 0)) :=
        exprPreserves_bin (exprPreserves_pushr 1) (exprPreserves_pushr 0)
          (.inr (.inr (.inr (.inr rfl))))
      rcases evalExpr_sub_mp hPres1 hPresM heHi1 with ⟨sa, sb, hsa, hsb, _, rfl⟩
      have hsaW := hSub1 hsa; subst sa
      have hsbM := hMod hsb; subst sb
      have hw1 : w1 = (w - 1 - amt % w) - 0 + 1 := SmtSort.bv.inj (Sigma.mk.inj he1Eq).1; subst hw1
      have he1Val : e1 = Ops.Bv.bvextract (w - 1 - amt % w) 0 x := dynVal_bv_inj he1Eq
      subst he1Val
      rcases den_bvextract he2 with ⟨hi2, lo2, wx2, x2, hhi2, hlo2, hx2, he2Eq⟩
      rcases den_var_bv_eq hx hx2 with ⟨rfl, rfl⟩
      rcases den_numx hhi2 with ⟨hi2N, heHi2, hhi2Eq⟩
      have hhi2N : hi2 = hi2N := Int.ofNat.inj (eq_of_heq (Sigma.mk.inj hhi2Eq).2); subst hi2
      have hhi2W := hSub1 heHi2; subst hi2N
      rcases den_numx hlo2 with ⟨lo2N, heLo2, hlo2Eq⟩
      have hlo2N : lo2 = lo2N := Int.ofNat.inj (eq_of_heq (Sigma.mk.inj hlo2Eq).2); subst lo2
      rcases evalExpr_sub_mp (exprPreserves_pushr 0) hPresM heLo2 with ⟨la, lb, hla, hlb, _, rfl⟩
      have hlaW : la = w := den_num_eq (evalExpr_eReg_mp hla).2.1 hn0; subst la
      have hlbM := hMod hlb; subst lb
      have hw2 : w2 = (w - 1) - (w - amt % w) + 1 := SmtSort.bv.inj (Sigma.mk.inj he2Eq).1
      subst hw2
      have he2Val : e2 = Ops.Bv.bvextract (w - 1) (w - amt % w) x := dynVal_bv_inj he2Eq
      subst he2Val
      exact bvrotateLeft_elim hwPos hne x
    · rw [hdv1] at hBv; cases (Sigma.mk.inj hBv).1

rare_rewrite bv_rotate_left_eliminate_2 :
  pBvRotL (pnum 1) (pvar 0) ↦ pvar 0
    with [gNumv 1 1, gWidth 0 0, gNumEq (eMod (eReg 1) (eReg 0)) (eLit 0)]
  by
    intro tm si hg _ vL vR hL hR _
    have hgn1 : SemGuardHolds tm si (gNumv 1 1) := hg _ (List.mem_cons_self ..)
    have hgw0 : SemGuardHolds tm si (gWidth 0 0) :=
      hg _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have heqG : SemGuardHolds tm si (gNumEq (eMod (eReg 1) (eReg 0)) (eLit 0)) :=
      hg _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    rcases den_bvRotateLeft hL with ⟨amt, w, x, hamt, hx, rfl⟩
    rcases den_num hamt with ⟨z, hzEq, ht1⟩
    have hz : Int.ofNat amt = z := eq_of_heq (Sigma.mk.inj hzEq).2; subst z
    rcases hgn1 with ⟨dv1, n1, ht1', hn1, _, hsem1⟩
    have hdv1 := den_var_eq ht1' ht1
    rcases hsem1 with hInt | ⟨_, _, _, hBv⟩
    · rw [hdv1] at hInt
      have hamtEq : amt = n1 := Int.ofNat.inj (eq_of_heq (Sigma.mk.inj hInt).2); subst n1
      rcases hgw0 with ⟨w0, x0, hx0, hn0, hwPos, _⟩
      rcases den_var_bv_eq hx hx0 with ⟨rfl, rfl⟩
      rcases heqG with ⟨vm, v0, hem, he0, hrel⟩
      rcases evalExpr_mod_mp (exprPreserves_pushr 1) (exprPreserves_pushr 0) hem with
        ⟨ma, mb, hma, hmb, _, rfl⟩
      have hmaEq : ma = amt := den_num_eq (evalExpr_eReg_mp hma).2.1 hn1; subst ma
      have hmbEq : mb = w := den_num_eq (evalExpr_eReg_mp hmb).2.1 hn0; subst mb
      have hv0 : v0 = 0 := evalExpr_eLit_mp (by decide) he0; subst v0
      have hmod0 : amt % w = 0 := beq_iff_eq.mp hrel
      rw [den_var_eq hR hx]
      exact dynVal_eq_of_bv_eq (bvrotateLeft_mod_zero hwPos hmod0 x)
    · rw [hdv1] at hBv; cases (Sigma.mk.inj hBv).1

rare_rewrite bv_rotate_right_eliminate_1 :
  pBvRotR (pnum 1) (pvar 0) ↦
    withNumv 1 1 (withBvWidth 0 0 (pBvConcat
      (pBvExtract
        (pnumx (eSub (eMod (eReg 1) (eReg 0)) (eLit 1)))
        (pnumx (eLit 0)) (pvar 0))
      (pBvExtract
        (pnumx (eSub (eReg 0) (eLit 1)))
        (pnumx (eMod (eReg 1) (eReg 0))) (pvar 0))))
    with [gNumNe (eMod (eReg 1) (eReg 0)) (eLit 0)]
  by
    intro tm si hg _ vL vR hL hR _
    have hneG : SemGuardHolds tm si (gNumNe (eMod (eReg 1) (eReg 0)) (eLit 0)) :=
      hg _ (List.mem_cons_self ..)
    rcases den_bvRotateRight hL with ⟨amt, w, x, hamt, hx, rfl⟩
    rcases den_num hamt with ⟨z, hzEq, ht1⟩
    have hz : Int.ofNat amt = z := eq_of_heq (Sigma.mk.inj hzEq).2; subst z
    rcases den_withNumv hR with ⟨⟨dv1, n1, ht1', hn1, _, hsem1⟩, hR1⟩
    rcases den_withBvWidth hR1 with ⟨⟨w0, x0, hx0, hn0, hwPos, _⟩, hR2⟩
    rcases den_var_bv_eq hx hx0 with ⟨rfl, rfl⟩
    have hdv1 := den_var_eq ht1' ht1
    rcases hsem1 with hInt | ⟨_, _, _, hBv⟩
    · rw [hdv1] at hInt
      have hamtEq : amt = n1 := Int.ofNat.inj (eq_of_heq (Sigma.mk.inj hInt).2); subst n1
      have hMod : ∀ {e : Nat}, evalExpr si.nums (eMod (eReg 1) (eReg 0)) = some e →
          e = amt % w := by
        intro e he
        rcases evalExpr_mod_mp (exprPreserves_pushr 1) (exprPreserves_pushr 0) he with
          ⟨ma, mb, hma, hmb, _, rfl⟩
        have hmaEq : ma = amt := den_num_eq (evalExpr_eReg_mp hma).2.1 hn1; subst ma
        have hmbEq : mb = w := den_num_eq (evalExpr_eReg_mp hmb).2.1 hn0; subst mb; rfl
      have hSub1 : ∀ {e : Nat}, evalExpr si.nums (eSub (eReg 0) (eLit 1)) = some e →
          e = w - 1 := by
        intro e he
        rcases evalExpr_sub_mp (exprPreserves_pushr 0) (exprPreserves_pushi _) he with
          ⟨sa, sb, hsa, hsb, _, rfl⟩
        have hsaEq : sa = w := den_num_eq (evalExpr_eReg_mp hsa).2.1 hn0; subst sa
        have hsbEq : sb = 1 := evalExpr_eLit_mp (by decide) hsb; subst sb; rfl
      rcases hneG with ⟨vm, v0, hem, he0, hrel⟩
      have hvm := hMod hem; subst vm
      have hv0 : v0 = 0 := evalExpr_eLit_mp (by decide) he0; subst v0
      have hne : amt % w ≠ 0 := by simpa [evalNumRel] using hrel
      rcases den_bvconcat hR2 with ⟨w1, w2, e1, e2, he1, he2, rfl⟩
      rcases den_bvextract he1 with ⟨hi1, lo1, wx1, x1, hhi1, hlo1, hx1, he1Eq⟩
      rcases den_var_bv_eq hx hx1 with ⟨rfl, rfl⟩
      have hlo10 : lo1 = 0 :=
        Int.ofNat.inj (eq_of_heq (Sigma.mk.inj (den_numx_lit (by decide) hlo1)).2); subst lo1
      rcases den_numx hhi1 with ⟨hi1N, heHi1, hhi1Eq⟩
      have hhi1N : hi1 = hi1N := Int.ofNat.inj (eq_of_heq (Sigma.mk.inj hhi1Eq).2); subst hi1
      have hPresM : ExprPreserves (eMod (eReg 1) (eReg 0)) :=
        exprPreserves_bin (exprPreserves_pushr 1) (exprPreserves_pushr 0)
          (.inr (.inr (.inr (.inr rfl))))
      rcases evalExpr_sub_mp hPresM (exprPreserves_pushi _) heHi1 with ⟨sa, sb, hsa, hsb, _, rfl⟩
      have hsaM := hMod hsa; subst sa
      have hsb1 : sb = 1 := evalExpr_eLit_mp (by decide) hsb; subst sb
      have hw1 : w1 = (amt % w - 1) - 0 + 1 := SmtSort.bv.inj (Sigma.mk.inj he1Eq).1; subst hw1
      have he1Val : e1 = Ops.Bv.bvextract (amt % w - 1) 0 x := dynVal_bv_inj he1Eq; subst he1Val
      rcases den_bvextract he2 with ⟨hi2, lo2, wx2, x2, hhi2, hlo2, hx2, he2Eq⟩
      rcases den_var_bv_eq hx hx2 with ⟨rfl, rfl⟩
      rcases den_numx hhi2 with ⟨hi2N, heHi2, hhi2Eq⟩
      have hhi2N : hi2 = hi2N := Int.ofNat.inj (eq_of_heq (Sigma.mk.inj hhi2Eq).2); subst hi2
      have hhi2W := hSub1 heHi2; subst hi2N
      rcases den_numx hlo2 with ⟨lo2N, heLo2, hlo2Eq⟩
      have hlo2N : lo2 = lo2N := Int.ofNat.inj (eq_of_heq (Sigma.mk.inj hlo2Eq).2); subst lo2
      have hlo2M := hMod heLo2; subst lo2N
      have hw2 : w2 = (w - 1) - amt % w + 1 := SmtSort.bv.inj (Sigma.mk.inj he2Eq).1; subst hw2
      have he2Val : e2 = Ops.Bv.bvextract (w - 1) (amt % w) x := dynVal_bv_inj he2Eq; subst he2Val
      exact bvrotateRight_elim hwPos hne x
    · rw [hdv1] at hBv; cases (Sigma.mk.inj hBv).1

rare_rewrite bv_rotate_right_eliminate_2 :
  pBvRotR (pnum 1) (pvar 0) ↦ pvar 0
    with [gNumv 1 1, gWidth 0 0, gNumEq (eMod (eReg 1) (eReg 0)) (eLit 0)]
  by
    intro tm si hg _ vL vR hL hR _
    have hgn1 : SemGuardHolds tm si (gNumv 1 1) := hg _ (List.mem_cons_self ..)
    have hgw0 : SemGuardHolds tm si (gWidth 0 0) :=
      hg _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have heqG : SemGuardHolds tm si (gNumEq (eMod (eReg 1) (eReg 0)) (eLit 0)) :=
      hg _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    rcases den_bvRotateRight hL with ⟨amt, w, x, hamt, hx, rfl⟩
    rcases den_num hamt with ⟨z, hzEq, ht1⟩
    have hz : Int.ofNat amt = z := eq_of_heq (Sigma.mk.inj hzEq).2; subst z
    rcases hgn1 with ⟨dv1, n1, ht1', hn1, _, hsem1⟩
    have hdv1 := den_var_eq ht1' ht1
    rcases hsem1 with hInt | ⟨_, _, _, hBv⟩
    · rw [hdv1] at hInt
      have hamtEq : amt = n1 := Int.ofNat.inj (eq_of_heq (Sigma.mk.inj hInt).2); subst n1
      rcases hgw0 with ⟨w0, x0, hx0, hn0, hwPos, _⟩
      rcases den_var_bv_eq hx hx0 with ⟨rfl, rfl⟩
      rcases heqG with ⟨vm, v0, hem, he0, hrel⟩
      rcases evalExpr_mod_mp (exprPreserves_pushr 1) (exprPreserves_pushr 0) hem with
        ⟨ma, mb, hma, hmb, _, rfl⟩
      have hmaEq : ma = amt := den_num_eq (evalExpr_eReg_mp hma).2.1 hn1; subst ma
      have hmbEq : mb = w := den_num_eq (evalExpr_eReg_mp hmb).2.1 hn0; subst mb
      have hv0 : v0 = 0 := evalExpr_eLit_mp (by decide) he0; subst v0
      have hmod0 : amt % w = 0 := beq_iff_eq.mp hrel
      rw [den_var_eq hR hx]
      exact dynVal_eq_of_bv_eq (bvrotateRight_mod_zero hwPos hmod0 x)
    · rw [hdv1] at hBv; cases (Sigma.mk.inj hBv).1

/-- All 18 named verified rules in `BvShift`. -/
def bvShiftNamedRules : List (String × VerifiedRule) :=
  [ ("bv_shl_zero", toVerifiedRule bv_shl_zero)
  , ("bv_lshr_zero", toVerifiedRule bv_lshr_zero)
  , ("bv_ashr_zero", toVerifiedRule bv_ashr_zero)
  , ("bv_shl_by_const_0", toVerifiedRule bv_shl_by_const_0)
  , ("bv_lshr_by_const_0", toVerifiedRule bv_lshr_by_const_0)
  , ("bv_ashr_by_const_0", toVerifiedRule bv_ashr_by_const_0)
  , ("bv_shl_by_const_1", toVerifiedRule bv_shl_by_const_1)
  , ("bv_shl_by_const_2", toVerifiedRule bv_shl_by_const_2)
  , ("bv_lshr_by_const_1", toVerifiedRule bv_lshr_by_const_1)
  , ("bv_lshr_by_const_2", toVerifiedRule bv_lshr_by_const_2)
  , ("bv_ashr_by_const_1", toVerifiedRule bv_ashr_by_const_1)
  , ("bv_ashr_by_const_2", toVerifiedRule bv_ashr_by_const_2)
  , ("bv_rotate_left_zero", toVerifiedRule bv_rotate_left_zero)
  , ("bv_rotate_right_zero", toVerifiedRule bv_rotate_right_zero)
  , ("bv_rotate_left_eliminate_1", toVerifiedRule bv_rotate_left_eliminate_1)
  , ("bv_rotate_left_eliminate_2", toVerifiedRule bv_rotate_left_eliminate_2)
  , ("bv_rotate_right_eliminate_1", toVerifiedRule bv_rotate_right_eliminate_1)
  , ("bv_rotate_right_eliminate_2", toVerifiedRule bv_rotate_right_eliminate_2)
  ]

end

end LeanQbe.T.Examples.Cpc.Rare.Lib.BvShift
