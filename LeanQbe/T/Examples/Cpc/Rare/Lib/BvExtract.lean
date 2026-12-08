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
# BitVec RARE Rewrite Library: Extract, Concat, Extend & Extend-vs-Const (`BvExtract`)

30 kernel-verified (`<= std3`, width-polymorphic) BitVec RARE rewrite rules covering:
- Whole, nested, and complemented extractions (`bv_extract_whole`, `bv_extract_extract`,
  `bv_extract_not`, 3 rules),
- Extract-over-concat & concat-extract-merge (`bv_extract_concat_{1..4}`,
  `bv_concat_extract_merge`, 5 rules),
- Equality-of-extract splitting (`bv_eq_extract_elim{1,2,3}`, 3 rules),
- `zero_extend`/`sign_extend` eliminations, merging, and extract-over-sign-extend
  (`bv_{zero,sign}_extend_eliminate*`, `bv_merge_*_extend*`, `bv_extract_sign_extend_{1..3}`,
  9 rules),
- Extend-vs-constant equality and `bvult` rules (`bv_{zero,sign}_extend_{eq,ult}_const_*`,
  10 rules).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cpc.Rare.Lib.BvExtract

open LeanQbe.T.Examples.Cpc
open LeanQbe.T.Examples.Cpc.SmtLib2
open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Cpc.Rare
open LeanQbe.T.Examples.Cpc.Rare.Dsl
open LeanQbe.T.Examples.Cpc.Rare.Lib.BvLemmas
open LeanQbe.T.Examples.Cpc.Rare.Lib.BvUnpack

@[expose] public section

/-! ## 1. Core Extraction, Concatenation & Extract-Equality Rules (11 Rules) -/

section ExtractHelpers

private theorem num_numv_eq {tm : TheoryModel} {si : SemInst tm} {r rn k : Nat}
    (ht : si.terms r = some ⟨.int, Int.ofNat k⟩)
    (hgn : ∃ dv n, si.terms r = some dv ∧ si.nums rn = some n ∧ n < u64Limit ∧ SemNumVal n dv) :
    si.nums rn = some k := by
  rcases hgn with ⟨dv, n, ht', hn, _, hsem⟩
  have hdv := den_var_eq ht' ht
  rcases hsem with hInt | ⟨_, _, _, hBv⟩
  · rw [hdv] at hInt
    have hk : k = n := Int.ofNat.inj (eq_of_heq (Sigma.mk.inj hInt).2); subst n; exact hn
  · rw [hdv] at hBv; cases (Sigma.mk.inj hBv).1

end ExtractHelpers

rare_rewrite bv_extract_whole :
  pBvExtract (pnum 1) (pnumx (eLit 0)) (pvar 0) ↦ pvar 0
    with [gNumv 1 1, gWidth 0 0, gNumEq (eAdd (eReg 1) (eLit 1)) (eReg 0)]
  by
    intro tm si hg _ vL vR hL hR _
    have hgn1 : SemGuardHolds tm si (gNumv 1 1) := hg _ (List.mem_cons_self ..)
    have hgw0 : SemGuardHolds tm si (gWidth 0 0) :=
      hg _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have heqG : SemGuardHolds tm si (gNumEq (eAdd (eReg 1) (eLit 1)) (eReg 0)) :=
      hg _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    rcases den_bvextract hL with ⟨hi, lo, w, x, hhi, hlo, hx, rfl⟩
    have hlo0 : lo = 0 :=
      Int.ofNat.inj (eq_of_heq (Sigma.mk.inj (den_numx_lit (by decide) hlo)).2); subst lo
    rcases den_num hhi with ⟨z, hzEq, ht1⟩
    have hz : Int.ofNat hi = z := eq_of_heq (Sigma.mk.inj hzEq).2; subst z
    have hn1 := num_numv_eq ht1 hgn1
    rcases hgw0 with ⟨w0, x0, hx0, hn0, hwPos, _⟩
    rcases den_var_bv_eq hx hx0 with ⟨rfl, rfl⟩
    rcases heqG with ⟨va, vb, hea, heb, hrel⟩
    rcases evalExpr_add_mp (exprPreserves_pushr 1) (exprPreserves_pushi _) hea with
      ⟨a1, a2, ha1, ha2, _, rfl⟩
    have ha1Eq : a1 = hi := den_num_eq (evalExpr_eReg_mp ha1).2.1 hn1; subst a1
    have ha2Eq : a2 = 1 := evalExpr_eLit_mp (by decide) ha2; subst a2
    have hvb : vb = w := den_num_eq (evalExpr_eReg_mp heb).2.1 hn0; subst vb
    have hhiEq : hi = w - 1 := by have := beq_iff_eq.mp hrel; omega
    subst hi
    rw [den_var_eq hR hx]
    exact bvextract_whole_dyn hwPos x

rare_rewrite bv_extract_extract :
  pBvExtract (pnum 1) (pnum 2) (pBvExtract (pnum 3) (pnum 4) (pvar 0)) ↦
    withNumv 1 1 (withNumv 2 2 (withNumv 4 4
      (pBvExtract (pnumx (eAdd (eReg 4) (eReg 1))) (pnumx (eAdd (eReg 4) (eReg 2))) (pvar 0))))
    with [gNumv 3 3, gNumLe (eReg 4) (eReg 3), gNumLe (eReg 2) (eReg 1),
      gNumLe (eAdd (eReg 4) (eReg 1)) (eReg 3)]
  by
    intro tm si hg _ vL vR hL hR _
    have hgn3 : SemGuardHolds tm si (gNumv 3 3) := hg _ (List.mem_cons_self ..)
    have hijG : SemGuardHolds tm si (gNumLe (eReg 4) (eReg 3)) :=
      hg _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have hklG : SemGuardHolds tm si (gNumLe (eReg 2) (eReg 1)) :=
      hg _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have hbdG : SemGuardHolds tm si (gNumLe (eAdd (eReg 4) (eReg 1)) (eReg 3)) :=
      hg _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
    rcases den_bvextract hL with ⟨l, k, wm, m, hl, hk, hm, rfl⟩
    rcases den_bvextract hm with ⟨j, i, w, x, hj, hi, hx, hmEq⟩
    have hwm : wm = j - i + 1 := SmtSort.bv.inj (Sigma.mk.inj hmEq).1; subst hwm
    have hmVal : m = Ops.Bv.bvextract j i x := dynVal_bv_inj hmEq; subst hmVal
    rcases den_num hl with ⟨zl, hzl, ht1⟩
    have hzl' : Int.ofNat l = zl := eq_of_heq (Sigma.mk.inj hzl).2; subst zl
    rcases den_num hk with ⟨zk, hzk, ht2⟩
    have hzk' : Int.ofNat k = zk := eq_of_heq (Sigma.mk.inj hzk).2; subst zk
    rcases den_num hj with ⟨zj, hzj, ht3⟩
    have hzj' : Int.ofNat j = zj := eq_of_heq (Sigma.mk.inj hzj).2; subst zj
    rcases den_num hi with ⟨zi, hzi, ht4⟩
    have hzi' : Int.ofNat i = zi := eq_of_heq (Sigma.mk.inj hzi).2; subst zi
    rcases den_withNumv hR with ⟨hgn1, hR1⟩
    rcases den_withNumv hR1 with ⟨hgn2, hR2⟩
    rcases den_withNumv hR2 with ⟨hgn4, hR3⟩
    have hn1 := num_numv_eq ht1 hgn1
    have hn2 := num_numv_eq ht2 hgn2
    have hn3 := num_numv_eq ht3 hgn3
    have hn4 := num_numv_eq ht4 hgn4
    rcases hijG with ⟨vi, vj, hei, hej, hrel1⟩
    have hvi : vi = i := den_num_eq (evalExpr_eReg_mp hei).2.1 hn4; subst vi
    have hvj : vj = j := den_num_eq (evalExpr_eReg_mp hej).2.1 hn3; subst vj
    have hij : i ≤ j := of_decide_eq_true hrel1
    rcases hklG with ⟨vk, vl, hek, hel, hrel2⟩
    have hvk : vk = k := den_num_eq (evalExpr_eReg_mp hek).2.1 hn2; subst vk
    have hvl : vl = l := den_num_eq (evalExpr_eReg_mp hel).2.1 hn1; subst vl
    have hkl : k ≤ l := of_decide_eq_true hrel2
    rcases hbdG with ⟨vs, vj2, hes, hej2, hrel3⟩
    rcases evalExpr_add_mp (exprPreserves_pushr 4) (exprPreserves_pushr 1) hes with
      ⟨sa, sb, hsa, hsb, _, rfl⟩
    have hsaEq : sa = i := den_num_eq (evalExpr_eReg_mp hsa).2.1 hn4; subst sa
    have hsbEq : sb = l := den_num_eq (evalExpr_eReg_mp hsb).2.1 hn1; subst sb
    have hvj2 : vj2 = j := den_num_eq (evalExpr_eReg_mp hej2).2.1 hn3; subst vj2
    have hbd : i + l ≤ j := of_decide_eq_true hrel3
    rcases den_bvextract hR3 with ⟨hiR, loR, wR, xR, hhiR, hloR, hxR, rfl⟩
    rcases den_var_bv_eq hx hxR with ⟨rfl, rfl⟩
    rcases den_numx hhiR with ⟨hiRN, heHiR, hhiREq⟩
    have hhiRN : hiR = hiRN := Int.ofNat.inj (eq_of_heq (Sigma.mk.inj hhiREq).2); subst hiR
    rcases evalExpr_add_mp (exprPreserves_pushr 4) (exprPreserves_pushr 1) heHiR with
      ⟨ra1, ra2, hra1, hra2, _, rfl⟩
    have hra1Eq : ra1 = i := den_num_eq (evalExpr_eReg_mp hra1).2.1 hn4; subst ra1
    have hra2Eq : ra2 = l := den_num_eq (evalExpr_eReg_mp hra2).2.1 hn1; subst ra2
    rcases den_numx hloR with ⟨loRN, heLoR, hloREq⟩
    have hloRN : loR = loRN := Int.ofNat.inj (eq_of_heq (Sigma.mk.inj hloREq).2); subst loR
    rcases evalExpr_add_mp (exprPreserves_pushr 4) (exprPreserves_pushr 2) heLoR with
      ⟨rb1, rb2, hrb1, hrb2, _, rfl⟩
    have hrb1Eq : rb1 = i := den_num_eq (evalExpr_eReg_mp hrb1).2.1 hn4; subst rb1
    have hrb2Eq : rb2 = k := den_num_eq (evalExpr_eReg_mp hrb2).2.1 hn2; subst rb2
    exact bvextract_extract_dyn hij hkl hbd x

rare_rewrite bv_extract_not :
  pBvExtract (pnum 1) (pnum 2) (pBvNot (pvar 0)) ↦ pBvNot (pBvExtract (pvar 1) (pvar 2) (pvar 0))
    with [gNumv 1 1, gNumv 2 2, gWidth 0 0, gNumLe (eReg 2) (eReg 1), gNumLt (eReg 1) (eReg 0)]
  by
    intro tm si hg _ vL vR hL hR _
    have hgn1 : SemGuardHolds tm si (gNumv 1 1) := hg _ (List.mem_cons_self ..)
    have hgn2 : SemGuardHolds tm si (gNumv 2 2) :=
      hg _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have hgw0 : SemGuardHolds tm si (gWidth 0 0) :=
      hg _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have hleG : SemGuardHolds tm si (gNumLe (eReg 2) (eReg 1)) :=
      hg _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
    have hltG : SemGuardHolds tm si (gNumLt (eReg 1) (eReg 0)) :=
      hg _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))
    rcases den_bvextract hL with ⟨hi, lo, w, nx, hhi, hlo, hnx, rfl⟩
    rcases den_bvnot hnx with ⟨w1, x, hx, hnxEq⟩
    have hw1 : w = w1 := SmtSort.bv.inj (Sigma.mk.inj hnxEq).1; subst hw1
    have hnxVal : nx = Ops.Bv.bvnot x := dynVal_bv_inj hnxEq; subst hnxVal
    rcases den_num hhi with ⟨zh, hzh, ht1⟩
    have hzh' : Int.ofNat hi = zh := eq_of_heq (Sigma.mk.inj hzh).2; subst zh
    rcases den_num hlo with ⟨zl, hzl, ht2⟩
    have hzl' : Int.ofNat lo = zl := eq_of_heq (Sigma.mk.inj hzl).2; subst zl
    have hn1 := num_numv_eq ht1 hgn1
    have hn2 := num_numv_eq ht2 hgn2
    rcases hgw0 with ⟨w0, x0, hx0, hn0, _, _⟩
    rcases den_var_bv_eq hx hx0 with ⟨rfl, rfl⟩
    rcases hleG with ⟨vl, vh, hel, heh, hrel1⟩
    have hvl : vl = lo := den_num_eq (evalExpr_eReg_mp hel).2.1 hn2; subst vl
    have hvh : vh = hi := den_num_eq (evalExpr_eReg_mp heh).2.1 hn1; subst vh
    have hloLe : lo ≤ hi := of_decide_eq_true hrel1
    rcases hltG with ⟨vh2, vw2, heh2, hew2, hrel2⟩
    have hvh2 : vh2 = hi := den_num_eq (evalExpr_eReg_mp heh2).2.1 hn1; subst vh2
    have hvw2 : vw2 = w := den_num_eq (evalExpr_eReg_mp hew2).2.1 hn0; subst vw2
    have hhiLt : hi < w := of_decide_eq_true hrel2
    rcases den_bvnot hR with ⟨wR, eR, heR, rfl⟩
    rcases den_bvextract heR with ⟨hiR, loR, wxR, xR, hhiR, hloR, hxR, heREq⟩
    have hhiR' : hiR = hi := Int.ofNat.inj (eq_of_heq (Sigma.mk.inj (den_var_eq hhiR ht1)).2)
    subst hiR
    have hloR' : loR = lo := Int.ofNat.inj (eq_of_heq (Sigma.mk.inj (den_var_eq hloR ht2)).2)
    subst loR
    rcases den_var_bv_eq hx hxR with ⟨rfl, rfl⟩
    have hwR : wR = hi - lo + 1 := SmtSort.bv.inj (Sigma.mk.inj heREq).1; subst hwR
    have heRVal : eR = Ops.Bv.bvextract hi lo x := dynVal_bv_inj heREq; subst heRVal
    exact dynVal_eq_of_bv_eq (bvextract_not_eq hloLe hhiLt x)

rare_rewrite bv_extract_concat_1 :
  pBvExtract (pnum 2) (pnum 3) (pBvConcat (pvar 1) (pvar 0)) ↦
    pBvExtract (pvar 2) (pvar 3) (pvar 0)
    with [gNumv 2 2, gNumv 3 3, gWidth 0 0, gNumLe (eReg 3) (eReg 2), gNumLt (eReg 2) (eReg 0)]
  by
    intro tm si hg _ vL vR hL hR _
    have hgn2 : SemGuardHolds tm si (gNumv 2 2) := hg _ (List.mem_cons_self ..)
    have hgn3 : SemGuardHolds tm si (gNumv 3 3) :=
      hg _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have hgw0 : SemGuardHolds tm si (gWidth 0 0) :=
      hg _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have hleG : SemGuardHolds tm si (gNumLe (eReg 3) (eReg 2)) :=
      hg _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
    have hltG : SemGuardHolds tm si (gNumLt (eReg 2) (eReg 0)) :=
      hg _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))
    rcases den_bvextract hL with ⟨hi, lo, wc, c, hhi, hlo, hc, rfl⟩
    rcases den_bvconcat hc with ⟨wy, wx, y, x, _, hx, hcEq⟩
    have hwc : wc = wy + wx := SmtSort.bv.inj (Sigma.mk.inj hcEq).1; subst hwc
    have hcVal : c = Ops.Bv.bvconcat y x := dynVal_bv_inj hcEq; subst hcVal
    rcases den_num hhi with ⟨zh, hzh, ht2⟩
    have hzh' : Int.ofNat hi = zh := eq_of_heq (Sigma.mk.inj hzh).2; subst zh
    rcases den_num hlo with ⟨zl, hzl, ht3⟩
    have hzl' : Int.ofNat lo = zl := eq_of_heq (Sigma.mk.inj hzl).2; subst zl
    have hn2 := num_numv_eq ht2 hgn2
    have hn3 := num_numv_eq ht3 hgn3
    rcases hgw0 with ⟨wx0, x0, hx0, hn0, _, _⟩
    rcases den_var_bv_eq hx hx0 with ⟨rfl, rfl⟩
    rcases hleG with ⟨vl, vh, hel, heh, hrel1⟩
    have hvl : vl = lo := den_num_eq (evalExpr_eReg_mp hel).2.1 hn3; subst vl
    have hvh : vh = hi := den_num_eq (evalExpr_eReg_mp heh).2.1 hn2; subst vh
    have hloLe : lo ≤ hi := of_decide_eq_true hrel1
    rcases hltG with ⟨vh2, vw2, heh2, hew2, hrel2⟩
    have hvh2 : vh2 = hi := den_num_eq (evalExpr_eReg_mp heh2).2.1 hn2; subst vh2
    have hvw2 : vw2 = wx := den_num_eq (evalExpr_eReg_mp hew2).2.1 hn0; subst vw2
    have hhiLt : hi < wx := of_decide_eq_true hrel2
    rcases den_bvextract hR with ⟨hiR, loR, wxR, xR, hhiR, hloR, hxR, rfl⟩
    have hhiR' : hiR = hi := Int.ofNat.inj (eq_of_heq (Sigma.mk.inj (den_var_eq hhiR ht2)).2)
    subst hiR
    have hloR' : loR = lo := Int.ofNat.inj (eq_of_heq (Sigma.mk.inj (den_var_eq hloR ht3)).2)
    subst loR
    rcases den_var_bv_eq hx hxR with ⟨rfl, rfl⟩
    exact dynVal_eq_of_bv_eq (bvextract_concat_low hloLe hhiLt y x)

rare_rewrite bv_extract_concat_2 :
  pBvExtract (pnum 2) (pnum 3) (pBvConcat (pvar 1) (pvar 0)) ↦
    withNumv 2 2 (withNumv 3 3 (withBvWidth 0 0 (pBvConcat
      (pBvExtract (pnumx (eSub (eReg 2) (eReg 0))) (pnumx (eLit 0)) (pvar 1))
      (pBvExtract (pnumx (eSub (eReg 0) (eLit 1))) (pvar 3) (pvar 0)))))
    with [gNumLt (eReg 3) (eReg 0), gNumLe (eReg 0) (eReg 2)]
  by
    intro tm si hg _ vL vR hL hR _
    have hltG : SemGuardHolds tm si (gNumLt (eReg 3) (eReg 0)) := hg _ (List.mem_cons_self ..)
    have hleG : SemGuardHolds tm si (gNumLe (eReg 0) (eReg 2)) :=
      hg _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    rcases den_bvextract hL with ⟨hi, lo, wc, c, hhi, hlo, hc, rfl⟩
    rcases den_bvconcat hc with ⟨wy, wx, y, x, hy, hx, hcEq⟩
    have hwc : wc = wy + wx := SmtSort.bv.inj (Sigma.mk.inj hcEq).1; subst hwc
    have hcVal : c = Ops.Bv.bvconcat y x := dynVal_bv_inj hcEq; subst hcVal
    rcases den_num hhi with ⟨zh, hzh, ht2⟩
    have hzh' : Int.ofNat hi = zh := eq_of_heq (Sigma.mk.inj hzh).2; subst zh
    rcases den_num hlo with ⟨zl, hzl, ht3⟩
    have hzl' : Int.ofNat lo = zl := eq_of_heq (Sigma.mk.inj hzl).2; subst zl
    rcases den_withNumv hR with ⟨hgn2, hR1⟩
    rcases den_withNumv hR1 with ⟨hgn3, hR2⟩
    rcases den_withBvWidth hR2 with ⟨⟨wx0, x0, hx0, hn0, _, _⟩, hR3⟩
    have hn2 := num_numv_eq ht2 hgn2
    have hn3 := num_numv_eq ht3 hgn3
    rcases den_var_bv_eq hx hx0 with ⟨rfl, rfl⟩
    rcases hltG with ⟨vl, vw, hel, hew, hrel1⟩
    have hvl : vl = lo := den_num_eq (evalExpr_eReg_mp hel).2.1 hn3; subst vl
    have hvw : vw = wx := den_num_eq (evalExpr_eReg_mp hew).2.1 hn0; subst vw
    have hloLt : lo < wx := of_decide_eq_true hrel1
    rcases hleG with ⟨vw2, vh, hew2, heh, hrel2⟩
    have hvw2 : vw2 = wx := den_num_eq (evalExpr_eReg_mp hew2).2.1 hn0; subst vw2
    have hvh : vh = hi := den_num_eq (evalExpr_eReg_mp heh).2.1 hn2; subst vh
    have hhiGe : wx ≤ hi := of_decide_eq_true hrel2
    rcases den_bvconcat hR3 with ⟨w1, w2, e1, e2, he1, he2, rfl⟩
    rcases den_bvextract he1 with ⟨hi1, lo1, wy1, y1, hhi1, hlo1, hy1, he1Eq⟩
    rcases den_var_bv_eq hy hy1 with ⟨rfl, rfl⟩
    have hlo10 : lo1 = 0 :=
      Int.ofNat.inj (eq_of_heq (Sigma.mk.inj (den_numx_lit (by decide) hlo1)).2); subst lo1
    rcases den_numx hhi1 with ⟨hi1N, heSub1, hhi1Eq⟩
    have hhi1N : hi1 = hi1N := Int.ofNat.inj (eq_of_heq (Sigma.mk.inj hhi1Eq).2); subst hi1
    rcases evalExpr_sub_mp (exprPreserves_pushr 2) (exprPreserves_pushr 0) heSub1 with
      ⟨sa, sb, hsa, hsb, _, rfl⟩
    have hsaEq : sa = hi := den_num_eq (evalExpr_eReg_mp hsa).2.1 hn2; subst sa
    have hsbEq : sb = wx := den_num_eq (evalExpr_eReg_mp hsb).2.1 hn0; subst sb
    have hw1 : w1 = (hi - wx) - 0 + 1 := SmtSort.bv.inj (Sigma.mk.inj he1Eq).1; subst hw1
    have he1Val : e1 = Ops.Bv.bvextract (hi - wx) 0 y := dynVal_bv_inj he1Eq; subst he1Val
    rcases den_bvextract he2 with ⟨hi2, lo2, wx2, x2, hhi2, hlo2, hx2, he2Eq⟩
    rcases den_var_bv_eq hx hx2 with ⟨rfl, rfl⟩
    have hlo2Eq : lo2 = lo := Int.ofNat.inj (eq_of_heq (Sigma.mk.inj (den_var_eq hlo2 ht3)).2)
    subst lo2
    rcases den_numx hhi2 with ⟨hi2N, heSub2, hhi2Eq⟩
    have hhi2N : hi2 = hi2N := Int.ofNat.inj (eq_of_heq (Sigma.mk.inj hhi2Eq).2); subst hi2
    rcases evalExpr_sub_mp (exprPreserves_pushr 0) (exprPreserves_pushi _) heSub2 with
      ⟨sc, sd, hsc, hsd, _, rfl⟩
    have hscEq : sc = wx := den_num_eq (evalExpr_eReg_mp hsc).2.1 hn0; subst sc
    have hsdEq : sd = 1 := evalExpr_eLit_mp (by decide) hsd; subst sd
    have hw2 : w2 = (wx - 1) - lo + 1 := SmtSort.bv.inj (Sigma.mk.inj he2Eq).1; subst hw2
    have he2Val : e2 = Ops.Bv.bvextract (wx - 1) lo x := dynVal_bv_inj he2Eq; subst he2Val
    exact bvextract_concat_split hloLt hhiGe y x

rare_rewrite bv_extract_concat_3 :
  pBvExtract (pnum 2) (pnum 3) (pBvConcat (pvar 1) (pvar 0)) ↦
    withNumv 2 2 (withNumv 3 3 (withBvWidth 0 0
      (pBvExtract (pnumx (eSub (eReg 2) (eReg 0))) (pnumx (eSub (eReg 3) (eReg 0))) (pvar 1))))
    with [gNumLe (eReg 0) (eReg 3), gNumLe (eReg 3) (eReg 2)]
  by
    intro tm si hg _ vL vR hL hR _
    have hgeG : SemGuardHolds tm si (gNumLe (eReg 0) (eReg 3)) := hg _ (List.mem_cons_self ..)
    have hleG : SemGuardHolds tm si (gNumLe (eReg 3) (eReg 2)) :=
      hg _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    rcases den_bvextract hL with ⟨hi, lo, wc, c, hhi, hlo, hc, rfl⟩
    rcases den_bvconcat hc with ⟨wy, wx, y, x, hy, hx, hcEq⟩
    have hwc : wc = wy + wx := SmtSort.bv.inj (Sigma.mk.inj hcEq).1; subst hwc
    have hcVal : c = Ops.Bv.bvconcat y x := dynVal_bv_inj hcEq; subst hcVal
    rcases den_num hhi with ⟨zh, hzh, ht2⟩
    have hzh' : Int.ofNat hi = zh := eq_of_heq (Sigma.mk.inj hzh).2; subst zh
    rcases den_num hlo with ⟨zl, hzl, ht3⟩
    have hzl' : Int.ofNat lo = zl := eq_of_heq (Sigma.mk.inj hzl).2; subst zl
    rcases den_withNumv hR with ⟨hgn2, hR1⟩
    rcases den_withNumv hR1 with ⟨hgn3, hR2⟩
    rcases den_withBvWidth hR2 with ⟨⟨wx0, x0, hx0, hn0, _, _⟩, hR3⟩
    have hn2 := num_numv_eq ht2 hgn2
    have hn3 := num_numv_eq ht3 hgn3
    rcases den_var_bv_eq hx hx0 with ⟨rfl, rfl⟩
    rcases hgeG with ⟨vw, vl, hew, hel, hrel1⟩
    have hvw : vw = wx := den_num_eq (evalExpr_eReg_mp hew).2.1 hn0; subst vw
    have hvl : vl = lo := den_num_eq (evalExpr_eReg_mp hel).2.1 hn3; subst vl
    have hwxLe : wx ≤ lo := of_decide_eq_true hrel1
    rcases hleG with ⟨vl2, vh, hel2, heh, hrel2⟩
    have hvl2 : vl2 = lo := den_num_eq (evalExpr_eReg_mp hel2).2.1 hn3; subst vl2
    have hvh : vh = hi := den_num_eq (evalExpr_eReg_mp heh).2.1 hn2; subst vh
    have hloLe : lo ≤ hi := of_decide_eq_true hrel2
    rcases den_bvextract hR3 with ⟨hiR, loR, wyR, yR, hhiR, hloR, hyR, rfl⟩
    rcases den_var_bv_eq hy hyR with ⟨rfl, rfl⟩
    rcases den_numx hhiR with ⟨hiRN, heSub1, hhiREq⟩
    have hhiRN : hiR = hiRN := Int.ofNat.inj (eq_of_heq (Sigma.mk.inj hhiREq).2); subst hiR
    rcases evalExpr_sub_mp (exprPreserves_pushr 2) (exprPreserves_pushr 0) heSub1 with
      ⟨sa, sb, hsa, hsb, _, rfl⟩
    have hsaEq : sa = hi := den_num_eq (evalExpr_eReg_mp hsa).2.1 hn2; subst sa
    have hsbEq : sb = wx := den_num_eq (evalExpr_eReg_mp hsb).2.1 hn0; subst sb
    rcases den_numx hloR with ⟨loRN, heSub2, hloREq⟩
    have hloRN : loR = loRN := Int.ofNat.inj (eq_of_heq (Sigma.mk.inj hloREq).2); subst loR
    rcases evalExpr_sub_mp (exprPreserves_pushr 3) (exprPreserves_pushr 0) heSub2 with
      ⟨sc, sd, hsc, hsd, _, rfl⟩
    have hscEq : sc = lo := den_num_eq (evalExpr_eReg_mp hsc).2.1 hn3; subst sc
    have hsdEq : sd = wx := den_num_eq (evalExpr_eReg_mp hsd).2.1 hn0; subst sd
    exact bvextract_concat_high hwxLe hloLe y x

rare_rewrite bv_extract_concat_4 :
  pBvExtract (pnum 3) (pnum 4) (pBvConcat (pvar 2) (pBvConcat (pvar 1) (pvar 0))) ↦
    withNumv 3 3 (withNumv 4 4 (withBvWidth 0 0
      (pBvExtract (pnumx (eSub (eReg 3) (eReg 0))) (pnumx (eSub (eReg 4) (eReg 0))) (pvar 1))))
    with [gWidth 1 1, gNumLe (eReg 0) (eReg 4), gNumLe (eReg 4) (eReg 3),
      gNumLt (eReg 3) (eAdd (eReg 0) (eReg 1))]
  by
    intro tm si hg _ vL vR hL hR _
    have hgw1 : SemGuardHolds tm si (gWidth 1 1) := hg _ (List.mem_cons_self ..)
    have hgeG : SemGuardHolds tm si (gNumLe (eReg 0) (eReg 4)) :=
      hg _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have hleG : SemGuardHolds tm si (gNumLe (eReg 4) (eReg 3)) :=
      hg _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have hltG : SemGuardHolds tm si (gNumLt (eReg 3) (eAdd (eReg 0) (eReg 1))) :=
      hg _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
    rcases den_bvextract hL with ⟨hi, lo, wc, c, hhi, hlo, hc, rfl⟩
    rcases den_bvconcat hc with ⟨wz, wyx, z, yx, _, hyx, hcEq⟩
    have hwc : wc = wz + wyx := SmtSort.bv.inj (Sigma.mk.inj hcEq).1; subst hwc
    have hcVal : c = Ops.Bv.bvconcat z yx := dynVal_bv_inj hcEq; subst hcVal
    rcases den_bvconcat hyx with ⟨wy, wx, y, x, hy, hx, hyxEq⟩
    have hwyx : wyx = wy + wx := SmtSort.bv.inj (Sigma.mk.inj hyxEq).1; subst hwyx
    have hyxVal : yx = Ops.Bv.bvconcat y x := dynVal_bv_inj hyxEq; subst hyxVal
    rcases den_num hhi with ⟨zh, hzh, ht3⟩
    have hzh' : Int.ofNat hi = zh := eq_of_heq (Sigma.mk.inj hzh).2; subst zh
    rcases den_num hlo with ⟨zl, hzl, ht4⟩
    have hzl' : Int.ofNat lo = zl := eq_of_heq (Sigma.mk.inj hzl).2; subst zl
    rcases den_withNumv hR with ⟨hgn3, hR1⟩
    rcases den_withNumv hR1 with ⟨hgn4, hR2⟩
    rcases den_withBvWidth hR2 with ⟨⟨wx0, x0, hx0, hn0, _, _⟩, hR3⟩
    have hn3 := num_numv_eq ht3 hgn3
    have hn4 := num_numv_eq ht4 hgn4
    rcases den_var_bv_eq hx hx0 with ⟨rfl, rfl⟩
    rcases hgw1 with ⟨wy0, y0, hy0, hn1, _, _⟩
    rcases den_var_bv_eq hy hy0 with ⟨rfl, rfl⟩
    rcases hgeG with ⟨vw, vl, hew, hel, hrel1⟩
    have hvw : vw = wx := den_num_eq (evalExpr_eReg_mp hew).2.1 hn0; subst vw
    have hvl : vl = lo := den_num_eq (evalExpr_eReg_mp hel).2.1 hn4; subst vl
    have hwxLe : wx ≤ lo := of_decide_eq_true hrel1
    rcases hleG with ⟨vl2, vh, hel2, heh, hrel2⟩
    have hvl2 : vl2 = lo := den_num_eq (evalExpr_eReg_mp hel2).2.1 hn4; subst vl2
    have hvh : vh = hi := den_num_eq (evalExpr_eReg_mp heh).2.1 hn3; subst vh
    have hloLe : lo ≤ hi := of_decide_eq_true hrel2
    rcases hltG with ⟨vh2, vsum, heh2, heSum, hrel3⟩
    have hvh2 : vh2 = hi := den_num_eq (evalExpr_eReg_mp heh2).2.1 hn3; subst vh2
    rcases evalExpr_add_mp (exprPreserves_pushr 0) (exprPreserves_pushr 1) heSum with
      ⟨sa, sb, hsa, hsb, _, rfl⟩
    have hsaEq : sa = wx := den_num_eq (evalExpr_eReg_mp hsa).2.1 hn0; subst sa
    have hsbEq : sb = wy := den_num_eq (evalExpr_eReg_mp hsb).2.1 hn1; subst sb
    have hhiLt : hi < wy + wx := by have := of_decide_eq_true hrel3; omega
    rcases den_bvextract hR3 with ⟨hiR, loR, wyR, yR, hhiR, hloR, hyR, rfl⟩
    rcases den_var_bv_eq hy hyR with ⟨rfl, rfl⟩
    rcases den_numx hhiR with ⟨hiRN, heSub1, hhiREq⟩
    have hhiRN : hiR = hiRN := Int.ofNat.inj (eq_of_heq (Sigma.mk.inj hhiREq).2); subst hiR
    rcases evalExpr_sub_mp (exprPreserves_pushr 3) (exprPreserves_pushr 0) heSub1 with
      ⟨sc, sd, hsc, hsd, _, rfl⟩
    have hscEq : sc = hi := den_num_eq (evalExpr_eReg_mp hsc).2.1 hn3; subst sc
    have hsdEq : sd = wx := den_num_eq (evalExpr_eReg_mp hsd).2.1 hn0; subst sd
    rcases den_numx hloR with ⟨loRN, heSub2, hloREq⟩
    have hloRN : loR = loRN := Int.ofNat.inj (eq_of_heq (Sigma.mk.inj hloREq).2); subst loR
    rcases evalExpr_sub_mp (exprPreserves_pushr 4) (exprPreserves_pushr 0) heSub2 with
      ⟨se, sf, hse, hsf, _, rfl⟩
    have hseEq : se = lo := den_num_eq (evalExpr_eReg_mp hse).2.1 hn4; subst se
    have hsfEq : sf = wx := den_num_eq (evalExpr_eReg_mp hsf).2.1 hn0; subst sf
    rw [bvextract_concat_low hloLe hhiLt z (Ops.Bv.bvconcat y x)]
    exact bvextract_concat_high hwxLe hloLe y x

rare_rewrite bv_concat_extract_merge :
  pBvConcat (pBvExtract (pnum 1) (pnum 2) (pvar 0)) (pBvExtract (pnum 3) (pnum 4) (pvar 0)) ↦
    pBvExtract (pvar 1) (pvar 4) (pvar 0)
    with [gNumv 1 1, gNumv 2 2, gNumv 3 3, gNumv 4 4,
      gNumLe (eReg 4) (eReg 3), gNumEq (eReg 2) (eAdd (eReg 3) (eLit 1)),
      gNumLe (eReg 2) (eReg 1)]
  by
    intro tm si hg _ vL vR hL hR _
    have hgn1 : SemGuardHolds tm si (gNumv 1 1) := hg _ (List.mem_cons_self ..)
    have hgn2 : SemGuardHolds tm si (gNumv 2 2) :=
      hg _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have hgn3 : SemGuardHolds tm si (gNumv 3 3) :=
      hg _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have hgn4 : SemGuardHolds tm si (gNumv 4 4) :=
      hg _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
    have hlo2G : SemGuardHolds tm si (gNumLe (eReg 4) (eReg 3)) :=
      hg _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))
    have hadjG : SemGuardHolds tm si (gNumEq (eReg 2) (eAdd (eReg 3) (eLit 1))) :=
      hg _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_self ..))))))
    have hlo1G : SemGuardHolds tm si (gNumLe (eReg 2) (eReg 1)) :=
      hg _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))))
    rcases den_bvconcat hL with ⟨w1, w2, e1, e2, he1, he2, rfl⟩
    rcases den_bvextract he1 with ⟨hi1, lo1, wx, x, hhi1, hlo1, hx1, he1Eq⟩
    have hw1 : w1 = hi1 - lo1 + 1 := SmtSort.bv.inj (Sigma.mk.inj he1Eq).1; subst hw1
    have he1Val : e1 = Ops.Bv.bvextract hi1 lo1 x := dynVal_bv_inj he1Eq; subst he1Val
    rcases den_bvextract he2 with ⟨hi2, lo2, wx2, x2, hhi2, hlo2, hx2, he2Eq⟩
    rcases den_var_bv_eq hx1 hx2 with ⟨rfl, rfl⟩
    have hw2 : w2 = hi2 - lo2 + 1 := SmtSort.bv.inj (Sigma.mk.inj he2Eq).1; subst hw2
    have he2Val : e2 = Ops.Bv.bvextract hi2 lo2 x := dynVal_bv_inj he2Eq; subst he2Val
    rcases den_num hhi1 with ⟨z1, hz1, ht1⟩
    have hz1' : Int.ofNat hi1 = z1 := eq_of_heq (Sigma.mk.inj hz1).2; subst z1
    rcases den_num hlo1 with ⟨z2, hz2, ht2⟩
    have hz2' : Int.ofNat lo1 = z2 := eq_of_heq (Sigma.mk.inj hz2).2; subst z2
    rcases den_num hhi2 with ⟨z3, hz3, ht3⟩
    have hz3' : Int.ofNat hi2 = z3 := eq_of_heq (Sigma.mk.inj hz3).2; subst z3
    rcases den_num hlo2 with ⟨z4, hz4, ht4⟩
    have hz4' : Int.ofNat lo2 = z4 := eq_of_heq (Sigma.mk.inj hz4).2; subst z4
    have hn1 := num_numv_eq ht1 hgn1
    have hn2 := num_numv_eq ht2 hgn2
    have hn3 := num_numv_eq ht3 hgn3
    have hn4 := num_numv_eq ht4 hgn4
    rcases hlo2G with ⟨v4, v3, he4, he3, hrel43⟩
    have hv4 : v4 = lo2 := den_num_eq (evalExpr_eReg_mp he4).2.1 hn4; subst v4
    have hv3 : v3 = hi2 := den_num_eq (evalExpr_eReg_mp he3).2.1 hn3; subst v3
    have hlo2Le : lo2 ≤ hi2 := of_decide_eq_true hrel43
    rcases hadjG with ⟨v2, v3p, he2', he3p, hrelAdj⟩
    have hv2 : v2 = lo1 := den_num_eq (evalExpr_eReg_mp he2').2.1 hn2; subst v2
    rcases evalExpr_add_mp (exprPreserves_pushr 3) (exprPreserves_pushi _) he3p with
      ⟨sa, sb, hsa, hsb, _, rfl⟩
    have hsaEq : sa = hi2 := den_num_eq (evalExpr_eReg_mp hsa).2.1 hn3; subst sa
    have hsbEq : sb = 1 := evalExpr_eLit_mp (by decide) hsb; subst sb
    have hadj : lo1 = hi2 + 1 := beq_iff_eq.mp hrelAdj
    rcases hlo1G with ⟨v2b, v1b, he2b, he1b, hrel21⟩
    have hv2b : v2b = lo1 := den_num_eq (evalExpr_eReg_mp he2b).2.1 hn2; subst v2b
    have hv1b : v1b = hi1 := den_num_eq (evalExpr_eReg_mp he1b).2.1 hn1; subst v1b
    have hlo1Le : lo1 ≤ hi1 := of_decide_eq_true hrel21
    rcases den_bvextract hR with ⟨hiR, loR, wxR, xR, hhiR, hloR, hxR, rfl⟩
    have hhiR' : hiR = hi1 := Int.ofNat.inj (eq_of_heq (Sigma.mk.inj (den_var_eq hhiR ht1)).2)
    subst hiR
    have hloR' : loR = lo2 := Int.ofNat.inj (eq_of_heq (Sigma.mk.inj (den_var_eq hloR ht4)).2)
    subst loR
    rcases den_var_bv_eq hx1 hxR with ⟨rfl, rfl⟩
    exact bvconcat_extract_merge_dyn hlo2Le hadj hlo1Le x

rare_rewrite bv_eq_extract_elim1 :
  pEq (pBvExtract (pnum 2) (pnum 3) (pvar 0)) (pvar 1) ↦
    withNumv 2 2 (withNumv 3 3 (withBvWidth 0 0 (pEq (pvar 0)
      (pBvConcat
        (pBvExtract (pnumx (eSub (eReg 0) (eLit 1))) (pnumx (eAdd (eReg 2) (eLit 1))) (pvar 0))
        (pBvConcat (pvar 1)
          (pBvExtract (pnumx (eSub (eReg 3) (eLit 1))) (pnumx (eLit 0)) (pvar 0)))))))
    with [gNumLt (eLit 0) (eReg 3), gNumLe (eReg 3) (eReg 2),
      gNumLt (eAdd (eReg 2) (eLit 1)) (eReg 0)]
  by
    intro tm si hg _ vL vR hL hR _
    have hposG : SemGuardHolds tm si (gNumLt (eLit 0) (eReg 3)) := hg _ (List.mem_cons_self ..)
    have hleG : SemGuardHolds tm si (gNumLe (eReg 3) (eReg 2)) :=
      hg _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have hltG : SemGuardHolds tm si (gNumLt (eAdd (eReg 2) (eLit 1)) (eReg 0)) :=
      hg _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    rcases den_eq hL with ⟨σ, a, y, ha, hy, rfl⟩
    rcases den_bvextract ha with ⟨hi, lo, w, x, hhi, hlo, hx, haEq⟩
    have hσ : σ = .bv (hi - lo + 1) := (Sigma.mk.inj haEq).1; subst hσ
    have haVal : a = Ops.Bv.bvextract hi lo x := dynVal_bv_inj haEq; subst haVal
    rcases den_num hhi with ⟨zh, hzh, ht2⟩
    have hzh' : Int.ofNat hi = zh := eq_of_heq (Sigma.mk.inj hzh).2; subst zh
    rcases den_num hlo with ⟨zl, hzl, ht3⟩
    have hzl' : Int.ofNat lo = zl := eq_of_heq (Sigma.mk.inj hzl).2; subst zl
    rcases den_withNumv hR with ⟨hgn2, hR1⟩
    rcases den_withNumv hR1 with ⟨hgn3, hR2⟩
    rcases den_withBvWidth hR2 with ⟨⟨w0, x0, hx0, hn0, _, _⟩, hR3⟩
    have hn2 := num_numv_eq ht2 hgn2
    have hn3 := num_numv_eq ht3 hgn3
    rcases den_var_bv_eq hx hx0 with ⟨rfl, rfl⟩
    rcases hposG with ⟨v0, vl, he0, hel, hrel1⟩
    have hv0 : v0 = 0 := evalExpr_eLit_mp (by decide) he0; subst v0
    have hvl : vl = lo := den_num_eq (evalExpr_eReg_mp hel).2.1 hn3; subst vl
    have hloPos : 0 < lo := of_decide_eq_true hrel1
    rcases hleG with ⟨vl2, vh, hel2, heh, hrel2⟩
    have hvl2 : vl2 = lo := den_num_eq (evalExpr_eReg_mp hel2).2.1 hn3; subst vl2
    have hvh : vh = hi := den_num_eq (evalExpr_eReg_mp heh).2.1 hn2; subst vh
    have hloLe : lo ≤ hi := of_decide_eq_true hrel2
    rcases hltG with ⟨vp, vw, hep, hew, hrel3⟩
    rcases evalExpr_add_mp (exprPreserves_pushr 2) (exprPreserves_pushi _) hep with
      ⟨sa, sb, hsa, hsb, _, rfl⟩
    have hsaEq : sa = hi := den_num_eq (evalExpr_eReg_mp hsa).2.1 hn2; subst sa
    have hsbEq : sb = 1 := evalExpr_eLit_mp (by decide) hsb; subst sb
    have hvw : vw = w := den_num_eq (evalExpr_eReg_mp hew).2.1 hn0; subst vw
    have hhiLt : hi + 1 < w := of_decide_eq_true hrel3
    rcases den_eq hR3 with ⟨σR, xR, cR, hxR, hcR, rfl⟩
    have hσR : σR = .bv w := (Sigma.mk.inj (den_var_eq hxR hx)).1; subst hσR
    have hxRVal : xR = x := dynVal_bv_inj (den_var_eq hxR hx); subst xR
    rcases den_bvconcat hcR with ⟨wHi, wMidLo, eHi, cMidLo, heHi, hcMidLo, hcREq⟩
    rcases den_bvextract heHi with ⟨hi1, lo1, wx1, x1, hhi1, hlo1, hx1, heHiEq⟩
    rcases den_var_bv_eq hx hx1 with ⟨rfl, rfl⟩
    rcases den_numx hhi1 with ⟨hi1N, heSub1, hhi1Eq⟩
    have hhi1N : hi1 = hi1N := Int.ofNat.inj (eq_of_heq (Sigma.mk.inj hhi1Eq).2); subst hi1
    rcases evalExpr_sub_mp (exprPreserves_pushr 0) (exprPreserves_pushi _) heSub1 with
      ⟨sc, sd, hsc, hsd, _, rfl⟩
    have hscEq : sc = w := den_num_eq (evalExpr_eReg_mp hsc).2.1 hn0; subst sc
    have hsdEq : sd = 1 := evalExpr_eLit_mp (by decide) hsd; subst sd
    rcases den_numx hlo1 with ⟨lo1N, heAdd1, hlo1Eq⟩
    have hlo1N : lo1 = lo1N := Int.ofNat.inj (eq_of_heq (Sigma.mk.inj hlo1Eq).2); subst lo1
    rcases evalExpr_add_mp (exprPreserves_pushr 2) (exprPreserves_pushi _) heAdd1 with
      ⟨se, sf, hse, hsf, _, rfl⟩
    have hseEq : se = hi := den_num_eq (evalExpr_eReg_mp hse).2.1 hn2; subst se
    have hsfEq : sf = 1 := evalExpr_eLit_mp (by decide) hsf; subst sf
    have hwHi : wHi = (w - 1) - (hi + 1) + 1 := SmtSort.bv.inj (Sigma.mk.inj heHiEq).1; subst hwHi
    have heHiVal : eHi = Ops.Bv.bvextract (w - 1) (hi + 1) x := dynVal_bv_inj heHiEq; subst heHiVal
    rcases den_bvconcat hcMidLo with ⟨wy2, wLo, y2, eLo, hy2, heLo, hcMidLoEq⟩
    rcases den_var_bv_eq hy hy2 with ⟨rfl, rfl⟩
    rcases den_bvextract heLo with ⟨hi2, lo2, wx2, x2, hhi2, hlo2, hx2, heLoEq⟩
    rcases den_var_bv_eq hx hx2 with ⟨rfl, rfl⟩
    have hlo20 : lo2 = 0 :=
      Int.ofNat.inj (eq_of_heq (Sigma.mk.inj (den_numx_lit (by decide) hlo2)).2); subst lo2
    rcases den_numx hhi2 with ⟨hi2N, heSub2, hhi2Eq⟩
    have hhi2N : hi2 = hi2N := Int.ofNat.inj (eq_of_heq (Sigma.mk.inj hhi2Eq).2); subst hi2
    rcases evalExpr_sub_mp (exprPreserves_pushr 3) (exprPreserves_pushi _) heSub2 with
      ⟨sg, sh, hsg, hsh, _, rfl⟩
    have hsgEq : sg = lo := den_num_eq (evalExpr_eReg_mp hsg).2.1 hn3; subst sg
    have hshEq : sh = 1 := evalExpr_eLit_mp (by decide) hsh; subst sh
    have hwLo : wLo = (lo - 1) - 0 + 1 := SmtSort.bv.inj (Sigma.mk.inj heLoEq).1; subst hwLo
    have heLoVal : eLo = Ops.Bv.bvextract (lo - 1) 0 x := dynVal_bv_inj heLoEq; subst heLoVal
    have hwMidLo : wMidLo = (hi - lo + 1) + ((lo - 1) - 0 + 1) :=
      SmtSort.bv.inj (Sigma.mk.inj hcMidLoEq).1; subst hwMidLo
    have hcMidLoVal : cMidLo = Ops.Bv.bvconcat y (Ops.Bv.bvextract (lo - 1) 0 x) :=
      dynVal_bv_inj hcMidLoEq; subst hcMidLoVal
    have hcRCast : cR = (Ops.Bv.bvconcat (Ops.Bv.bvextract (w - 1) (hi + 1) x)
        (Ops.Bv.bvconcat y (Ops.Bv.bvextract (lo - 1) 0 x))).cast (by omega) := by
      have : (⟨.bv w, cR⟩ : DynVal tm.R tm.U tm.D) =
          ⟨.bv w, (Ops.Bv.bvconcat (Ops.Bv.bvextract (w - 1) (hi + 1) x)
            (Ops.Bv.bvconcat y (Ops.Bv.bvextract (lo - 1) 0 x))).cast (by omega)⟩ := by
        rw [hcREq, dynVal_bv_cast_eq]
      exact dynVal_bv_inj this
    rw [hcRCast]
    exact dynVal_eq_of_bool_iff (bv_eq_extract_split_mid hloPos hloLe hhiLt x y)

rare_rewrite bv_eq_extract_elim2 :
  pEq (pBvExtract (pnum 2) (pnumx (eLit 0)) (pvar 0)) (pvar 1) ↦
    withNumv 2 2 (withBvWidth 0 0 (pEq (pvar 0)
      (pBvConcat
        (pBvExtract (pnumx (eSub (eReg 0) (eLit 1))) (pnumx (eAdd (eReg 2) (eLit 1))) (pvar 0))
        (pvar 1))))
    with [gNumLt (eAdd (eReg 2) (eLit 1)) (eReg 0)]
  by
    intro tm si hg _ vL vR hL hR _
    have hltG : SemGuardHolds tm si (gNumLt (eAdd (eReg 2) (eLit 1)) (eReg 0)) :=
      hg _ (List.mem_cons_self ..)
    rcases den_eq hL with ⟨σ, a, y, ha, hy, rfl⟩
    rcases den_bvextract ha with ⟨hi, lo, w, x, hhi, hlo, hx, haEq⟩
    have hlo0 : lo = 0 :=
      Int.ofNat.inj (eq_of_heq (Sigma.mk.inj (den_numx_lit (by decide) hlo)).2); subst lo
    have hσ : σ = .bv (hi - 0 + 1) := (Sigma.mk.inj haEq).1; subst hσ
    have haVal : a = Ops.Bv.bvextract hi 0 x := dynVal_bv_inj haEq; subst haVal
    rcases den_num hhi with ⟨zh, hzh, ht2⟩
    have hzh' : Int.ofNat hi = zh := eq_of_heq (Sigma.mk.inj hzh).2; subst zh
    rcases den_withNumv hR with ⟨hgn2, hR1⟩
    rcases den_withBvWidth hR1 with ⟨⟨w0, x0, hx0, hn0, _, _⟩, hR2⟩
    have hn2 := num_numv_eq ht2 hgn2
    rcases den_var_bv_eq hx hx0 with ⟨rfl, rfl⟩
    rcases hltG with ⟨vp, vw, hep, hew, hrel⟩
    rcases evalExpr_add_mp (exprPreserves_pushr 2) (exprPreserves_pushi _) hep with
      ⟨sa, sb, hsa, hsb, _, rfl⟩
    have hsaEq : sa = hi := den_num_eq (evalExpr_eReg_mp hsa).2.1 hn2; subst sa
    have hsbEq : sb = 1 := evalExpr_eLit_mp (by decide) hsb; subst sb
    have hvw : vw = w := den_num_eq (evalExpr_eReg_mp hew).2.1 hn0; subst vw
    have hhiLt : hi + 1 < w := of_decide_eq_true hrel
    rcases den_eq hR2 with ⟨σR, xR, cR, hxR, hcR, rfl⟩
    have hσR : σR = .bv w := (Sigma.mk.inj (den_var_eq hxR hx)).1; subst hσR
    have hxRVal : xR = x := dynVal_bv_inj (den_var_eq hxR hx); subst xR
    rcases den_bvconcat hcR with ⟨wHi, wy2, eHi, y2, heHi, hy2, hcREq⟩
    rcases den_var_bv_eq hy hy2 with ⟨rfl, rfl⟩
    rcases den_bvextract heHi with ⟨hi1, lo1, wx1, x1, hhi1, hlo1, hx1, heHiEq⟩
    rcases den_var_bv_eq hx hx1 with ⟨rfl, rfl⟩
    rcases den_numx hhi1 with ⟨hi1N, heSub1, hhi1Eq⟩
    have hhi1N : hi1 = hi1N := Int.ofNat.inj (eq_of_heq (Sigma.mk.inj hhi1Eq).2); subst hi1
    rcases evalExpr_sub_mp (exprPreserves_pushr 0) (exprPreserves_pushi _) heSub1 with
      ⟨sc, sd, hsc, hsd, _, rfl⟩
    have hscEq : sc = w := den_num_eq (evalExpr_eReg_mp hsc).2.1 hn0; subst sc
    have hsdEq : sd = 1 := evalExpr_eLit_mp (by decide) hsd; subst sd
    rcases den_numx hlo1 with ⟨lo1N, heAdd1, hlo1Eq⟩
    have hlo1N : lo1 = lo1N := Int.ofNat.inj (eq_of_heq (Sigma.mk.inj hlo1Eq).2); subst lo1
    rcases evalExpr_add_mp (exprPreserves_pushr 2) (exprPreserves_pushi _) heAdd1 with
      ⟨se, sf, hse, hsf, _, rfl⟩
    have hseEq : se = hi := den_num_eq (evalExpr_eReg_mp hse).2.1 hn2; subst se
    have hsfEq : sf = 1 := evalExpr_eLit_mp (by decide) hsf; subst sf
    have hwHi : wHi = (w - 1) - (hi + 1) + 1 := SmtSort.bv.inj (Sigma.mk.inj heHiEq).1; subst hwHi
    have heHiVal : eHi = Ops.Bv.bvextract (w - 1) (hi + 1) x := dynVal_bv_inj heHiEq; subst heHiVal
    have hcRCast : cR = (Ops.Bv.bvconcat (Ops.Bv.bvextract (w - 1) (hi + 1) x) y).cast
        (by omega) := by
      have : (⟨.bv w, cR⟩ : DynVal tm.R tm.U tm.D) =
          ⟨.bv w, (Ops.Bv.bvconcat (Ops.Bv.bvextract (w - 1) (hi + 1) x) y).cast (by omega)⟩ := by
        rw [hcREq, dynVal_bv_cast_eq, BitVec.cast_eq]
      exact dynVal_bv_inj this
    rw [hcRCast]
    exact dynVal_eq_of_bool_iff (bv_eq_extract_split_low hhiLt x y)

rare_rewrite bv_eq_extract_elim3 :
  pEq (pBvExtract (pnum 2) (pnum 3) (pvar 0)) (pvar 1) ↦
    withNumv 2 2 (withNumv 3 3 (withBvWidth 0 0 (pEq (pvar 0)
      (pBvConcat (pvar 1)
        (pBvExtract (pnumx (eSub (eReg 3) (eLit 1))) (pnumx (eLit 0)) (pvar 0))))))
    with [gNumLt (eLit 0) (eReg 3), gNumLt (eReg 3) (eReg 0),
      gNumEq (eAdd (eReg 2) (eLit 1)) (eReg 0)]
  by
    intro tm si hg _ vL vR hL hR _
    have hposG : SemGuardHolds tm si (gNumLt (eLit 0) (eReg 3)) := hg _ (List.mem_cons_self ..)
    have hltG : SemGuardHolds tm si (gNumLt (eReg 3) (eReg 0)) :=
      hg _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have heqG : SemGuardHolds tm si (gNumEq (eAdd (eReg 2) (eLit 1)) (eReg 0)) :=
      hg _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    rcases den_eq hL with ⟨σ, a, y, ha, hy, rfl⟩
    rcases den_bvextract ha with ⟨hi, lo, w, x, hhi, hlo, hx, haEq⟩
    have hσ : σ = .bv (hi - lo + 1) := (Sigma.mk.inj haEq).1; subst hσ
    have haVal : a = Ops.Bv.bvextract hi lo x := dynVal_bv_inj haEq; subst haVal
    rcases den_num hhi with ⟨zh, hzh, ht2⟩
    have hzh' : Int.ofNat hi = zh := eq_of_heq (Sigma.mk.inj hzh).2; subst zh
    rcases den_num hlo with ⟨zl, hzl, ht3⟩
    have hzl' : Int.ofNat lo = zl := eq_of_heq (Sigma.mk.inj hzl).2; subst zl
    rcases den_withNumv hR with ⟨hgn2, hR1⟩
    rcases den_withNumv hR1 with ⟨hgn3, hR2⟩
    rcases den_withBvWidth hR2 with ⟨⟨w0, x0, hx0, hn0, _, _⟩, hR3⟩
    have hn2 := num_numv_eq ht2 hgn2
    have hn3 := num_numv_eq ht3 hgn3
    rcases den_var_bv_eq hx hx0 with ⟨rfl, rfl⟩
    rcases hposG with ⟨v0, vl, he0, hel, hrel1⟩
    have hv0 : v0 = 0 := evalExpr_eLit_mp (by decide) he0; subst v0
    have hvl : vl = lo := den_num_eq (evalExpr_eReg_mp hel).2.1 hn3; subst vl
    have hloPos : 0 < lo := of_decide_eq_true hrel1
    rcases hltG with ⟨vl2, vw, hel2, hew, hrel2⟩
    have hvl2 : vl2 = lo := den_num_eq (evalExpr_eReg_mp hel2).2.1 hn3; subst vl2
    have hvw : vw = w := den_num_eq (evalExpr_eReg_mp hew).2.1 hn0; subst vw
    have hloLt : lo < w := of_decide_eq_true hrel2
    rcases heqG with ⟨vp, vw2, hep, hew2, hrel3⟩
    rcases evalExpr_add_mp (exprPreserves_pushr 2) (exprPreserves_pushi _) hep with
      ⟨sa, sb, hsa, hsb, _, rfl⟩
    have hsaEq : sa = hi := den_num_eq (evalExpr_eReg_mp hsa).2.1 hn2; subst sa
    have hsbEq : sb = 1 := evalExpr_eLit_mp (by decide) hsb; subst sb
    have hvw2 : vw2 = w := den_num_eq (evalExpr_eReg_mp hew2).2.1 hn0; subst vw2
    have hhiEq : hi = w - 1 := by have := beq_iff_eq.mp hrel3; omega
    subst hi
    rcases den_eq hR3 with ⟨σR, xR, cR, hxR, hcR, rfl⟩
    have hσR : σR = .bv w := (Sigma.mk.inj (den_var_eq hxR hx)).1; subst hσR
    have hxRVal : xR = x := dynVal_bv_inj (den_var_eq hxR hx); subst xR
    rcases den_bvconcat hcR with ⟨wy2, wLo, y2, eLo, hy2, heLo, hcREq⟩
    rcases den_var_bv_eq hy hy2 with ⟨rfl, rfl⟩
    rcases den_bvextract heLo with ⟨hi2, lo2, wx2, x2, hhi2, hlo2, hx2, heLoEq⟩
    rcases den_var_bv_eq hx hx2 with ⟨rfl, rfl⟩
    have hlo20 : lo2 = 0 :=
      Int.ofNat.inj (eq_of_heq (Sigma.mk.inj (den_numx_lit (by decide) hlo2)).2); subst lo2
    rcases den_numx hhi2 with ⟨hi2N, heSub2, hhi2Eq⟩
    have hhi2N : hi2 = hi2N := Int.ofNat.inj (eq_of_heq (Sigma.mk.inj hhi2Eq).2); subst hi2
    rcases evalExpr_sub_mp (exprPreserves_pushr 3) (exprPreserves_pushi _) heSub2 with
      ⟨sg, sh, hsg, hsh, _, rfl⟩
    have hsgEq : sg = lo := den_num_eq (evalExpr_eReg_mp hsg).2.1 hn3; subst sg
    have hshEq : sh = 1 := evalExpr_eLit_mp (by decide) hsh; subst sh
    have hwLo : wLo = (lo - 1) - 0 + 1 := SmtSort.bv.inj (Sigma.mk.inj heLoEq).1; subst hwLo
    have heLoVal : eLo = Ops.Bv.bvextract (lo - 1) 0 x := dynVal_bv_inj heLoEq; subst heLoVal
    have hcRCast : cR = (Ops.Bv.bvconcat y (Ops.Bv.bvextract (lo - 1) 0 x)).cast (by omega) := by
      have : (⟨.bv w, cR⟩ : DynVal tm.R tm.U tm.D) =
          ⟨.bv w, (Ops.Bv.bvconcat y (Ops.Bv.bvextract (lo - 1) 0 x)).cast (by omega)⟩ := by
        rw [hcREq, dynVal_bv_cast_eq, BitVec.cast_eq]
      exact dynVal_bv_inj this
    rw [hcRCast]
    exact dynVal_eq_of_bool_iff (bv_eq_extract_split_high hloPos hloLt x y)

/-! ## 2. Extension Eliminations, Merging & Extract-over-Sign-Extend (9 Rules) -/

rare_rewrite bv_zero_extend_eliminate :
  pBvZeroExt (pnum 1) (pvar 0) ↦ withNumv 1 1 (pBvConcat (bvxZero (eReg 1)) (pvar 0))
    with [gNumLt (eLit 0) (eReg 1)]
  by
    intro tm si _ _ vL vR hL hR _
    rcases den_bvZeroExtend hL with ⟨k, w, x, hk, hx, rfl⟩
    rcases den_num hk with ⟨zk, hzk, ht1⟩
    have hzk' : Int.ofNat k = zk := eq_of_heq (Sigma.mk.inj hzk).2; subst zk
    rcases den_withNumv hR with ⟨hgn1, hR1⟩
    have hn1 := num_numv_eq ht1 hgn1
    rcases den_bvconcat hR1 with ⟨wk, wx, zk0, x2, hzk0, hx2, rfl⟩
    rcases den_var_bv_eq hx hx2 with ⟨rfl, rfl⟩
    rcases den_bvx_zero hzk0 with ⟨wk', hek, _, hzkEq⟩
    have hwk : wk = wk' := SmtSort.bv.inj (Sigma.mk.inj hzkEq).1; subst hwk
    have hzkVal : zk0 = 0#wk := dynVal_bv_inj hzkEq; subst hzkVal
    have hwkEq : wk = k := den_num_eq (evalExpr_eReg_mp hek).2.1 hn1; subst wk
    exact bvzeroExtend_eq_concat_dyn x

rare_rewrite bv_zero_extend_eliminate_0 :
  pBvZeroExt (pnumx (eLit 0)) (pvar 0) ↦ pvar 0
  by
    intro tm si _ _ vL vR hL hR _
    rcases den_bvZeroExtend hL with ⟨k, w, x, hk, hx, rfl⟩
    have hk0 : k = 0 :=
      Int.ofNat.inj (eq_of_heq (Sigma.mk.inj (den_numx_lit (by decide) hk)).2); subst k
    rw [den_var_eq hR hx]
    apply dynVal_bv_eq (Nat.add_zero w)
    intro i hi; simp [Ops.Bv.bvzeroExtend]

rare_rewrite bv_sign_extend_eliminate_0 :
  pBvSignExt (pnumx (eLit 0)) (pvar 0) ↦ pvar 0
  by
    intro tm si _ _ vL vR hL hR _
    rcases den_bvSignExtend hL with ⟨k, w, x, hk, hx, rfl⟩
    have hk0 : k = 0 :=
      Int.ofNat.inj (eq_of_heq (Sigma.mk.inj (den_numx_lit (by decide) hk)).2); subst k
    rw [den_var_eq hR hx]
    exact bvsignExtend_zero_dyn x

rare_rewrite bv_merge_sign_extend_1 :
  pBvSignExt (pnum 1) (pBvSignExt (pnum 2) (pvar 0)) ↦
    withNumv 1 1 (withNumv 2 2 (pBvSignExt (pnumx (eAdd (eReg 1) (eReg 2))) (pvar 0)))
  by
    intro tm si _ _ vL vR hL hR _
    rcases den_bvSignExtend hL with ⟨i, wj, y, hi, hy, rfl⟩
    rcases den_bvSignExtend hy with ⟨j, w, x, hj, hx, hyEq⟩
    have hwj : wj = w + j := SmtSort.bv.inj (Sigma.mk.inj hyEq).1; subst hwj
    have hyVal : y = Ops.Bv.bvsignExtend j x := dynVal_bv_inj hyEq; subst hyVal
    rcases den_num hi with ⟨zi, hzi, ht1⟩
    have hzi' : Int.ofNat i = zi := eq_of_heq (Sigma.mk.inj hzi).2; subst zi
    rcases den_num hj with ⟨zj, hzj, ht2⟩
    have hzj' : Int.ofNat j = zj := eq_of_heq (Sigma.mk.inj hzj).2; subst zj
    rcases den_withNumv hR with ⟨hgn1, hR1⟩
    rcases den_withNumv hR1 with ⟨hgn2, hR2⟩
    have hn1 := num_numv_eq ht1 hgn1
    have hn2 := num_numv_eq ht2 hgn2
    rcases den_bvSignExtend hR2 with ⟨k, wR, xR, hk, hxR, rfl⟩
    rcases den_var_bv_eq hx hxR with ⟨rfl, rfl⟩
    rcases den_numx hk with ⟨kN, heAdd, hkEq⟩
    have hkN : k = kN := Int.ofNat.inj (eq_of_heq (Sigma.mk.inj hkEq).2); subst k
    rcases evalExpr_add_mp (exprPreserves_pushr 1) (exprPreserves_pushr 2) heAdd with
      ⟨sa, sb, hsa, hsb, _, rfl⟩
    have hsaEq : sa = i := den_num_eq (evalExpr_eReg_mp hsa).2.1 hn1; subst sa
    have hsbEq : sb = j := den_num_eq (evalExpr_eReg_mp hsb).2.1 hn2; subst sb
    exact bvsignExtend_signExtend_dyn x

rare_rewrite bv_merge_sign_extend_2 :
  pBvSignExt (pnum 1) (pBvZeroExt (pnum 2) (pvar 0)) ↦
    withNumv 1 1 (withNumv 2 2 (pBvZeroExt (pnumx (eAdd (eReg 1) (eReg 2))) (pvar 0)))
    with [gNumLt (eLit 0) (eReg 2)]
  by
    intro tm si hg _ vL vR hL hR _
    have hposG : SemGuardHolds tm si (gNumLt (eLit 0) (eReg 2)) := hg _ (List.mem_cons_self ..)
    rcases den_bvSignExtend hL with ⟨i, wj, y, hi, hy, rfl⟩
    rcases den_bvZeroExtend hy with ⟨j, w, x, hj, hx, hyEq⟩
    have hwj : wj = w + j := SmtSort.bv.inj (Sigma.mk.inj hyEq).1; subst hwj
    have hyVal : y = Ops.Bv.bvzeroExtend j x := dynVal_bv_inj hyEq; subst hyVal
    rcases den_num hi with ⟨zi, hzi, ht1⟩
    have hzi' : Int.ofNat i = zi := eq_of_heq (Sigma.mk.inj hzi).2; subst zi
    rcases den_num hj with ⟨zj, hzj, ht2⟩
    have hzj' : Int.ofNat j = zj := eq_of_heq (Sigma.mk.inj hzj).2; subst zj
    rcases den_withNumv hR with ⟨hgn1, hR1⟩
    rcases den_withNumv hR1 with ⟨hgn2, hR2⟩
    have hn1 := num_numv_eq ht1 hgn1
    have hn2 := num_numv_eq ht2 hgn2
    rcases hposG with ⟨v0, vj, he0, hej, hrel⟩
    have hv0 : v0 = 0 := evalExpr_eLit_mp (by decide) he0; subst v0
    have hvj : vj = j := den_num_eq (evalExpr_eReg_mp hej).2.1 hn2; subst vj
    have hjPos : 0 < j := of_decide_eq_true hrel
    rcases den_bvZeroExtend hR2 with ⟨k, wR, xR, hk, hxR, rfl⟩
    rcases den_var_bv_eq hx hxR with ⟨rfl, rfl⟩
    rcases den_numx hk with ⟨kN, heAdd, hkEq⟩
    have hkN : k = kN := Int.ofNat.inj (eq_of_heq (Sigma.mk.inj hkEq).2); subst k
    rcases evalExpr_add_mp (exprPreserves_pushr 1) (exprPreserves_pushr 2) heAdd with
      ⟨sa, sb, hsa, hsb, _, rfl⟩
    have hsaEq : sa = i := den_num_eq (evalExpr_eReg_mp hsa).2.1 hn1; subst sa
    have hsbEq : sb = j := den_num_eq (evalExpr_eReg_mp hsb).2.1 hn2; subst sb
    exact bvsignExtend_zeroExtend_dyn hjPos x

rare_rewrite bv_merge_zero_extend :
  pBvZeroExt (pnum 1) (pBvZeroExt (pnum 2) (pvar 0)) ↦
    withNumv 1 1 (withNumv 2 2 (pBvZeroExt (pnumx (eAdd (eReg 1) (eReg 2))) (pvar 0)))
  by
    intro tm si _ _ vL vR hL hR _
    rcases den_bvZeroExtend hL with ⟨i, wj, y, hi, hy, rfl⟩
    rcases den_bvZeroExtend hy with ⟨j, w, x, hj, hx, hyEq⟩
    have hwj : wj = w + j := SmtSort.bv.inj (Sigma.mk.inj hyEq).1; subst hwj
    have hyVal : y = Ops.Bv.bvzeroExtend j x := dynVal_bv_inj hyEq; subst hyVal
    rcases den_num hi with ⟨zi, hzi, ht1⟩
    have hzi' : Int.ofNat i = zi := eq_of_heq (Sigma.mk.inj hzi).2; subst zi
    rcases den_num hj with ⟨zj, hzj, ht2⟩
    have hzj' : Int.ofNat j = zj := eq_of_heq (Sigma.mk.inj hzj).2; subst zj
    rcases den_withNumv hR with ⟨hgn1, hR1⟩
    rcases den_withNumv hR1 with ⟨hgn2, hR2⟩
    have hn1 := num_numv_eq ht1 hgn1
    have hn2 := num_numv_eq ht2 hgn2
    rcases den_bvZeroExtend hR2 with ⟨k, wR, xR, hk, hxR, rfl⟩
    rcases den_var_bv_eq hx hxR with ⟨rfl, rfl⟩
    rcases den_numx hk with ⟨kN, heAdd, hkEq⟩
    have hkN : k = kN := Int.ofNat.inj (eq_of_heq (Sigma.mk.inj hkEq).2); subst k
    rcases evalExpr_add_mp (exprPreserves_pushr 1) (exprPreserves_pushr 2) heAdd with
      ⟨sa, sb, hsa, hsb, _, rfl⟩
    have hsaEq : sa = i := den_num_eq (evalExpr_eReg_mp hsa).2.1 hn1; subst sa
    have hsbEq : sb = j := den_num_eq (evalExpr_eReg_mp hsb).2.1 hn2; subst sb
    exact bvzeroExtend_zeroExtend_dyn x

rare_rewrite bv_extract_sign_extend_1 :
  pBvExtract (pnum 1) (pnum 2) (pBvSignExt (pnum 3) (pvar 0)) ↦
    pBvExtract (pvar 1) (pvar 2) (pvar 0)
    with [gNumv 1 1, gNumv 2 2, gWidth 0 0, gNumLe (eReg 2) (eReg 1), gNumLt (eReg 1) (eReg 0)]
  by
    intro tm si hg _ vL vR hL hR _
    have hgn1 : SemGuardHolds tm si (gNumv 1 1) := hg _ (List.mem_cons_self ..)
    have hgn2 : SemGuardHolds tm si (gNumv 2 2) :=
      hg _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have hgw0 : SemGuardHolds tm si (gWidth 0 0) :=
      hg _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have hleG : SemGuardHolds tm si (gNumLe (eReg 2) (eReg 1)) :=
      hg _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
    have hltG : SemGuardHolds tm si (gNumLt (eReg 1) (eReg 0)) :=
      hg _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))
    rcases den_bvextract hL with ⟨hi, lo, ws, s, hhi, hlo, hs, rfl⟩
    rcases den_bvSignExtend hs with ⟨k, w, x, _, hx, hsEq⟩
    have hws : ws = w + k := SmtSort.bv.inj (Sigma.mk.inj hsEq).1; subst hws
    have hsVal : s = Ops.Bv.bvsignExtend k x := dynVal_bv_inj hsEq; subst hsVal
    rcases den_num hhi with ⟨zh, hzh, ht1⟩
    have hzh' : Int.ofNat hi = zh := eq_of_heq (Sigma.mk.inj hzh).2; subst zh
    rcases den_num hlo with ⟨zl, hzl, ht2⟩
    have hzl' : Int.ofNat lo = zl := eq_of_heq (Sigma.mk.inj hzl).2; subst zl
    have hn1 := num_numv_eq ht1 hgn1
    have hn2 := num_numv_eq ht2 hgn2
    rcases hgw0 with ⟨w0, x0, hx0, hn0, _, _⟩
    rcases den_var_bv_eq hx hx0 with ⟨rfl, rfl⟩
    rcases hleG with ⟨vl, vh, hel, heh, hrel1⟩
    have hvl : vl = lo := den_num_eq (evalExpr_eReg_mp hel).2.1 hn2; subst vl
    have hvh : vh = hi := den_num_eq (evalExpr_eReg_mp heh).2.1 hn1; subst vh
    have hloLe : lo ≤ hi := of_decide_eq_true hrel1
    rcases hltG with ⟨vh2, vw2, heh2, hew2, hrel2⟩
    have hvh2 : vh2 = hi := den_num_eq (evalExpr_eReg_mp heh2).2.1 hn1; subst vh2
    have hvw2 : vw2 = w := den_num_eq (evalExpr_eReg_mp hew2).2.1 hn0; subst vw2
    have hhiLt : hi < w := of_decide_eq_true hrel2
    rcases den_bvextract hR with ⟨hiR, loR, wR, xR, hhiR, hloR, hxR, rfl⟩
    have hhiR' : hiR = hi := Int.ofNat.inj (eq_of_heq (Sigma.mk.inj (den_var_eq hhiR ht1)).2)
    subst hiR
    have hloR' : loR = lo := Int.ofNat.inj (eq_of_heq (Sigma.mk.inj (den_var_eq hloR ht2)).2)
    subst loR
    rcases den_var_bv_eq hx hxR with ⟨rfl, rfl⟩
    exact dynVal_eq_of_bv_eq (bvextract_signExtend_low hloLe hhiLt x)

rare_rewrite bv_extract_sign_extend_2 :
  pBvExtract (pnum 1) (pnum 2) (pBvSignExt (pnum 3) (pvar 0)) ↦
    withNumv 1 1 (withNumv 2 2 (withNumv 3 3 (withBvWidth 0 0
      (pBvSignExt (pnumx (eSub (eAdd (eReg 1) (eLit 1)) (eReg 0)))
        (pBvExtract (pnumx (eSub (eReg 0) (eLit 1))) (pvar 2) (pvar 0))))))
    with [gNumLt (eReg 2) (eReg 0), gNumLe (eReg 0) (eReg 1),
      gNumLt (eReg 1) (eAdd (eReg 0) (eReg 3))]
  by
    intro tm si hg _ vL vR hL hR _
    have hloG : SemGuardHolds tm si (gNumLt (eReg 2) (eReg 0)) := hg _ (List.mem_cons_self ..)
    have hgeG : SemGuardHolds tm si (gNumLe (eReg 0) (eReg 1)) :=
      hg _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have hltG : SemGuardHolds tm si (gNumLt (eReg 1) (eAdd (eReg 0) (eReg 3))) :=
      hg _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    rcases den_bvextract hL with ⟨hi, lo, ws, s, hhi, hlo, hs, rfl⟩
    rcases den_bvSignExtend hs with ⟨k, w, x, hk, hx, hsEq⟩
    have hws : ws = w + k := SmtSort.bv.inj (Sigma.mk.inj hsEq).1; subst hws
    have hsVal : s = Ops.Bv.bvsignExtend k x := dynVal_bv_inj hsEq; subst hsVal
    rcases den_num hhi with ⟨zh, hzh, ht1⟩
    have hzh' : Int.ofNat hi = zh := eq_of_heq (Sigma.mk.inj hzh).2; subst zh
    rcases den_num hlo with ⟨zl, hzl, ht2⟩
    have hzl' : Int.ofNat lo = zl := eq_of_heq (Sigma.mk.inj hzl).2; subst zl
    rcases den_num hk with ⟨zk, hzk, ht3⟩
    have hzk' : Int.ofNat k = zk := eq_of_heq (Sigma.mk.inj hzk).2; subst zk
    rcases den_withNumv hR with ⟨hgn1, hR1⟩
    rcases den_withNumv hR1 with ⟨hgn2, hR2⟩
    rcases den_withNumv hR2 with ⟨hgn3, hR3⟩
    rcases den_withBvWidth hR3 with ⟨⟨w0, x0, hx0, hn0, _, _⟩, hR4⟩
    have hn1 := num_numv_eq ht1 hgn1
    have hn2 := num_numv_eq ht2 hgn2
    have hn3 := num_numv_eq ht3 hgn3
    rcases den_var_bv_eq hx hx0 with ⟨rfl, rfl⟩
    rcases hloG with ⟨vl, vw, hel, hew, hrel1⟩
    have hvl : vl = lo := den_num_eq (evalExpr_eReg_mp hel).2.1 hn2; subst vl
    have hvw : vw = w := den_num_eq (evalExpr_eReg_mp hew).2.1 hn0; subst vw
    have hloLt : lo < w := of_decide_eq_true hrel1
    rcases hgeG with ⟨vw2, vh, hew2, heh, hrel2⟩
    have hvw2 : vw2 = w := den_num_eq (evalExpr_eReg_mp hew2).2.1 hn0; subst vw2
    have hvh : vh = hi := den_num_eq (evalExpr_eReg_mp heh).2.1 hn1; subst vh
    have hhiGe : w ≤ hi := of_decide_eq_true hrel2
    rcases hltG with ⟨vh2, vsum, heh2, heSum, hrel3⟩
    have hvh2 : vh2 = hi := den_num_eq (evalExpr_eReg_mp heh2).2.1 hn1; subst vh2
    rcases evalExpr_add_mp (exprPreserves_pushr 0) (exprPreserves_pushr 3) heSum with
      ⟨sa, sb, hsa, hsb, _, rfl⟩
    have hsaEq : sa = w := den_num_eq (evalExpr_eReg_mp hsa).2.1 hn0; subst sa
    have hsbEq : sb = k := den_num_eq (evalExpr_eReg_mp hsb).2.1 hn3; subst sb
    have hhiLt : hi < w + k := of_decide_eq_true hrel3
    rcases den_bvSignExtend hR4 with ⟨kR, wEx, ex, hkR, hex, rfl⟩
    rcases den_numx hkR with ⟨kRN, heSub1, hkREq⟩
    have hkRN : kR = kRN := Int.ofNat.inj (eq_of_heq (Sigma.mk.inj hkREq).2); subst kR
    have hPresAdd : ExprPreserves (eAdd (eReg 1) (eLit 1)) :=
      exprPreserves_bin (exprPreserves_pushr 1) (exprPreserves_pushi _) (.inl rfl)
    rcases evalExpr_sub_mp hPresAdd (exprPreserves_pushr 0) heSub1 with ⟨sc, sd, hsc, hsd, _, rfl⟩
    rcases evalExpr_add_mp (exprPreserves_pushr 1) (exprPreserves_pushi _) hsc with
      ⟨sc1, sc2, hsc1, hsc2, _, rfl⟩
    have hsc1Eq : sc1 = hi := den_num_eq (evalExpr_eReg_mp hsc1).2.1 hn1; subst sc1
    have hsc2Eq : sc2 = 1 := evalExpr_eLit_mp (by decide) hsc2; subst sc2
    have hsdEq : sd = w := den_num_eq (evalExpr_eReg_mp hsd).2.1 hn0; subst sd
    rcases den_bvextract hex with ⟨hi2, lo2, wx2, x2, hhi2, hlo2, hx2, hexEq⟩
    rcases den_var_bv_eq hx hx2 with ⟨rfl, rfl⟩
    have hlo2Eq : lo2 = lo := Int.ofNat.inj (eq_of_heq (Sigma.mk.inj (den_var_eq hlo2 ht2)).2)
    subst lo2
    rcases den_numx hhi2 with ⟨hi2N, heSub2, hhi2Eq⟩
    have hhi2N : hi2 = hi2N := Int.ofNat.inj (eq_of_heq (Sigma.mk.inj hhi2Eq).2); subst hi2
    rcases evalExpr_sub_mp (exprPreserves_pushr 0) (exprPreserves_pushi _) heSub2 with
      ⟨se, sf, hse, hsf, _, rfl⟩
    have hseEq : se = w := den_num_eq (evalExpr_eReg_mp hse).2.1 hn0; subst se
    have hsfEq : sf = 1 := evalExpr_eLit_mp (by decide) hsf; subst sf
    have hwEx : wEx = (w - 1) - lo + 1 := SmtSort.bv.inj (Sigma.mk.inj hexEq).1; subst hwEx
    have hexVal : ex = Ops.Bv.bvextract (w - 1) lo x := dynVal_bv_inj hexEq; subst hexVal
    exact bvextract_signExtend_split hloLt hhiGe hhiLt x

rare_rewrite bv_extract_sign_extend_3 :
  pBvExtract (pnum 1) (pnum 2) (pBvSignExt (pnum 3) (pvar 0)) ↦
    withNumv 1 1 (withNumv 2 2 (withNumv 3 3 (withBvWidth 0 0
      (pBvRepeat (pnumx (eAdd (eSub (eReg 1) (eReg 2)) (eLit 1)))
        (pBvExtract (pnumx (eSub (eReg 0) (eLit 1))) (pnumx (eSub (eReg 0) (eLit 1))) (pvar 0))))))
    with [gNumLe (eReg 0) (eReg 2), gNumLe (eReg 2) (eReg 1),
      gNumLt (eReg 1) (eAdd (eReg 0) (eReg 3))]
  by
    intro tm si hg _ vL vR hL hR _
    have hloG : SemGuardHolds tm si (gNumLe (eReg 0) (eReg 2)) := hg _ (List.mem_cons_self ..)
    have hleG : SemGuardHolds tm si (gNumLe (eReg 2) (eReg 1)) :=
      hg _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have hltG : SemGuardHolds tm si (gNumLt (eReg 1) (eAdd (eReg 0) (eReg 3))) :=
      hg _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    rcases den_bvextract hL with ⟨hi, lo, ws, s, hhi, hlo, hs, rfl⟩
    rcases den_bvSignExtend hs with ⟨k, w, x, hk, hx, hsEq⟩
    have hws : ws = w + k := SmtSort.bv.inj (Sigma.mk.inj hsEq).1; subst hws
    have hsVal : s = Ops.Bv.bvsignExtend k x := dynVal_bv_inj hsEq; subst hsVal
    rcases den_num hhi with ⟨zh, hzh, ht1⟩
    have hzh' : Int.ofNat hi = zh := eq_of_heq (Sigma.mk.inj hzh).2; subst zh
    rcases den_num hlo with ⟨zl, hzl, ht2⟩
    have hzl' : Int.ofNat lo = zl := eq_of_heq (Sigma.mk.inj hzl).2; subst zl
    rcases den_num hk with ⟨zk, hzk, ht3⟩
    have hzk' : Int.ofNat k = zk := eq_of_heq (Sigma.mk.inj hzk).2; subst zk
    rcases den_withNumv hR with ⟨hgn1, hR1⟩
    rcases den_withNumv hR1 with ⟨hgn2, hR2⟩
    rcases den_withNumv hR2 with ⟨hgn3, hR3⟩
    rcases den_withBvWidth hR3 with ⟨⟨w0, x0, hx0, hn0, hwPos, _⟩, hR4⟩
    have hn1 := num_numv_eq ht1 hgn1
    have hn2 := num_numv_eq ht2 hgn2
    have hn3 := num_numv_eq ht3 hgn3
    rcases den_var_bv_eq hx hx0 with ⟨rfl, rfl⟩
    rcases hloG with ⟨vw, vl, hew, hel, hrel1⟩
    have hvw : vw = w := den_num_eq (evalExpr_eReg_mp hew).2.1 hn0; subst vw
    have hvl : vl = lo := den_num_eq (evalExpr_eReg_mp hel).2.1 hn2; subst vl
    have hloGe : w ≤ lo := of_decide_eq_true hrel1
    rcases hleG with ⟨vl2, vh, hel2, heh, hrel2⟩
    have hvl2 : vl2 = lo := den_num_eq (evalExpr_eReg_mp hel2).2.1 hn2; subst vl2
    have hvh : vh = hi := den_num_eq (evalExpr_eReg_mp heh).2.1 hn1; subst vh
    have hloLe : lo ≤ hi := of_decide_eq_true hrel2
    rcases hltG with ⟨vh2, vsum, heh2, heSum, hrel3⟩
    have hvh2 : vh2 = hi := den_num_eq (evalExpr_eReg_mp heh2).2.1 hn1; subst vh2
    rcases evalExpr_add_mp (exprPreserves_pushr 0) (exprPreserves_pushr 3) heSum with
      ⟨sa, sb, hsa, hsb, _, rfl⟩
    have hsaEq : sa = w := den_num_eq (evalExpr_eReg_mp hsa).2.1 hn0; subst sa
    have hsbEq : sb = k := den_num_eq (evalExpr_eReg_mp hsb).2.1 hn3; subst sb
    have hhiLt : hi < w + k := of_decide_eq_true hrel3
    have hSub1 : ∀ {e : Nat}, evalExpr si.nums (eSub (eReg 0) (eLit 1)) = some e → e = w - 1 := by
      intro e he
      rcases evalExpr_sub_mp (exprPreserves_pushr 0) (exprPreserves_pushi _) he with
        ⟨s1, s2, hs1, hs2, _, rfl⟩
      have hs1Eq : s1 = w := den_num_eq (evalExpr_eReg_mp hs1).2.1 hn0; subst s1
      have hs2Eq : s2 = 1 := evalExpr_eLit_mp (by decide) hs2; subst s2; rfl
    rcases den_bvRepeat hR4 with ⟨rn, wb, b, hrn, hb, rfl⟩
    rcases den_numx hrn with ⟨rnN, heAdd1, hrnEq⟩
    have hrnN : rn = rnN := Int.ofNat.inj (eq_of_heq (Sigma.mk.inj hrnEq).2); subst rn
    have hPresSub : ExprPreserves (eSub (eReg 1) (eReg 2)) :=
      exprPreserves_bin (exprPreserves_pushr 1) (exprPreserves_pushr 2) (.inr (.inl rfl))
    rcases evalExpr_add_mp hPresSub (exprPreserves_pushi _) heAdd1 with ⟨sc, sd, hsc, hsd, _, rfl⟩
    rcases evalExpr_sub_mp (exprPreserves_pushr 1) (exprPreserves_pushr 2) hsc with
      ⟨sc1, sc2, hsc1, hsc2, _, rfl⟩
    have hsc1Eq : sc1 = hi := den_num_eq (evalExpr_eReg_mp hsc1).2.1 hn1; subst sc1
    have hsc2Eq : sc2 = lo := den_num_eq (evalExpr_eReg_mp hsc2).2.1 hn2; subst sc2
    have hsdEq : sd = 1 := evalExpr_eLit_mp (by decide) hsd; subst sd
    rcases den_bvextract hb with ⟨hi2, lo2, wx2, x2, hhi2, hlo2, hx2, hbEq⟩
    rcases den_var_bv_eq hx hx2 with ⟨rfl, rfl⟩
    rcases den_numx hhi2 with ⟨hi2N, heHi2, hhi2Eq⟩
    have hhi2N : hi2 = hi2N := Int.ofNat.inj (eq_of_heq (Sigma.mk.inj hhi2Eq).2); subst hi2
    have hhi2W := hSub1 heHi2; subst hi2N
    rcases den_numx hlo2 with ⟨lo2N, heLo2, hlo2Eq⟩
    have hlo2N : lo2 = lo2N := Int.ofNat.inj (eq_of_heq (Sigma.mk.inj hlo2Eq).2); subst lo2
    have hlo2W := hSub1 heLo2; subst lo2N
    have hwb : wb = (w - 1) - (w - 1) + 1 := SmtSort.bv.inj (Sigma.mk.inj hbEq).1; subst hwb
    have hbVal : b = Ops.Bv.bvextract (w - 1) (w - 1) x := dynVal_bv_inj hbEq; subst hbVal
    exact bvextract_signExtend_high hwPos hloGe hloLe hhiLt x

/-! ## 3. Extend-vs-Constant Equality & `bvult` Rules (10 Rules) -/

private theorem eval_sub1_eq {tm : TheoryModel} {si : SemInst tm} {rn w e : Nat}
    (hn : si.nums rn = some w) (he : evalExpr si.nums (eSub (eReg rn) (eLit 1)) = some e) :
    e = w - 1 := by
  rcases evalExpr_sub_mp (exprPreserves_pushr rn) (exprPreserves_pushi _) he with
    ⟨sa, sb, hsa, hsb, _, rfl⟩
  have hsaEq : sa = w := den_num_eq (evalExpr_eReg_mp hsa).2.1 hn; subst sa
  have hsbEq : sb = 1 := evalExpr_eLit_mp (by decide) hsb; subst sb; rfl

private theorem den_extract_low_var {tm : TheoryModel} {si : SemInst tm} {r w wm : Nat}
    {c : BitVec wm} (hc : si.terms r = some ⟨.bv wm, c⟩) (hn0 : si.nums 0 = some w)
    {v : DynVal tm.R tm.U tm.D}
    (h : PatDenotes tm si (pBvExtract (pnumx (eSub (eReg 0) (eLit 1))) (pnumx (eLit 0)) (pvar r))
      v) :
    v = ⟨.bv ((w - 1) - 0 + 1), Ops.Bv.bvextract (w - 1) 0 c⟩ := by
  rcases den_bvextract h with ⟨hi, lo, wc, c2, hhi, hlo, hc2, rfl⟩
  rcases den_var_bv_eq hc hc2 with ⟨rfl, rfl⟩
  have hlo0 : lo = 0 :=
    Int.ofNat.inj (eq_of_heq (Sigma.mk.inj (den_numx_lit (by decide) hlo)).2); subst lo
  rcases den_numx hhi with ⟨hiN, heHi, hhiEq⟩
  have hhiN : hi = hiN := Int.ofNat.inj (eq_of_heq (Sigma.mk.inj hhiEq).2); subst hi
  have hhiW := eval_sub1_eq hn0 heHi; subst hiN
  simp only [BitVec.cast_eq]

private theorem den_bvx_pow2_w {tm : TheoryModel} {si : SemInst tm} {w wm : Nat}
    (hn0 : si.nums 0 = some w) (hn2 : si.nums 2 = some wm)
    {v : DynVal tm.R tm.U tm.D} (h : PatDenotes tm si (bvxPow2 (eReg 0) (eReg 2)) v) :
    w < wm ∧ v = ⟨.bv wm, BitVec.ofNat wm (2 ^ w)⟩ := by
  rcases den_bvx_pow2 h with ⟨wR, p, hew, _, hep, hpLt, rfl⟩
  have hwR : wR = wm := den_num_eq (evalExpr_eReg_mp hew).2.1 hn2; subst wR
  have hp : p = w := den_num_eq (evalExpr_eReg_mp hep).2.1 hn0; subst p
  exact ⟨hpLt, rfl⟩

private theorem den_bvx_pow2_wm1 {tm : TheoryModel} {si : SemInst tm} {w wm : Nat}
    (hn0 : si.nums 0 = some w) (hn2 : si.nums 2 = some wm)
    {v : DynVal tm.R tm.U tm.D}
    (h : PatDenotes tm si (bvxPow2 (eSub (eReg 0) (eLit 1)) (eReg 2)) v) :
    w - 1 < wm ∧ v = ⟨.bv wm, BitVec.ofNat wm (2 ^ (w - 1))⟩ := by
  rcases den_bvx_pow2 h with ⟨wR, p, hew, _, hep, hpLt, rfl⟩
  have hwR : wR = wm := den_num_eq (evalExpr_eReg_mp hew).2.1 hn2; subst wR
  have hp := eval_sub1_eq hn0 hep; subst p
  exact ⟨hpLt, rfl⟩

private theorem den_bvx_negpow2_wm1 {tm : TheoryModel} {si : SemInst tm} {w wm : Nat}
    (hn0 : si.nums 0 = some w) (hn2 : si.nums 2 = some wm)
    {v : DynVal tm.R tm.U tm.D}
    (h : PatDenotes tm si (bvxNegPow2 (eSub (eReg 0) (eLit 1)) (eReg 2)) v) :
    w - 1 < wm ∧ v = ⟨.bv wm, Ops.Bv.bvneg (BitVec.ofNat wm (2 ^ (w - 1)))⟩ := by
  rcases den_bvx_negpow2 h with ⟨wR, p, hew, _, hep, hpLt, rfl⟩
  have hwR : wR = wm := den_num_eq (evalExpr_eReg_mp hew).2.1 hn2; subst wR
  have hp := eval_sub1_eq hn0 hep; subst p
  exact ⟨hpLt, rfl⟩

private theorem bvneg_pow2_toNat {p wm : Nat} (hp : p < wm) :
    (Ops.Bv.bvneg (BitVec.ofNat wm (2 ^ p))).toNat = 2 ^ wm - 2 ^ p := by
  have hlt : 2 ^ p < 2 ^ wm := Nat.pow_lt_pow_right (by decide) hp
  have hpos : 0 < 2 ^ p := Nat.two_pow_pos p
  rw [Ops.Bv.bvneg, BitVec.toNat_neg, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt,
    Nat.mod_eq_of_lt (by omega)]

private theorem bvnot_pow2_toNat {p wm : Nat} (hp : p < wm) :
    (Ops.Bv.bvnot (BitVec.ofNat wm (2 ^ p))).toNat = 2 ^ wm - 1 - 2 ^ p := by
  have hlt : 2 ^ p < 2 ^ wm := Nat.pow_lt_pow_right (by decide) hp
  rw [Ops.Bv.bvnot, BitVec.toNat_not, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]

section ExtendConstHelpers

private theorem bvsub_pow2_one_toNat {p wm : Nat} (hp : p < wm) :
    (Ops.Bv.bvsub (BitVec.ofNat wm (2 ^ p)) (BitVec.ofNat wm 1)).toNat = 2 ^ p - 1 := by
  have hlt : 2 ^ p < 2 ^ wm := Nat.pow_lt_pow_right (by decide) hp
  have hpos : 0 < 2 ^ p := Nat.two_pow_pos p
  have hwPos : 0 < wm := by omega
  have h1 : 1 < 2 ^ wm := Nat.one_lt_two_pow (by omega)
  rw [Ops.Bv.bvsub, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt h1]
  have hdecomp : 2 ^ wm - 1 + 2 ^ p = (2 ^ p - 1) + 2 ^ wm := by omega
  rw [hdecomp, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

end ExtendConstHelpers

rare_rewrite bv_zero_extend_eq_const_1 :
  [pBvUlt (pvar 1) (bvxPow2 (eReg 0) (eReg 2))] ⊢
  pEq (pBvZeroExt (pnum 2) (pvar 0)) (pvar 1) ↦
    withBvWidth 0 0 (withBvWidth 2 1
      (pEq (pvar 0) (pBvExtract (pnumx (eSub (eReg 0) (eLit 1))) (pnumx (eLit 0)) (pvar 1))))
  by
    intro tm si _ hp vL vR hL hR _
    rcases hp _ (List.mem_cons_self ..) with ⟨vp, hvp, hvpH⟩
    rcases den_eq hL with ⟨σ, a, c, ha, hc, rfl⟩
    rcases den_bvZeroExtend ha with ⟨m, w, x, _, hx, haEq⟩
    have hσ : σ = .bv (w + m) := (Sigma.mk.inj haEq).1; subst hσ
    have haVal : a = Ops.Bv.bvzeroExtend m x := dynVal_bv_inj haEq; subst haVal
    rcases den_withBvWidth hR with ⟨⟨w0, x0, hx0, hn0, hwPos, _⟩, hR1⟩
    rcases den_withBvWidth hR1 with ⟨⟨wm0, c0, hc0, hn2, _, _⟩, hR2⟩
    rcases den_var_bv_eq hx hx0 with ⟨rfl, rfl⟩
    rcases den_var_bv_eq hc hc0 with ⟨rfl, rfl⟩
    rcases den_bv_cmp (op := .bvult) rfl hvp with ⟨wp, cp, bp, hcp, hbp, rfl⟩
    rcases den_var_bv_eq hc hcp with ⟨rfl, rfl⟩
    rcases den_bvx_pow2_w hn0 hn2 hbp with ⟨hwLt, hbpEq⟩
    have hbpV : bp = BitVec.ofNat (w + m) (2 ^ w) := dynVal_bv_inj hbpEq; subst hbpV
    have hcLt : c.toNat < 2 ^ w := by
      have h1 : c.toNat < (BitVec.ofNat (w + m) (2 ^ w)).toNat := (Ops.Bv.bvult_iff ..).mp hvpH
      have hpowLt : 2 ^ w < 2 ^ (w + m) := Nat.pow_lt_pow_right (by decide) hwLt
      rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpowLt] at h1
    rcases den_eq hR2 with ⟨σR, xR, eR, hxR, heR, rfl⟩
    have hσR : σR = .bv w := (Sigma.mk.inj (den_var_eq hxR hx)).1; subst hσR
    have hxRV : xR = x := dynVal_bv_inj (den_var_eq hxR hx); subst xR
    have heR' := den_extract_low_var hc hn0 heR
    apply dynVal_eq_of_bool_iff
    rw [bvzeroExtend_eq_of_lt (R := tm.R) (U := tm.U) (D := tm.D) hwPos x c hcLt, ← heR']
    exact ⟨dynVal_bv_inj, fun h => by rw [h]⟩

rare_rewrite bv_zero_extend_eq_const_2 :
  [pBvUge (pvar 1) (bvxPow2 (eReg 0) (eReg 2))] ⊢
  pEq (pBvZeroExt (pnum 2) (pvar 0)) (pvar 1) ↦ withBvWidth 0 0 (withBvWidth 2 1 pFalse)
  by
    intro tm si _ hp vL vR hL hR _
    rcases hp _ (List.mem_cons_self ..) with ⟨vp, hvp, hvpH⟩
    rcases den_eq hL with ⟨σ, a, c, ha, hc, rfl⟩
    rcases den_bvZeroExtend ha with ⟨m, w, x, _, hx, haEq⟩
    have hσ : σ = .bv (w + m) := (Sigma.mk.inj haEq).1; subst hσ
    have haVal : a = Ops.Bv.bvzeroExtend m x := dynVal_bv_inj haEq; subst haVal
    rcases den_withBvWidth hR with ⟨⟨w0, x0, hx0, hn0, _, _⟩, hR1⟩
    rcases den_withBvWidth hR1 with ⟨⟨wm0, c0, hc0, hn2, _, _⟩, hR2⟩
    rcases den_var_bv_eq hx hx0 with ⟨rfl, rfl⟩
    rcases den_var_bv_eq hc hc0 with ⟨rfl, rfl⟩
    rcases den_bv_cmp (op := .bvuge) rfl hvp with ⟨wp, cp, bp, hcp, hbp, rfl⟩
    rcases den_var_bv_eq hc hcp with ⟨rfl, rfl⟩
    rcases den_bvx_pow2_w hn0 hn2 hbp with ⟨hwLt, hbpEq⟩
    have hbpV : bp = BitVec.ofNat (w + m) (2 ^ w) := dynVal_bv_inj hbpEq; subst hbpV
    have hcGe : 2 ^ w ≤ c.toNat := by
      have h1 : (BitVec.ofNat (w + m) (2 ^ w)).toNat ≤ c.toNat := (Ops.Bv.bvuge_iff ..).mp hvpH
      have hpowLt : 2 ^ w < 2 ^ (w + m) := Nat.pow_lt_pow_right (by decide) hwLt
      rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpowLt] at h1
    rw [den_false hR2]
    exact dynVal_eq_of_bool_iff ⟨bvzeroExtend_ne_of_ge x c hcGe, False.elim⟩

rare_rewrite bv_sign_extend_eq_const_1 :
  [pOr2
    (pBvUlt (pvar 1) (bvxPow2 (eSub (eReg 0) (eLit 1)) (eReg 2)))
    (pBvUge (pvar 1) (bvxNegPow2 (eSub (eReg 0) (eLit 1)) (eReg 2)))] ⊢
  pEq (pBvSignExt (pnum 2) (pvar 0)) (pvar 1) ↦
    withBvWidth 0 0 (withBvWidth 2 1
      (pEq (pvar 0) (pBvExtract (pnumx (eSub (eReg 0) (eLit 1))) (pnumx (eLit 0)) (pvar 1))))
  by
    intro tm si _ hp vL vR hL hR _
    rcases hp _ (List.mem_cons_self ..) with ⟨vp, hvp, hvpH⟩
    rcases den_eq hL with ⟨σ, a, c, ha, hc, rfl⟩
    rcases den_bvSignExtend ha with ⟨m, w, x, _, hx, haEq⟩
    have hσ : σ = .bv (w + m) := (Sigma.mk.inj haEq).1; subst hσ
    have haVal : a = Ops.Bv.bvsignExtend m x := dynVal_bv_inj haEq; subst haVal
    rcases den_withBvWidth hR with ⟨⟨w0, x0, hx0, hn0, hwPos, _⟩, hR1⟩
    rcases den_withBvWidth hR1 with ⟨⟨wm0, c0, hc0, hn2, _, _⟩, hR2⟩
    rcases den_var_bv_eq hx hx0 with ⟨rfl, rfl⟩
    rcases den_var_bv_eq hc hc0 with ⟨rfl, rfl⟩
    rcases den_or2 hvp with ⟨P, Q, hP, hQ, rfl⟩
    rcases den_bv_cmp (op := .bvult) rfl hP with ⟨wp1, cp1, bp1, hcp1, hbp1, hPEq⟩
    rcases den_var_bv_eq hc hcp1 with ⟨rfl, rfl⟩
    rcases den_bvx_pow2_wm1 hn0 hn2 hbp1 with ⟨hp1Lt, hbp1Eq⟩
    have hbp1V : bp1 = BitVec.ofNat (w + m) (2 ^ (w - 1)) := dynVal_bv_inj hbp1Eq; subst hbp1V
    have hP' : P = Ops.Bv.bvult c (BitVec.ofNat (w + m) (2 ^ (w - 1))) :=
      eq_of_heq (Sigma.mk.inj hPEq).2; subst hP'
    rcases den_bv_cmp (op := .bvuge) rfl hQ with ⟨wp2, cp2, bp2, hcp2, hbp2, hQEq⟩
    rcases den_var_bv_eq hc hcp2 with ⟨rfl, rfl⟩
    rcases den_bvx_negpow2_wm1 hn0 hn2 hbp2 with ⟨hp2Lt, hbp2Eq⟩
    have hbp2V : bp2 = Ops.Bv.bvneg (BitVec.ofNat (w + m) (2 ^ (w - 1))) := dynVal_bv_inj hbp2Eq
    subst hbp2V
    have hQ' : Q = Ops.Bv.bvuge c (Ops.Bv.bvneg (BitVec.ofNat (w + m) (2 ^ (w - 1)))) :=
      eq_of_heq (Sigma.mk.inj hQEq).2; subst hQ'
    have hcond : c.toNat < 2 ^ (w - 1) ∨ 2 ^ (w + m) - 2 ^ (w - 1) ≤ c.toNat := by
      rcases hvpH with h1 | h2
      · left
        have h1' := (Ops.Bv.bvult_iff ..).mp h1
        have hpowLt : 2 ^ (w - 1) < 2 ^ (w + m) := Nat.pow_lt_pow_right (by decide) hp1Lt
        rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpowLt] at h1'
      · right
        have h2' := (Ops.Bv.bvuge_iff ..).mp h2
        rwa [bvneg_pow2_toNat hp2Lt] at h2'
    rcases den_eq hR2 with ⟨σR, xR, eR, hxR, heR, rfl⟩
    have hσR : σR = .bv w := (Sigma.mk.inj (den_var_eq hxR hx)).1; subst hσR
    have hxRV : xR = x := dynVal_bv_inj (den_var_eq hxR hx); subst xR
    have heR' := den_extract_low_var hc hn0 heR
    apply dynVal_eq_of_bool_iff
    rw [bvsignExtend_eq_of_valid (R := tm.R) (U := tm.U) (D := tm.D) hwPos x c hcond, ← heR']
    exact ⟨dynVal_bv_inj, fun h => by rw [h]⟩

rare_rewrite bv_sign_extend_eq_const_2 :
  [pAnd2
    (pBvUge (pvar 1) (bvxPow2 (eSub (eReg 0) (eLit 1)) (eReg 2)))
    (pBvUlt (pvar 1) (bvxNegPow2 (eSub (eReg 0) (eLit 1)) (eReg 2)))] ⊢
  pEq (pBvSignExt (pnum 2) (pvar 0)) (pvar 1) ↦ withBvWidth 0 0 (withBvWidth 2 1 pFalse)
  by
    intro tm si _ hp vL vR hL hR _
    rcases hp _ (List.mem_cons_self ..) with ⟨vp, hvp, hvpH⟩
    rcases den_eq hL with ⟨σ, a, c, ha, hc, rfl⟩
    rcases den_bvSignExtend ha with ⟨m, w, x, _, hx, haEq⟩
    have hσ : σ = .bv (w + m) := (Sigma.mk.inj haEq).1; subst hσ
    have haVal : a = Ops.Bv.bvsignExtend m x := dynVal_bv_inj haEq; subst haVal
    rcases den_withBvWidth hR with ⟨⟨w0, x0, hx0, hn0, hwPos, _⟩, hR1⟩
    rcases den_withBvWidth hR1 with ⟨⟨wm0, c0, hc0, hn2, _, _⟩, hR2⟩
    rcases den_var_bv_eq hx hx0 with ⟨rfl, rfl⟩
    rcases den_var_bv_eq hc hc0 with ⟨rfl, rfl⟩
    rcases den_and2 hvp with ⟨P, Q, hP, hQ, rfl⟩
    rcases den_bv_cmp (op := .bvuge) rfl hP with ⟨wp1, cp1, bp1, hcp1, hbp1, hPEq⟩
    rcases den_var_bv_eq hc hcp1 with ⟨rfl, rfl⟩
    rcases den_bvx_pow2_wm1 hn0 hn2 hbp1 with ⟨hp1Lt, hbp1Eq⟩
    have hbp1V : bp1 = BitVec.ofNat (w + m) (2 ^ (w - 1)) := dynVal_bv_inj hbp1Eq; subst hbp1V
    have hP' : P = Ops.Bv.bvuge c (BitVec.ofNat (w + m) (2 ^ (w - 1))) :=
      eq_of_heq (Sigma.mk.inj hPEq).2; subst hP'
    rcases den_bv_cmp (op := .bvult) rfl hQ with ⟨wp2, cp2, bp2, hcp2, hbp2, hQEq⟩
    rcases den_var_bv_eq hc hcp2 with ⟨rfl, rfl⟩
    rcases den_bvx_negpow2_wm1 hn0 hn2 hbp2 with ⟨hp2Lt, hbp2Eq⟩
    have hbp2V : bp2 = Ops.Bv.bvneg (BitVec.ofNat (w + m) (2 ^ (w - 1))) := dynVal_bv_inj hbp2Eq
    subst hbp2V
    have hQ' : Q = Ops.Bv.bvult c (Ops.Bv.bvneg (BitVec.ofNat (w + m) (2 ^ (w - 1)))) :=
      eq_of_heq (Sigma.mk.inj hQEq).2; subst hQ'
    have hlo : 2 ^ (w - 1) ≤ c.toNat := by
      have h1 := (Ops.Bv.bvuge_iff ..).mp hvpH.1
      have hpowLt : 2 ^ (w - 1) < 2 ^ (w + m) := Nat.pow_lt_pow_right (by decide) hp1Lt
      rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpowLt] at h1
    have hhi : c.toNat < 2 ^ (w + m) - 2 ^ (w - 1) := by
      have h2 := (Ops.Bv.bvult_iff ..).mp hvpH.2
      rwa [bvneg_pow2_toNat hp2Lt] at h2
    rw [den_false hR2]
    exact dynVal_eq_of_bool_iff ⟨bvsignExtend_ne_of_mid hwPos x c hlo hhi, False.elim⟩

rare_rewrite bv_zero_extend_ult_const_1 :
  [pBvUlt (pvar 1) (bvxPow2 (eReg 0) (eReg 2))] ⊢
  pBvUlt (pBvZeroExt (pnum 2) (pvar 0)) (pvar 1) ↦
    withBvWidth 0 0 (withBvWidth 2 1
      (pBvUlt (pvar 0) (pBvExtract (pnumx (eSub (eReg 0) (eLit 1))) (pnumx (eLit 0)) (pvar 1))))
  by
    intro tm si _ hp vL vR hL hR _
    rcases hp _ (List.mem_cons_self ..) with ⟨vp, hvp, hvpH⟩
    rcases den_bv_cmp (op := .bvult) rfl hL with ⟨wm, a, c, ha, hc, rfl⟩
    rcases den_bvZeroExtend ha with ⟨m, w, x, _, hx, haEq⟩
    have hwm : wm = w + m := SmtSort.bv.inj (Sigma.mk.inj haEq).1; subst hwm
    have haVal : a = Ops.Bv.bvzeroExtend m x := dynVal_bv_inj haEq; subst haVal
    rcases den_withBvWidth hR with ⟨⟨w0, x0, hx0, hn0, hwPos, _⟩, hR1⟩
    rcases den_withBvWidth hR1 with ⟨⟨wm0, c0, hc0, hn2, _, _⟩, hR2⟩
    rcases den_var_bv_eq hx hx0 with ⟨rfl, rfl⟩
    rcases den_var_bv_eq hc hc0 with ⟨rfl, rfl⟩
    rcases den_bv_cmp (op := .bvult) rfl hvp with ⟨wp, cp, bp, hcp, hbp, rfl⟩
    rcases den_var_bv_eq hc hcp with ⟨rfl, rfl⟩
    rcases den_bvx_pow2_w hn0 hn2 hbp with ⟨hwLt, hbpEq⟩
    have hbpV : bp = BitVec.ofNat (w + m) (2 ^ w) := dynVal_bv_inj hbpEq; subst hbpV
    have hcLt : c.toNat < 2 ^ w := by
      have h1 := (Ops.Bv.bvult_iff ..).mp hvpH
      have hpowLt : 2 ^ w < 2 ^ (w + m) := Nat.pow_lt_pow_right (by decide) hwLt
      rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpowLt] at h1
    rcases den_bv_cmp (op := .bvult) rfl hR2 with ⟨wR, xR, eR, hxR, heR, rfl⟩
    rcases den_var_bv_eq hx hxR with ⟨rfl, rfl⟩
    have heR' := den_extract_low_var hc hn0 heR
    have heRCast : eR = (Ops.Bv.bvextract (w - 1) 0 c).cast (by omega) := by
      have : (⟨.bv w, eR⟩ : DynVal tm.R tm.U tm.D) =
          ⟨.bv w, (Ops.Bv.bvextract (w - 1) 0 c).cast (by omega)⟩ := by
        rw [heR', dynVal_bv_cast_eq]
      exact dynVal_bv_inj this
    rw [heRCast]
    exact dynVal_eq_of_bool_iff (bvzeroExtend_ult_of_lt hwPos x c hcLt)

rare_rewrite bv_zero_extend_ult_const_2 :
  [pBvUlt (pvar 1) (bvxPow2 (eReg 0) (eReg 2))] ⊢
  pBvUlt (pvar 1) (pBvZeroExt (pnum 2) (pvar 0)) ↦
    withBvWidth 0 0 (withBvWidth 2 1
      (pBvUlt (pBvExtract (pnumx (eSub (eReg 0) (eLit 1))) (pnumx (eLit 0)) (pvar 1)) (pvar 0)))
  by
    intro tm si _ hp vL vR hL hR _
    rcases hp _ (List.mem_cons_self ..) with ⟨vp, hvp, hvpH⟩
    rcases den_bv_cmp (op := .bvult) rfl hL with ⟨wm, c, a, hc, ha, rfl⟩
    rcases den_bvZeroExtend ha with ⟨m, w, x, _, hx, haEq⟩
    have hwm : wm = w + m := SmtSort.bv.inj (Sigma.mk.inj haEq).1; subst hwm
    have haVal : a = Ops.Bv.bvzeroExtend m x := dynVal_bv_inj haEq; subst haVal
    rcases den_withBvWidth hR with ⟨⟨w0, x0, hx0, hn0, hwPos, _⟩, hR1⟩
    rcases den_withBvWidth hR1 with ⟨⟨wm0, c0, hc0, hn2, _, _⟩, hR2⟩
    rcases den_var_bv_eq hx hx0 with ⟨rfl, rfl⟩
    rcases den_var_bv_eq hc hc0 with ⟨rfl, rfl⟩
    rcases den_bv_cmp (op := .bvult) rfl hvp with ⟨wp, cp, bp, hcp, hbp, rfl⟩
    rcases den_var_bv_eq hc hcp with ⟨rfl, rfl⟩
    rcases den_bvx_pow2_w hn0 hn2 hbp with ⟨hwLt, hbpEq⟩
    have hbpV : bp = BitVec.ofNat (w + m) (2 ^ w) := dynVal_bv_inj hbpEq; subst hbpV
    have hcLt : c.toNat < 2 ^ w := by
      have h1 := (Ops.Bv.bvult_iff ..).mp hvpH
      have hpowLt : 2 ^ w < 2 ^ (w + m) := Nat.pow_lt_pow_right (by decide) hwLt
      rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpowLt] at h1
    rcases den_bv_cmp (op := .bvult) rfl hR2 with ⟨wR, eR, xR, heR, hxR, rfl⟩
    rcases den_var_bv_eq hx hxR with ⟨rfl, rfl⟩
    have heR' := den_extract_low_var hc hn0 heR
    have heRCast : eR = (Ops.Bv.bvextract (w - 1) 0 c).cast (by omega) := by
      have : (⟨.bv w, eR⟩ : DynVal tm.R tm.U tm.D) =
          ⟨.bv w, (Ops.Bv.bvextract (w - 1) 0 c).cast (by omega)⟩ := by
        rw [heR', dynVal_bv_cast_eq]
      exact dynVal_bv_inj this
    rw [heRCast]
    exact dynVal_eq_of_bool_iff (bvult_zeroExtend_of_lt hwPos x c hcLt)

rare_rewrite bv_sign_extend_ult_const_1 :
  [pOr2
    (pBvUle (pvar 1) (bvxPow2 (eSub (eReg 0) (eLit 1)) (eReg 2)))
    (pBvUge (pvar 1) (bvxNegPow2 (eSub (eReg 0) (eLit 1)) (eReg 2)))] ⊢
  pBvUlt (pBvSignExt (pnum 2) (pvar 0)) (pvar 1) ↦
    withBvWidth 0 0 (withBvWidth 2 1
      (pBvUlt (pvar 0) (pBvExtract (pnumx (eSub (eReg 0) (eLit 1))) (pnumx (eLit 0)) (pvar 1))))
  by
    intro tm si _ hp vL vR hL hR _
    rcases hp _ (List.mem_cons_self ..) with ⟨vp, hvp, hvpH⟩
    rcases den_bv_cmp (op := .bvult) rfl hL with ⟨wm, a, c, ha, hc, rfl⟩
    rcases den_bvSignExtend ha with ⟨m, w, x, _, hx, haEq⟩
    have hwm : wm = w + m := SmtSort.bv.inj (Sigma.mk.inj haEq).1; subst hwm
    have haVal : a = Ops.Bv.bvsignExtend m x := dynVal_bv_inj haEq; subst haVal
    rcases den_withBvWidth hR with ⟨⟨w0, x0, hx0, hn0, hwPos, _⟩, hR1⟩
    rcases den_withBvWidth hR1 with ⟨⟨wm0, c0, hc0, hn2, _, _⟩, hR2⟩
    rcases den_var_bv_eq hx hx0 with ⟨rfl, rfl⟩
    rcases den_var_bv_eq hc hc0 with ⟨rfl, rfl⟩
    rcases den_or2 hvp with ⟨P, Q, hP, hQ, rfl⟩
    rcases den_bv_cmp (op := .bvule) rfl hP with ⟨wp1, cp1, bp1, hcp1, hbp1, hPEq⟩
    rcases den_var_bv_eq hc hcp1 with ⟨rfl, rfl⟩
    rcases den_bvx_pow2_wm1 hn0 hn2 hbp1 with ⟨hp1Lt, hbp1Eq⟩
    have hbp1V : bp1 = BitVec.ofNat (w + m) (2 ^ (w - 1)) := dynVal_bv_inj hbp1Eq; subst hbp1V
    have hP' : P = Ops.Bv.bvule c (BitVec.ofNat (w + m) (2 ^ (w - 1))) :=
      eq_of_heq (Sigma.mk.inj hPEq).2; subst hP'
    rcases den_bv_cmp (op := .bvuge) rfl hQ with ⟨wp2, cp2, bp2, hcp2, hbp2, hQEq⟩
    rcases den_var_bv_eq hc hcp2 with ⟨rfl, rfl⟩
    rcases den_bvx_negpow2_wm1 hn0 hn2 hbp2 with ⟨hp2Lt, hbp2Eq⟩
    have hbp2V : bp2 = Ops.Bv.bvneg (BitVec.ofNat (w + m) (2 ^ (w - 1))) := dynVal_bv_inj hbp2Eq
    subst hbp2V
    have hQ' : Q = Ops.Bv.bvuge c (Ops.Bv.bvneg (BitVec.ofNat (w + m) (2 ^ (w - 1)))) :=
      eq_of_heq (Sigma.mk.inj hQEq).2; subst hQ'
    have hcond : c.toNat ≤ 2 ^ (w - 1) ∨ 2 ^ (w + m) - 2 ^ (w - 1) ≤ c.toNat := by
      rcases hvpH with h1 | h2
      · left
        have h1' := (Ops.Bv.bvule_iff ..).mp h1
        have hpowLt : 2 ^ (w - 1) < 2 ^ (w + m) := Nat.pow_lt_pow_right (by decide) hp1Lt
        rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpowLt] at h1'
      · right
        have h2' := (Ops.Bv.bvuge_iff ..).mp h2
        rwa [bvneg_pow2_toNat hp2Lt] at h2'
    rcases den_bv_cmp (op := .bvult) rfl hR2 with ⟨wR, xR, eR, hxR, heR, rfl⟩
    rcases den_var_bv_eq hx hxR with ⟨rfl, rfl⟩
    have heR' := den_extract_low_var hc hn0 heR
    have heRCast : eR = (Ops.Bv.bvextract (w - 1) 0 c).cast (by omega) := by
      have : (⟨.bv w, eR⟩ : DynVal tm.R tm.U tm.D) =
          ⟨.bv w, (Ops.Bv.bvextract (w - 1) 0 c).cast (by omega)⟩ := by
        rw [heR', dynVal_bv_cast_eq]
      exact dynVal_bv_inj this
    rw [heRCast]
    exact dynVal_eq_of_bool_iff (bvsignExtend_ult_const_1 hwPos x c hcond)

rare_rewrite bv_sign_extend_ult_const_2 :
  [pAnd2
    (pBvUge (pvar 1) (bvxPow2 (eSub (eReg 0) (eLit 1)) (eReg 2)))
    (pBvUle (pvar 1) (bvxNegPow2 (eSub (eReg 0) (eLit 1)) (eReg 2)))] ⊢
  pBvUlt (pBvSignExt (pnum 2) (pvar 0)) (pvar 1) ↦
    withBvWidth 0 0 (withBvWidth 2 1
      (pEq
        (pBvExtract (pnumx (eSub (eReg 0) (eLit 1))) (pnumx (eSub (eReg 0) (eLit 1))) (pvar 0))
        (bvxVal (eLit 0) (eLit 1))))
  by
    intro tm si _ hp vL vR hL hR _
    rcases hp _ (List.mem_cons_self ..) with ⟨vp, hvp, hvpH⟩
    rcases den_bv_cmp (op := .bvult) rfl hL with ⟨wm, a, c, ha, hc, rfl⟩
    rcases den_bvSignExtend ha with ⟨m, w, x, _, hx, haEq⟩
    have hwm : wm = w + m := SmtSort.bv.inj (Sigma.mk.inj haEq).1; subst hwm
    have haVal : a = Ops.Bv.bvsignExtend m x := dynVal_bv_inj haEq; subst haVal
    rcases den_withBvWidth hR with ⟨⟨w0, x0, hx0, hn0, hwPos, _⟩, hR1⟩
    rcases den_withBvWidth hR1 with ⟨⟨wm0, c0, hc0, hn2, _, _⟩, hR2⟩
    rcases den_var_bv_eq hx hx0 with ⟨rfl, rfl⟩
    rcases den_var_bv_eq hc hc0 with ⟨rfl, rfl⟩
    rcases den_and2 hvp with ⟨P, Q, hP, hQ, rfl⟩
    rcases den_bv_cmp (op := .bvuge) rfl hP with ⟨wp1, cp1, bp1, hcp1, hbp1, hPEq⟩
    rcases den_var_bv_eq hc hcp1 with ⟨rfl, rfl⟩
    rcases den_bvx_pow2_wm1 hn0 hn2 hbp1 with ⟨hp1Lt, hbp1Eq⟩
    have hbp1V : bp1 = BitVec.ofNat (w + m) (2 ^ (w - 1)) := dynVal_bv_inj hbp1Eq; subst hbp1V
    have hP' : P = Ops.Bv.bvuge c (BitVec.ofNat (w + m) (2 ^ (w - 1))) :=
      eq_of_heq (Sigma.mk.inj hPEq).2; subst hP'
    rcases den_bv_cmp (op := .bvule) rfl hQ with ⟨wp2, cp2, bp2, hcp2, hbp2, hQEq⟩
    rcases den_var_bv_eq hc hcp2 with ⟨rfl, rfl⟩
    rcases den_bvx_negpow2_wm1 hn0 hn2 hbp2 with ⟨hp2Lt, hbp2Eq⟩
    have hbp2V : bp2 = Ops.Bv.bvneg (BitVec.ofNat (w + m) (2 ^ (w - 1))) := dynVal_bv_inj hbp2Eq
    subst hbp2V
    have hQ' : Q = Ops.Bv.bvule c (Ops.Bv.bvneg (BitVec.ofNat (w + m) (2 ^ (w - 1)))) :=
      eq_of_heq (Sigma.mk.inj hQEq).2; subst hQ'
    have hlo : 2 ^ (w - 1) ≤ c.toNat := by
      have h1 := (Ops.Bv.bvuge_iff ..).mp hvpH.1
      have hpowLt : 2 ^ (w - 1) < 2 ^ (w + m) := Nat.pow_lt_pow_right (by decide) hp1Lt
      rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpowLt] at h1
    have hhi : c.toNat ≤ 2 ^ (w + m) - 2 ^ (w - 1) := by
      have h2 := (Ops.Bv.bvule_iff ..).mp hvpH.2
      rwa [bvneg_pow2_toNat hp2Lt] at h2
    rcases den_eq hR2 with ⟨σR, eR, zR, heR, hzR, rfl⟩
    have hz0 := den_bvx_val01 hzR
    have hσR : σR = .bv 1 := (Sigma.mk.inj hz0).1; subst hσR
    have hzV : zR = 0#1 := dynVal_bv_inj hz0; subst hzV
    rcases den_bvextract heR with ⟨hiR, loR, wxR, xR, hhiR, hloR, hxR, heREq⟩
    rcases den_var_bv_eq hx hxR with ⟨rfl, rfl⟩
    simp only [BitVec.cast_eq] at heREq
    rcases den_numx hhiR with ⟨hiRN, heHiR, hhiREq⟩
    have hhiRN : hiR = hiRN := Int.ofNat.inj (eq_of_heq (Sigma.mk.inj hhiREq).2); subst hiR
    have hhiW := eval_sub1_eq hn0 heHiR; subst hiRN
    rcases den_numx hloR with ⟨loRN, heLoR, hloREq⟩
    have hloRN : loR = loRN := Int.ofNat.inj (eq_of_heq (Sigma.mk.inj hloREq).2); subst loR
    have hloW := eval_sub1_eq hn0 heLoR; subst loRN
    have heRBit : eR = BitVec.ofBool x.msb := by
      have h1 : (⟨.bv 1, eR⟩ : DynVal tm.R tm.U tm.D) =
          ⟨.bv 1, (Ops.Bv.bvextract (w - 1) (w - 1) x).cast (by omega)⟩ := by
        rw [heREq, dynVal_bv_cast_eq]
      rw [dynVal_bv_inj h1, bvextract_msb_eq_bv1 hwPos x]
    rw [heRBit]
    apply dynVal_eq_of_bool_iff
    rw [bvCmpSem, bvsignExtend_ult_const_2 hwPos x c hlo hhi]
    cases x.msb <;> simp

rare_rewrite bv_sign_extend_ult_const_3 :
  [pOr2
    (pBvUlt (pvar 1) (bvxPow2 (eSub (eReg 0) (eLit 1)) (eReg 2)))
    (pBvUge (pvar 1) (pBvNot (bvxPow2 (eSub (eReg 0) (eLit 1)) (eReg 2))))] ⊢
  pBvUlt (pvar 1) (pBvSignExt (pnum 2) (pvar 0)) ↦
    withBvWidth 0 0 (withBvWidth 2 1
      (pBvUlt (pBvExtract (pnumx (eSub (eReg 0) (eLit 1))) (pnumx (eLit 0)) (pvar 1)) (pvar 0)))
  by
    intro tm si _ hp vL vR hL hR _
    rcases hp _ (List.mem_cons_self ..) with ⟨vp, hvp, hvpH⟩
    rcases den_bv_cmp (op := .bvult) rfl hL with ⟨wm, c, a, hc, ha, rfl⟩
    rcases den_bvSignExtend ha with ⟨m, w, x, _, hx, haEq⟩
    have hwm : wm = w + m := SmtSort.bv.inj (Sigma.mk.inj haEq).1; subst hwm
    have haVal : a = Ops.Bv.bvsignExtend m x := dynVal_bv_inj haEq; subst haVal
    rcases den_withBvWidth hR with ⟨⟨w0, x0, hx0, hn0, hwPos, _⟩, hR1⟩
    rcases den_withBvWidth hR1 with ⟨⟨wm0, c0, hc0, hn2, _, _⟩, hR2⟩
    rcases den_var_bv_eq hx hx0 with ⟨rfl, rfl⟩
    rcases den_var_bv_eq hc hc0 with ⟨rfl, rfl⟩
    rcases den_or2 hvp with ⟨P, Q, hP, hQ, rfl⟩
    rcases den_bv_cmp (op := .bvult) rfl hP with ⟨wp1, cp1, bp1, hcp1, hbp1, hPEq⟩
    rcases den_var_bv_eq hc hcp1 with ⟨rfl, rfl⟩
    rcases den_bvx_pow2_wm1 hn0 hn2 hbp1 with ⟨hp1Lt, hbp1Eq⟩
    have hbp1V : bp1 = BitVec.ofNat (w + m) (2 ^ (w - 1)) := dynVal_bv_inj hbp1Eq; subst hbp1V
    have hP' : P = Ops.Bv.bvult c (BitVec.ofNat (w + m) (2 ^ (w - 1))) :=
      eq_of_heq (Sigma.mk.inj hPEq).2; subst hP'
    rcases den_bv_cmp (op := .bvuge) rfl hQ with ⟨wp2, cp2, nbp2, hcp2, hnbp2, hQEq⟩
    rcases den_var_bv_eq hc hcp2 with ⟨rfl, rfl⟩
    rcases den_bvnot hnbp2 with ⟨wn2, bp2, hbp2, hnbp2Eq⟩
    have hwn2 : w + m = wn2 := SmtSort.bv.inj (Sigma.mk.inj hnbp2Eq).1; subst hwn2
    have hnbp2V : nbp2 = Ops.Bv.bvnot bp2 := dynVal_bv_inj hnbp2Eq; subst hnbp2V
    rcases den_bvx_pow2_wm1 hn0 hn2 hbp2 with ⟨hp2Lt, hbp2Eq⟩
    have hbp2V : bp2 = BitVec.ofNat (w + m) (2 ^ (w - 1)) := dynVal_bv_inj hbp2Eq; subst hbp2V
    have hQ' : Q = Ops.Bv.bvuge c (Ops.Bv.bvnot (BitVec.ofNat (w + m) (2 ^ (w - 1)))) :=
      eq_of_heq (Sigma.mk.inj hQEq).2; subst hQ'
    have hcond : c.toNat < 2 ^ (w - 1) ∨ 2 ^ (w + m) - 1 - 2 ^ (w - 1) ≤ c.toNat := by
      rcases hvpH with h1 | h2
      · left
        have h1' := (Ops.Bv.bvult_iff ..).mp h1
        have hpowLt : 2 ^ (w - 1) < 2 ^ (w + m) := Nat.pow_lt_pow_right (by decide) hp1Lt
        rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpowLt] at h1'
      · right
        have h2' := (Ops.Bv.bvuge_iff ..).mp h2
        rwa [bvnot_pow2_toNat hp2Lt] at h2'
    rcases den_bv_cmp (op := .bvult) rfl hR2 with ⟨wR, eR, xR, heR, hxR, rfl⟩
    rcases den_var_bv_eq hx hxR with ⟨rfl, rfl⟩
    have heR' := den_extract_low_var hc hn0 heR
    have heRCast : eR = (Ops.Bv.bvextract (w - 1) 0 c).cast (by omega) := by
      have : (⟨.bv w, eR⟩ : DynVal tm.R tm.U tm.D) =
          ⟨.bv w, (Ops.Bv.bvextract (w - 1) 0 c).cast (by omega)⟩ := by
        rw [heR', dynVal_bv_cast_eq]
      exact dynVal_bv_inj this
    rw [heRCast]
    exact dynVal_eq_of_bool_iff (bvsignExtend_ult_const_3 hwPos x c hcond)

rare_rewrite bv_sign_extend_ult_const_4 :
  [pAnd2
    (pBvUge (pvar 1) (pBvSub (bvxPow2 (eSub (eReg 0) (eLit 1)) (eReg 2))
      (bvxVal (eLit 1) (eReg 2))))
    (pBvUlt (pvar 1) (bvxNegPow2 (eSub (eReg 0) (eLit 1)) (eReg 2)))] ⊢
  pBvUlt (pvar 1) (pBvSignExt (pnum 2) (pvar 0)) ↦
    withBvWidth 0 0 (withBvWidth 2 1
      (pEq
        (pBvExtract (pnumx (eSub (eReg 0) (eLit 1))) (pnumx (eSub (eReg 0) (eLit 1))) (pvar 0))
        (bvxVal (eLit 1) (eLit 1))))
  by
    intro tm si _ hp vL vR hL hR _
    rcases hp _ (List.mem_cons_self ..) with ⟨vp, hvp, hvpH⟩
    rcases den_bv_cmp (op := .bvult) rfl hL with ⟨wm, c, a, hc, ha, rfl⟩
    rcases den_bvSignExtend ha with ⟨m, w, x, _, hx, haEq⟩
    have hwm : wm = w + m := SmtSort.bv.inj (Sigma.mk.inj haEq).1; subst hwm
    have haVal : a = Ops.Bv.bvsignExtend m x := dynVal_bv_inj haEq; subst haVal
    rcases den_withBvWidth hR with ⟨⟨w0, x0, hx0, hn0, hwPos, _⟩, hR1⟩
    rcases den_withBvWidth hR1 with ⟨⟨wm0, c0, hc0, hn2, _, _⟩, hR2⟩
    rcases den_var_bv_eq hx hx0 with ⟨rfl, rfl⟩
    rcases den_var_bv_eq hc hc0 with ⟨rfl, rfl⟩
    rcases den_and2 hvp with ⟨P, Q, hP, hQ, rfl⟩
    rcases den_bv_cmp (op := .bvuge) rfl hP with ⟨wp1, cp1, subB, hcp1, hsubB, hPEq⟩
    rcases den_var_bv_eq hc hcp1 with ⟨rfl, rfl⟩
    rcases den_bv_bin (op := .bvsub) rfl hsubB with ⟨ws1, pB, oB, hpB, hoB, hsubEq⟩
    have hws1 : w + m = ws1 := SmtSort.bv.inj (Sigma.mk.inj hsubEq).1; subst hws1
    have hsubV : subB = Ops.Bv.bvsub pB oB := dynVal_bv_inj hsubEq; subst hsubV
    rcases den_bvx_pow2_wm1 hn0 hn2 hpB with ⟨hp1Lt, hpBEq⟩
    have hpBV : pB = BitVec.ofNat (w + m) (2 ^ (w - 1)) := dynVal_bv_inj hpBEq; subst hpBV
    rcases den_bvx_val hoB with ⟨woB, noB, _, _, he1o, _, hoBEq⟩
    have hwoB : w + m = woB := SmtSort.bv.inj (Sigma.mk.inj hoBEq).1; subst hwoB
    have hnoB : noB = 1 := evalExpr_eLit_mp (by decide) he1o; subst noB
    have hoBV : oB = BitVec.ofNat (w + m) 1 := dynVal_bv_inj hoBEq; subst hoBV
    have hP' : P = Ops.Bv.bvuge c
        (Ops.Bv.bvsub (BitVec.ofNat (w + m) (2 ^ (w - 1))) (BitVec.ofNat (w + m) 1)) :=
      eq_of_heq (Sigma.mk.inj hPEq).2; subst hP'
    rcases den_bv_cmp (op := .bvult) rfl hQ with ⟨wp2, cp2, bp2, hcp2, hbp2, hQEq⟩
    rcases den_var_bv_eq hc hcp2 with ⟨rfl, rfl⟩
    rcases den_bvx_negpow2_wm1 hn0 hn2 hbp2 with ⟨hp2Lt, hbp2Eq⟩
    have hbp2V : bp2 = Ops.Bv.bvneg (BitVec.ofNat (w + m) (2 ^ (w - 1))) := dynVal_bv_inj hbp2Eq
    subst hbp2V
    have hQ' : Q = Ops.Bv.bvult c (Ops.Bv.bvneg (BitVec.ofNat (w + m) (2 ^ (w - 1)))) :=
      eq_of_heq (Sigma.mk.inj hQEq).2; subst hQ'
    have hlo : 2 ^ (w - 1) - 1 ≤ c.toNat := by
      have h1 := (Ops.Bv.bvuge_iff ..).mp hvpH.1
      rwa [bvsub_pow2_one_toNat hp1Lt] at h1
    have hhi : c.toNat < 2 ^ (w + m) - 2 ^ (w - 1) := by
      have h2 := (Ops.Bv.bvult_iff ..).mp hvpH.2
      rwa [bvneg_pow2_toNat hp2Lt] at h2
    rcases den_eq hR2 with ⟨σR, eR, oR, heR, hoR, rfl⟩
    have ho1 := den_bvx_val11 hoR
    have hσR : σR = .bv 1 := (Sigma.mk.inj ho1).1; subst hσR
    have hoV : oR = 1#1 := dynVal_bv_inj ho1; subst hoV
    rcases den_bvextract heR with ⟨hiR, loR, wxR, xR, hhiR, hloR, hxR, heREq⟩
    rcases den_var_bv_eq hx hxR with ⟨rfl, rfl⟩
    simp only [BitVec.cast_eq] at heREq
    rcases den_numx hhiR with ⟨hiRN, heHiR, hhiREq⟩
    have hhiRN : hiR = hiRN := Int.ofNat.inj (eq_of_heq (Sigma.mk.inj hhiREq).2); subst hiR
    have hhiW := eval_sub1_eq hn0 heHiR; subst hiRN
    rcases den_numx hloR with ⟨loRN, heLoR, hloREq⟩
    have hloRN : loR = loRN := Int.ofNat.inj (eq_of_heq (Sigma.mk.inj hloREq).2); subst loR
    have hloW := eval_sub1_eq hn0 heLoR; subst loRN
    have heRBit : eR = BitVec.ofBool x.msb := by
      have h1 : (⟨.bv 1, eR⟩ : DynVal tm.R tm.U tm.D) =
          ⟨.bv 1, (Ops.Bv.bvextract (w - 1) (w - 1) x).cast (by omega)⟩ := by
        rw [heREq, dynVal_bv_cast_eq]
      rw [dynVal_bv_inj h1, bvextract_msb_eq_bv1 hwPos x]
    rw [heRBit]
    apply dynVal_eq_of_bool_iff
    rw [bvCmpSem, bvsignExtend_ult_const_4 hwPos x c hlo hhi]
    cases x.msb <;> simp

/-- All 30 named verified rules in `BvExtract`. -/
def bvExtractNamedRules : List (String × VerifiedRule) :=
  [ ("bv_extract_whole", toVerifiedRule bv_extract_whole)
  , ("bv_extract_extract", toVerifiedRule bv_extract_extract)
  , ("bv_extract_not", toVerifiedRule bv_extract_not)
  , ("bv_extract_concat_1", toVerifiedRule bv_extract_concat_1)
  , ("bv_extract_concat_2", toVerifiedRule bv_extract_concat_2)
  , ("bv_extract_concat_3", toVerifiedRule bv_extract_concat_3)
  , ("bv_extract_concat_4", toVerifiedRule bv_extract_concat_4)
  , ("bv_concat_extract_merge", toVerifiedRule bv_concat_extract_merge)
  , ("bv_eq_extract_elim1", toVerifiedRule bv_eq_extract_elim1)
  , ("bv_eq_extract_elim2", toVerifiedRule bv_eq_extract_elim2)
  , ("bv_eq_extract_elim3", toVerifiedRule bv_eq_extract_elim3)
  , ("bv_zero_extend_eliminate", toVerifiedRule bv_zero_extend_eliminate)
  , ("bv_zero_extend_eliminate_0", toVerifiedRule bv_zero_extend_eliminate_0)
  , ("bv_sign_extend_eliminate_0", toVerifiedRule bv_sign_extend_eliminate_0)
  , ("bv_merge_sign_extend_1", toVerifiedRule bv_merge_sign_extend_1)
  , ("bv_merge_sign_extend_2", toVerifiedRule bv_merge_sign_extend_2)
  , ("bv_merge_zero_extend", toVerifiedRule bv_merge_zero_extend)
  , ("bv_extract_sign_extend_1", toVerifiedRule bv_extract_sign_extend_1)
  , ("bv_extract_sign_extend_2", toVerifiedRule bv_extract_sign_extend_2)
  , ("bv_extract_sign_extend_3", toVerifiedRule bv_extract_sign_extend_3)
  , ("bv_zero_extend_eq_const_1", toVerifiedRule bv_zero_extend_eq_const_1)
  , ("bv_zero_extend_eq_const_2", toVerifiedRule bv_zero_extend_eq_const_2)
  , ("bv_sign_extend_eq_const_1", toVerifiedRule bv_sign_extend_eq_const_1)
  , ("bv_sign_extend_eq_const_2", toVerifiedRule bv_sign_extend_eq_const_2)
  , ("bv_zero_extend_ult_const_1", toVerifiedRule bv_zero_extend_ult_const_1)
  , ("bv_zero_extend_ult_const_2", toVerifiedRule bv_zero_extend_ult_const_2)
  , ("bv_sign_extend_ult_const_1", toVerifiedRule bv_sign_extend_ult_const_1)
  , ("bv_sign_extend_ult_const_2", toVerifiedRule bv_sign_extend_ult_const_2)
  , ("bv_sign_extend_ult_const_3", toVerifiedRule bv_sign_extend_ult_const_3)
  , ("bv_sign_extend_ult_const_4", toVerifiedRule bv_sign_extend_ult_const_4)
  ]

end

end LeanQbe.T.Examples.Cpc.Rare.Lib.BvExtract
