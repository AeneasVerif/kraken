/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.LcnfC0BigNum
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_trim
public import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.MulMath
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.L2bHelpers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNum
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNumMath
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.L2bHelpers

/-!
# Inline 4×4 Multiply Fast-Path WP Proof (`Mul4x4`)

Sub-AST extraction (`mul4x4Expr`) and unified WP proof (`mul4x4_wp`) for the
`na == 4 && nb == 4` fast path of `bn_mul`, supporting both disjoint operands (`bnMulSpec`)
and aliased squaring (`a == b`, `bnMulSqrSpec`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum

open Std Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.ProofUtil
open LeanQbe.T.LeanLCNF
open LeanQbe.T.LeanLCNF.Runtime.Ref
open LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib
open scoped LeanQbe.T.FC

c0_subexpr! mul4x4Expr from bn_mul_body at
  [ letSkip 1, jnzF, letSkip 1, jnzF
  , group, entry, letSkip 1, jnzT, letSkip 1, jnzT ]

private theorem add0_eq {x y : Nat} (h : x = y + 0) : x = y := by rwa [Nat.add_zero] at h

private theorem set8_take8 (xs : List (BitVec 64)) (r0 r1 r2 r3 r4 r5 r6 r7 : BitVec 64)
    (h8 : 8 ≤ xs.length) :
    ((((((((xs.set 0 r0).set 1 r1).set 2 r2).set 3 r3).set 4 r4).set 5 r5).set 6 r6).set 7 r7).take
      8 = [r0, r1, r2, r3, r4, r5, r6, r7] := by
  have hL {ys : List (BitVec 64)} {i : Nat} (v : BitVec 64) (h : ys.length = xs.length)
      (hi : i < 8) : (ys.set i v).take (i + 1) = ys.take i ++ [v] :=
    list_take_succ_set ys v (h ▸ Nat.lt_of_lt_of_le hi h8)
  rw [hL r7 (by simp only [List.length_set]) (by decide),
    hL r6 (by simp only [List.length_set]) (by decide),
    hL r5 (by simp only [List.length_set]) (by decide),
    hL r4 (by simp only [List.length_set]) (by decide),
    hL r3 (by simp only [List.length_set]) (by decide),
    hL r2 (by simp only [List.length_set]) (by decide),
    hL r1 (by simp only [List.length_set]) (by decide),
    hL r0 rfl (by decide)]
  rfl

/-- Unified WP soundness proof for the inline `4×4` multiply fast path (`mul4x4Expr`). -/
public theorem mul4x4_wp {Γ : Env} (hTrim : Γ.Has "bn_trim" bnTrimSpec)
    {a na b nb out : BitVec 64}
    {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {bXs outXs : List (BitVec 64)} {R : Mem 64 → Prop} {a0 a1 a2 a3 : BitVec 64}
    (hA0 : loadVal m i64 (a + BitVec.ofNat 64 (8 * 0)) = some a0)
    (hA1 : loadVal m i64 (a + BitVec.ofNat 64 (8 * 1)) = some a1)
    (hA2 : loadVal m i64 (a + BitVec.ofNat 64 (8 * 2)) = some a2)
    (hA3 : loadVal m i64 (a + BitVec.ofNat 64 (8 * 3)) = some a3)
    (hb4 : 4 ≤ bXs.length) (ho8 : 8 ≤ outXs.length)
    (hm : (array64 out outXs ⋆ (array64 b bXs ⋆ R)) m)
    (hQ : ∀ outXs' m', outXs'.length = outXs.length →
      let prod := limbsVal [a0, a1, a2, a3] *
        limbsVal [bXs[0]'(by omega), bXs[1]'(by omega), bXs[2]'(by omega), bXs[3]'(by omega)]
      let tn := limbLenNat prod
      tn ≤ outXs.length →
      limbsVal (outXs'.take tn) = prod →
      (array64 out outXs' ⋆ (array64 b bXs ⋆ R)) m' →
      Q (BitVec.ofNat 64 tn, ()) m') :
    wp Γ Q X (mul4x4Expr a b out) m := by
  -- Keep `na`, `nb` in the signature for callers passing `(na := ...) (nb := ...)` (e.g. `bn_mul`).
  let _ := na; let _ := nb
  have hb0 : 0 < bXs.length := Nat.lt_of_lt_of_le (by decide) hb4
  have hb1 : 1 < bXs.length := Nat.lt_of_lt_of_le (by decide) hb4
  have hb2 : 2 < bXs.length := Nat.lt_of_lt_of_le (by decide) hb4
  have hb3 : 3 < bXs.length := Nat.lt_of_lt_of_le (by decide) hb4
  unfold mul4x4Expr
  -- Load a[0..3]
  step_addr; rw [wp_load]; refine ⟨a0, hA0, ?_⟩
  step_addr; rw [wp_load]; refine ⟨a1, hA1, ?_⟩
  step_addr; rw [wp_load]; refine ⟨a2, hA2, ?_⟩
  step_addr; rw [wp_load]; refine ⟨a3, hA3, ?_⟩
  -- Row 0
  step_addr; refine wp_load_array64_2 (i := 0) rfl hb0 hm ?_
  refine wp_umulw_mk _ _ _ fun r0 h0 hm00 => ?_
  step_addr
  refine wp_store_array64 (i := 0) rfl (Nat.lt_of_lt_of_le (by decide) ho8) hm fun m0 hm0 => ?_
  refine wp_umulw_mk _ _ _ fun l1 h1 hm01 => ?_
  refine wp_addc_mk _ _ _ _ fun t1 c00 ha00 => ?_
  refine wp_umulw_mk _ _ _ fun l2 h2 hm02 => ?_
  refine wp_addc_mk _ _ _ _ fun t2 c01 ha01 => ?_
  refine wp_umulw_mk _ _ _ fun l3 h3 hm03 => ?_
  refine wp_addc_mk _ _ _ _ fun t3 c02 ha02 => ?_
  refine wp_addc_mk _ _ _ _ fun t4 d00 ha03 => ?_
  have hr0 : limbsVal [r0, t1, t2, t3, t4] = limbsVal [a0, a1, a2, a3] * (bXs[0]'hb0).toNat :=
    mul4x4_row0_nat hm00 hm01 hm02 hm03 (add0_eq ha00) ha01 ha02 ha03
  -- Row 1
  step_addr; refine wp_load_array64_2 (i := 1) rfl hb1 hm0 ?_
  refine wp_umulw_mk _ _ _ fun ml0 mh0 hm10 => ?_
  refine wp_addc_mk _ _ _ _ fun r1 cx10 hcx10 => ?_
  step_addr
  refine wp_store_array64 (i := 1) rfl
    (by simp only [List.length_set]; exact Nat.lt_of_lt_of_le (by decide) ho8) hm0 fun m1 hm1 => ?_
  refine wp_umulw_mk _ _ _ fun ml1 mh1 hm11 => ?_
  refine wp_addc_mk _ _ _ _ fun q1 ox10 hox10 => ?_
  refine wp_addc_mk _ _ _ _ fun u2 cx11 hcx11 => ?_
  refine wp_umulw_mk _ _ _ fun ml2 mh2 hm12 => ?_
  refine wp_addc_mk _ _ _ _ fun q2 ox11 hox11 => ?_
  refine wp_addc_mk _ _ _ _ fun u3 cx12 hcx12 => ?_
  refine wp_umulw_mk _ _ _ fun ml3 mh3 hm13 => ?_
  refine wp_addc_mk _ _ _ _ fun q3 ox12 hox12 => ?_
  refine wp_addc_mk _ _ _ _ fun u4 cx13 hcx13 => ?_
  refine wp_addc_mk _ _ _ _ fun q4 dx10 hox13 => ?_
  refine wp_addc_mk _ _ _ _ fun u5 dx11 hcx14 => ?_
  have hr1 : limbsVal [r1, u2, u3, u4, u5] =
      limbsVal [a0, a1, a2, a3] * (bXs[1]'hb1).toNat + limbsVal [t1, t2, t3, t4] :=
    mul4x4_rowAcc_nat hm10 hm11 hm12 hm13 (add0_eq hcx10) (add0_eq hox10)
      hcx11 hox11 hcx12 hox12 hcx13 hox13 hcx14
  -- Row 2
  step_addr; refine wp_load_array64_2 (i := 2) rfl hb2 hm1 ?_
  refine wp_umulw_mk _ _ _ fun ml0 mh0 hm20 => ?_
  refine wp_addc_mk _ _ _ _ fun r2 cx20 hcx20 => ?_
  step_addr
  refine wp_store_array64 (i := 2) rfl
    (by simp only [List.length_set]; exact Nat.lt_of_lt_of_le (by decide) ho8) hm1 fun m2 hm2 => ?_
  refine wp_umulw_mk _ _ _ fun ml1 mh1 hm21 => ?_
  refine wp_addc_mk _ _ _ _ fun q1 ox20 hox20 => ?_
  refine wp_addc_mk _ _ _ _ fun v3 cx21 hcx21 => ?_
  refine wp_umulw_mk _ _ _ fun ml2 mh2 hm22 => ?_
  refine wp_addc_mk _ _ _ _ fun q2 ox21 hox21 => ?_
  refine wp_addc_mk _ _ _ _ fun v4 cx22 hcx22 => ?_
  refine wp_umulw_mk _ _ _ fun ml3 mh3 hm23 => ?_
  refine wp_addc_mk _ _ _ _ fun q3 ox22 hox22 => ?_
  refine wp_addc_mk _ _ _ _ fun v5 cx23 hcx23 => ?_
  refine wp_addc_mk _ _ _ _ fun q4 dx20 hox23 => ?_
  refine wp_addc_mk _ _ _ _ fun v6 dx21 hcx24 => ?_
  have hr2 : limbsVal [r2, v3, v4, v5, v6] =
      limbsVal [a0, a1, a2, a3] * (bXs[2]'hb2).toNat + limbsVal [u2, u3, u4, u5] :=
    mul4x4_rowAcc_nat hm20 hm21 hm22 hm23 (add0_eq hcx20) (add0_eq hox20)
      hcx21 hox21 hcx22 hox22 hcx23 hox23 hcx24
  -- Row 3
  step_addr; refine wp_load_array64_2 (i := 3) rfl hb3 hm2 ?_
  refine wp_umulw_mk _ _ _ fun ml0 mh0 hm30 => ?_
  refine wp_addc_mk _ _ _ _ fun r3 cx30 hcx30 => ?_
  step_addr
  refine wp_store_array64 (i := 3) rfl
    (by simp only [List.length_set]; exact Nat.lt_of_lt_of_le (by decide) ho8) hm2 fun m3 hm3 => ?_
  refine wp_umulw_mk _ _ _ fun ml1 mh1 hm31 => ?_
  refine wp_addc_mk _ _ _ _ fun q1 ox30 hox30 => ?_
  refine wp_addc_mk _ _ _ _ fun r4 cx31 hcx31 => ?_
  step_addr
  refine wp_store_array64 (i := 4) rfl
    (by simp only [List.length_set]; exact Nat.lt_of_lt_of_le (by decide) ho8) hm3 fun m4 hm4 => ?_
  refine wp_umulw_mk _ _ _ fun ml2 mh2 hm32 => ?_
  refine wp_addc_mk _ _ _ _ fun q2 ox31 hox31 => ?_
  refine wp_addc_mk _ _ _ _ fun r5 cx32 hcx32 => ?_
  step_addr
  refine wp_store_array64 (i := 5) rfl
    (by simp only [List.length_set]; exact Nat.lt_of_lt_of_le (by decide) ho8) hm4 fun m5 hm5 => ?_
  refine wp_umulw_mk _ _ _ fun ml3 mh3 hm33 => ?_
  refine wp_addc_mk _ _ _ _ fun q3 ox32 hox32 => ?_
  refine wp_addc_mk _ _ _ _ fun r6 cx33 hcx33 => ?_
  step_addr
  refine wp_store_array64 (i := 6) rfl
    (by simp only [List.length_set]; exact Nat.lt_of_lt_of_le (by decide) ho8) hm5 fun m6 hm6 => ?_
  refine wp_addc_mk _ _ _ _ fun q4 dx30 hox33 => ?_
  refine wp_addc_mk _ _ _ _ fun r7 dx31 hcx34 => ?_
  step_addr
  refine wp_store_array64 (i := 7) rfl
    (by simp only [List.length_set]; exact Nat.lt_of_lt_of_le (by decide) ho8) hm6 fun m7 hm7 => ?_
  have htake8 : limbsVal (((((((((outXs.set 0 r0).set 1 r1).set 2 r2).set 3 r3).set 4 r4).set
      5 r5).set 6 r6).set 7 r7).take 8) =
      limbsVal [a0, a1, a2, a3] *
        limbsVal [bXs[0]'hb0, bXs[1]'hb1, bXs[2]'hb2, bXs[3]'hb3] := by
    rw [set8_take8 outXs r0 r1 r2 r3 r4 r5 r6 r7 ho8]
    exact mul4x4_combine_nat hr0 hr1 hr2
      (mul4x4_rowAcc_nat hm30 hm31 hm32 hm33 (add0_eq hcx30) (add0_eq hox30)
        hcx31 hox31 hcx32 hox32 hcx33 hox33 hcx34)
  exact bn_trim_tail_wp hTrim (nMax := 8) (by decide) (by simp only [List.length_set]; exact ho8)
    hm7 htake8 fun hLenLe hTakeEq =>
      hQ _ m7 (by simp only [List.length_set])
        (by simp only [List.length_set] at hLenLe; exact hLenLe) hTakeEq hm7

end LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum
