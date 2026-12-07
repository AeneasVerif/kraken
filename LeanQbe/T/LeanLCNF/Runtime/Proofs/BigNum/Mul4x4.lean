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
import LeanQbe.T.Logic.ProofKit
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr

/-!
# Inline 4×4 Multiply Fast-Path WP Proof (`Mul4x4`)

Sub-AST extraction (`mul4x4Expr`) and unified WP proof (`mul4x4_wp`) for the
`na == 4 && nb == 4` fast path of `bn_mul`, supporting both disjoint operands (`bnMulSpec`)
and aliased squaring (`a == b`, `bnMulSqrSpec`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum

open Std Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.C0Step
open LeanQbe.T.ProofKit
open LeanQbe.T.ProofUtil
open LeanQbe.T.LeanLCNF
open LeanQbe.T.LeanLCNF.Runtime.Ref
open LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib
open scoped LeanQbe.T.FC

c0_subexpr! mul4x4Expr from bn_mul_body at
  [ letSkip 1, jnzF, letSkip 1, jnzF
  , group, entry, letSkip 1, jnzT, letSkip 1, jnzT ]

private theorem bv64_0_m4 : (0 : BitVec 64) = 0#64 := rfl
private theorem bv64_1_m4 : (1 : BitVec 64) = 1#64 := rfl
private theorem bv64_2_m4 : (2 : BitVec 64) = 2#64 := rfl
private theorem bv64_3_m4 : (3 : BitVec 64) = 3#64 := rfl
private theorem bv64_4_m4 : (4 : BitVec 64) = 4#64 := rfl
private theorem bv64_5_m4 : (5 : BitVec 64) = 5#64 := rfl
private theorem bv64_6_m4 : (6 : BitVec 64) = 6#64 := rfl
private theorem bv64_7_m4 : (7 : BitVec 64) = 7#64 := rfl
private theorem bv64_8_m4 : (8 : BitVec 64) = 8#64 := rfl

local macro "step_addr" : tactic =>
  `(tactic| (
    simp only [
      LeanQbe.T.wp_let_copy_eq, LeanQbe.T.wp_let_add_eq, LeanQbe.T.wp_let_sub_eq,
      LeanQbe.T.wp_let_mul_eq, LeanQbe.T.wp_let_cmp_eq,
      LeanQbe.T.Ty.hasFloat, LeanQbe.T.lift2, LeanQbe.T.liftCmp, LeanQbe.T.CmpOp.evalBits,
      LeanQbe.T.Arg.val_var, LeanQbe.T.Arg.val_imm, LeanQbe.T.Arg.val,
      LeanQbe.T.vals_nil, LeanQbe.T.vals_cons,
      bv64_0_m4, bv64_1_m4, bv64_2_m4, bv64_3_m4, bv64_4_m4, bv64_5_m4, bv64_6_m4, bv64_7_m4,
      bv64_8_m4, cast_eq, Bool.false_eq_true, ↓reduceIte]
    try dsimp only [Prod.fst, Prod.snd, LeanQbe.T.Arg.val]))

private theorem wp_load_b4 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {out b : BitVec 64} {outXs bXs : List (BitVec 64)} {R : Mem 64 → Prop}
    {i : Nat} {addr : Arg Val i64} {k : Val i64 → Expr Val Cont [i64]}
    (haddr : addr.val = b + BitVec.ofNat 64 (8 * i)) (hi : i < bXs.length)
    (hm : (array64 out outXs ⋆ (array64 b bXs ⋆ R)) m)
    (hk : wp Γ Q X (k (bXs[i]'hi)) m) :
    wp Γ Q X (Expr.load i64 addr k) m := by
  rw [wp_load]; refine ⟨bXs[i]'hi, ?_, hk⟩
  simpa [haddr] using
    loadVal_array64 (R := array64 out outXs ⋆ R) (i := i) hi (sep_cast hm (by ac_rfl))

private theorem wp_store_o4 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {out b : BitVec 64} {outXs bXs : List (BitVec 64)} {R : Mem 64 → Prop}
    {i : Nat} {v addr : Arg Val i64} {k : Expr Val Cont [i64]}
    (haddr : addr.val = out + BitVec.ofNat 64 (8 * i)) (hi : i < outXs.length)
    (hm : (array64 out outXs ⋆ (array64 b bXs ⋆ R)) m)
    (hk : ∀ m', (array64 out (outXs.set i v.val) ⋆ (array64 b bXs ⋆ R)) m' → wp Γ Q X k m') :
    wp Γ Q X (.store v addr k) m :=
  wp_store_array64 (R := array64 b bXs ⋆ R) haddr hi hm hk

private theorem set8_take8 (xs : List (BitVec 64)) (r0 r1 r2 r3 r4 r5 r6 r7 : BitVec 64)
    (h8 : 8 ≤ xs.length) :
    ((((((((xs.set 0 r0).set 1 r1).set 2 r2).set 3 r3).set 4 r4).set 5 r5).set 6 r6).set 7 r7).take
      8 = [r0, r1, r2, r3, r4, r5, r6, r7] := by
  apply List.ext_getElem
  · simp [h8]
  · intro k hk1 hk2
    have hk : k < 8 := by simpa using hk2
    simp only [List.getElem_take]
    rcases k with _ | _ | _ | _ | _ | _ | _ | _ | k
    · simp
    · simp
    · simp
    · simp
    · simp
    · simp
    · simp
    · simp
    · omega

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
    wp Γ Q X (mul4x4Expr a na b nb out) m := by
  unfold mul4x4Expr
  dsimp only [LeanQbe.T.FC.Ext.exprJnzT, LeanQbe.T.FC.Ext.exprJnzF, LeanQbe.T.FC.Ext.exprLetK,
    LeanQbe.T.FC.Ext.exprGroupEntry, cast_eq, ↓reduceDIte]
  -- Load a[0..3]
  step_addr; rw [wp_load]; refine ⟨a0, hA0, ?_⟩
  step_addr; rw [wp_load]; refine ⟨a1, hA1, ?_⟩
  step_addr; rw [wp_load]; refine ⟨a2, hA2, ?_⟩
  step_addr; rw [wp_load]; refine ⟨a3, hA3, ?_⟩
  -- Row 0
  step_addr; refine wp_load_b4 (i := 0) rfl (by omega) hm ?_
  refine wp_umulw_mk _ _ _ fun r0 h0 hm00 => ?_
  step_addr; refine wp_store_o4 (i := 0) rfl (by omega) hm fun m0 hm0 => ?_
  refine wp_umulw_mk _ _ _ fun l1 h1 hm01 => ?_
  refine wp_addc_mk _ _ _ _ fun t1 c00 ha00 => ?_
  refine wp_umulw_mk _ _ _ fun l2 h2 hm02 => ?_
  refine wp_addc_mk _ _ _ _ fun t2 c01 ha01 => ?_
  refine wp_umulw_mk _ _ _ fun l3 h3 hm03 => ?_
  refine wp_addc_mk _ _ _ _ fun t3 c02 ha02 => ?_
  refine wp_addc_mk _ _ _ _ fun t4 d00 ha03 => ?_
  have hr0 : limbsVal [r0, t1, t2, t3, t4] =
      limbsVal [a0, a1, a2, a3] * (bXs[0]'(by omega)).toNat :=
    mul4x4_row0_nat hm00 hm01 hm02 hm03
      (by simpa [Arg.val] using ha00) (by simpa [Arg.val] using ha01)
      (by simpa [Arg.val] using ha02)
      (by simpa [Arg.val, show (0#64 : BitVec 64).toNat = 0 from rfl] using ha03)
  -- Row 1
  step_addr; refine wp_load_b4 (i := 1) rfl (by omega) hm0 ?_
  refine wp_umulw_mk _ _ _ fun ml0 mh0 hm10 => ?_
  refine wp_addc_mk _ _ _ _ fun r1 cx10 hcx10 => ?_
  step_addr; refine wp_store_o4 (i := 1) rfl (by simp; omega) hm0 fun m1 hm1 => ?_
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
      limbsVal [a0, a1, a2, a3] * (bXs[1]'(by omega)).toNat + limbsVal [t1, t2, t3, t4] :=
    mul4x4_rowAcc_nat hm10 hm11 hm12 hm13
      (by simpa [Arg.val] using hcx10) (by simpa [Arg.val] using hox10)
      (by simpa [Arg.val] using hcx11) (by simpa [Arg.val] using hox11)
      (by simpa [Arg.val] using hcx12) (by simpa [Arg.val] using hox12)
      (by simpa [Arg.val] using hcx13)
      (by simpa [Arg.val, show (0#64 : BitVec 64).toNat = 0 from rfl] using hox13)
      (by simpa [Arg.val, show (0#64 : BitVec 64).toNat = 0 from rfl] using hcx14)
  -- Row 2
  step_addr; refine wp_load_b4 (i := 2) rfl (by omega) hm1 ?_
  refine wp_umulw_mk _ _ _ fun ml0 mh0 hm20 => ?_
  refine wp_addc_mk _ _ _ _ fun r2 cx20 hcx20 => ?_
  step_addr; refine wp_store_o4 (i := 2) rfl (by simp; omega) hm1 fun m2 hm2 => ?_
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
      limbsVal [a0, a1, a2, a3] * (bXs[2]'(by omega)).toNat + limbsVal [u2, u3, u4, u5] :=
    mul4x4_rowAcc_nat hm20 hm21 hm22 hm23
      (by simpa [Arg.val] using hcx20) (by simpa [Arg.val] using hox20)
      (by simpa [Arg.val] using hcx21) (by simpa [Arg.val] using hox21)
      (by simpa [Arg.val] using hcx22) (by simpa [Arg.val] using hox22)
      (by simpa [Arg.val] using hcx23)
      (by simpa [Arg.val, show (0#64 : BitVec 64).toNat = 0 from rfl] using hox23)
      (by simpa [Arg.val, show (0#64 : BitVec 64).toNat = 0 from rfl] using hcx24)
  -- Row 3
  step_addr; refine wp_load_b4 (i := 3) rfl (by omega) hm2 ?_
  refine wp_umulw_mk _ _ _ fun ml0 mh0 hm30 => ?_
  refine wp_addc_mk _ _ _ _ fun r3 cx30 hcx30 => ?_
  step_addr; refine wp_store_o4 (i := 3) rfl (by simp; omega) hm2 fun m3 hm3 => ?_
  refine wp_umulw_mk _ _ _ fun ml1 mh1 hm31 => ?_
  refine wp_addc_mk _ _ _ _ fun q1 ox30 hox30 => ?_
  refine wp_addc_mk _ _ _ _ fun r4 cx31 hcx31 => ?_
  step_addr; refine wp_store_o4 (i := 4) rfl (by simp; omega) hm3 fun m4 hm4 => ?_
  refine wp_umulw_mk _ _ _ fun ml2 mh2 hm32 => ?_
  refine wp_addc_mk _ _ _ _ fun q2 ox31 hox31 => ?_
  refine wp_addc_mk _ _ _ _ fun r5 cx32 hcx32 => ?_
  step_addr; refine wp_store_o4 (i := 5) rfl (by simp; omega) hm4 fun m5 hm5 => ?_
  refine wp_umulw_mk _ _ _ fun ml3 mh3 hm33 => ?_
  refine wp_addc_mk _ _ _ _ fun q3 ox32 hox32 => ?_
  refine wp_addc_mk _ _ _ _ fun r6 cx33 hcx33 => ?_
  step_addr; refine wp_store_o4 (i := 6) rfl (by simp; omega) hm5 fun m6 hm6 => ?_
  refine wp_addc_mk _ _ _ _ fun q4 dx30 hox33 => ?_
  refine wp_addc_mk _ _ _ _ fun r7 dx31 hcx34 => ?_
  step_addr; refine wp_store_o4 (i := 7) rfl (by simp; omega) hm6 fun m7 hm7 => ?_
  have hr3 : limbsVal [r3, r4, r5, r6, r7] =
      limbsVal [a0, a1, a2, a3] * (bXs[3]'(by omega)).toNat + limbsVal [v3, v4, v5, v6] :=
    mul4x4_rowAcc_nat hm30 hm31 hm32 hm33
      (by simpa [Arg.val] using hcx30) (by simpa [Arg.val] using hox30)
      (by simpa [Arg.val] using hcx31) (by simpa [Arg.val] using hox31)
      (by simpa [Arg.val] using hcx32) (by simpa [Arg.val] using hox32)
      (by simpa [Arg.val] using hcx33)
      (by simpa [Arg.val, show (0#64 : BitVec 64).toNat = 0 from rfl] using hox33)
      (by simpa [Arg.val, show (0#64 : BitVec 64).toNat = 0 from rfl] using hcx34)
  have hcomb := mul4x4_combine_nat hr0 hr1 hr2 hr3
  have htake8 : limbsVal (((((((((outXs.set 0 r0).set 1 r1).set 2 r2).set 3 r3).set 4 r4).set
      5 r5).set 6 r6).set 7 r7).take 8) =
      limbsVal [a0, a1, a2, a3] *
        limbsVal [bXs[0]'(by omega), bXs[1]'(by omega), bXs[2]'(by omega), bXs[3]'(by omega)] := by
    rw [set8_take8 outXs r0 r1 r2 r3 r4 r5 r6 r7 ho8]
    exact hcomb
  exact bn_trim_tail_wp hTrim (nMax := 8) (by decide) (by simp [ho8]) hm7 htake8
    fun hLenLe hTakeEq =>
      hQ _ m7 (by simp) (by simpa using hLenLe) hTakeEq hm7

end LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum
