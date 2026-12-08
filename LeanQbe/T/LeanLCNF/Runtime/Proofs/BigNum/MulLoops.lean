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
# Schoolbook `mul_1_u4` + Dual-Carry `addmul_1_u4` WP Proofs (`MulLoops`)

Sub-AST extractions (`mulSmallExpr`, `mulFastExpr`) and WP soundness proofs (`mulSmall_wp`,
`mulFast_wp`) for the general schoolbook branches of `bn_mul` (`1 ≤ na ≤ nb`).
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

c0_subexpr! mulSmallExpr from bn_mul_body at
  [ letSkip 1, jnzF, letSkip 1, jnzF
  , group, body 0
  , group, body 0
  , group, body 0
  , letSkip 1, jnzT ]

c0_subexpr! mulFastExpr from bn_mul_body at
  [ letSkip 1, jnzF, letSkip 1, jnzF
  , group, body 0
  , group, body 0
  , group, body 0
  , letSkip 1, jnzF ]

private theorem bv64_0_ml : (0 : BitVec 64) = 0#64 := rfl
private theorem bv64_1_ml : (1 : BitVec 64) = 1#64 := rfl
private theorem bv64_2_ml : (2 : BitVec 64) = 2#64 := rfl
private theorem bv64_3_ml : (3 : BitVec 64) = 3#64 := rfl
private theorem bv64_4_ml : (4 : BitVec 64) = 4#64 := rfl
private theorem bv64_8_ml : (8 : BitVec 64) = 8#64 := rfl

local macro "step_addr" : tactic =>
  `(tactic| (
    simp only [
      LeanQbe.T.wp_let_copy_eq, LeanQbe.T.wp_let_add_eq, LeanQbe.T.wp_let_sub_eq,
      LeanQbe.T.wp_let_mul_eq, LeanQbe.T.wp_let_and_eq, LeanQbe.T.wp_let_cmp_eq,
      LeanQbe.T.Ty.hasFloat, LeanQbe.T.lift2, LeanQbe.T.liftCmp, LeanQbe.T.CmpOp.evalBits,
      LeanQbe.T.Arg.val_var, LeanQbe.T.Arg.val_imm, LeanQbe.T.Arg.val,
      LeanQbe.T.vals_nil, LeanQbe.T.vals_cons,
      LeanQbe.T.Blocks.get,
      bv64_0_ml, bv64_1_ml, bv64_2_ml, bv64_3_ml, bv64_4_ml, bv64_8_ml,
      cast_eq, Bool.false_eq_true, ↓reduceIte]
    try dsimp only [Prod.fst, Prod.snd, LeanQbe.T.Arg.val]))

private theorem bv64_off_add (base : BitVec 64) (i j : Nat) :
    (base + 8#64 * BitVec.ofNat 64 i) + BitVec.ofNat 64 j * 8#64 =
      base + BitVec.ofNat 64 (8 * (i + j)) := by
  rw [bv64_8_mul_ofNat_eq, bv64_mul8_ofNat_eq, BitVec.add_assoc, bv64_ofNat_add_eq, Nat.mul_add]

private theorem bv64_off_add_k (base : BitVec 64) (i j k : Nat) :
    (base + 8#64 * BitVec.ofNat 64 i) + (BitVec.ofNat 64 j + BitVec.ofNat 64 k) * 8#64 =
      base + BitVec.ofNat 64 (8 * (i + j + k)) := by
  rw [bv64_ofNat_add_eq, bv64_off_add, Nat.add_assoc]

private theorem wp_load_a_ml {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {out a b : BitVec 64} {outXs aXs bXs : List (BitVec 64)} {R : Mem 64 → Prop}
    {i : Nat} {addr : Arg Val i64} {k : Val i64 → Expr Val Cont [i64]}
    (haddr : addr.val = a + BitVec.ofNat 64 (8 * i)) (hi : i < aXs.length)
    (hm : (array64 out outXs ⋆ (array64 a aXs ⋆ array64 b bXs ⋆ R)) m)
    (hk : wp Γ Q X (k (aXs[i]'hi)) m) :
    wp Γ Q X (Expr.load i64 addr k) m := by
  rw [wp_load]; refine ⟨aXs[i]'hi, ?_, hk⟩
  simpa [haddr] using
    loadVal_array64 (R := array64 out outXs ⋆ array64 b bXs ⋆ R) (i := i) hi
      (sep_cast hm (by ac_rfl))

private theorem wp_load_b_ml {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {out a b : BitVec 64} {outXs aXs bXs : List (BitVec 64)} {R : Mem 64 → Prop}
    {i : Nat} {addr : Arg Val i64} {k : Val i64 → Expr Val Cont [i64]}
    (haddr : addr.val = b + BitVec.ofNat 64 (8 * i)) (hi : i < bXs.length)
    (hm : (array64 out outXs ⋆ (array64 a aXs ⋆ array64 b bXs ⋆ R)) m)
    (hk : wp Γ Q X (k (bXs[i]'hi)) m) :
    wp Γ Q X (Expr.load i64 addr k) m := by
  rw [wp_load]; refine ⟨bXs[i]'hi, ?_, hk⟩
  simpa [haddr] using
    loadVal_array64 (R := array64 out outXs ⋆ array64 a aXs ⋆ R) (i := i) hi
      (sep_cast hm (by ac_rfl))

private theorem wp_load_o_ml {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {out a b : BitVec 64} {outXs aXs bXs : List (BitVec 64)} {R : Mem 64 → Prop}
    {i : Nat} {addr : Arg Val i64} {k : Val i64 → Expr Val Cont [i64]}
    (haddr : addr.val = out + BitVec.ofNat 64 (8 * i)) (hi : i < outXs.length)
    (hm : (array64 out outXs ⋆ (array64 a aXs ⋆ array64 b bXs ⋆ R)) m)
    (hk : wp Γ Q X (k (outXs[i]'hi)) m) :
    wp Γ Q X (Expr.load i64 addr k) m := by
  rw [wp_load]; refine ⟨outXs[i]'hi, ?_, hk⟩
  simpa [haddr] using
    loadVal_array64 (R := array64 a aXs ⋆ array64 b bXs ⋆ R) (i := i) hi hm

private theorem wp_store_o_ml {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {out a b : BitVec 64} {outXs aXs bXs : List (BitVec 64)} {R : Mem 64 → Prop}
    {i : Nat} {v addr : Arg Val i64} {k : Expr Val Cont [i64]}
    (haddr : addr.val = out + BitVec.ofNat 64 (8 * i)) (hi : i < outXs.length)
    (hm : (array64 out outXs ⋆ (array64 a aXs ⋆ array64 b bXs ⋆ R)) m)
    (hk : ∀ m', (array64 out (outXs.set i v.val) ⋆ (array64 a aXs ⋆ array64 b bXs ⋆ R)) m' →
      wp Γ Q X k m') :
    wp Γ Q X (.store v addr k) m :=
  wp_store_array64 (R := array64 a aXs ⋆ array64 b bXs ⋆ R) haddr hi hm hk

/-! ## 1. Algebraic Invariant Maintenance Helpers -/

private theorem mul1_inv_step1 {outP bP a0 carry s cy bj : Nat} {j : Nat}
    (hInv : outP + 2 ^ (64 * j) * carry = bP * a0)
    (hStep : s + 2 ^ 64 * cy = bj * a0 + carry) :
    (outP + 2 ^ (64 * j) * s) + 2 ^ (64 * (j + 1)) * cy =
      (bP + 2 ^ (64 * j) * bj) * a0 := by
  have hp : 2 ^ (64 * (j + 1)) = 2 ^ (64 * j) * 2 ^ 64 := by rw [Nat.mul_add, Nat.pow_add]
  rw [hp]
  generalize (2 : Nat) ^ (64 * j) = P at hInv ⊢
  grind

private theorem mul1_inv_step4 {outP bP a0 carry s4 cy b4 : Nat} {j : Nat}
    (hInv : outP + 2 ^ (64 * j) * carry = bP * a0)
    (hStep : s4 + 2 ^ 256 * cy = b4 * a0 + carry) :
    (outP + 2 ^ (64 * j) * s4) + 2 ^ (64 * (j + 4)) * cy =
      (bP + 2 ^ (64 * j) * b4) * a0 := by
  have hp : 2 ^ (64 * (j + 4)) = 2 ^ (64 * j) * 2 ^ 256 := by
    rw [show 64 * (j + 4) = 64 * j + 256 by omega, Nat.pow_add]
  rw [hp]
  generalize (2 : Nat) ^ (64 * j) = P at hInv ⊢
  grind

private theorem addmul1_inv_step1 {outPre outNew aPrev carry cy ai cur o0 bj bPre : Nat}
    {i j : Nat}
    (hSwap : outNew + 2 ^ (64 * (i + j)) * cur = outPre + 2 ^ (64 * (i + j)) * o0)
    (hStep : o0 + 2 ^ 64 * cy = cur + bj * ai + carry)
    (hInv : outPre + 2 ^ (64 * (i + j)) * carry = aPrev + 2 ^ (64 * i) * (bPre * ai)) :
    outNew + 2 ^ (64 * (i + (j + 1))) * cy =
      aPrev + 2 ^ (64 * i) * ((bPre + 2 ^ (64 * j) * bj) * ai) := by
  have hp1 : 2 ^ (64 * (i + (j + 1))) = 2 ^ (64 * (i + j)) * 2 ^ 64 := by
    rw [show 64 * (i + (j + 1)) = 64 * (i + j) + 64 by omega, Nat.pow_add]
  have hp2 : 2 ^ (64 * (i + j)) = 2 ^ (64 * i) * 2 ^ (64 * j) := by
    rw [Nat.mul_add, Nat.pow_add]
  rw [hp1]
  rw [hp2] at hSwap hInv ⊢
  generalize (2 : Nat) ^ (64 * i) = Pi at hSwap hInv ⊢
  generalize (2 : Nat) ^ (64 * j) = Pj at hSwap hInv ⊢
  grind

private theorem addmul1_inv_step4 {outPre outNew aPrev carry cy ai cur4 o4 b4 bPre : Nat}
    {i j : Nat}
    (hSwap : outNew + 2 ^ (64 * (i + j)) * cur4 = outPre + 2 ^ (64 * (i + j)) * o4)
    (hStep : o4 + 2 ^ 256 * cy = cur4 + b4 * ai + carry)
    (hInv : outPre + 2 ^ (64 * (i + j)) * carry = aPrev + 2 ^ (64 * i) * (bPre * ai)) :
    outNew + 2 ^ (64 * (i + (j + 4))) * cy =
      aPrev + 2 ^ (64 * i) * ((bPre + 2 ^ (64 * j) * b4) * ai) := by
  have hp1 : 2 ^ (64 * (i + (j + 4))) = 2 ^ (64 * (i + j)) * 2 ^ 256 := by
    rw [show 64 * (i + (j + 4)) = 64 * (i + j) + 256 by omega, Nat.pow_add]
  have hp2 : 2 ^ (64 * (i + j)) = 2 ^ (64 * i) * 2 ^ (64 * j) := by
    rw [Nat.mul_add, Nat.pow_add]
  rw [hp1]
  rw [hp2] at hSwap hInv ⊢
  generalize (2 : Nat) ^ (64 * i) = Pi at hSwap hInv ⊢
  generalize (2 : Nat) ^ (64 * j) = Pj at hSwap hInv ⊢
  grind

private theorem mul_row_finish {outP aPrev ai bAll carry : Nat} {i nb : Nat}
    (hInv : outP + 2 ^ (64 * (i + nb)) * carry = aPrev * bAll + 2 ^ (64 * i) * (bAll * ai)) :
    outP + 2 ^ (64 * (i + nb)) * carry = (aPrev + 2 ^ (64 * i) * ai) * bAll := by
  rw [hInv]; grind

/-! ## 2. Small `nb < 4` Schoolbook Branch (`mulSmall_wp`) -/

set_option linter.unusedVariables false in
/-- WP proof for `mulSmallExpr` (`1 ≤ na ≤ nb < 4`). -/
public theorem mulSmall_wp {Γ : Env} (hTrim : Γ.Has "bn_trim" bnTrimSpec)
    {a0 na0 b0 nb0 out a na b nb : BitVec 64}
    {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {aXs bXs outXs : List (BitVec 64)} {R : Mem 64 → Prop}
    (hnaPos : 0 < na.toNat) (_hnbPos : 0 < nb.toNat)
    (hna : na.toNat ≤ aXs.length) (hnb : nb.toNat ≤ bXs.length)
    (hnout : na.toNat + nb.toNat ≤ outXs.length) (hsum64 : na.toNat + nb.toNat < 2 ^ 64)
    (hm : (array64 out outXs ⋆ (array64 a aXs ⋆ array64 b bXs ⋆ R)) m)
    (hQ : ∀ outXs' m', outXs'.length = outXs.length →
      let prod := limbsVal (aXs.take na.toNat) * limbsVal (bXs.take nb.toNat)
      let tn := limbLenNat prod
      tn ≤ outXs.length →
      limbsVal (outXs'.take tn) = prod →
      (array64 out outXs' ⋆ (array64 a aXs ⋆ array64 b bXs ⋆ R)) m' →
      Q (BitVec.ofNat 64 tn, ()) m') :
    wp Γ Q X (mulSmallExpr out a na b nb) m := by
  unfold mulSmallExpr
  -- Row 0: a0 = a[0], 1x mul_1 loop
  step_addr
  refine wp_load_a_ml (i := 0) rfl (by omega) hm ?_
  let av0 := aXs[0]'(by omega)
  refine wp_pair_up_loop 0 nb.toNat nb.isLt (α := List (BitVec 64))
    (fun j carry0 outXs0 m0 => outXs0.length = outXs.length ∧
      limbsVal (outXs0.take j) + 2 ^ (64 * j) * carry0.toNat =
        limbsVal (bXs.take j) * av0.toNat ∧
      (array64 out outXs0 ⋆ (array64 a aXs ⋆ array64 b bXs ⋆ R)) m0)
    (fun J0 hJ0 => by
      rw [wp_jump]
      exact hJ0 0#64 outXs m (Nat.zero_le _) ⟨rfl, by simp, hm⟩)
    ?_
  intro J0 j carry0 outXs0 m0 hjLe hjLt64 hjToNat ⟨hlen0, hInv0, hm0⟩ hRec0
  step_addr
  by_cases hlt : j < nb.toNat
  · have hultT : (BitVec.ofNat 64 j).ult nb = true := by
      rw [BitVec.ult, decide_eq_true_eq, hjToNat]; exact hlt
    refine wp_jnz_true hultT ?_
    step_addr
    refine wp_load_b_ml (i := j) (by dsimp only [Arg.val]; rw [bv64_mul8_ofNat_eq])
      (by omega) hm0 ?_
    refine wp_umulw_mk _ _ _ fun lo hi hmul => ?_
    refine wp_addc_mk _ _ _ _ fun s c hadd => ?_
    step_addr
    refine wp_store_o_ml (i := j) (by dsimp only [Arg.val]; rw [bv64_mul8_ofNat_eq])
      (by omega) hm0 fun m1 hm1 => ?_
    refine wp_addc_mk _ _ _ _ fun cy d hcy => ?_
    step_addr
    rw [wp_jump]
    refine hRec0 cy (outXs0.set j s) m1 hlt ⟨by simp [hlen0], ?_, hm1⟩
    rw [limbsVal_take_set_succ outXs0 s (by omega), limbsVal_take_succ (by omega : j < bXs.length)]
    exact mul1_inv_step1 hInv0 (mul1_step1_nat hmul (by simpa [Arg.val] using hadd)
      (by simpa [Arg.val, show (0#64 : BitVec 64).toNat = 0 from rfl] using hcy))
  · have hjEq : j = nb.toNat := by omega
    subst hjEq
    have hultF : (BitVec.ofNat 64 nb.toNat).ult nb = false := by
      rw [BitVec.ult, decide_eq_false_iff_not, hjToNat]; omega
    refine wp_jnz_false hultF ?_
    step_addr
    refine wp_store_o_ml (i := nb.toNat)
      (by dsimp only [Arg.val]; rw [bv64_mul8_eq_r]) (by omega) hm0 fun mR0 hmR0 => ?_
    have hRow0 : limbsVal ((outXs0.set nb.toNat carry0).take (1 + nb.toNat)) =
        limbsVal (aXs.take 1) * limbsVal (bXs.take nb.toNat) := by
      have ha1 : aXs.take 1 = [av0] := by
        rw [show 1 = 0 + 1 from rfl, List.take_succ_eq_append_getElem (by omega)]; rfl
      rw [show 1 + nb.toNat = nb.toNat + 1 by omega,
        limbsVal_take_set_succ outXs0 carry0 (by omega), hInv0, ha1,
        limbsVal_cons, limbsVal_nil, Nat.mul_zero, Nat.add_zero, Nat.mul_comm]
    -- Outer loop i = 1 .. na - 1 (loop state: `(j_dead, i)`)
    refine wp_pair_up_loop 1 na.toNat na.isLt (α := List (BitVec 64))
      (fun iNat _ outXs' mL => outXs'.length = outXs.length ∧
        limbsVal (outXs'.take (iNat + nb.toNat)) =
          limbsVal (aXs.take iNat) * limbsVal (bXs.take nb.toNat) ∧
        (array64 out outXs' ⋆ (array64 a aXs ⋆ array64 b bXs ⋆ R)) mL)
      (fun Ji hJi => by
        rw [wp_jump]
        exact hJi (BitVec.ofNat 64 nb.toNat) (outXs0.set nb.toNat carry0) mR0 (by omega)
          ⟨by simp [hlen0], hRow0, hmR0⟩)
      ?_
    intro Ji iNat _ outXs' mL hiLe hiLt64 hiToNat ⟨hlen', hProdInv, hmL⟩ hRecI
    step_addr
    by_cases hltI : iNat < na.toNat
    · have hultIT : (BitVec.ofNat 64 iNat).ult na = true := by
        rw [BitVec.ult, decide_eq_true_eq, hiToNat]; exact hltI
      refine wp_jnz_true hultIT ?_
      step_addr
      refine wp_load_a_ml (i := iNat) (by dsimp only [Arg.val]; rw [bv64_mul8_ofNat_eq])
        (by omega) hmL ?_
      step_addr
      let ai := aXs[iNat]'(by omega)
      refine wp_loop_inv
        (fun (ys : Tup Val [i64, i64]) mIn =>
          ∃ j outXs'', j ≤ nb.toNat ∧ ys.1 = BitVec.ofNat 64 j ∧ outXs''.length = outXs.length ∧
            limbsVal (outXs''.take (iNat + nb.toNat)) + 2 ^ (64 * (iNat + j)) * ys.2.1.toNat =
              limbsVal (aXs.take iNat) * limbsVal (bXs.take nb.toNat) +
                2 ^ (64 * iNat) * (limbsVal (bXs.take j) * ai.toNat) ∧
            (array64 out outXs'' ⋆ (array64 a aXs ⋆ array64 b bXs ⋆ R)) mIn)
        (fun (ys : Tup Val [i64, i64]) _ => nb.toNat - ys.1.toNat)
        (fun Jj hJj => by
          rw [wp_jump]
          exact hJj (0#64, 0#64, ()) mL ⟨0, outXs', Nat.zero_le _, rfl, hlen',
            by simp [hProdInv], hmL⟩)
        ?_
      rintro Jj ⟨jBv, carry, ⟨⟩⟩ mIn ⟨j, outXs'', hjLeIn, hjEqIn, hlen'', hMacInv, hmIn⟩ hRecIn
      dsimp only at hjEqIn; subst hjEqIn
      have hjToNatIn : (BitVec.ofNat 64 j).toNat = j := ArrayCursorInv.toNat_ofNat_lt (by omega)
      step_addr
      by_cases hltJ : j < nb.toNat
      · have hultJT : (BitVec.ofNat 64 j).ult nb = true := by
          rw [BitVec.ult, decide_eq_true_eq, hjToNatIn]; exact hltJ
        refine wp_jnz_true hultJT ?_
        step_addr
        refine wp_load_b_ml (i := j) (by dsimp only [Arg.val]; rw [bv64_mul8_ofNat_eq])
          (by omega) hmIn ?_
        refine wp_umulw_mk _ _ _ fun lo hi hmul => ?_
        refine wp_addc_mk _ _ _ _ fun t0 ox ht0 => ?_
        step_addr
        refine wp_load_o_ml (i := iNat + j) (by dsimp only [Arg.val]; rw [bv64_off_add])
          (by omega) hmIn ?_
        refine wp_addc_mk _ _ _ _ fun o0 cx ho0 => ?_
        step_addr
        refine wp_store_o_ml (i := iNat + j) (by dsimp only [Arg.val]; rw [bv64_off_add])
          (by omega) hmIn fun m1 hm1 => ?_
        refine wp_addc_mk _ _ _ _ fun c1 d1 hc1 => ?_
        refine wp_addc_mk _ _ _ _ fun c2 d2 hc2 => ?_
        step_addr
        rw [wp_jump]
        dsimp only [Arg.val, vals]
        rw [bv64_ofNat_add_eq j 1]
        refine hRecIn (BitVec.ofNat 64 (j + 1), c2, ()) m1 ?_
          ⟨j + 1, outXs''.set (iNat + j) o0, hltJ, rfl, by simp [hlen''], ?_, hm1⟩
        · show nb.toNat - (BitVec.ofNat 64 (j + 1)).toNat < nb.toNat - (BitVec.ofNat 64 j).toNat
          rw [hjToNatIn, ArrayCursorInv.toNat_ofNat_lt (by omega)]; omega
        · rw [limbsVal_take_succ (by omega : j < bXs.length)]
          exact addmul1_inv_step1
            (limbsVal_take_set_of_lt outXs'' o0 (p := iNat + j) (M := iNat + nb.toNat)
              (by omega) (by omega))
            (addmul1_step1_nat hmul (by simpa [Arg.val] using ht0) (by simpa [Arg.val] using ho0)
              (by simpa [Arg.val, show (0#64 : BitVec 64).toNat = 0 from rfl] using hc1)
              (by simpa [Arg.val, show (0#64 : BitVec 64).toNat = 0 from rfl] using hc2))
            hMacInv
      · have hjEqNb : j = nb.toNat := by omega
        subst hjEqNb
        have hultJF : (BitVec.ofNat 64 nb.toNat).ult nb = false := by
          rw [BitVec.ult, decide_eq_false_iff_not, hjToNatIn]; omega
        refine wp_jnz_false hultJF ?_
        step_addr
        have hinbEq : BitVec.ofNat 64 iNat + nb = BitVec.ofNat 64 (iNat + nb.toNat) := by
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
        refine wp_store_o_ml (i := iNat + nb.toNat)
          (by dsimp only [Arg.val]; rw [hinbEq, bv64_mul8_ofNat_eq]) (by omega) hmIn
          fun mRow hmRow => ?_
        step_addr
        rw [wp_jump]
        refine hRecI (BitVec.ofNat 64 nb.toNat) (outXs''.set (iNat + nb.toNat) carry) mRow hltI
          ⟨by simp [hlen''], ?_, hmRow⟩
        rw [show iNat + 1 + nb.toNat = (iNat + nb.toNat) + 1 by omega,
          limbsVal_take_set_succ outXs'' carry (by omega),
          limbsVal_take_succ (by omega : iNat < aXs.length)]
        exact mul_row_finish hMacInv
    · have hiEqNa : iNat = na.toNat := by omega
      subst hiEqNa
      have hultIF : (BitVec.ofNat 64 na.toNat).ult na = false := by
        rw [BitVec.ult, decide_eq_false_iff_not, hiToNat]; omega
      refine wp_jnz_false hultIF ?_
      step_addr
      have hsumEq : na + nb = BitVec.ofNat 64 (na.toNat + nb.toNat) := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
      rw [hsumEq]
      exact bn_trim_tail_wp hTrim hsum64 (by omega) hmL hProdInv fun hLenLe hTakeEq =>
        hQ outXs' mL hlen' (by rw [hlen'] at hLenLe; exact hLenLe) hTakeEq hmL

/-! ## 3. Fast `nb ≥ 4` 4×-Unrolled Schoolbook Branch (`mulFast_wp`) -/

private c0_subexpr! mulFastRow0U4Expr from mulFastExpr at
  [ to_load, loadSkip 1, entry ]

private c0_subexpr! mulFastInnerU4Expr from mulFastExpr at
  [ to_load, loadSkip 1, body 0
  , to_group, body 0, to_jnz, jnzF, to_store, storeSkip 1
  , to_group, body 0, to_jnz, jnzT, to_load, loadSkip 1, to_group, entry ]

private theorem mulFast_row0_u4_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {out a b nb4Bv av0 : BitVec 64} {aXs bXs outXs : List (BitVec 64)} {R : Mem 64 → Prop}
    {Jbrk : Tup Cont [[i64, i64]]}
    (hnb4Dvd : nb4Bv.toNat % 4 = 0) (hnb4Ge4 : 4 ≤ nb4Bv.toNat)
    (hnb4B : nb4Bv.toNat ≤ bXs.length) (hnb4O : nb4Bv.toNat ≤ outXs.length)
    (hm : (array64 out outXs ⋆ (array64 a aXs ⋆ array64 b bXs ⋆ R)) m)
    (hJbrk : ∀ (xs : Tup Val [i64, i64]) mPost4,
      (∃ outXs4, xs.2.1 = BitVec.ofNat 64 nb4Bv.toNat ∧ outXs4.length = outXs.length ∧
        limbsVal (outXs4.take nb4Bv.toNat) + 2 ^ (64 * nb4Bv.toNat) * xs.1.toNat =
          limbsVal (bXs.take nb4Bv.toNat) * av0.toNat ∧
        (array64 out outXs4 ⋆ (array64 a aXs ⋆ array64 b bXs ⋆ R)) mPost4) →
      Jbrk.1 xs mPost4) :
    wp Γ Q X (mulFastRow0U4Expr out b nb4Bv av0 Jbrk) m := by
  let nb4 := nb4Bv.toNat
  unfold mulFastRow0U4Expr
  refine wp_loop_inv
    (fun (ys : Tup Val [i64, i64]) m0 =>
      ∃ jNat outXs0, jNat < nb4 ∧ jNat % 4 = 0 ∧ ys.2.1 = BitVec.ofNat 64 jNat ∧
        outXs0.length = outXs.length ∧
        limbsVal (outXs0.take jNat) + 2 ^ (64 * jNat) * ys.1.toNat =
          limbsVal (bXs.take jNat) * av0.toNat ∧
        (array64 out outXs0 ⋆ (array64 a aXs ⋆ array64 b bXs ⋆ R)) m0)
    (fun (ys : Tup Val [i64, i64]) _ => nb4 - ys.2.1.toNat)
    (fun Jl hJl => by
      rw [wp_jump]
      exact hJl (0#64, 0#64, ()) m ⟨0, outXs, by omega, rfl, rfl, rfl, by simp, hm⟩)
    ?_
  rintro Jl ⟨carry0, jBv, ⟨⟩⟩ m0 ⟨jNat, outXs0, hjLt, hjDvd, hjEq, hlen0, hInv0, hm0⟩ hRec4
  dsimp only at hjEq; subst hjEq
  have hj4Le : jNat + 4 ≤ nb4 := by omega
  have hjToNat : (BitVec.ofNat 64 jNat).toNat = jNat := ArrayCursorInv.toNat_ofNat_lt (by omega)
  have hadd1 : BitVec.ofNat 64 jNat + 1#64 = BitVec.ofNat 64 (jNat + 1) :=
    bv64_ofNat_add_eq jNat 1
  have hadd2 : BitVec.ofNat 64 jNat + 2#64 = BitVec.ofNat 64 (jNat + 2) :=
    bv64_ofNat_add_eq jNat 2
  have hadd3 : BitVec.ofNat 64 jNat + 3#64 = BitVec.ofNat 64 (jNat + 3) :=
    bv64_ofNat_add_eq jNat 3
  have hadd4 : BitVec.ofNat 64 jNat + 4#64 = BitVec.ofNat 64 (jNat + 4) :=
    bv64_ofNat_add_eq jNat 4
  simp only [Blocks.get]
  refine wp_jnz_true rfl ?_
  -- Limb 0
  step_addr
  refine wp_load_b_ml (i := jNat)
    (by dsimp only [Arg.val]; rw [bv64_mul8_ofNat_eq]) (by omega) hm0 ?_
  refine wp_umulw_mk _ _ _ fun l0 h0 hm0' => ?_
  refine wp_addc_mk _ _ _ _ fun s0 c0 ha0 => ?_
  step_addr
  refine wp_store_o_ml (i := jNat)
    (by dsimp only [Arg.val]; rw [bv64_mul8_ofNat_eq]) (by omega) hm0 fun m1 hm1 => ?_
  -- Limb 1
  step_addr
  refine wp_load_b_ml (i := jNat + 1)
    (by dsimp only [Arg.val]; rw [hadd1, bv64_mul8_ofNat_eq]) (by omega) hm1 ?_
  refine wp_umulw_mk _ _ _ fun l1 h1 hm1' => ?_
  refine wp_addc_mk _ _ _ _ fun s1 c1 ha1 => ?_
  step_addr
  refine wp_store_o_ml (i := jNat + 1)
    (by dsimp only [Arg.val]; rw [hadd1, bv64_mul8_ofNat_eq]) (by simp [hlen0]; omega) hm1
    fun m2 hm2 => ?_
  -- Limb 2
  step_addr
  refine wp_load_b_ml (i := jNat + 2)
    (by dsimp only [Arg.val]; rw [hadd2, bv64_mul8_ofNat_eq]) (by omega) hm2 ?_
  refine wp_umulw_mk _ _ _ fun l2 h2 hm2' => ?_
  refine wp_addc_mk _ _ _ _ fun s2 c2 ha2 => ?_
  step_addr
  refine wp_store_o_ml (i := jNat + 2)
    (by dsimp only [Arg.val]; rw [hadd2, bv64_mul8_ofNat_eq]) (by simp [hlen0]; omega) hm2
    fun m3 hm3 => ?_
  -- Limb 3
  step_addr
  refine wp_load_b_ml (i := jNat + 3)
    (by dsimp only [Arg.val]; rw [hadd3, bv64_mul8_ofNat_eq]) (by omega) hm3 ?_
  refine wp_umulw_mk _ _ _ fun l3 h3 hm3' => ?_
  refine wp_addc_mk _ _ _ _ fun s3 c3 ha3 => ?_
  step_addr
  refine wp_store_o_ml (i := jNat + 3)
    (by dsimp only [Arg.val]; rw [hadd3, bv64_mul8_ofNat_eq]) (by simp [hlen0]; omega) hm3
    fun m4 hm4 => ?_
  refine wp_addc_mk _ _ _ _ fun cy d hcy => ?_
  have hInvNext :
      limbsVal (((((outXs0.set jNat s0).set (jNat + 1) s1).set (jNat + 2) s2).set
        (jNat + 3) s3).take (jNat + 4)) + 2 ^ (64 * (jNat + 4)) * cy.toNat =
        limbsVal (bXs.take (jNat + 4)) * av0.toNat := by
    rw [limbsVal_set4_take outXs0 s0 s1 s2 s3 (by omega), limbsVal_take_add4 bXs (by omega)]
    exact mul1_inv_step4 hInv0 (mul1_step4_nat hm0' hm1' hm2' hm3'
      (by simpa [Arg.val] using ha0) (by simpa [Arg.val] using ha1)
      (by simpa [Arg.val] using ha2) (by simpa [Arg.val] using ha3)
      (by simpa [Arg.val, show (0#64 : BitVec 64).toNat = 0 from rfl] using hcy))
  step_addr
  rw [hadd4]
  by_cases hDone : jNat + 4 = nb4Bv.toNat
  · have hgeBool : nb4Bv.ule (BitVec.ofNat 64 (jNat + 4)) = true := by
      rw [BitVec.ule, decide_eq_true_eq, ArrayCursorInv.toNat_ofNat_lt (by omega)]; omega
    refine wp_jnz_true hgeBool ?_
    rw [wp_jump]
    exact hJbrk (cy, BitVec.ofNat 64 (jNat + 4), ()) m4
      ⟨_, by rw [hDone], by simp [hlen0], by rw [← hDone]; exact hInvNext, hm4⟩
  · have hltNext : jNat + 4 < nb4 := by omega
    have hgeBool : nb4Bv.ule (BitVec.ofNat 64 (jNat + 4)) = false := by
      rw [BitVec.ule, decide_eq_false_iff_not, ArrayCursorInv.toNat_ofNat_lt (by omega)]; omega
    refine wp_jnz_false hgeBool ?_
    rw [wp_jump]
    refine hRec4 (cy, BitVec.ofNat 64 (jNat + 4), ()) m4 ?_
      ⟨jNat + 4, _, hltNext, by omega, rfl, by simp [hlen0], hInvNext, hm4⟩
    show nb4 - (BitVec.ofNat 64 (jNat + 4)).toNat < nb4 - (BitVec.ofNat 64 jNat).toNat
    rw [hjToNat, ArrayCursorInv.toNat_ofNat_lt (by omega)]; omega

private theorem mulFast_inner_u4_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {mL : Mem 64}
    {out a b nb4Bv ai : BitVec 64} {aXs bXs outXs outXs' : List (BitVec 64)} {R : Mem 64 → Prop}
    {iNat nbNat : Nat} {Jbrk : Tup Cont [[i64, i64]]}
    (hnb4Dvd : nb4Bv.toNat % 4 = 0) (hnb4Le : nb4Bv.toNat ≤ nbNat)
    (hnb4Ge4 : 4 ≤ nb4Bv.toNat)
    (hnbB : nbNat ≤ bXs.length) (houtBound : iNat + nbNat ≤ outXs.length)
    (hlen' : outXs'.length = outXs.length)
    (hProdInv : limbsVal (outXs'.take (iNat + nbNat)) =
      limbsVal (aXs.take iNat) * limbsVal (bXs.take nbNat))
    (hmL : (array64 out outXs' ⋆ (array64 a aXs ⋆ array64 b bXs ⋆ R)) mL)
    (hJbrk : ∀ (xs : Tup Val [i64, i64]) mPostIn4,
      (∃ outXsIn4, xs.1 = BitVec.ofNat 64 nb4Bv.toNat ∧ outXsIn4.length = outXs.length ∧
        limbsVal (outXsIn4.take (iNat + nbNat)) +
            2 ^ (64 * (iNat + nb4Bv.toNat)) * xs.2.1.toNat =
          limbsVal (aXs.take iNat) * limbsVal (bXs.take nbNat) +
            2 ^ (64 * iNat) * (limbsVal (bXs.take nb4Bv.toNat) * ai.toNat) ∧
        (array64 out outXsIn4 ⋆ (array64 a aXs ⋆ array64 b bXs ⋆ R)) mPostIn4) →
      Jbrk.1 xs mPostIn4) :
    wp Γ Q X (mulFastInnerU4Expr b nb4Bv ai (out + 8#64 * BitVec.ofNat 64 iNat) Jbrk) mL := by
  let nb4 := nb4Bv.toNat
  unfold mulFastInnerU4Expr
  refine wp_loop_inv
    (fun (ys : Tup Val [i64, i64]) mIn =>
      ∃ jNat outXs'', jNat < nb4 ∧ jNat % 4 = 0 ∧ ys.1 = BitVec.ofNat 64 jNat ∧
        outXs''.length = outXs.length ∧
        limbsVal (outXs''.take (iNat + nbNat)) +
            2 ^ (64 * (iNat + jNat)) * ys.2.1.toNat =
          limbsVal (aXs.take iNat) * limbsVal (bXs.take nbNat) +
            2 ^ (64 * iNat) * (limbsVal (bXs.take jNat) * ai.toNat) ∧
        (array64 out outXs'' ⋆ (array64 a aXs ⋆ array64 b bXs ⋆ R)) mIn)
    (fun (ys : Tup Val [i64, i64]) _ => nb4 - ys.1.toNat)
    (fun Jl hJl => by
      rw [wp_jump]
      exact hJl (0#64, 0#64, ()) mL
        ⟨0, outXs', by omega, rfl, rfl, hlen', by simp [hProdInv], hmL⟩)
    ?_
  rintro Jl ⟨jBv, carry, ⟨⟩⟩ mIn ⟨jNat, outXs'', hjLt, hjDvd, hjEq, hlen'', hMacInv, hmIn⟩ hRec4
  dsimp only at hjEq; subst hjEq
  have hj4Le : jNat + 4 ≤ nb4 := by omega
  have hjToNat : (BitVec.ofNat 64 jNat).toNat = jNat := ArrayCursorInv.toNat_ofNat_lt (by omega)
  have hadd1 : BitVec.ofNat 64 jNat + 1#64 = BitVec.ofNat 64 (jNat + 1) :=
    bv64_ofNat_add_eq jNat 1
  have hadd2 : BitVec.ofNat 64 jNat + 2#64 = BitVec.ofNat 64 (jNat + 2) :=
    bv64_ofNat_add_eq jNat 2
  have hadd3 : BitVec.ofNat 64 jNat + 3#64 = BitVec.ofNat 64 (jNat + 3) :=
    bv64_ofNat_add_eq jNat 3
  have hadd4 : BitVec.ofNat 64 jNat + 4#64 = BitVec.ofNat 64 (jNat + 4) :=
    bv64_ofNat_add_eq jNat 4
  simp only [Blocks.get]
  refine wp_jnz_true rfl ?_
  -- Limb 0
  step_addr
  refine wp_load_b_ml (i := jNat)
    (by dsimp only [Arg.val]; rw [bv64_mul8_ofNat_eq]) (by omega) hmIn ?_
  refine wp_umulw_mk _ _ _ fun l0 h0 hm0 => ?_
  refine wp_addc_mk _ _ _ _ fun t0 ox0 ht0 => ?_
  step_addr
  refine wp_load_o_ml (i := iNat + jNat)
    (by dsimp only [Arg.val]; rw [bv64_off_add]) (by omega) hmIn ?_
  refine wp_addc_mk _ _ _ _ fun o0 cx0 ho0 => ?_
  step_addr
  refine wp_store_o_ml (i := iNat + jNat)
    (by dsimp only [Arg.val]; rw [bv64_off_add]) (by omega) hmIn fun m1 hm1 => ?_
  -- Limb 1
  step_addr
  refine wp_load_b_ml (i := jNat + 1)
    (by dsimp only [Arg.val]; rw [hadd1, bv64_mul8_ofNat_eq]) (by omega) hm1 ?_
  refine wp_umulw_mk _ _ _ fun l1 h1 hm1' => ?_
  refine wp_addc_mk _ _ _ _ fun t1 ox1 ht1 => ?_
  step_addr
  refine wp_load_o_ml (i := iNat + jNat + 1)
    (by dsimp only [Arg.val]; rw [bv64_off_add_k]) (by simp [hlen'']; omega) hm1 ?_
  refine wp_addc_mk _ _ _ _ fun o1 cx1 ho1 => ?_
  step_addr
  refine wp_store_o_ml (i := iNat + jNat + 1)
    (by dsimp only [Arg.val]; rw [bv64_off_add_k]) (by simp [hlen'']; omega) hm1 fun m2 hm2 => ?_
  -- Limb 2
  step_addr
  refine wp_load_b_ml (i := jNat + 2)
    (by dsimp only [Arg.val]; rw [hadd2, bv64_mul8_ofNat_eq]) (by omega) hm2 ?_
  refine wp_umulw_mk _ _ _ fun l2 h2 hm2' => ?_
  refine wp_addc_mk _ _ _ _ fun t2 ox2 ht2 => ?_
  step_addr
  refine wp_load_o_ml (i := iNat + jNat + 2)
    (by dsimp only [Arg.val]; rw [bv64_off_add_k]) (by simp [hlen'']; omega) hm2 ?_
  refine wp_addc_mk _ _ _ _ fun o2 cx2 ho2 => ?_
  step_addr
  refine wp_store_o_ml (i := iNat + jNat + 2)
    (by dsimp only [Arg.val]; rw [bv64_off_add_k]) (by simp [hlen'']; omega) hm2 fun m3 hm3 => ?_
  -- Limb 3
  step_addr
  refine wp_load_b_ml (i := jNat + 3)
    (by dsimp only [Arg.val]; rw [hadd3, bv64_mul8_ofNat_eq]) (by omega) hm3 ?_
  refine wp_umulw_mk _ _ _ fun l3 h3 hm3' => ?_
  refine wp_addc_mk _ _ _ _ fun t3 ox3 ht3 => ?_
  step_addr
  refine wp_load_o_ml (i := iNat + jNat + 3)
    (by dsimp only [Arg.val]; rw [bv64_off_add_k]) (by simp [hlen'']; omega) hm3 ?_
  refine wp_addc_mk _ _ _ _ fun o3 cx3 ho3 => ?_
  step_addr
  refine wp_store_o_ml (i := iNat + jNat + 3)
    (by dsimp only [Arg.val]; rw [bv64_off_add_k]) (by simp [hlen'']; omega) hm3 fun m4 hm4 => ?_
  -- Final carry merge
  refine wp_addc_mk _ _ _ _ fun c1 d1 hc1 => ?_
  refine wp_addc_mk _ _ _ _ fun c2 d2 hc2 => ?_
  have hElem1 : (outXs''.set (iNat + jNat) o0)[iNat + jNat + 1]'(by simp [hlen'']; omega) =
      outXs''[iNat + jNat + 1]'(by omega) := by
    rw [List.getElem_set_ne (by omega)]
  have hElem2 : ((outXs''.set (iNat + jNat) o0).set (iNat + jNat + 1) o1)[iNat + jNat + 2]'(
      by simp [hlen'']; omega) = outXs''[iNat + jNat + 2]'(by omega) := by
    rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega)]
  have hElem3 : (((outXs''.set (iNat + jNat) o0).set (iNat + jNat + 1) o1).set
      (iNat + jNat + 2) o2)[iNat + jNat + 3]'(by simp [hlen'']; omega) =
      outXs''[iNat + jNat + 3]'(by omega) := by
    rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega),
      List.getElem_set_ne (by omega)]
  simp only [Arg.val] at ho1 ho2 ho3
  rw [hElem1] at ho1; rw [hElem2] at ho2; rw [hElem3] at ho3
  have hStep4 := addmul1_step4_nat hm0 hm1' hm2' hm3'
    (by simpa [Arg.val] using ht0) (by simpa [Arg.val] using ho0)
    (by simpa [Arg.val] using ht1) ho1
    (by simpa [Arg.val] using ht2) ho2
    (by simpa [Arg.val] using ht3) ho3
    (by simpa [Arg.val, show (0#64 : BitVec 64).toNat = 0 from rfl] using hc1)
    (by simpa [Arg.val, show (0#64 : BitVec 64).toNat = 0 from rfl] using hc2)
  have hMacNext :
      limbsVal (((((outXs''.set (iNat + jNat) o0).set (iNat + jNat + 1) o1).set
        (iNat + jNat + 2) o2).set (iNat + jNat + 3) o3).take (iNat + nbNat)) +
        2 ^ (64 * (iNat + (jNat + 4))) * c2.toNat =
      limbsVal (aXs.take iNat) * limbsVal (bXs.take nbNat) +
        2 ^ (64 * iNat) * (limbsVal (bXs.take (jNat + 4)) * ai.toNat) := by
    rw [limbsVal_take_add4 bXs (by omega)]
    exact addmul1_inv_step4
      (limbsVal_set4_window outXs'' o0 o1 o2 o3 (i := iNat + jNat) (M := iNat + nbNat)
        (by omega) (by omega))
      hStep4 hMacInv
  step_addr
  rw [hadd4]
  by_cases hDone : jNat + 4 = nb4Bv.toNat
  · have hgeBool : nb4Bv.ule (BitVec.ofNat 64 (jNat + 4)) = true := by
      rw [BitVec.ule, decide_eq_true_eq, ArrayCursorInv.toNat_ofNat_lt (by omega)]; omega
    refine wp_jnz_true hgeBool ?_
    rw [wp_jump]
    exact hJbrk (BitVec.ofNat 64 (jNat + 4), c2, ()) m4
      ⟨_, by rw [hDone], by simp [hlen''], by rw [← hDone]; exact hMacNext, hm4⟩
  · have hltNext : jNat + 4 < nb4 := by omega
    have hgeBool : nb4Bv.ule (BitVec.ofNat 64 (jNat + 4)) = false := by
      rw [BitVec.ule, decide_eq_false_iff_not, ArrayCursorInv.toNat_ofNat_lt (by omega)]; omega
    refine wp_jnz_false hgeBool ?_
    rw [wp_jump]
    refine hRec4 (BitVec.ofNat 64 (jNat + 4), c2, ()) m4 ?_
      ⟨jNat + 4, _, hltNext, by omega, rfl, by simp [hlen''], hMacNext, hm4⟩
    show nb4 - (BitVec.ofNat 64 (jNat + 4)).toNat < nb4 - (BitVec.ofNat 64 jNat).toNat
    rw [hjToNat, ArrayCursorInv.toNat_ofNat_lt (by omega)]; omega

set_option linter.unusedVariables false in
/-- WP proof for `mulFastExpr` (`1 ≤ na ≤ nb`, `4 ≤ nb`): 4× `mul_1_u4` + 4× dual-carry
`addmul_1_u4`. -/
public theorem mulFast_wp {Γ : Env} (hTrim : Γ.Has "bn_trim" bnTrimSpec)
    {a0 na0 b0 nb0 out a na b nb : BitVec 64}
    {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {aXs bXs outXs : List (BitVec 64)} {R : Mem 64 → Prop}
    (hnaPos : 0 < na.toNat) (hnbGe4 : 4 ≤ nb.toNat)
    (hna : na.toNat ≤ aXs.length) (hnb : nb.toNat ≤ bXs.length)
    (hnout : na.toNat + nb.toNat ≤ outXs.length) (hsum64 : na.toNat + nb.toNat < 2 ^ 64)
    (hm : (array64 out outXs ⋆ (array64 a aXs ⋆ array64 b bXs ⋆ R)) m)
    (hQ : ∀ outXs' m', outXs'.length = outXs.length →
      let prod := limbsVal (aXs.take na.toNat) * limbsVal (bXs.take nb.toNat)
      let tn := limbLenNat prod
      tn ≤ outXs.length →
      limbsVal (outXs'.take tn) = prod →
      (array64 out outXs' ⋆ (array64 a aXs ⋆ array64 b bXs ⋆ R)) m' →
      Q (BitVec.ofNat 64 tn, ()) m') :
    wp Γ Q X (mulFastExpr out a na b nb) m := by
  unfold mulFastExpr
  step_addr
  let nb4Bv := nb &&& 0xfffffffffffffffc#64
  let nb4 := nb4Bv.toNat
  have hnb4Eq : nb4 = nb.toNat - nb.toNat % 4 := bv64_and_neg4_toNat nb
  have hnb4Dvd : nb4 % 4 = 0 := by omega
  have hnb4Le : nb4 ≤ nb.toNat := by omega
  have hnb4Ge4 : 4 ≤ nb4 := by omega
  have hnb4Lt64 : nb4 < 2 ^ 64 := by omega
  -- Row 0: a0 = a[0], bottom-tested 4x mul_1_u4 + 1x tail
  refine wp_load_a_ml (i := 0) rfl (by omega) hm ?_
  let av0 := aXs[0]'(by omega)
  refine wp_join_tup _ _
    (fun p mPost4 => ∃ outXs4, p.2.1 = BitVec.ofNat 64 nb4 ∧ outXs4.length = outXs.length ∧
      limbsVal (outXs4.take nb4) + 2 ^ (64 * nb4) * p.1.toNat =
        limbsVal (bXs.take nb4) * av0.toNat ∧
      (array64 out outXs4 ⋆ (array64 a aXs ⋆ array64 b bXs ⋆ R)) mPost4)
    ?_ ?_
  · -- Row 0 tail loop `while (j < nb)` + outer loop `i = 1..na-1`
    rintro ⟨carry4, j4Bv, ⟨⟩⟩ mPost4 ⟨outXs4, hj4Eq, hlen4, hInv4, hm4⟩
    dsimp only at hj4Eq; subst hj4Eq
    refine wp_pair_up_loop nb4 nb.toNat nb.isLt (α := List (BitVec 64))
      (fun j carry0 outXs0 m0 => outXs0.length = outXs.length ∧
        limbsVal (outXs0.take j) + 2 ^ (64 * j) * carry0.toNat =
          limbsVal (bXs.take j) * av0.toNat ∧
        (array64 out outXs0 ⋆ (array64 a aXs ⋆ array64 b bXs ⋆ R)) m0)
      (fun J0 hJ0 => by
        rw [wp_jump]
        exact hJ0 carry4 outXs4 mPost4 hnb4Le ⟨hlen4, hInv4, hm4⟩)
      ?_
    intro J0 j carry0 outXs0 m0 hjLe hjLt64 hjToNat ⟨hlen0, hInv0, hm0⟩ hRec0
    step_addr
    by_cases hlt : j < nb.toNat
    · have hultT : (BitVec.ofNat 64 j).ult nb = true := by
        rw [BitVec.ult, decide_eq_true_eq, hjToNat]; exact hlt
      refine wp_jnz_true hultT ?_
      step_addr
      refine wp_load_b_ml (i := j) (by dsimp only [Arg.val]; rw [bv64_mul8_ofNat_eq])
        (by omega) hm0 ?_
      refine wp_umulw_mk _ _ _ fun lo hi hmul => ?_
      refine wp_addc_mk _ _ _ _ fun s c hadd => ?_
      step_addr
      refine wp_store_o_ml (i := j) (by dsimp only [Arg.val]; rw [bv64_mul8_ofNat_eq])
        (by omega) hm0 fun m1 hm1 => ?_
      refine wp_addc_mk _ _ _ _ fun cy d hcy => ?_
      step_addr
      rw [wp_jump]
      refine hRec0 cy (outXs0.set j s) m1 hlt ⟨by simp [hlen0], ?_, hm1⟩
      rw [limbsVal_take_set_succ outXs0 s (by omega),
        limbsVal_take_succ (by omega : j < bXs.length)]
      exact mul1_inv_step1 hInv0 (mul1_step1_nat hmul (by simpa [Arg.val] using hadd)
        (by simpa [Arg.val, show (0#64 : BitVec 64).toNat = 0 from rfl] using hcy))
    · have hjEq : j = nb.toNat := by omega
      subst hjEq
      have hultF : (BitVec.ofNat 64 nb.toNat).ult nb = false := by
        rw [BitVec.ult, decide_eq_false_iff_not, hjToNat]; omega
      refine wp_jnz_false hultF ?_
      step_addr
      refine wp_store_o_ml (i := nb.toNat)
        (by dsimp only [Arg.val]; rw [bv64_mul8_eq_r]) (by omega) hm0 fun mR0 hmR0 => ?_
      have hRow0 : limbsVal ((outXs0.set nb.toNat carry0).take (1 + nb.toNat)) =
          limbsVal (aXs.take 1) * limbsVal (bXs.take nb.toNat) := by
        have ha1 : aXs.take 1 = [av0] := by
          rw [show 1 = 0 + 1 from rfl, List.take_succ_eq_append_getElem (by omega)]; rfl
        rw [show 1 + nb.toNat = nb.toNat + 1 by omega,
          limbsVal_take_set_succ outXs0 carry0 (by omega), hInv0, ha1,
          limbsVal_cons, limbsVal_nil, Nat.mul_zero, Nat.add_zero, Nat.mul_comm]
      -- Outer loop i = 1 .. na - 1 (loop state: `(j_dead, i)`)
      refine wp_pair_up_loop 1 na.toNat na.isLt (α := List (BitVec 64))
        (fun iNat _ outXs' mL => outXs'.length = outXs.length ∧
          limbsVal (outXs'.take (iNat + nb.toNat)) =
            limbsVal (aXs.take iNat) * limbsVal (bXs.take nb.toNat) ∧
          (array64 out outXs' ⋆ (array64 a aXs ⋆ array64 b bXs ⋆ R)) mL)
        (fun Ji hJi => by
          rw [wp_jump]
          exact hJi (BitVec.ofNat 64 nb.toNat) (outXs0.set nb.toNat carry0) mR0 (by omega)
            ⟨by simp [hlen0], hRow0, hmR0⟩)
        ?_
      intro Ji iNat _ outXs' mL hiLe hiLt64 hiToNat ⟨hlen', hProdInv, hmL⟩ hRecI
      step_addr
      by_cases hltI : iNat < na.toNat
      · have hultIT : (BitVec.ofNat 64 iNat).ult na = true := by
          rw [BitVec.ult, decide_eq_true_eq, hiToNat]; exact hltI
        refine wp_jnz_true hultIT ?_
        step_addr
        refine wp_load_a_ml (i := iNat) (by dsimp only [Arg.val]; rw [bv64_mul8_ofNat_eq])
          (by omega) hmL ?_
        step_addr
        let ai := aXs[iNat]'(by omega)
        -- Inner 4x dual-carry bottom-tested loop (break join; state is `(j, carry)`)
        refine wp_join_tup _ _
          (fun p mPostIn4 => ∃ outXsIn4, p.1 = BitVec.ofNat 64 nb4 ∧
            outXsIn4.length = outXs.length ∧
            limbsVal (outXsIn4.take (iNat + nb.toNat)) +
                2 ^ (64 * (iNat + nb4)) * p.2.1.toNat =
              limbsVal (aXs.take iNat) * limbsVal (bXs.take nb.toNat) +
                2 ^ (64 * iNat) * (limbsVal (bXs.take nb4) * ai.toNat) ∧
            (array64 out outXsIn4 ⋆ (array64 a aXs ⋆ array64 b bXs ⋆ R)) mPostIn4)
          ?_ ?_
        · -- Inner 1x tail loop `while (j < nb)` (state is `(j, carry)`)
          rintro ⟨jIn4Bv, carryIn4, ⟨⟩⟩ mPostIn4 ⟨outXsIn4, hjIn4Eq, hlenIn4, hMacIn4, hmIn4⟩
          dsimp only at hjIn4Eq; subst hjIn4Eq
          refine wp_loop_inv
            (fun (ys : Tup Val [i64, i64]) mIn =>
              ∃ j outXs'', j ≤ nb.toNat ∧ ys.1 = BitVec.ofNat 64 j ∧
                outXs''.length = outXs.length ∧
                limbsVal (outXs''.take (iNat + nb.toNat)) +
                    2 ^ (64 * (iNat + j)) * ys.2.1.toNat =
                  limbsVal (aXs.take iNat) * limbsVal (bXs.take nb.toNat) +
                    2 ^ (64 * iNat) * (limbsVal (bXs.take j) * ai.toNat) ∧
                (array64 out outXs'' ⋆ (array64 a aXs ⋆ array64 b bXs ⋆ R)) mIn)
            (fun (ys : Tup Val [i64, i64]) _ => nb.toNat - ys.1.toNat)
            (fun Jj hJj => by
              rw [wp_jump]
              exact hJj (BitVec.ofNat 64 nb4, carryIn4, ()) mPostIn4
                ⟨nb4, outXsIn4, hnb4Le, rfl, hlenIn4, hMacIn4, hmIn4⟩)
            ?_
          rintro Jj ⟨jBv, carry, ⟨⟩⟩ mIn ⟨j, outXs'', hjLeIn, hjEqIn, hlen'', hMacInv, hmIn⟩ hRecIn
          dsimp only at hjEqIn; subst hjEqIn
          have hjToNatIn : (BitVec.ofNat 64 j).toNat = j := ArrayCursorInv.toNat_ofNat_lt (by omega)
          step_addr
          by_cases hltJ : j < nb.toNat
          · have hultJT : (BitVec.ofNat 64 j).ult nb = true := by
              rw [BitVec.ult, decide_eq_true_eq, hjToNatIn]; exact hltJ
            refine wp_jnz_true hultJT ?_
            step_addr
            refine wp_load_b_ml (i := j) (by dsimp only [Arg.val]; rw [bv64_mul8_ofNat_eq])
              (by omega) hmIn ?_
            refine wp_umulw_mk _ _ _ fun lo hi hmul => ?_
            refine wp_addc_mk _ _ _ _ fun t0 ox ht0 => ?_
            step_addr
            refine wp_load_o_ml (i := iNat + j) (by dsimp only [Arg.val]; rw [bv64_off_add])
              (by omega) hmIn ?_
            refine wp_addc_mk _ _ _ _ fun o0 cx ho0 => ?_
            step_addr
            refine wp_store_o_ml (i := iNat + j) (by dsimp only [Arg.val]; rw [bv64_off_add])
              (by omega) hmIn fun m1 hm1 => ?_
            refine wp_addc_mk _ _ _ _ fun c1 d1 hc1 => ?_
            refine wp_addc_mk _ _ _ _ fun c2 d2 hc2 => ?_
            step_addr
            rw [wp_jump]
            dsimp only [Arg.val, vals]
            rw [bv64_ofNat_add_eq j 1]
            refine hRecIn (BitVec.ofNat 64 (j + 1), c2, ()) m1 ?_
              ⟨j + 1, outXs''.set (iNat + j) o0, hltJ, rfl, by simp [hlen''], ?_, hm1⟩
            · show nb.toNat - (BitVec.ofNat 64 (j + 1)).toNat < nb.toNat - (BitVec.ofNat 64 j).toNat
              rw [hjToNatIn, ArrayCursorInv.toNat_ofNat_lt (by omega)]; omega
            · rw [limbsVal_take_succ (by omega : j < bXs.length)]
              exact addmul1_inv_step1
                (limbsVal_take_set_of_lt outXs'' o0 (p := iNat + j) (M := iNat + nb.toNat)
                  (by omega) (by omega))
                (addmul1_step1_nat hmul (by simpa [Arg.val] using ht0)
                  (by simpa [Arg.val] using ho0)
                  (by simpa [Arg.val, show (0#64 : BitVec 64).toNat = 0 from rfl] using hc1)
                  (by simpa [Arg.val, show (0#64 : BitVec 64).toNat = 0 from rfl] using hc2))
                hMacInv
          · have hjEqNb : j = nb.toNat := by omega
            subst hjEqNb
            have hultJF : (BitVec.ofNat 64 nb.toNat).ult nb = false := by
              rw [BitVec.ult, decide_eq_false_iff_not, hjToNatIn]; omega
            refine wp_jnz_false hultJF ?_
            step_addr
            have hinbEq : BitVec.ofNat 64 iNat + nb = BitVec.ofNat 64 (iNat + nb.toNat) := by
              apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
            refine wp_store_o_ml (i := iNat + nb.toNat)
              (by dsimp only [Arg.val]; rw [hinbEq, bv64_mul8_ofNat_eq]) (by omega) hmIn
              fun mRow hmRow => ?_
            step_addr
            rw [wp_jump]
            refine hRecI (BitVec.ofNat 64 nb.toNat) (outXs''.set (iNat + nb.toNat) carry) mRow hltI
              ⟨by simp [hlen''], ?_, hmRow⟩
            rw [show iNat + 1 + nb.toNat = (iNat + nb.toNat) + 1 by omega,
              limbsVal_take_set_succ outXs'' carry (by omega),
              limbsVal_take_succ (by omega : iNat < aXs.length)]
            exact mul_row_finish hMacInv
        · -- Inner 4x dual-carry bottom-tested loop body (state is `(j, carry)`)
          intro Jbrk hJbrk
          exact mulFast_inner_u4_wp hnb4Dvd hnb4Le hnb4Ge4 hnb (by omega)
            hlen' hProdInv hmL hJbrk
      · have hiEqNa : iNat = na.toNat := by omega
        subst hiEqNa
        have hultIF : (BitVec.ofNat 64 na.toNat).ult na = false := by
          rw [BitVec.ult, decide_eq_false_iff_not, hiToNat]; omega
        refine wp_jnz_false hultIF ?_
        step_addr
        have hsumEq : na + nb = BitVec.ofNat 64 (na.toNat + nb.toNat) := by
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
        rw [hsumEq]
        exact bn_trim_tail_wp hTrim hsum64 (by omega) hmL hProdInv fun hLenLe hTakeEq =>
          hQ outXs' mL hlen' (by rw [hlen'] at hLenLe; exact hLenLe) hTakeEq hmL
  · -- Row 0 bottom-tested 4x mul_1_u4 loop body
    intro Jbrk hJbrk
    exact mulFast_row0_u4_wp hnb4Dvd hnb4Ge4 (Nat.le_trans hnb4Le hnb)
      (Nat.le_trans hnb4Le (by omega)) hm hJbrk

end LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum
