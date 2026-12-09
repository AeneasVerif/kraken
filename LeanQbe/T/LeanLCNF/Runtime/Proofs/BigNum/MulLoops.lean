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
meta import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.L2bHelpers

/-!
# Schoolbook `mul_1_u4` + Dual-Carry `addmul_1_u4` WP Proofs (`MulLoops`)

Sub-AST extractions (`mulSmallExpr`, `mulFastExpr`) and WP soundness proofs (`mulSmall_wp`,
`mulFast_wp`) for the general schoolbook branches of `bn_mul` (`1 ≤ na ≤ nb`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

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

private theorem add0_eq {x y : Nat} (h : x = y + 0) : x = y := by rwa [Nat.add_zero] at h

private theorem ne_add_pos {a k : Nat} (hk : 0 < k) : a ≠ a + k :=
  Nat.ne_of_lt (Nat.lt_add_of_pos_right hk)

/-! ## 1. Algebraic Invariant Maintenance & Shared 1× Loop Helpers -/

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

private theorem mul_row0_val {aXs bXs outXs0 : List (BitVec 64)} {nb : Nat} {carry0 : BitVec 64}
    (ha0 : 0 < aXs.length) (hnbO : nb < outXs0.length)
    (hInv0 : limbsVal (outXs0.take nb) + 2 ^ (64 * nb) * carry0.toNat =
      limbsVal (bXs.take nb) * (aXs[0]'ha0).toNat) :
    limbsVal ((outXs0.set nb carry0).take (1 + nb)) =
      limbsVal (aXs.take 1) * limbsVal (bXs.take nb) := by
  have ha1 : aXs.take 1 = [aXs[0]'ha0] := by
    rw [show 1 = 0 + 1 from rfl, List.take_succ_eq_append_getElem ha0]; rfl
  rw [Nat.add_comm 1 nb, limbsVal_take_set_succ outXs0 carry0 hnbO,
    hInv0, ha1, limbsVal_cons, limbsVal_nil, Nat.mul_zero, Nat.add_zero, Nat.mul_comm]

private c0_subexpr! mulRow0StepExpr from mulSmallExpr at
  [ to_load, loadSkip 1, body 0, to_jnz, jnzT ]

private c0_subexpr! mulInnerBodyExpr from mulSmallExpr at
  [ to_load, loadSkip 1, body 0, to_jnz, jnzF, to_store, storeSkip 1
  , to_group, body 0, to_jnz, jnzT, to_load, loadSkip 1, to_group, body 0 ]

/-- Shared Row-0 `1×` `mul_1` step (`j < nb`) for both `mulSmall_wp` and `mulFast_wp`. -/
private theorem mul_row0_step1_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {m0 : Mem 64}
    {out a b nb av0 carry0 : BitVec 64} {aXs bXs outXs outXs0 : List (BitVec 64)}
    {R : Mem 64 → Prop} {J0 : Cont [i64, i64]} {j : Nat}
    (hlt : j < nb.toNat) (hnb : nb.toNat ≤ bXs.length) (hnbOut : nb.toNat ≤ outXs.length)
    (hlen0 : outXs0.length = outXs.length)
    (hInv0 : limbsVal (outXs0.take j) + 2 ^ (64 * j) * carry0.toNat =
      limbsVal (bXs.take j) * av0.toNat)
    (hm0 : (array64 out outXs0 ⋆ (array64 a aXs ⋆ array64 b bXs ⋆ R)) m0)
    (hRec0 : ∀ v' a' m', j + 1 ≤ nb.toNat →
      (a'.length = outXs.length ∧
        limbsVal (a'.take (j + 1)) + 2 ^ (64 * (j + 1)) * v'.toNat =
          limbsVal (bXs.take (j + 1)) * av0.toNat ∧
        (array64 out a' ⋆ (array64 a aXs ⋆ array64 b bXs ⋆ R)) m') →
      J0 (v', BitVec.ofNat 64 j + 1, ()) m') :
    wp Γ Q X (mulRow0StepExpr out b av0 (J0, ()) carry0 (BitVec.ofNat 64 j)) m0 := by
  have hjB : j < bXs.length := Nat.lt_of_lt_of_le hlt hnb
  have hjO : j < outXs0.length := Nat.lt_of_lt_of_le hlt (hlen0.symm ▸ hnbOut)
  unfold mulRow0StepExpr
  step_addr
  refine wp_load_array64_3 (i := j) rfl hjB hm0 ?_
  refine wp_umulw_mk _ _ _ fun lo hi hmul => ?_
  refine wp_addc_mk _ _ _ _ fun s c hadd => ?_
  step_addr
  refine wp_store_array64 (i := j) rfl hjO hm0 fun m1 hm1 => ?_
  refine wp_addc_mk _ _ _ _ fun cy d hcy => ?_
  step_addr
  rw [wp_jump]
  dsimp only [Arg.val, vals]
  rw [← bv64_ofNat_add_ofNat j 1, ← bv64_1]
  refine hRec0 cy (outXs0.set j s) m1 hlt ⟨by simp [hlen0], ?_, hm1⟩
  rw [limbsVal_take_set_succ outXs0 s hjO, limbsVal_take_succ hjB]
  exact mul1_inv_step1 hInv0 (mul1_step1_nat hmul (add0_eq hadd) hcy)

/-- Shared inner `1×` `addmul_1` loop body + carry store for both `mulSmall_wp` and `mulFast_wp`. -/
private theorem mul_inner_1x_body_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {mIn : Mem 64}
    {out a na b nb carry : BitVec 64} {aXs bXs outXs outXs'' : List (BitVec 64)}
    {R : Mem 64 → Prop} {Ji Jj : Cont [i64, i64]} {iNat j : Nat}
    (hltI : iNat < na.toNat) (hjLeIn : j ≤ nb.toNat)
    (hna : na.toNat ≤ aXs.length) (hnb : nb.toNat ≤ bXs.length)
    (hnout : na.toNat + nb.toNat ≤ outXs.length) (hlen'' : outXs''.length = outXs.length)
    (hMacInv : limbsVal (outXs''.take (iNat + nb.toNat)) + 2 ^ (64 * (iNat + j)) * carry.toNat =
      limbsVal (aXs.take iNat) * limbsVal (bXs.take nb.toNat) +
        2 ^ (64 * iNat) *
          (limbsVal (bXs.take j) * (aXs[iNat]'(Nat.lt_of_lt_of_le hltI hna)).toNat))
    (hmIn : (array64 out outXs'' ⋆ (array64 a aXs ⋆ array64 b bXs ⋆ R)) mIn)
    (hRecIn : ∀ (ys : Tup Val [i64, i64]) m', nb.toNat - ys.1.toNat < nb.toNat - j →
      (∃ j' outXs3, j' ≤ nb.toNat ∧ ys.1 = BitVec.ofNat 64 j' ∧ outXs3.length = outXs.length ∧
        limbsVal (outXs3.take (iNat + nb.toNat)) + 2 ^ (64 * (iNat + j')) * ys.2.1.toNat =
          limbsVal (aXs.take iNat) * limbsVal (bXs.take nb.toNat) +
            2 ^ (64 * iNat) *
              (limbsVal (bXs.take j') * (aXs[iNat]'(Nat.lt_of_lt_of_le hltI hna)).toNat) ∧
        (array64 out outXs3 ⋆ (array64 a aXs ⋆ array64 b bXs ⋆ R)) m') →
      Jj ys m')
    (hRecI : ∀ v' a' m', iNat + 1 ≤ na.toNat →
      (a'.length = outXs.length ∧
        limbsVal (a'.take (iNat + 1 + nb.toNat)) =
          limbsVal (aXs.take (iNat + 1)) * limbsVal (bXs.take nb.toNat) ∧
        (array64 out a' ⋆ (array64 a aXs ⋆ array64 b bXs ⋆ R)) m') →
      Ji (v', BitVec.ofNat 64 iNat + 1, ()) m') :
    wp Γ Q X (mulInnerBodyExpr out b nb (Ji, ()) (BitVec.ofNat 64 iNat)
      (aXs[iNat]'(Nat.lt_of_lt_of_le hltI hna)) (out + BitVec.ofNat 64 (8 * iNat))
      (Jj, ()) (BitVec.ofNat 64 j) carry) mIn := by
  have haI : iNat < aXs.length := Nat.lt_of_lt_of_le hltI hna
  have hinbOut : iNat + nb.toNat < outXs.length :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_right hltI _) hnout
  have hjToNatIn : (BitVec.ofNat 64 j).toNat = j :=
    ArrayCursorInv.toNat_ofNat_lt (Nat.lt_of_le_of_lt hjLeIn nb.isLt)
  unfold mulInnerBodyExpr
  step_addr
  by_cases hltJ : j < nb.toNat
  · have hjB : j < bXs.length := Nat.lt_of_lt_of_le hltJ hnb
    have hijO : iNat + j < outXs''.length :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left hltJ _) (Nat.le_of_lt (hlen''.symm ▸ hinbOut))
    have hultJT : (BitVec.ofNat 64 j).ult nb = true := by
      rw [BitVec.ult, decide_eq_true_eq, hjToNatIn]; exact hltJ
    refine wp_jnz_true hultJT ?_
    step_addr
    refine wp_load_array64_3 (i := j) rfl hjB hmIn ?_
    refine wp_umulw_mk _ _ _ fun lo hi hmul => ?_
    refine wp_addc_mk _ _ _ _ fun t0 ox ht0 => ?_
    step_addr
    refine wp_load_array64 (i := iNat + j) rfl hijO hmIn ?_
    refine wp_addc_mk _ _ _ _ fun o0 cx ho0 => ?_
    step_addr
    refine wp_store_array64 (i := iNat + j) rfl hijO hmIn fun m1 hm1 => ?_
    refine wp_addc_mk _ _ _ _ fun c1 d1 hc1 => ?_
    refine wp_addc_mk _ _ _ _ fun c2 d2 hc2 => ?_
    step_addr
    rw [wp_jump]
    dsimp only [Arg.val, vals]
    refine hRecIn (BitVec.ofNat 64 (j + 1), c2, ()) m1 ?_
      ⟨j + 1, outXs''.set (iNat + j) o0, hltJ, rfl, by simp [hlen''], ?_, hm1⟩
    · dsimp only
      rw [ArrayCursorInv.toNat_ofNat_lt (Nat.lt_of_le_of_lt hltJ nb.isLt)]; omega
    · rw [limbsVal_take_succ hjB]
      exact addmul1_inv_step1
        (limbsVal_take_set_of_lt outXs'' o0 (p := iNat + j) (M := iNat + nb.toNat)
          (Nat.add_lt_add_left hltJ _) (Nat.le_of_lt (hlen''.symm ▸ hinbOut)))
        (addmul1_step1_nat hmul (add0_eq ht0) (add0_eq ho0) hc1 hc2)
        hMacInv
  · have hjEqNb : j = nb.toNat := Nat.le_antisymm hjLeIn (Nat.le_of_not_lt hltJ)
    subst hjEqNb
    have hultJF : (BitVec.ofNat 64 nb.toNat).ult nb = false := by
      rw [BitVec.ult, decide_eq_false_iff_not, hjToNatIn]; exact Nat.lt_irrefl _
    refine wp_jnz_false hultJF ?_
    step_addr
    have hinbAddr : out + (BitVec.ofNat 64 iNat + nb) * 8#64 =
        out + BitVec.ofNat 64 (8 * (iNat + nb.toNat)) := by
      conv => lhs; rw [← bv64_ofNat_toNat nb]
      rw [bv64_ofNat_add_ofNat, bv64_ofNat_mul8]
    refine wp_store_array64 (i := iNat + nb.toNat) hinbAddr (hlen''.symm ▸ hinbOut) hmIn
      fun mRow hmRow => ?_
    step_addr
    rw [wp_jump]
    dsimp only [Arg.val, vals]
    rw [← bv64_ofNat_add_ofNat iNat 1, ← bv64_1]
    refine hRecI (BitVec.ofNat 64 nb.toNat) (outXs''.set (iNat + nb.toNat) carry) mRow hltI
      ⟨by simp [hlen''], ?_, hmRow⟩
    rw [show iNat + 1 + nb.toNat = (iNat + nb.toNat) + 1 by omega,
      limbsVal_take_set_succ outXs'' carry (hlen''.symm ▸ hinbOut),
      limbsVal_take_succ haI]
    exact mul_row_finish hMacInv

/-! ## 2. Small `nb < 4` Schoolbook Branch (`mulSmall_wp`) -/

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
  -- Keep `a0`, `na0`, `b0`, `nb0` in the signature for callers passing them by name (`bn_mul`).
  let _ := a0; let _ := na0; let _ := b0; let _ := nb0
  have ha0 : 0 < aXs.length := Nat.lt_of_lt_of_le hnaPos hna
  have hnbLtOut : nb.toNat < outXs.length :=
    Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_left hnaPos) hnout
  unfold mulSmallExpr
  step_addr
  refine wp_load_array64_2r (i := 0) rfl ha0 hm ?_
  let av0 := aXs[0]'ha0
  refine wp_pair_up_loop 0 nb.toNat nb.isLt (α := List (BitVec 64))
    (fun j carry0 outXs0 m0 => outXs0.length = outXs.length ∧
      limbsVal (outXs0.take j) + 2 ^ (64 * j) * carry0.toNat =
        limbsVal (bXs.take j) * av0.toNat ∧
      (array64 out outXs0 ⋆ (array64 a aXs ⋆ array64 b bXs ⋆ R)) m0)
    (fun J0 hJ0 => by
      rw [wp_jump]
      exact hJ0 0#64 outXs m (Nat.zero_le _) ⟨rfl, by simp, hm⟩)
    ?_
  intro J0 j carry0 outXs0 m0 hjLe _ hjToNat ⟨hlen0, hInv0, hm0⟩ hRec0
  step_addr
  by_cases hlt : j < nb.toNat
  · have hultT : (BitVec.ofNat 64 j).ult nb = true := by
      rw [BitVec.ult, decide_eq_true_eq, hjToNat]; exact hlt
    refine wp_jnz_true hultT ?_
    exact mul_row0_step1_wp hlt hnb (Nat.le_of_lt hnbLtOut) hlen0 hInv0 hm0 hRec0
  · have hjEq : j = nb.toNat := Nat.le_antisymm hjLe (Nat.le_of_not_lt hlt)
    subst hjEq
    have hultF : (BitVec.ofNat 64 nb.toNat).ult nb = false := by
      rw [BitVec.ult, decide_eq_false_iff_not, hjToNat]; exact Nat.lt_irrefl _
    refine wp_jnz_false hultF ?_
    step_addr
    refine wp_store_array64 (i := nb.toNat) (by dsimp only [Arg.val]; rw [bv64_mul8_eq_r])
      (hlen0.symm ▸ hnbLtOut) hm0 fun mR0 hmR0 => ?_
    refine wp_pair_up_loop 1 na.toNat na.isLt (α := List (BitVec 64))
      (fun iNat _ outXs' mL => outXs'.length = outXs.length ∧
        limbsVal (outXs'.take (iNat + nb.toNat)) =
          limbsVal (aXs.take iNat) * limbsVal (bXs.take nb.toNat) ∧
        (array64 out outXs' ⋆ (array64 a aXs ⋆ array64 b bXs ⋆ R)) mL)
      (fun Ji hJi => by
        rw [wp_jump]
        exact hJi (BitVec.ofNat 64 nb.toNat) (outXs0.set nb.toNat carry0) mR0 hnaPos
          ⟨by simp [hlen0], mul_row0_val ha0 (hlen0.symm ▸ hnbLtOut) hInv0, hmR0⟩)
      ?_
    intro Ji iNat jDead outXs' mL hiLe _ hiToNat ⟨hlen', hProdInv, hmL⟩ hRecI
    step_addr
    by_cases hltI : iNat < na.toNat
    · have hultIT : (BitVec.ofNat 64 iNat).ult na = true := by
        rw [BitVec.ult, decide_eq_true_eq, hiToNat]; exact hltI
      refine wp_jnz_true hultIT ?_
      step_addr
      refine wp_load_array64_2r (i := iNat) rfl (Nat.lt_of_lt_of_le hltI hna) hmL ?_
      step_addr
      let ai := aXs[iNat]'(Nat.lt_of_lt_of_le hltI hna)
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
      have hjToNatIn : (BitVec.ofNat 64 j).toNat = j :=
        ArrayCursorInv.toNat_ofNat_lt (Nat.lt_of_le_of_lt hjLeIn nb.isLt)
      dsimp only [Blocks.get_here]
      exact mul_inner_1x_body_wp hltI hjLeIn hna hnb hnout hlen'' hMacInv hmIn
        (fun ys m' hltμ hInv => hRecIn ys m' (by dsimp only; rwa [hjToNatIn]) hInv) hRecI
    · have hiEqNa : iNat = na.toNat := Nat.le_antisymm hiLe (Nat.le_of_not_lt hltI)
      subst hiEqNa
      have hultIF : (BitVec.ofNat 64 na.toNat).ult na = false := by
        rw [BitVec.ult, decide_eq_false_iff_not, hiToNat]; exact Nat.lt_irrefl _
      refine wp_jnz_false hultIF ?_
      step_addr
      rw [show na + nb = BitVec.ofNat 64 (na.toNat + nb.toNat) by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]]
      exact bn_trim_tail_wp hTrim hsum64 (hlen'.symm ▸ hnout) hmL hProdInv fun hLenLe hTakeEq =>
        hQ outXs' mL hlen' (hlen' ▸ hLenLe) hTakeEq hmL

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
      exact hJl (0#64, 0#64, ()) m
        ⟨0, outXs, Nat.lt_of_lt_of_le (by decide) hnb4Ge4, rfl, rfl, rfl, by simp, hm⟩)
    ?_
  rintro Jl ⟨carry0, jBv, ⟨⟩⟩ m0 ⟨jNat, outXs0, hjLt, hjDvd, hjEq, hlen0, hInv0, hm0⟩ hRec4
  dsimp only at hjEq; subst hjEq
  have hj4Le : jNat + 4 ≤ nb4 := by omega
  have hj4Lt64 : jNat + 4 < 2 ^ 64 := Nat.lt_of_le_of_lt hj4Le nb4Bv.isLt
  have hjToNat : (BitVec.ofNat 64 jNat).toNat = jNat :=
    ArrayCursorInv.toNat_ofNat_lt (Nat.lt_trans hjLt nb4Bv.isLt)
  have hb3 : jNat + 3 < bXs.length :=
    Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_trans hj4Le hnb4B)
  have ho3 : jNat + 3 < outXs0.length :=
    Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_trans hj4Le (hlen0.symm ▸ hnb4O))
  dsimp only [Blocks.get_here]
  refine wp_jnz_true rfl ?_
  step_addr; refine wp_load_array64_3 (i := jNat) rfl (idx0_lt_of_add3 hb3) hm0 ?_
  refine wp_umulw_mk _ _ _ fun l0 h0 hm0' => ?_
  refine wp_addc_mk _ _ _ _ fun s0 c0 ha0 => ?_
  step_addr; refine wp_store_array64 (i := jNat) rfl (idx0_lt_of_add3 ho3) hm0 fun m1 hm1 => ?_
  step_addr; refine wp_load_array64_3 (i := jNat + 1) rfl (idx_lt_of_add3 hb3) hm1 ?_
  refine wp_umulw_mk _ _ _ fun l1 h1 hm1' => ?_
  refine wp_addc_mk _ _ _ _ fun s1 c1 ha1 => ?_
  step_addr
  refine wp_store_array64 (i := jNat + 1) rfl
    (by rw [List.length_set]; exact idx_lt_of_add3 ho3) hm1 fun m2 hm2 => ?_
  step_addr; refine wp_load_array64_3 (i := jNat + 2) rfl (idx_lt_of_add3 hb3) hm2 ?_
  refine wp_umulw_mk _ _ _ fun l2 h2 hm2' => ?_
  refine wp_addc_mk _ _ _ _ fun s2 c2 ha2 => ?_
  step_addr
  refine wp_store_array64 (i := jNat + 2) rfl
    (by simp only [List.length_set]; exact idx_lt_of_add3 ho3) hm2 fun m3 hm3 => ?_
  step_addr; refine wp_load_array64_3 (i := jNat + 3) rfl hb3 hm3 ?_
  refine wp_umulw_mk _ _ _ fun l3 h3 hm3' => ?_
  refine wp_addc_mk _ _ _ _ fun s3 c3 ha3 => ?_
  step_addr
  refine wp_store_array64 (i := jNat + 3) rfl
    (by simp only [List.length_set]; exact ho3) hm3 fun m4 hm4 => ?_
  refine wp_addc_mk _ _ _ _ fun cy d hcy => ?_
  have hInvNext :
      limbsVal (((((outXs0.set jNat s0).set (jNat + 1) s1).set (jNat + 2) s2).set
        (jNat + 3) s3).take (jNat + 4)) + 2 ^ (64 * (jNat + 4)) * cy.toNat =
        limbsVal (bXs.take (jNat + 4)) * av0.toNat := by
    rw [limbsVal_set4_take outXs0 s0 s1 s2 s3 (Nat.succ_le_of_lt ho3),
      limbsVal_take_add4 bXs (Nat.succ_le_of_lt hb3)]
    exact mul1_inv_step4 hInv0
      (mul1_step4_nat hm0' hm1' hm2' hm3' (add0_eq ha0) ha1 ha2 ha3 hcy)
  step_addr
  by_cases hDone : jNat + 4 = nb4Bv.toNat
  · have hgeBool : nb4Bv.ule (BitVec.ofNat 64 (jNat + 4)) = true := by
      rw [BitVec.ule, decide_eq_true_eq, ArrayCursorInv.toNat_ofNat_lt hj4Lt64, hDone]
      exact Nat.le_refl _
    refine wp_jnz_true hgeBool ?_
    rw [wp_jump]
    exact hJbrk (cy, BitVec.ofNat 64 (jNat + 4), ()) m4
      ⟨_, by rw [hDone], by simp [hlen0], by rw [← hDone]; exact hInvNext, hm4⟩
  · have hltNext : jNat + 4 < nb4 := Nat.lt_of_le_of_ne hj4Le hDone
    have hgeBool : nb4Bv.ule (BitVec.ofNat 64 (jNat + 4)) = false := by
      rw [BitVec.ule, decide_eq_false_iff_not, ArrayCursorInv.toNat_ofNat_lt hj4Lt64]
      exact Nat.not_le_of_gt hltNext
    refine wp_jnz_false hgeBool ?_
    rw [wp_jump]
    refine hRec4 (cy, BitVec.ofNat 64 (jNat + 4), ()) m4 ?_
      ⟨jNat + 4, _, hltNext, by omega, rfl, by simp [hlen0], hInvNext, hm4⟩
    show nb4 - (BitVec.ofNat 64 (jNat + 4)).toNat < nb4 - (BitVec.ofNat 64 jNat).toNat
    rw [hjToNat, ArrayCursorInv.toNat_ofNat_lt hj4Lt64]; omega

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
    wp Γ Q X (mulFastInnerU4Expr b nb4Bv ai (out + BitVec.ofNat 64 (8 * iNat)) Jbrk) mL := by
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
        ⟨0, outXs', Nat.lt_of_lt_of_le (by decide) hnb4Ge4, rfl, rfl, hlen',
          by simp [hProdInv], hmL⟩)
    ?_
  rintro Jl ⟨jBv, carry, ⟨⟩⟩ mIn ⟨jNat, outXs'', hjLt, hjDvd, hjEq, hlen'', hMacInv, hmIn⟩ hRec4
  dsimp only at hjEq; subst hjEq
  have hj4Le : jNat + 4 ≤ nb4 := by omega
  have hj4Lt64 : jNat + 4 < 2 ^ 64 := Nat.lt_of_le_of_lt hj4Le nb4Bv.isLt
  have hjToNat : (BitVec.ofNat 64 jNat).toNat = jNat :=
    ArrayCursorInv.toNat_ofNat_lt (Nat.lt_trans hjLt nb4Bv.isLt)
  have hb3 : jNat + 3 < bXs.length :=
    Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_trans hj4Le (Nat.le_trans hnb4Le hnbB))
  have hij4Le : iNat + jNat + 4 ≤ iNat + nbNat := by
    rw [Nat.add_assoc]; exact Nat.add_le_add_left (Nat.le_trans hj4Le hnb4Le) iNat
  have hoBound3 : iNat + jNat + 3 < outXs''.length :=
    Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_trans hij4Le (hlen''.symm ▸ houtBound))
  dsimp only [Blocks.get_here]
  refine wp_jnz_true rfl ?_
  step_addr; refine wp_load_array64_3 (i := jNat) rfl (idx0_lt_of_add3 hb3) hmIn ?_
  refine wp_umulw_mk _ _ _ fun l0 h0 hm0 => ?_
  refine wp_addc_mk _ _ _ _ fun t0 ox0 ht0 => ?_
  step_addr; refine wp_load_array64 (i := iNat + jNat) rfl (idx0_lt_of_add3 hoBound3) hmIn ?_
  refine wp_addc_mk _ _ _ _ fun o0 cx0 ha0_o => ?_
  step_addr
  refine wp_store_array64 (i := iNat + jNat) rfl (idx0_lt_of_add3 hoBound3) hmIn fun m1 hm1 => ?_
  step_addr; refine wp_load_array64_3 (i := jNat + 1) rfl (idx_lt_of_add3 hb3) hm1 ?_
  refine wp_umulw_mk _ _ _ fun l1 h1 hm1' => ?_
  refine wp_addc_mk _ _ _ _ fun t1 ox1 ht1 => ?_
  step_addr
  refine wp_load_array64 (i := iNat + jNat + 1) rfl
    (by rw [List.length_set]; exact idx_lt_of_add3 hoBound3) hm1 ?_
  refine wp_addc_mk _ _ _ _ fun o1 cx1 ha1_o => ?_
  step_addr
  refine wp_store_array64 (i := iNat + jNat + 1) rfl
    (by rw [List.length_set]; exact idx_lt_of_add3 hoBound3) hm1 fun m2 hm2 => ?_
  step_addr; refine wp_load_array64_3 (i := jNat + 2) rfl (idx_lt_of_add3 hb3) hm2 ?_
  refine wp_umulw_mk _ _ _ fun l2 h2 hm2' => ?_
  refine wp_addc_mk _ _ _ _ fun t2 ox2 ht2 => ?_
  step_addr
  refine wp_load_array64 (i := iNat + jNat + 2) rfl
    (by simp only [List.length_set]; exact idx_lt_of_add3 hoBound3) hm2 ?_
  refine wp_addc_mk _ _ _ _ fun o2 cx2 ha2_o => ?_
  step_addr
  refine wp_store_array64 (i := iNat + jNat + 2) rfl
    (by simp only [List.length_set]; exact idx_lt_of_add3 hoBound3) hm2 fun m3 hm3 => ?_
  step_addr; refine wp_load_array64_3 (i := jNat + 3) rfl hb3 hm3 ?_
  refine wp_umulw_mk _ _ _ fun l3 h3 hm3' => ?_
  refine wp_addc_mk _ _ _ _ fun t3 ox3 ht3 => ?_
  step_addr
  refine wp_load_array64 (i := iNat + jNat + 3) rfl
    (by simp only [List.length_set]; exact hoBound3) hm3 ?_
  refine wp_addc_mk _ _ _ _ fun o3 cx3 ha3_o => ?_
  step_addr
  refine wp_store_array64 (i := iNat + jNat + 3) rfl
    (by simp only [List.length_set]; exact hoBound3) hm3 fun m4 hm4 => ?_
  -- Final carry merge
  refine wp_addc_mk _ _ _ _ fun c1 d1 hc1 => ?_
  refine wp_addc_mk _ _ _ _ fun c2 d2 hc2 => ?_
  rw [List.getElem_set_ne (ne_add_pos (k := 1) (by decide))] at ha1_o
  rw [List.getElem_set_ne (ne_add_pos (k := 1) (by decide)),
    List.getElem_set_ne (ne_add_pos (k := 2) (by decide))] at ha2_o
  rw [List.getElem_set_ne (ne_add_pos (k := 1) (by decide)),
    List.getElem_set_ne (ne_add_pos (k := 2) (by decide)),
    List.getElem_set_ne (ne_add_pos (k := 3) (by decide))] at ha3_o
  dsimp only [Arg.val] at ha1_o ha2_o ha3_o
  have hMacNext :
      limbsVal (((((outXs''.set (iNat + jNat) o0).set (iNat + jNat + 1) o1).set
        (iNat + jNat + 2) o2).set (iNat + jNat + 3) o3).take (iNat + nbNat)) +
        2 ^ (64 * (iNat + (jNat + 4))) * c2.toNat =
      limbsVal (aXs.take iNat) * limbsVal (bXs.take nbNat) +
        2 ^ (64 * iNat) * (limbsVal (bXs.take (jNat + 4)) * ai.toNat) := by
    rw [limbsVal_take_add4 bXs (Nat.succ_le_of_lt hb3)]
    exact addmul1_inv_step4
      (limbsVal_set4_window outXs'' o0 o1 o2 o3 (i := iNat + jNat) (M := iNat + nbNat)
        hij4Le (hlen''.symm ▸ houtBound))
      (addmul1_step4_nat hm0 hm1' hm2' hm3'
        (add0_eq ht0) (add0_eq ha0_o) ht1 ha1_o ht2 ha2_o ht3 ha3_o hc1 hc2)
      hMacInv
  step_addr
  by_cases hDone : jNat + 4 = nb4Bv.toNat
  · have hgeBool : nb4Bv.ule (BitVec.ofNat 64 (jNat + 4)) = true := by
      rw [BitVec.ule, decide_eq_true_eq, ArrayCursorInv.toNat_ofNat_lt hj4Lt64, hDone]
      exact Nat.le_refl _
    refine wp_jnz_true hgeBool ?_
    rw [wp_jump]
    exact hJbrk (BitVec.ofNat 64 (jNat + 4), c2, ()) m4
      ⟨_, by rw [hDone], by simp [hlen''], by rw [← hDone]; exact hMacNext, hm4⟩
  · have hltNext : jNat + 4 < nb4 := Nat.lt_of_le_of_ne hj4Le hDone
    have hgeBool : nb4Bv.ule (BitVec.ofNat 64 (jNat + 4)) = false := by
      rw [BitVec.ule, decide_eq_false_iff_not, ArrayCursorInv.toNat_ofNat_lt hj4Lt64]
      exact Nat.not_le_of_gt hltNext
    refine wp_jnz_false hgeBool ?_
    rw [wp_jump]
    refine hRec4 (BitVec.ofNat 64 (jNat + 4), c2, ()) m4 ?_
      ⟨jNat + 4, _, hltNext, by omega, rfl, by simp [hlen''], hMacNext, hm4⟩
    show nb4 - (BitVec.ofNat 64 (jNat + 4)).toNat < nb4 - (BitVec.ofNat 64 jNat).toNat
    rw [hjToNat, ArrayCursorInv.toNat_ofNat_lt hj4Lt64]; omega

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
  -- Keep `a0`, `na0`, `b0`, `nb0` in the signature for callers passing them by name (`bn_mul`).
  let _ := a0; let _ := na0; let _ := b0; let _ := nb0
  have ha0 : 0 < aXs.length := Nat.lt_of_lt_of_le hnaPos hna
  have hnbLtOut : nb.toNat < outXs.length :=
    Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_left hnaPos) hnout
  unfold mulFastExpr
  step_addr
  let nb4Bv := nb &&& 0xfffffffffffffffc#64
  let nb4 := nb4Bv.toNat
  have hnb4Eq : nb4 = nb.toNat - nb.toNat % 4 := bv64_and_neg4_toNat nb
  have hnb4Dvd : nb4 % 4 = 0 := by omega
  have hnb4Le : nb4 ≤ nb.toNat := by omega
  have hnb4Ge4 : 4 ≤ nb4 := by omega
  refine wp_load_array64_2r (i := 0) rfl ha0 hm ?_
  let av0 := aXs[0]'ha0
  refine wp_join_tup _ _
    (fun p mPost4 => ∃ outXs4, p.2.1 = BitVec.ofNat 64 nb4 ∧ outXs4.length = outXs.length ∧
      limbsVal (outXs4.take nb4) + 2 ^ (64 * nb4) * p.1.toNat =
        limbsVal (bXs.take nb4) * av0.toNat ∧
      (array64 out outXs4 ⋆ (array64 a aXs ⋆ array64 b bXs ⋆ R)) mPost4)
    ?_ ?_
  · rintro ⟨carry4, j4Bv, ⟨⟩⟩ mPost4 ⟨outXs4, hj4Eq, hlen4, hInv4, hm4⟩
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
    intro J0 j carry0 outXs0 m0 hjLe _ hjToNat ⟨hlen0, hInv0, hm0⟩ hRec0
    step_addr
    by_cases hlt : j < nb.toNat
    · have hultT : (BitVec.ofNat 64 j).ult nb = true := by
        rw [BitVec.ult, decide_eq_true_eq, hjToNat]; exact hlt
      refine wp_jnz_true hultT ?_
      exact mul_row0_step1_wp hlt hnb (Nat.le_of_lt hnbLtOut) hlen0 hInv0 hm0 hRec0
    · have hjEq : j = nb.toNat := Nat.le_antisymm hjLe (Nat.le_of_not_lt hlt)
      subst hjEq
      have hultF : (BitVec.ofNat 64 nb.toNat).ult nb = false := by
        rw [BitVec.ult, decide_eq_false_iff_not, hjToNat]; exact Nat.lt_irrefl _
      refine wp_jnz_false hultF ?_
      step_addr
      refine wp_store_array64 (i := nb.toNat) (by dsimp only [Arg.val]; rw [bv64_mul8_eq_r])
        (hlen0.symm ▸ hnbLtOut) hm0 fun mR0 hmR0 => ?_
      refine wp_pair_up_loop 1 na.toNat na.isLt (α := List (BitVec 64))
        (fun iNat _ outXs' mL => outXs'.length = outXs.length ∧
          limbsVal (outXs'.take (iNat + nb.toNat)) =
            limbsVal (aXs.take iNat) * limbsVal (bXs.take nb.toNat) ∧
          (array64 out outXs' ⋆ (array64 a aXs ⋆ array64 b bXs ⋆ R)) mL)
        (fun Ji hJi => by
          rw [wp_jump]
          exact hJi (BitVec.ofNat 64 nb.toNat) (outXs0.set nb.toNat carry0) mR0 hnaPos
            ⟨by simp [hlen0], mul_row0_val ha0 (hlen0.symm ▸ hnbLtOut) hInv0, hmR0⟩)
        ?_
      intro Ji iNat jDead outXs' mL hiLe _ hiToNat ⟨hlen', hProdInv, hmL⟩ hRecI
      step_addr
      by_cases hltI : iNat < na.toNat
      · have hultIT : (BitVec.ofNat 64 iNat).ult na = true := by
          rw [BitVec.ult, decide_eq_true_eq, hiToNat]; exact hltI
        refine wp_jnz_true hultIT ?_
        step_addr
        refine wp_load_array64_2r (i := iNat) rfl (Nat.lt_of_lt_of_le hltI hna) hmL ?_
        step_addr
        let ai := aXs[iNat]'(Nat.lt_of_lt_of_le hltI hna)
        refine wp_join_tup _ _
          (fun p mPostIn4 => ∃ outXsIn4, p.1 = BitVec.ofNat 64 nb4 ∧
            outXsIn4.length = outXs.length ∧
            limbsVal (outXsIn4.take (iNat + nb.toNat)) +
                2 ^ (64 * (iNat + nb4)) * p.2.1.toNat =
              limbsVal (aXs.take iNat) * limbsVal (bXs.take nb.toNat) +
                2 ^ (64 * iNat) * (limbsVal (bXs.take nb4) * ai.toNat) ∧
            (array64 out outXsIn4 ⋆ (array64 a aXs ⋆ array64 b bXs ⋆ R)) mPostIn4)
          ?_ ?_
        · rintro ⟨jIn4Bv, carryIn4, ⟨⟩⟩ mPostIn4 ⟨outXsIn4, hjIn4Eq, hlenIn4, hMacIn4, hmIn4⟩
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
          have hjToNatIn : (BitVec.ofNat 64 j).toNat = j :=
            ArrayCursorInv.toNat_ofNat_lt (Nat.lt_of_le_of_lt hjLeIn nb.isLt)
          dsimp only [Blocks.get_here]
          exact mul_inner_1x_body_wp hltI hjLeIn hna hnb hnout hlen'' hMacInv hmIn
            (fun ys m' hltμ hInv => hRecIn ys m' (by dsimp only; rwa [hjToNatIn]) hInv) hRecI
        · intro Jbrk hJbrk
          exact mulFast_inner_u4_wp hnb4Dvd hnb4Le hnb4Ge4 hnb
            (Nat.le_trans (Nat.add_le_add_right (Nat.le_of_lt hltI) _) hnout)
            hlen' hProdInv hmL hJbrk
      · have hiEqNa : iNat = na.toNat := Nat.le_antisymm hiLe (Nat.le_of_not_lt hltI)
        subst hiEqNa
        have hultIF : (BitVec.ofNat 64 na.toNat).ult na = false := by
          rw [BitVec.ult, decide_eq_false_iff_not, hiToNat]; exact Nat.lt_irrefl _
        refine wp_jnz_false hultIF ?_
        step_addr
        rw [show na + nb = BitVec.ofNat 64 (na.toNat + nb.toNat) by
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]]
        exact bn_trim_tail_wp hTrim hsum64 (hlen'.symm ▸ hnout) hmL hProdInv fun hLenLe hTakeEq =>
          hQ outXs' mL hlen' (hlen' ▸ hLenLe) hTakeEq hmL
  · intro Jbrk hJbrk
    exact mulFast_row0_u4_wp hnb4Dvd hnb4Ge4 (Nat.le_trans hnb4Le hnb)
      (Nat.le_trans hnb4Le (Nat.le_of_lt hnbLtOut)) hm hJbrk

end LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum
