/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.LcnfC0BigNum
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_add_one
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_trim
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.L2bHelpers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNum
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNumMath
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.ProofKit
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# WP Soundness Proof for `bn_add_one` (`Runtime.Proofs.BigNum.bn_add_one`)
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

private theorem bn_add_one_exit {Γ : Env} (hTrim : Γ.Has "bn_trim" bnTrimSpec)
    {a na out : BitVec 64} {mPost : Mem 64} {Q : Post [i64]} {X : XPost}
    {aXs outXs outXs' : List (BitVec 64)} {R : Mem 64 → Prop} {carry : Bool} (vEnd : BitVec 64)
    (hna1Lt : na.toNat + 1 < 2 ^ 64) (hnout : na.toNat + 1 ≤ outXs.length)
    (hlenOut' : outXs'.length = outXs.length)
    (hSumInv : limbsVal (outXs'.take na.toNat) + (if carry then 1 else 0) * 2 ^ (64 * na.toNat) =
      limbsVal (aXs.take na.toNat) + 1)
    (hvEnd : vEnd.toNat = if carry then 1 else 0)
    (hmPost : (array64 out (outXs'.set na.toNat vEnd) ⋆ (array64 a aXs ⋆ R)) mPost)
    (hQ : ∀ outXs' m', outXs'.length = outXs.length →
      limbLenNat (limbsVal (aXs.take na.toNat) + 1) ≤ outXs.length →
      limbsVal (outXs'.take (limbLenNat (limbsVal (aXs.take na.toNat) + 1))) =
        limbsVal (aXs.take na.toNat) + 1 →
      (array64 a aXs ⋆ array64 out outXs' ⋆ R) m' →
      Q (BitVec.ofNat 64 (limbLenNat (limbsVal (aXs.take na.toNat) + 1)), ()) m') :
    wp Γ Q X
      (Expr.call (V := Val) (L := Cont) (rs := [i64]) (as := [i64, i64]) (bs := [i64]) "bn_trim"
        (Arg.var out, Arg.var ((na + 1 : BitVec 64), ()).fst, ()) fun p =>
        Expr.ret (Arg.var p.fst, ()))
      mPost := by
  have hSumFinal : limbsVal ((outXs'.set na.toNat vEnd).take (na.toNat + 1)) =
      limbsVal (aXs.take na.toNat) + 1 := by
    rw [limbsVal_take_set_succ outXs' _ (by omega), ← hSumInv, hvEnd,
      Nat.mul_comm (2 ^ (64 * na.toNat))]
  dsimp only
  rw [show na + 1 = BitVec.ofNat 64 (na.toNat + 1) from by
    apply BitVec.eq_of_toNat_eq; c0_bv_omega]
  exact bn_trim_tail_wp hTrim hna1Lt (by simp [hlenOut']; omega) hmPost hSumFinal
    fun hLenLe hTakeEq =>
      hQ (outXs'.set na.toNat vEnd) mPost (by simpa using hlenOut')
        (by rw [List.length_set, hlenOut'] at hLenLe; exact hLenLe)
        hTakeEq (sep_unpick2_3 hmPost)

/-- WP soundness proof for `bn_add_one` against `bnAddOneSpec`. -/
public theorem bn_add_one_wp (Γ : Env) (hTrim : Γ.Has "bn_trim" bnTrimSpec) :
    ∀ xs m Q X, bnAddOneSpec xs m Q X → Func.wp Γ bn_add_one_body xs m Q X := by
  intro ⟨a, na, out, ⟨⟩⟩ m Q X ⟨aXs, outXs, R, hna, hnout, hna1Lt, hm, hQ⟩
  have haLenMax : aXs.length ≤ 2 ^ 61 := array64_length_le_pow61 (sep_cast hm (sep_assoc _ _ _))
  have hoLenMax : outXs.length ≤ 2 ^ 61 := array64_length_le_pow61 (sep_pick2_3 hm)
  unfold Func.wp bn_add_one_body
  refine wp_pair_up_loop 0 na.toNat na.isLt (α := List (BitVec 64))
    (fun i carry outXs' mL => outXs'.length = outXs.length ∧
      limbsVal (outXs'.take i) + (if carry then 1 else 0) * 2 ^ (64 * i) =
        limbsVal (aXs.take i) + 1 ∧
      (array64 out outXs' ⋆ (array64 a aXs ⋆ R)) mL)
    (fun J hJ => by
      sym =>
        fsteps
        tactic =>
          exact hJ true outXs m (Nat.zero_le _)
            ⟨rfl, by rw [limbsVal_take_zero]; rfl, sep_pick2_3 hm⟩)
    ?_
  intro J i carry outXs' mL hiLe hiLt64 hiToNat ⟨hlenOut', hSumInv, hmL⟩ hRec
  simp only [Blocks.get]
  sym =>
    fsteps
    · tactic =>
        have hlt : i < na.toNat := by c0_bv_omega
        have hi8 : (BitVec.ofNat 64 i * 8#64).toNat / 8 = i := by
          rw [bv64_mul8_toNat, hiToNat, Nat.mod_eq_of_lt (by omega),
            Nat.mul_div_right _ (by decide)]
        let va := aXs[i]'(Nat.lt_of_lt_of_le hlt hna)
        let s := va + 0#64 + BitVec.ofNat 64 (Bool.toNat carry)
        rename_i mPost pk hpk_eq hpkLen hmPost
        rw [hpk_eq] at hmPost
        simp only [hi8] at hmPost ⊢
        rw [show BitVec.toNat 0 = 0 from rfl]
        refine hRec _ (outXs'.set i s) mPost hlt ⟨by simp [hlenOut'], ?_, hmPost⟩
        rw [limbsVal_take_set_succ outXs' s (by omega),
          limbsVal_take_succ (Nat.lt_of_lt_of_le hlt hna)]
        have hstep := addc_limbs_step hSumInv (bv64_addc_eq va 0#64 carry)
        rwa [show (0#64 : BitVec 64).toNat = 0 from rfl, Nat.mul_zero, Nat.add_zero] at hstep
    · tactic =>
        have hiEq : i = na.toNat := by c0_bv_omega
        subst hiEq
        have hna8 : (na * 8#64).toNat / 8 = na.toNat := by
          rw [bv64_mul8_toNat, Nat.mod_eq_of_lt (by omega), Nat.mul_div_right _ (by decide)]
        rename_i mPost pk hpk_eq hpkLen hmPost
        rw [hpk_eq, hna8] at hmPost
        have hct : carry = true := by assumption
        exact bn_add_one_exit hTrim 1#64 hna1Lt hnout hlenOut' hSumInv
          (by simp [hct]) hmPost hQ
    · tactic =>
        have hiEq : i = na.toNat := by c0_bv_omega
        subst hiEq
        have hna8 : (na * 8#64).toNat / 8 = na.toNat := by
          rw [bv64_mul8_toNat, Nat.mod_eq_of_lt (by omega), Nat.mul_div_right _ (by decide)]
        rename_i mPost pk hpk_eq hpkLen hmPost
        rw [hpk_eq, hna8] at hmPost
        have hcf : carry = false := by assumption
        exact bn_add_one_exit hTrim 0#64 hna1Lt hnout hlenOut' hSumInv
          (by simp [hcf]) hmPost hQ

end LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum
