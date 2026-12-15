/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
public import LeanQbe.T.LeanLCNF.LcnfC0BigNum
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.LimbHelpers
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.BvBits
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.GrindAttr

/-!
# WP Soundness Proof for `bn_copy` (`Runtime.Proofs.BigNum.bn_copy`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.BvBits
open LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum

/-- `Γ`-parametric WP soundness proof for `bn_copy` against `bnCopySpec`. -/
public theorem bn_copy_wp (Γ : Env) :
    ∀ xs m Q X, bnCopySpec xs m Q X → Func.wp Γ bn_copy.body xs m Q X := by
  rintro ⟨dst, src, n, ⟨⟩⟩ m Q X ⟨dstXs, srcXs, R, hndst, hnsrc, hm, hQ⟩
  have hlenDst : dstXs.length ≤ 2 ^ 61 :=
    array64_length_le_pow61 (by rw [← Std.ExtHashMap.sep_assoc]; exact hm)
  dsimp only [Func.wp, bn_copy, bn_copy_body]
  refine wp_while_record (α := Nat × List (BitVec 64))
    (fun q => (BitVec.ofNat 64 q.1, ()))
    (fun q => n.toNat - q.1)
    (fun q => q.1 ≤ n.toNat ∧ q.2.length = dstXs.length ∧ q.2 = srcXs.take q.1 ++ dstXs.drop q.1)
    (fun q => array64 dst q.2) (array64 src srcXs ⋆ R) ?_ ?_
  · intro Js hJs
    sym =>
      fsteps
      ftactic =>
        exact hJs (0, dstXs) m ⟨Nat.zero_le _, rfl, rfl⟩
          (by rw [← Std.ExtHashMap.sep_assoc]; exact hm)
  · rintro Js ⟨idx, xs⟩ mL ⟨hidxLe, hlenEq, hxsEq⟩ hmL hRec
    dsimp only at hidxLe hlenEq hxsEq hmL ⊢
    have hlt64 : idx < 2 ^ 64 := Nat.lt_of_le_of_lt hidxLe n.isLt
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hiLt : idx < n.toNat := by wnf_omega
          have hlt61 : idx < 2 ^ 61 := by omega
          have hsrc : (BitVec.ofNat 64 idx).toNat < srcXs.length := by
            rw [bv_toNat_ofNat_lt hlt64]; omega
          have hdst : (BitVec.ofNat 64 idx).toNat < xs.length := by
            rw [bv_toNat_ofNat_lt hlt64]; omega
          sym =>
            fsteps
            ftactic =>
              rename_i mPost pk hpk _ hmPost
              subst hpk
              simp only [bv64_mul8_toNat_div8 hlt61] at hmPost
              rw [bv_ofNat_add_one]
              refine hRec (idx + 1, xs.set idx srcXs[idx]) _ (by omega)
                ⟨hiLt, by simp [hlenEq],
                  by dsimp only; rw [hxsEq, replacePrefix_set (by omega) (by omega)]⟩
                (fperm!% hmPost)
      · ftactic =>
          have hDone : idx = n.toNat := by wnf_omega
          rw [hDone] at hxsEq
          rw [hxsEq] at hmL
          rw [Std.ExtHashMap.sep_assoc]; exact hmL

end LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum
