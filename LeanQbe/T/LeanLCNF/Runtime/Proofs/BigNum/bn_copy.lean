/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_copy
public import LeanQbe.T.LeanLCNF.LcnfC0BigNum
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.LimbHelpers
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ProofKit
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
open LeanQbe.T.ProofKit
open LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum

/-- `Γ`-parametric WP soundness proof for `bn_copy` against `bnCopySpec`. -/
public theorem bn_copy_wp (Γ : Env) :
    ∀ xs m Q X, bnCopySpec xs m Q X → Func.wp Γ bn_copy.body xs m Q X := by
  rintro ⟨dst, src, n, ⟨⟩⟩ m Q X ⟨dstXs, srcXs, R, hndst, hnsrc, hm, hQ⟩
  have hlenDst : dstXs.length ≤ 2 ^ 61 :=
    array64_length_le_pow61 (show (array64 dst dstXs ⋆ (array64 src srcXs ⋆ R)) m by
      framecalc using hm)
  dsimp only [Func.wp, bn_copy, bn_copy_body]
  refine wp_while_mut_cursor64 0 n.toNat dstXs (fun (_ : Unit) => ())
    (fun i xs _ => xs = srcXs.take i ++ dstXs.drop i)
    (fun _ xs _ => array64 dst xs) (array64 src srcXs ⋆ R) ?_ ?_
  · intro Js hJs
    sym =>
      fsteps
      ftactic => exact hJs 0 dstXs () m (.init (Nat.zero_le _) hndst rfl) (by framecalc)
  · intro Js idx xs ⟨⟩ mL hinv hmL hRec
    have hlt64 : idx < 2 ^ 64 := Nat.lt_of_le_of_lt hinv.idx_le n.isLt
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hiLt : idx < n.toNat := by bv_omega
          have hlt61 : idx < 2 ^ 61 := by have := hinv.len_eq; omega
          have hsrc : (BitVec.ofNat 64 idx).toNat < srcXs.length := by
            rw [ArrayCursorInv.toNat_ofNat_lt hlt64]; omega
          have hdst : (BitVec.ofNat 64 idx).toNat < xs.length := by
            rw [ArrayCursorInv.toNat_ofNat_lt hlt64]; exact hinv.idx_lt_length hiLt
          sym =>
            fsteps
            ftactic =>
              rw [ArrayCursorInv.toNat_ofNat_lt hlt64] at *
              rw [ArrayCursorInv.ofNat_add_one]
              refine hRec (idx + 1) _ () _ (by omega)
                (hinv.step_set hiLt srcXs[idx]
                  (by rw [hinv.inv, replacePrefix_set (by omega) (by omega)]))
                (by simp only [bv64_mul8_toNat_div8 hlt61] at *; framecalc)
      · ftactic =>
          obtain ⟨rfl, _, _, rfl⟩ := hinv.done (by bv_omega)
          framecalc

end LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum
