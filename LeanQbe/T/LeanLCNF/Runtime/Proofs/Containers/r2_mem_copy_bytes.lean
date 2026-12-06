/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.LcnfC0Containers
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Containers.r2_mem_copy_bytes
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.Containers
import Kraken.Separation
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.GrindAttr

/-!
# WP Soundness Proof for `r2_mem_copy_bytes` (`Runtime.Proofs.Containers.r2_mem_copy_bytes`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.LeanLCNF.Runtime.Proofs.Containers

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.ProofUtil
open scoped LeanQbe.T.FC
open LeanQbe.T.LeanLCNF.Runtime.Spec.Containers
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib

/-- `Γ`-parametric WP soundness proof for `r2_mem_copy_bytes` against `r2MemCopyBytesSpec`. -/
public theorem r2_mem_copy_bytes_wp (Γ : Env) :
    ∀ xs m Q X, r2MemCopyBytesSpec xs m Q X → Func.wp Γ r2_mem_copy_bytes_body xs m Q X := by
  intro ⟨dst, src, len, ⟨⟩⟩ m Q X ⟨srcData, remCap, R, hslen, hle, hremFit, hm, hk⟩
  dsimp only [Func.wp, r2_mem_copy_bytes_body]
  have hfitLen : len.toNat ≤ 2 ^ 64 := Nat.le_of_lt len.isLt
  refine wp_loop_inv
    (fun (xs : Tup Val [i64]) mL =>
      ∃ (iNat : Nat), iNat ≤ len.toNat ∧ xs.1 = BitVec.ofNat 64 iNat ∧
        (bytes src srcData ⋆ bytes dst (srcData.take iNat) ⋆
          region (dst + BitVec.ofNat 64 iNat) (remCap - iNat) ⋆ R) mL)
    (fun (xs : Tup Val [i64]) _ => len.toNat - xs.1.toNat) ?_ ?_
  · intro Js hJs
    sym =>
      fsteps
      tactic =>
        refine ⟨0, Nat.zero_le _, rfl, ?_⟩
        framecalc
  · intro Js ⟨i, ⟨⟩⟩ mL ⟨iNat, hiLe, hiEq, hmL⟩ hRec
    dsimp only at hiEq
    subst hiEq
    have hiLt64 : iNat < 2 ^ 64 := by omega
    by_cases hlt : iNat < len.toNat
    · have hremPos : 0 < remCap - iNat := by omega
      have hremFit' : remCap - iNat ≤ 2 ^ 64 := by omega
      have hmL' : ∃ v0 : BitVec 8, (bytes src srcData ⋆ bytes dst (srcData.take iNat) ⋆
          cell (t := i8) (dst + BitVec.ofNat 64 iNat) v0 ⋆
          region (dst + BitVec.ofNat 64 iNat + 1#64) (remCap - iNat - 1) ⋆ R) mL := by
        framecalc
      obtain ⟨v0, hmL'⟩ := hmL'
      clear hmL
      sym =>
        fsteps
        · tactic =>
            simp [BitVec.toNat_add, Nat.mod_eq_of_lt hiLt64,
              Nat.mod_eq_of_lt (by omega : iNat + 1 < 2 ^ 64)]
            omega
        · tactic =>
            have hiLen : (List.take iNat srcData).length = iNat := List.length_take_of_le (by omega)
            refine ⟨iNat + 1, by omega, by bv_omega, ?_⟩
            have htake : List.take (iNat + 1) srcData =
                List.take iNat srcData ++ Int.toBytes 1 (BitVec.ofInt 8
                  (Int.ofBytes (List.take 1 (List.drop iNat srcData)))).toInt := by
              rw [FC.toBytes_ofInt_ofBytes 8 1 rfl (by simp; omega), List.take_add_one,
                List.getElem?_eq_getElem (by omega), Option.toList_some,
                List.drop_eq_getElem_cons (by omega)]
              rfl
            rw [htake]
            framecalc
    · sym =>
        fsteps
        tactic =>
          have heq : iNat = len.toNat := by
            have hc := ‹¬ iNat % 2 ^ 64 < BitVec.toNat len›
            rw [Nat.mod_eq_of_lt hiLt64] at hc; omega
          subst heq
          rw [List.take_of_length_le (by omega),
            show BitVec.ofNat 64 len.toNat = len from by simp] at hmL
          framecalc using hmL

end LeanQbe.T.LeanLCNF.Runtime.Proofs.Containers
