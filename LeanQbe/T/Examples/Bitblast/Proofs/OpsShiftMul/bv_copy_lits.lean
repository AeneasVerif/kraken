/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.OpsShiftMul.bv_copy_lits
public import LeanQbe.T.Examples.Bitblast.Src.OpsShiftMul
import LeanQbe.T.Examples.Bitblast.Proofs.OpsShiftMul.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# WP Soundness Proof for `bv_copy_lits` (`Proofs.OpsShiftMul.bv_copy_lits`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Bitblast.Proofs.OpsShiftMul

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Bitblast.Spec
open LeanQbe.T.Examples.Bitblast.Spec.OpsShiftMul
open LeanQbe.T.Examples.Bitblast.Src.OpsShiftMul
open LeanQbe.T.Examples.Bitblast.Proofs.Lib

attribute [local framecalc] bvHdrMem_eq_bytes

private def copyLitsInv (h : BitVec 64) (dstOff srcOff w : BitVec 32)
    (hdr : BVHdrState) (litsPool : List (BitVec 32)) (R : Mem 64 → Prop) :
    (BitVec 32 × List (BitVec 32)) → Mem 64 → Prop :=
  fun (j, lp) ml =>
    j.toNat ≤ w.toNat ∧
    lp.length = litsPool.length ∧
    (∀ p, p < dstOff.toNat ∨ dstOff.toNat + j.toNat ≤ p →
      lp.getD p 0#32 = litsPool.getD p 0#32) ∧
    (∀ k < j.toNat,
      lp.getD (dstOff.toNat + k) 0#32 = litsPool.getD (srcOff.toNat + k) 0#32) ∧
    (bvHdrMem h hdr ⋆ array (t := i32) hdr.lits_ptr lp ⋆ R) ml

/-- FrameCalc WP soundness proof for `bv_copy_lits` against `bvCopyLitsSpec`. -/
public theorem bv_copy_lits_wp (Γ : Env) :
    ∀ xs m Q X, bvCopyLitsSpec xs m Q X → Func.wp Γ bv_copy_lits_body xs m Q X := by
  rintro ⟨h, dstOff, srcOff, w, ⟨⟩⟩ m Q X
    ⟨hdr, litsPool, R, hlt, hdst, hsrc, hdisj, hm, hQ⟩
  unfold Func.wp bv_copy_lits_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_while_state (α := BitVec 32 × List (BitVec 32))
        (fun (j, _) => (j, ())) (fun (j, _) => w.toNat - j.toNat)
        (copyLitsInv h dstOff srcOff w hdr litsPool R) ?_ ?_
      · intro J hJ
        exact hJ (0#32, litsPool) m
          ⟨Nat.zero_le _, rfl, fun _ _ => rfl, fun _ hk => absurd hk (Nat.not_lt_zero _), hm⟩
      · intro J ⟨j, lp⟩ ml ⟨hj_le, hlp_len, hout, hin, hml⟩ ih
        have hnw_s : srcOff.toNat + j.toNat < 2 ^ 32 := by omega
        have hnw_d : dstOff.toNat + j.toNat < 2 ^ 32 := by omega
        sym =>
          fsteps
          · ftactic =>
              have hj_lt : j.toNat < w.toNat := by bv_omega
              have hsrc_lt : (srcOff + j).toNat < lp.length := by
                rw [BitVec.toNat_add, Nat.mod_eq_of_lt hnw_s, hlp_len]; omega
              have hdst_lt : (dstOff + j).toNat < lp.length := by
                rw [BitVec.toNat_add, Nat.mod_eq_of_lt hnw_d, hlp_len]; omega
              sym =>
                fsteps
                ftactic =>
                  have hj1 : (j + 1#32).toNat = j.toNat + 1 := by
                    have := w.isLt; bv_omega
                  have hsrc_idx : (srcOff + j).toNat = srcOff.toNat + j.toNat := by
                    rw [BitVec.toNat_add, Nat.mod_eq_of_lt hnw_s]
                  have hdst_idx : (dstOff + j).toNat = dstOff.toNat + j.toNat := by
                    rw [BitVec.toNat_add, Nat.mod_eq_of_lt hnw_d]
                  have hsrc_eq : lp[(srcOff + j).toNat]'hsrc_lt =
                      litsPool.getD (srcOff.toNat + j.toNat) 0#32 := by
                    rw [← ops_getD_eq_getElem lp 0#32 hsrc_lt, hsrc_idx]
                    exact hout _ (by omega)
                  let lp' := lp.set (dstOff + j).toNat (lp[(srcOff + j).toNat]'hsrc_lt)
                  refine ih (j + 1#32, lp') _ (by dsimp only; omega)
                    ⟨by omega, by simp [lp', hlp_len], ?_, ?_, ?_⟩
                  · intro p hp
                    have hne : (dstOff + j).toNat ≠ p := by rw [hdst_idx]; omega
                    rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne hne,
                      ← List.getD_eq_getElem?_getD]
                    exact hout p (by omega)
                  · intro k hk
                    by_cases hkj : k = j.toNat
                    · subst hkj
                      rw [← hdst_idx, List.getD_eq_getElem?_getD,
                        List.getElem?_set_self hdst_lt, Option.getD_some, hsrc_eq]
                    · have hne : (dstOff + j).toNat ≠ dstOff.toNat + k := by
                        rw [hdst_idx]; omega
                      rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne hne,
                        ← List.getD_eq_getElem?_getD]
                      exact hin k (by omega)
                  · framecalc
          · ftactic =>
              have hj_eq : j.toNat = w.toNat := by bv_omega
              exact hQ lp ml hlp_len (hj_eq ▸ hout) (hj_eq ▸ hin) hml
