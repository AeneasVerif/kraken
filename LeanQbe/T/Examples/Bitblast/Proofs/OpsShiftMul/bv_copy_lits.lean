/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.OpsShiftMul.bv_copy_lits
public import LeanQbe.T.Examples.Bitblast.Src.OpsShiftMul
import LeanQbe.T.Examples.Bitblast.Proofs.OpsShiftMul.Basic
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.TacticsPrelude

/-!
# WP Soundness Proof for `bv_copy_lits` (`Proofs.OpsShiftMul.bv_copy_lits`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Bitblast.Proofs.OpsShiftMul

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.Examples.Bitblast.Proofs.Lib
open LeanQbe.T.Examples.Bitblast.Spec
open LeanQbe.T.Examples.Bitblast.Spec.OpsShiftMul
open LeanQbe.T.Examples.Bitblast.Src.OpsShiftMul
open LeanQbe.T.Examples.Bitblast.Proofs.Lib

open scoped LeanQbe.T.C0Grind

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
        have hnw_s : srcOff.toNat + j.toNat < 2 ^ 32 := by c0_grind
        have hnw_d : dstOff.toNat + j.toNat < 2 ^ 32 := by c0_grind
        sym =>
          fsteps
          · ftactic =>
              have hj_lt : j.toNat < w.toNat := by c0_grind
              have hsrc_c : srcOff.toNat + j.toNat < lp.length := by rw [hlp_len]; c0_grind
              have hdst_c : dstOff.toNat + j.toNat < lp.length := by rw [hlp_len]; c0_grind
              sym =>
                fsteps
                ftactic =>
                  rename_i m_st pk pk_h _ hm_st
                  have hj1 : (j + 1#32).toNat = j.toNat + 1 := by
                    have := w.isLt; c0_grind
                  have hsrc_eq : lp[srcOff.toNat + j.toNat]'hsrc_c =
                      litsPool.getD (srcOff.toNat + j.toNat) 0#32 := by
                    rw [← ops_getD_eq_getElem lp 0#32 hsrc_c]
                    exact hout _ (by c0_grind)
                  refine ih (j + 1#32, pk) _ (by dsimp only; c0_grind)
                    ⟨by c0_grind, by rw [pk_h]; simp [hlp_len], ?_, ?_, sep_cast hm_st (by ac_rfl)⟩
                  · intro p hp
                    have hne : dstOff.toNat + j.toNat ≠ p := by c0_grind
                    rw [pk_h, List.getD_eq_getElem?_getD, List.getElem?_set_ne hne,
                      ← List.getD_eq_getElem?_getD]
                    exact hout p (by c0_grind)
                  · intro k hk
                    by_cases hkj : k = j.toNat
                    · subst hkj
                      rw [pk_h, List.getD_eq_getElem?_getD,
                        List.getElem?_set_self hdst_c, Option.getD_some, hsrc_eq]
                    · have hne : dstOff.toNat + j.toNat ≠ dstOff.toNat + k := by c0_grind
                      rw [pk_h, List.getD_eq_getElem?_getD, List.getElem?_set_ne hne,
                        ← List.getD_eq_getElem?_getD]
                      exact hin k (by c0_grind)
          · ftactic =>
              have hj_eq : j.toNat = w.toNat := by c0_grind
              exact hQ lp ml hlp_len (hj_eq ▸ hout) (hj_eq ▸ hin) hml
