/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Limits
public import LeanQbe.T.Examples.Kissat.Spec.Limits.kissat_mark_added_literal
public import LeanQbe.T.Examples.Kissat.Spec.Limits.kissat_ext_get64
public import LeanQbe.T.Examples.Kissat.Spec.Limits.kissat_ext_set64
public import LeanQbe.T.Examples.Kissat.Proofs.Limits.Basic
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude

/-!
# FrameCalc WP Proof of `kissat_mark_added_literal` (`Proofs.Limits.kissat_mark_added_literal`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Limits

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
open LeanQbe.T.Examples.Kissat.Src.Limits
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Limits
open Std.ExtHashMap

/-- FrameCalc WP soundness proof for `kissat_mark_added_literal` against
`Spec.Limits.markAddedLiteralSpec`. -/
public theorem kissat_mark_added_literal_wp (Γ : Env)
    (hGet : Γ.Has "kissat_ext_get64" extGet64Spec)
    (hSet : Γ.Has "kissat_ext_set64" extSet64Spec) :
    ∀ a m Q X, markAddedLiteralSpec a m Q X → Func.wp Γ kissat_mark_added_literal_body a m Q X := by
  rintro ⟨hp, lit, ⟨⟩⟩ m Q X ⟨h, fl, gu, R, hcv32, hfl, hgu, hm, hQ⟩
  unfold Func.wp kissat_mark_added_literal_body
  dsimp only [FullHdr.At] at hm
  sym =>
    fsteps
    · ftactic =>
        have hsh : (lit >>> (OfNat.ofNat 1 : Nat)).toNat = lit.toNat / 2 := by
          rw [show (OfNat.ofNat 1 : Nat) = 1 from rfl]; bv_omega
        have hcv_le : h.cur_vars.toNat ≤ lit.toNat / 2 := by omega
        simp only [hcv_le, ↓reduceIte] at hQ
        exact hQ
    all_goals ftactic =>
        have hsh : (lit >>> (OfNat.ofNat 1 : Nat)).toNat = lit.toNat / 2 := by
          rw [show (OfNat.ofNat 1 : Nat) = 1 from rfl]; bv_omega
        have hv_not : ¬ h.cur_vars.toNat ≤ lit.toNat / 2 := by omega
        have hv_lt : lit.toNat / 2 < fl.length := by omega
        have hv_eq : ((lit >>> 1#32).setWidth 64).toNat = lit.toNat / 2 := by
          simp [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight]; omega
        simp only [hv_not, ↓reduceIte] at hQ
        have hidx : ((lit >>> 1#32).setWidth 64 * 4#64).toNat / 4 = lit.toNat / 2 := by
          rw [BitVec.toNat_mul, hv_eq]; simp; omega
        have hfl_eq : fl[(lit >>> 1).toNat] = fl[lit.toNat / 2]?.getD 0#32 := by
          simp [hsh, List.getElem?_eq_getElem hv_lt]
        have hidx_eq : (lit >>> 1).toNat = lit.toNat / 2 := hsh
        sym =>
          all_goals ftactic =>
            first
              | (refine wp_call_of_spec _ _ ?_
                 dsimp only [LeanQbe.T.vals, Arg.val]
                 apply hGet
                 have hm_get := ‹(Eq (h.toBytes.At hp) ⋆ _) _›
                 rw [← sep_assoc (array h.flags _),
                   sep_comm (array h.flags _) (array h.glue_used _),
                   sep_assoc (array h.glue_used _), ← sep_assoc (Eq _)] at hm_get
                 refine ⟨h, gu, _, by omega, hm_get, ?_⟩
                 sym =>
                   fsteps_nogrp
                   ftactic =>
                     refine wp_call_of_spec _ _ ?_
                     dsimp only [LeanQbe.T.vals, Arg.val]
                     apply hSet
                     refine ⟨h, gu, _, by omega, hm_get, ?_⟩
                     intro m' gu' hm'
                     sym =>
                       fsteps
                       ftactic =>
                         (try simp only [hidx_eq, List.getElem?_eq_getElem hv_lt,
                           Option.getD_some] at *)
                         (try simp only [eq_true (by bv_omega : (lit &&& 1#32) ≠ 0#32),
                           ↓reduceIte] at *)
                         (try simp only [eq_false (by bv_omega : ¬ (lit &&& 1#32) ≠ 0#32),
                           ↓reduceIte] at *)
                         (try simp only [eq_true (by bv_omega :
                           (fl[lit.toNat / 2] &&& _) = 0#32), ↓reduceIte])
                         dsimp only [gu'] at hm'
                         simp only [show BitVec.toNat (24 : BitVec 64) = 24 from rfl,
                           show (24 : Nat) < 63 by decide, ↓reduceIte] at hm'
                         have hpk : _ := ‹_ = fl.set (lit.toNat / 2) _›
                         rw [hpk, sep_assoc (Eq _), ← sep_assoc (array h.glue_used _),
                           sep_comm (array h.glue_used _) (array h.flags _),
                           ← sep_assoc (Eq _), ← sep_assoc (Eq _)] at hm'
                         exact Eq.mp (by congr <;> first | exact Subsingleton.elim _ _ | rfl) hm')
              | (apply hQ
                 (try simp only [hidx_eq, List.getElem?_eq_getElem hv_lt,
                   Option.getD_some] at *)
                 (try simp only [eq_true (by bv_omega : (lit &&& 1#32) ≠ 0#32), ↓reduceIte] at *)
                 (try simp only [eq_false (by bv_omega : ¬ (lit &&& 1#32) ≠ 0#32), ↓reduceIte] at *)
                 (try simp only [eq_false (by bv_omega :
                   ¬ (fl[lit.toNat / 2] &&& _) = 0#32), ↓reduceIte])
                 have hpk : _ := ‹_ = fl.set (lit.toNat / 2) _›
                 have hm_s := ‹(Eq (h.toBytes.At hp) ⋆ _) _›
                 rw [hpk] at hm_s
                 simpa only [sep_assoc] using hm_s)

end LeanQbe.T.Examples.Kissat.Proofs.Limits
