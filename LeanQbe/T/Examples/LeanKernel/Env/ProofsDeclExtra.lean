/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
public import LeanQbe.T.Examples.LeanKernel.Runtime.Spec
public import LeanQbe.T.Examples.LeanKernel.Core.Spec
public import LeanQbe.T.Examples.LeanKernel.Env.Decl
public import LeanQbe.T.Examples.LeanKernel.Env.Spec
public import LeanQbe.T.Examples.LeanKernel.Env.ProofsDecl
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.MemLemmas
import Kraken.Separation

/-!
# Remaining Accessor, Predicate, & Helper WP Proofs for `Env/Decl.lean` (`49` functions)

Zero-`sorry`, `Γ`-parametric, `XPost := False`, `<= std3` FrameCalc WP proofs closing all
remaining accessors, tag predicates, `is_unsafe` dispatchers, recursor index/major-inductive
helpers, and inductive structure helpers of `Env/Decl.lean`:
- `41` uniform field/scalar/tag readers (`lk_defn_val_all` .. `lk_ctor_decl_type`),
- `8` compound predicates & helpers (`lk_cinfo_is_unsafe`, `lk_decl_is_unsafe`,
  `lk_rec_val_get_{first_minor_idx,first_index_idx,major_idx,major_induct}`,
  `lk_induct_val_{num_ctors,is_non_rec_structure}`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.Env.ProofsDeclExtra

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Decl
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.ProofsDecl
open scoped LeanQbe.T.FC

private theorem bv_add_assoc_eq' (o a b c : BitVec 64) (h : a + b = c) :
    o + a + b = o + c := by rw [BitVec.add_assoc, h]

private theorem lk_obj_tag_spec_mono' {o : BitVec 64} {m : Mem 64} {Q1 Q2 : Post [i32]}
    {X1 X2 : XPost} (h : lkObjTagSpec (o, ()) m Q1 X1) (himp : ∀ r m', Q1 r m' → Q2 r m') :
    lkObjTagSpec (o, ()) m Q2 X2 := by
  dsimp only [lkObjTagSpec] at h ⊢
  by_cases hsc : isTaggedScalar o = true
  · rw [ite_eq_left hsc] at h ⊢; exact himp _ _ h
  · rw [ite_eq_right hsc] at h ⊢; rcases h with ⟨hdr, R, hm, hQ⟩; exact ⟨hdr, R, hm, himp _ _ hQ⟩

private theorem bv8_sw32_ne_zero_iff (v : BitVec 8) :
    v.setWidth 32 ≠ 0#32 ↔ v ≠ 0#8 :=
  not_congr (bv8_sw32_eq_iff v 0#8)

public section

/-! ## 1. Remaining Field, Scalar, & Tag Readers (`41` functions) -/

theorem lk_defn_val_all_wp (Γ : Env) (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec) :
    ∀ xs m Q X, lkFieldGetSpec 3 xs m Q X → Func.wp Γ lk_defn_val_all.body xs m Q X := by
  dsimp [lk_defn_val_all]; rintro ⟨o, ⟨⟩⟩ m Q X ⟨v, R, hm, hQ⟩
  unfold Func.wp lk_defn_val_all_body; sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
    exact ⟨v, R, by simpa [bv_add_assoc_eq' o 8#64 24#64 32#64 rfl] using hm, hQ⟩

theorem lk_thm_val_all_wp (Γ : Env) (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec) :
    ∀ xs m Q X, lkFieldGetSpec 2 xs m Q X → Func.wp Γ lk_thm_val_all.body xs m Q X := by
  dsimp [lk_thm_val_all]; rintro ⟨o, ⟨⟩⟩ m Q X ⟨v, R, hm, hQ⟩
  unfold Func.wp lk_thm_val_all_body; sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
    exact ⟨v, R, by simpa [bv_add_assoc_eq' o 8#64 16#64 24#64 rfl] using hm, hQ⟩

theorem lk_opaque_val_all_wp (Γ : Env) (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec) :
    ∀ xs m Q X, lkFieldGetSpec 2 xs m Q X → Func.wp Γ lk_opaque_val_all.body xs m Q X := by
  dsimp [lk_opaque_val_all]; rintro ⟨o, ⟨⟩⟩ m Q X ⟨v, R, hm, hQ⟩
  unfold Func.wp lk_opaque_val_all_body; sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
    exact ⟨v, R, by simpa [bv_add_assoc_eq' o 8#64 16#64 24#64 rfl] using hm, hQ⟩

theorem lk_opaque_val_is_unsafe_wp (Γ : Env)
    (hGetU8 : Γ.Has "lk_ctor_get_uint8" lkCtorGetU8Spec) :
    ∀ xs m Q X, lkScalarU8GetSpec 24 xs m Q X →
      Func.wp Γ lk_opaque_val_is_unsafe.body xs m Q X := by
  dsimp [lk_opaque_val_is_unsafe]; rintro ⟨o, ⟨⟩⟩ m Q X ⟨v, R, hm, hQ⟩
  unfold Func.wp lk_opaque_val_is_unsafe_body; sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hGetU8; dsimp only [vals, Arg.val, lkCtorGetU8Spec]
    exact ⟨v, R, by simpa [bv_add_assoc_eq' o 8#64 24#64 32#64 rfl] using hm, hQ⟩

theorem lk_induct_val_nparams_wp (Γ : Env) (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec) :
    ∀ xs m Q X, lkFieldGetSpec 1 xs m Q X → Func.wp Γ lk_induct_val_nparams.body xs m Q X := by
  dsimp [lk_induct_val_nparams]; rintro ⟨o, ⟨⟩⟩ m Q X ⟨v, R, hm, hQ⟩
  unfold Func.wp lk_induct_val_nparams_body; sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
    exact ⟨v, R, by simpa [bv_add_assoc_eq' o 8#64 8#64 16#64 rfl] using hm, hQ⟩

theorem lk_induct_val_nindices_wp (Γ : Env) (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec) :
    ∀ xs m Q X, lkFieldGetSpec 2 xs m Q X → Func.wp Γ lk_induct_val_nindices.body xs m Q X := by
  dsimp [lk_induct_val_nindices]; rintro ⟨o, ⟨⟩⟩ m Q X ⟨v, R, hm, hQ⟩
  unfold Func.wp lk_induct_val_nindices_body; sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
    exact ⟨v, R, by simpa [bv_add_assoc_eq' o 8#64 16#64 24#64 rfl] using hm, hQ⟩

theorem lk_induct_val_all_wp (Γ : Env) (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec) :
    ∀ xs m Q X, lkFieldGetSpec 3 xs m Q X → Func.wp Γ lk_induct_val_all.body xs m Q X := by
  dsimp [lk_induct_val_all]; rintro ⟨o, ⟨⟩⟩ m Q X ⟨v, R, hm, hQ⟩
  unfold Func.wp lk_induct_val_all_body; sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
    exact ⟨v, R, by simpa [bv_add_assoc_eq' o 8#64 24#64 32#64 rfl] using hm, hQ⟩

theorem lk_induct_val_ctors_wp (Γ : Env) (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec) :
    ∀ xs m Q X, lkFieldGetSpec 4 xs m Q X → Func.wp Γ lk_induct_val_ctors.body xs m Q X := by
  dsimp [lk_induct_val_ctors]; rintro ⟨o, ⟨⟩⟩ m Q X ⟨v, R, hm, hQ⟩
  unfold Func.wp lk_induct_val_ctors_body; sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
    exact ⟨v, R, by simpa [bv_add_assoc_eq' o 8#64 32#64 40#64 rfl] using hm, hQ⟩

theorem lk_induct_val_nnested_wp (Γ : Env) (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec) :
    ∀ xs m Q X, lkFieldGetSpec 5 xs m Q X → Func.wp Γ lk_induct_val_nnested.body xs m Q X := by
  dsimp [lk_induct_val_nnested]; rintro ⟨o, ⟨⟩⟩ m Q X ⟨v, R, hm, hQ⟩
  unfold Func.wp lk_induct_val_nnested_body; sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
    exact ⟨v, R, by simpa [bv_add_assoc_eq' o 8#64 40#64 48#64 rfl] using hm, hQ⟩

theorem lk_induct_val_is_rec_wp (Γ : Env) (hGetU8 : Γ.Has "lk_ctor_get_uint8" lkCtorGetU8Spec) :
    ∀ xs m Q X, lkScalarU8GetSpec 48 xs m Q X →
      Func.wp Γ lk_induct_val_is_rec.body xs m Q X := by
  dsimp [lk_induct_val_is_rec]; rintro ⟨o, ⟨⟩⟩ m Q X ⟨v, R, hm, hQ⟩
  unfold Func.wp lk_induct_val_is_rec_body; sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hGetU8; dsimp only [vals, Arg.val, lkCtorGetU8Spec]
    exact ⟨v, R, by simpa [bv_add_assoc_eq' o 8#64 48#64 56#64 rfl] using hm, hQ⟩

theorem lk_induct_val_is_unsafe_wp (Γ : Env)
    (hGetU8 : Γ.Has "lk_ctor_get_uint8" lkCtorGetU8Spec) :
    ∀ xs m Q X, lkScalarU8GetSpec 49 xs m Q X →
      Func.wp Γ lk_induct_val_is_unsafe.body xs m Q X := by
  dsimp [lk_induct_val_is_unsafe]; rintro ⟨o, ⟨⟩⟩ m Q X ⟨v, R, hm, hQ⟩
  unfold Func.wp lk_induct_val_is_unsafe_body; sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hGetU8; dsimp only [vals, Arg.val, lkCtorGetU8Spec]
    exact ⟨v, R, by simpa [bv_add_assoc_eq' o 8#64 49#64 57#64 rfl] using hm, hQ⟩

theorem lk_induct_val_is_impredicative_wp (Γ : Env)
    (hGetU8 : Γ.Has "lk_ctor_get_uint8" lkCtorGetU8Spec) :
    ∀ xs m Q X, lkScalarU8GetSpec 50 xs m Q X →
      Func.wp Γ lk_induct_val_is_impredicative.body xs m Q X := by
  dsimp [lk_induct_val_is_impredicative]; rintro ⟨o, ⟨⟩⟩ m Q X ⟨v, R, hm, hQ⟩
  unfold Func.wp lk_induct_val_is_impredicative_body; sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hGetU8; dsimp only [vals, Arg.val, lkCtorGetU8Spec]
    exact ⟨v, R, by simpa [bv_add_assoc_eq' o 8#64 50#64 58#64 rfl] using hm, hQ⟩

theorem lk_induct_val_is_k_wp (Γ : Env)
    (hGetU8 : Γ.Has "lk_ctor_get_uint8" lkCtorGetU8Spec) :
    ∀ xs m Q X, lkScalarU8GetSpec 51 xs m Q X →
      Func.wp Γ lk_induct_val_is_k.body xs m Q X := by
  dsimp [lk_induct_val_is_k]; rintro ⟨o, ⟨⟩⟩ m Q X ⟨v, R, hm, hQ⟩
  unfold Func.wp lk_induct_val_is_k_body; sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hGetU8; dsimp only [vals, Arg.val, lkCtorGetU8Spec]
    exact ⟨v, R, by simpa [bv_add_assoc_eq' o 8#64 51#64 59#64 rfl] using hm, hQ⟩

theorem lk_induct_val_has_projections_wp (Γ : Env)
    (hGetU8 : Γ.Has "lk_ctor_get_uint8" lkCtorGetU8Spec) :
    ∀ xs m Q X, lkScalarU8GetSpec 52 xs m Q X →
      Func.wp Γ lk_induct_val_has_projections.body xs m Q X := by
  dsimp [lk_induct_val_has_projections]; rintro ⟨o, ⟨⟩⟩ m Q X ⟨v, R, hm, hQ⟩
  unfold Func.wp lk_induct_val_has_projections_body; sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hGetU8; dsimp only [vals, Arg.val, lkCtorGetU8Spec]
    exact ⟨v, R, by simpa [bv_add_assoc_eq' o 8#64 52#64 60#64 rfl] using hm, hQ⟩

theorem lk_induct_val_has_eta_wp (Γ : Env)
    (hGetU8 : Γ.Has "lk_ctor_get_uint8" lkCtorGetU8Spec) :
    ∀ xs m Q X, lkScalarU8GetSpec 53 xs m Q X →
      Func.wp Γ lk_induct_val_has_eta.body xs m Q X := by
  dsimp [lk_induct_val_has_eta]; rintro ⟨o, ⟨⟩⟩ m Q X ⟨v, R, hm, hQ⟩
  unfold Func.wp lk_induct_val_has_eta_body; sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hGetU8; dsimp only [vals, Arg.val, lkCtorGetU8Spec]
    exact ⟨v, R, by simpa [bv_add_assoc_eq' o 8#64 53#64 61#64 rfl] using hm, hQ⟩

theorem lk_induct_val_has_large_elim_wp (Γ : Env)
    (hGetU8 : Γ.Has "lk_ctor_get_uint8" lkCtorGetU8Spec) :
    ∀ xs m Q X, lkScalarU8GetSpec 54 xs m Q X →
      Func.wp Γ lk_induct_val_has_large_elim.body xs m Q X := by
  dsimp [lk_induct_val_has_large_elim]; rintro ⟨o, ⟨⟩⟩ m Q X ⟨v, R, hm, hQ⟩
  unfold Func.wp lk_induct_val_has_large_elim_body; sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hGetU8; dsimp only [vals, Arg.val, lkCtorGetU8Spec]
    exact ⟨v, R, by simpa [bv_add_assoc_eq' o 8#64 54#64 62#64 rfl] using hm, hQ⟩

theorem lk_ctor_val_induct_wp (Γ : Env) (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec) :
    ∀ xs m Q X, lkFieldGetSpec 1 xs m Q X → Func.wp Γ lk_ctor_val_induct.body xs m Q X := by
  dsimp [lk_ctor_val_induct]; rintro ⟨o, ⟨⟩⟩ m Q X ⟨v, R, hm, hQ⟩
  unfold Func.wp lk_ctor_val_induct_body; sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
    exact ⟨v, R, by simpa [bv_add_assoc_eq' o 8#64 8#64 16#64 rfl] using hm, hQ⟩

theorem lk_ctor_val_cidx_wp (Γ : Env) (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec) :
    ∀ xs m Q X, lkFieldGetSpec 2 xs m Q X → Func.wp Γ lk_ctor_val_cidx.body xs m Q X := by
  dsimp [lk_ctor_val_cidx]; rintro ⟨o, ⟨⟩⟩ m Q X ⟨v, R, hm, hQ⟩
  unfold Func.wp lk_ctor_val_cidx_body; sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
    exact ⟨v, R, by simpa [bv_add_assoc_eq' o 8#64 16#64 24#64 rfl] using hm, hQ⟩

theorem lk_ctor_val_is_unsafe_wp (Γ : Env)
    (hGetU8 : Γ.Has "lk_ctor_get_uint8" lkCtorGetU8Spec) :
    ∀ xs m Q X, lkScalarU8GetSpec 40 xs m Q X →
      Func.wp Γ lk_ctor_val_is_unsafe.body xs m Q X := by
  dsimp [lk_ctor_val_is_unsafe]; rintro ⟨o, ⟨⟩⟩ m Q X ⟨v, R, hm, hQ⟩
  unfold Func.wp lk_ctor_val_is_unsafe_body; sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hGetU8; dsimp only [vals, Arg.val, lkCtorGetU8Spec]
    exact ⟨v, R, by simpa [bv_add_assoc_eq' o 8#64 40#64 48#64 rfl] using hm, hQ⟩

theorem lk_rec_rule_ctor_wp (Γ : Env) (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec) :
    ∀ xs m Q X, lkFieldGetSpec 0 xs m Q X → Func.wp Γ lk_rec_rule_ctor.body xs m Q X := by
  dsimp [lk_rec_rule_ctor]; rintro ⟨o, ⟨⟩⟩ m Q X ⟨v, R, hm, hQ⟩
  unfold Func.wp lk_rec_rule_ctor_body; sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
    exact ⟨v, R, by simpa [bv_add_assoc_eq' o 8#64 0#64 8#64 rfl] using hm, hQ⟩

theorem lk_rec_rule_nfields_wp (Γ : Env) (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec) :
    ∀ xs m Q X, lkFieldGetSpec 1 xs m Q X → Func.wp Γ lk_rec_rule_nfields.body xs m Q X := by
  dsimp [lk_rec_rule_nfields]; rintro ⟨o, ⟨⟩⟩ m Q X ⟨v, R, hm, hQ⟩
  unfold Func.wp lk_rec_rule_nfields_body; sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
    exact ⟨v, R, by simpa [bv_add_assoc_eq' o 8#64 8#64 16#64 rfl] using hm, hQ⟩

theorem lk_rec_rule_rhs_wp (Γ : Env) (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec) :
    ∀ xs m Q X, lkFieldGetSpec 2 xs m Q X → Func.wp Γ lk_rec_rule_rhs.body xs m Q X := by
  dsimp [lk_rec_rule_rhs]; rintro ⟨o, ⟨⟩⟩ m Q X ⟨v, R, hm, hQ⟩
  unfold Func.wp lk_rec_rule_rhs_body; sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
    exact ⟨v, R, by simpa [bv_add_assoc_eq' o 8#64 16#64 24#64 rfl] using hm, hQ⟩

theorem lk_rec_val_all_wp (Γ : Env) (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec) :
    ∀ xs m Q X, lkFieldGetSpec 1 xs m Q X → Func.wp Γ lk_rec_val_all.body xs m Q X := by
  dsimp [lk_rec_val_all]; rintro ⟨o, ⟨⟩⟩ m Q X ⟨v, R, hm, hQ⟩
  unfold Func.wp lk_rec_val_all_body; sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
    exact ⟨v, R, by simpa [bv_add_assoc_eq' o 8#64 8#64 16#64 rfl] using hm, hQ⟩

theorem lk_rec_val_nparams_wp (Γ : Env) (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec) :
    ∀ xs m Q X, lkFieldGetSpec 2 xs m Q X → Func.wp Γ lk_rec_val_nparams.body xs m Q X := by
  dsimp [lk_rec_val_nparams]; rintro ⟨o, ⟨⟩⟩ m Q X ⟨v, R, hm, hQ⟩
  unfold Func.wp lk_rec_val_nparams_body; sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
    exact ⟨v, R, by simpa [bv_add_assoc_eq' o 8#64 16#64 24#64 rfl] using hm, hQ⟩

theorem lk_rec_val_nindices_wp (Γ : Env) (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec) :
    ∀ xs m Q X, lkFieldGetSpec 3 xs m Q X → Func.wp Γ lk_rec_val_nindices.body xs m Q X := by
  dsimp [lk_rec_val_nindices]; rintro ⟨o, ⟨⟩⟩ m Q X ⟨v, R, hm, hQ⟩
  unfold Func.wp lk_rec_val_nindices_body; sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
    exact ⟨v, R, by simpa [bv_add_assoc_eq' o 8#64 24#64 32#64 rfl] using hm, hQ⟩

theorem lk_rec_val_nmotives_wp (Γ : Env) (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec) :
    ∀ xs m Q X, lkFieldGetSpec 4 xs m Q X → Func.wp Γ lk_rec_val_nmotives.body xs m Q X := by
  dsimp [lk_rec_val_nmotives]; rintro ⟨o, ⟨⟩⟩ m Q X ⟨v, R, hm, hQ⟩
  unfold Func.wp lk_rec_val_nmotives_body; sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
    exact ⟨v, R, by simpa [bv_add_assoc_eq' o 8#64 32#64 40#64 rfl] using hm, hQ⟩

theorem lk_rec_val_nminors_wp (Γ : Env) (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec) :
    ∀ xs m Q X, lkFieldGetSpec 5 xs m Q X → Func.wp Γ lk_rec_val_nminors.body xs m Q X := by
  dsimp [lk_rec_val_nminors]; rintro ⟨o, ⟨⟩⟩ m Q X ⟨v, R, hm, hQ⟩
  unfold Func.wp lk_rec_val_nminors_body; sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
    exact ⟨v, R, by simpa [bv_add_assoc_eq' o 8#64 40#64 48#64 rfl] using hm, hQ⟩

theorem lk_rec_val_rules_wp (Γ : Env) (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec) :
    ∀ xs m Q X, lkFieldGetSpec 6 xs m Q X → Func.wp Γ lk_rec_val_rules.body xs m Q X := by
  dsimp [lk_rec_val_rules]; rintro ⟨o, ⟨⟩⟩ m Q X ⟨v, R, hm, hQ⟩
  unfold Func.wp lk_rec_val_rules_body; sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
    exact ⟨v, R, by simpa [bv_add_assoc_eq' o 8#64 48#64 56#64 rfl] using hm, hQ⟩

theorem lk_rec_val_k_wp (Γ : Env) (hGetU8 : Γ.Has "lk_ctor_get_uint8" lkCtorGetU8Spec) :
    ∀ xs m Q X, lkScalarU8GetSpec 56 xs m Q X → Func.wp Γ lk_rec_val_k.body xs m Q X := by
  dsimp [lk_rec_val_k]; rintro ⟨o, ⟨⟩⟩ m Q X ⟨v, R, hm, hQ⟩
  unfold Func.wp lk_rec_val_k_body; sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hGetU8; dsimp only [vals, Arg.val, lkCtorGetU8Spec]
    exact ⟨v, R, by simpa [bv_add_assoc_eq' o 8#64 56#64 64#64 rfl] using hm, hQ⟩

theorem lk_rec_val_is_unsafe_wp (Γ : Env)
    (hGetU8 : Γ.Has "lk_ctor_get_uint8" lkCtorGetU8Spec) :
    ∀ xs m Q X, lkScalarU8GetSpec 57 xs m Q X →
      Func.wp Γ lk_rec_val_is_unsafe.body xs m Q X := by
  dsimp [lk_rec_val_is_unsafe]; rintro ⟨o, ⟨⟩⟩ m Q X ⟨v, R, hm, hQ⟩
  unfold Func.wp lk_rec_val_is_unsafe_body; sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hGetU8; dsimp only [vals, Arg.val, lkCtorGetU8Spec]
    exact ⟨v, R, by simpa [bv_add_assoc_eq' o 8#64 57#64 65#64 rfl] using hm, hQ⟩

theorem lk_cinfo_is_induct_wp (Γ : Env) (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec) :
    ∀ xs m Q X, lkCinfoIsKindSpec 5#32 xs m Q X → Func.wp Γ lk_cinfo_is_induct.body xs m Q X := by
  dsimp [lk_cinfo_is_induct]; rintro ⟨ci, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_cinfo_is_induct_body; dsimp only [lkCinfoIsKindSpec, lkRhIsTagSpec] at hspec
  sym =>
    fsteps
    ftactic =>
      apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
      refine lk_obj_tag_spec_mono' hspec fun ⟨t, ⟨⟩⟩ m' hQ => ?_
      by_cases ht : t = 5#32
      · subst ht; sym => fsteps
      · have hne : (t == 5#32) = false := beq_false_of_ne ht; rw [hne] at hQ; sym => fsteps

theorem lk_cinfo_is_ax_wp (Γ : Env) (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec) :
    ∀ xs m Q X, lkCinfoIsKindSpec 0#32 xs m Q X → Func.wp Γ lk_cinfo_is_ax.body xs m Q X := by
  dsimp [lk_cinfo_is_ax]; rintro ⟨ci, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_cinfo_is_ax_body; dsimp only [lkCinfoIsKindSpec, lkRhIsTagSpec] at hspec
  sym =>
    fsteps
    ftactic =>
      apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
      refine lk_obj_tag_spec_mono' hspec fun ⟨t, ⟨⟩⟩ m' hQ => ?_
      by_cases ht : t = 0#32
      · subst ht; sym => fsteps
      · have hne : (t == 0#32) = false := beq_false_of_ne ht; rw [hne] at hQ; sym => fsteps

theorem lk_cinfo_is_rec_wp (Γ : Env) (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec) :
    ∀ xs m Q X, lkCinfoIsKindSpec 7#32 xs m Q X → Func.wp Γ lk_cinfo_is_rec.body xs m Q X := by
  dsimp [lk_cinfo_is_rec]; rintro ⟨ci, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_cinfo_is_rec_body; dsimp only [lkCinfoIsKindSpec, lkRhIsTagSpec] at hspec
  sym =>
    fsteps
    ftactic =>
      apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
      refine lk_obj_tag_spec_mono' hspec fun ⟨t, ⟨⟩⟩ m' hQ => ?_
      by_cases ht : t = 7#32
      · subst ht; sym => fsteps
      · have hne : (t == 7#32) = false := beq_false_of_ne ht; rw [hne] at hQ; sym => fsteps

theorem lk_cinfo_is_opaque_wp (Γ : Env) (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec) :
    ∀ xs m Q X, lkCinfoIsKindSpec 3#32 xs m Q X → Func.wp Γ lk_cinfo_is_opaque.body xs m Q X := by
  dsimp [lk_cinfo_is_opaque]; rintro ⟨ci, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_cinfo_is_opaque_body; dsimp only [lkCinfoIsKindSpec, lkRhIsTagSpec] at hspec
  sym =>
    fsteps
    ftactic =>
      apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
      refine lk_obj_tag_spec_mono' hspec fun ⟨t, ⟨⟩⟩ m' hQ => ?_
      by_cases ht : t = 3#32
      · subst ht; sym => fsteps
      · have hne : (t == 3#32) = false := beq_false_of_ne ht; rw [hne] at hQ; sym => fsteps

theorem lk_cinfo_is_quot_wp (Γ : Env) (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec) :
    ∀ xs m Q X, lkCinfoIsKindSpec 4#32 xs m Q X → Func.wp Γ lk_cinfo_is_quot.body xs m Q X := by
  dsimp [lk_cinfo_is_quot]; rintro ⟨ci, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_cinfo_is_quot_body; dsimp only [lkCinfoIsKindSpec, lkRhIsTagSpec] at hspec
  sym =>
    fsteps
    ftactic =>
      apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
      refine lk_obj_tag_spec_mono' hspec fun ⟨t, ⟨⟩⟩ m' hQ => ?_
      by_cases ht : t = 4#32
      · subst ht; sym => fsteps
      · have hne : (t == 4#32) = false := beq_false_of_ne ht; rw [hne] at hQ; sym => fsteps

theorem lk_decl_kind_wp (Γ : Env) (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec) :
    ∀ xs m Q X, lkObjTagSpec xs m Q X → Func.wp Γ lk_decl_kind.body xs m Q X := by
  dsimp [lk_decl_kind]; rintro ⟨d, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_decl_kind_body; sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hTag; exact hspec

theorem lk_decl_val_wp (Γ : Env) (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec) :
    ∀ xs m Q X, lkFieldGetSpec 0 xs m Q X → Func.wp Γ lk_decl_val.body xs m Q X := by
  dsimp [lk_decl_val]; rintro ⟨o, ⟨⟩⟩ m Q X ⟨v, R, hm, hQ⟩
  unfold Func.wp lk_decl_val_body; sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
    exact ⟨v, R, by simpa [bv_add_assoc_eq' o 8#64 0#64 8#64 rfl] using hm, hQ⟩

theorem lk_decl_induct_lparams_wp (Γ : Env) (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec) :
    ∀ xs m Q X, lkFieldGetSpec 0 xs m Q X → Func.wp Γ lk_decl_induct_lparams.body xs m Q X := by
  dsimp [lk_decl_induct_lparams]; rintro ⟨o, ⟨⟩⟩ m Q X ⟨v, R, hm, hQ⟩
  unfold Func.wp lk_decl_induct_lparams_body; sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
    exact ⟨v, R, by simpa [bv_add_assoc_eq' o 8#64 0#64 8#64 rfl] using hm, hQ⟩

theorem lk_decl_induct_nparams_wp (Γ : Env) (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec) :
    ∀ xs m Q X, lkFieldGetSpec 1 xs m Q X → Func.wp Γ lk_decl_induct_nparams.body xs m Q X := by
  dsimp [lk_decl_induct_nparams]; rintro ⟨o, ⟨⟩⟩ m Q X ⟨v, R, hm, hQ⟩
  unfold Func.wp lk_decl_induct_nparams_body; sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
    exact ⟨v, R, by simpa [bv_add_assoc_eq' o 8#64 8#64 16#64 rfl] using hm, hQ⟩

theorem lk_decl_induct_types_wp (Γ : Env) (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec) :
    ∀ xs m Q X, lkFieldGetSpec 2 xs m Q X → Func.wp Γ lk_decl_induct_types.body xs m Q X := by
  dsimp [lk_decl_induct_types]; rintro ⟨o, ⟨⟩⟩ m Q X ⟨v, R, hm, hQ⟩
  unfold Func.wp lk_decl_induct_types_body; sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
    exact ⟨v, R, by simpa [bv_add_assoc_eq' o 8#64 16#64 24#64 rfl] using hm, hQ⟩

theorem lk_indtype_name_wp (Γ : Env) (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec) :
    ∀ xs m Q X, lkFieldGetSpec 0 xs m Q X → Func.wp Γ lk_indtype_name.body xs m Q X := by
  dsimp [lk_indtype_name]; rintro ⟨o, ⟨⟩⟩ m Q X ⟨v, R, hm, hQ⟩
  unfold Func.wp lk_indtype_name_body; sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
    exact ⟨v, R, by simpa [bv_add_assoc_eq' o 8#64 0#64 8#64 rfl] using hm, hQ⟩

theorem lk_indtype_type_wp (Γ : Env) (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec) :
    ∀ xs m Q X, lkFieldGetSpec 1 xs m Q X → Func.wp Γ lk_indtype_type.body xs m Q X := by
  dsimp [lk_indtype_type]; rintro ⟨o, ⟨⟩⟩ m Q X ⟨v, R, hm, hQ⟩
  unfold Func.wp lk_indtype_type_body; sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
    exact ⟨v, R, by simpa [bv_add_assoc_eq' o 8#64 8#64 16#64 rfl] using hm, hQ⟩

theorem lk_indtype_ctors_wp (Γ : Env) (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec) :
    ∀ xs m Q X, lkFieldGetSpec 2 xs m Q X → Func.wp Γ lk_indtype_ctors.body xs m Q X := by
  dsimp [lk_indtype_ctors]; rintro ⟨o, ⟨⟩⟩ m Q X ⟨v, R, hm, hQ⟩
  unfold Func.wp lk_indtype_ctors_body; sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
    exact ⟨v, R, by simpa [bv_add_assoc_eq' o 8#64 16#64 24#64 rfl] using hm, hQ⟩

theorem lk_indtype_is_impredicative_wp (Γ : Env)
    (hGetU8 : Γ.Has "lk_ctor_get_uint8" lkCtorGetU8Spec) :
    ∀ xs m Q X, lkScalarU8GetSpec 24 xs m Q X →
      Func.wp Γ lk_indtype_is_impredicative.body xs m Q X := by
  dsimp [lk_indtype_is_impredicative]; rintro ⟨o, ⟨⟩⟩ m Q X ⟨v, R, hm, hQ⟩
  unfold Func.wp lk_indtype_is_impredicative_body; sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hGetU8; dsimp only [vals, Arg.val, lkCtorGetU8Spec]
    exact ⟨v, R, by simpa [bv_add_assoc_eq' o 8#64 24#64 32#64 rfl] using hm, hQ⟩

theorem lk_indtype_is_k_wp (Γ : Env)
    (hGetU8 : Γ.Has "lk_ctor_get_uint8" lkCtorGetU8Spec) :
    ∀ xs m Q X, lkScalarU8GetSpec 25 xs m Q X →
      Func.wp Γ lk_indtype_is_k.body xs m Q X := by
  dsimp [lk_indtype_is_k]; rintro ⟨o, ⟨⟩⟩ m Q X ⟨v, R, hm, hQ⟩
  unfold Func.wp lk_indtype_is_k_body; sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hGetU8; dsimp only [vals, Arg.val, lkCtorGetU8Spec]
    exact ⟨v, R, by simpa [bv_add_assoc_eq' o 8#64 25#64 33#64 rfl] using hm, hQ⟩

theorem lk_indtype_has_projections_wp (Γ : Env)
    (hGetU8 : Γ.Has "lk_ctor_get_uint8" lkCtorGetU8Spec) :
    ∀ xs m Q X, lkScalarU8GetSpec 26 xs m Q X →
      Func.wp Γ lk_indtype_has_projections.body xs m Q X := by
  dsimp [lk_indtype_has_projections]; rintro ⟨o, ⟨⟩⟩ m Q X ⟨v, R, hm, hQ⟩
  unfold Func.wp lk_indtype_has_projections_body; sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hGetU8; dsimp only [vals, Arg.val, lkCtorGetU8Spec]
    exact ⟨v, R, by simpa [bv_add_assoc_eq' o 8#64 26#64 34#64 rfl] using hm, hQ⟩

theorem lk_indtype_has_eta_wp (Γ : Env)
    (hGetU8 : Γ.Has "lk_ctor_get_uint8" lkCtorGetU8Spec) :
    ∀ xs m Q X, lkScalarU8GetSpec 27 xs m Q X →
      Func.wp Γ lk_indtype_has_eta.body xs m Q X := by
  dsimp [lk_indtype_has_eta]; rintro ⟨o, ⟨⟩⟩ m Q X ⟨v, R, hm, hQ⟩
  unfold Func.wp lk_indtype_has_eta_body; sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hGetU8; dsimp only [vals, Arg.val, lkCtorGetU8Spec]
    exact ⟨v, R, by simpa [bv_add_assoc_eq' o 8#64 27#64 35#64 rfl] using hm, hQ⟩

theorem lk_indtype_has_large_elim_wp (Γ : Env)
    (hGetU8 : Γ.Has "lk_ctor_get_uint8" lkCtorGetU8Spec) :
    ∀ xs m Q X, lkScalarU8GetSpec 28 xs m Q X →
      Func.wp Γ lk_indtype_has_large_elim.body xs m Q X := by
  dsimp [lk_indtype_has_large_elim]; rintro ⟨o, ⟨⟩⟩ m Q X ⟨v, R, hm, hQ⟩
  unfold Func.wp lk_indtype_has_large_elim_body; sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hGetU8; dsimp only [vals, Arg.val, lkCtorGetU8Spec]
    exact ⟨v, R, by simpa [bv_add_assoc_eq' o 8#64 28#64 36#64 rfl] using hm, hQ⟩

theorem lk_ctor_decl_name_wp (Γ : Env) (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec) :
    ∀ xs m Q X, lkFieldGetSpec 0 xs m Q X → Func.wp Γ lk_ctor_decl_name.body xs m Q X := by
  dsimp [lk_ctor_decl_name]; rintro ⟨o, ⟨⟩⟩ m Q X ⟨v, R, hm, hQ⟩
  unfold Func.wp lk_ctor_decl_name_body; sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
    exact ⟨v, R, by simpa [bv_add_assoc_eq' o 8#64 0#64 8#64 rfl] using hm, hQ⟩

theorem lk_ctor_decl_type_wp (Γ : Env) (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec) :
    ∀ xs m Q X, lkFieldGetSpec 1 xs m Q X → Func.wp Γ lk_ctor_decl_type.body xs m Q X := by
  dsimp [lk_ctor_decl_type]; rintro ⟨o, ⟨⟩⟩ m Q X ⟨v, R, hm, hQ⟩
  unfold Func.wp lk_ctor_decl_type_body; sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
    exact ⟨v, R, by simpa [bv_add_assoc_eq' o 8#64 8#64 16#64 rfl] using hm, hQ⟩

/-! ## 2. Compound `is_unsafe`, Recursor Index, & Structure Helper Specs & WP Proofs (`8` fns) -/

@[expose] def lkCinfoIsUnsafeSpec : Spec [i64] [i32] :=
  fun (ci, ()) m Q _ =>
    isTaggedScalar ci = false ∧
    ∃ (hdr : LeanObjHdr) (R : Mem 64 → Prop),
      (LeanObjHdr.bytesRep.atPtr ci hdr ⋆ R) m ∧
      if hdr.tag = 0#8 then
        ∃ (vp : BitVec 64) (u : BitVec 8) (R1 R2 : Mem 64 → Prop),
          (cell64 (ci + 8#64) vp ⋆ R1) m ∧ (cell (t := i8) (vp + 16#64) u ⋆ R2) m ∧
          Q (u.setWidth 32, ()) m
      else if hdr.tag = 1#8 then
        ∃ (vp : BitVec 64) (s : BitVec 8) (R1 R2 : Mem 64 → Prop),
          (cell64 (ci + 8#64) vp ⋆ R1) m ∧ (cell (t := i8) (vp + 40#64) s ⋆ R2) m ∧
          Q (if s = 0#8 then 1#32 else 0#32, ()) m
      else if hdr.tag = 3#8 then
        ∃ (vp : BitVec 64) (u : BitVec 8) (R1 R2 : Mem 64 → Prop),
          (cell64 (ci + 8#64) vp ⋆ R1) m ∧ (cell (t := i8) (vp + 32#64) u ⋆ R2) m ∧
          Q (u.setWidth 32, ()) m
      else if hdr.tag = 5#8 then
        ∃ (vp : BitVec 64) (u : BitVec 8) (R1 R2 : Mem 64 → Prop),
          (cell64 (ci + 8#64) vp ⋆ R1) m ∧ (cell (t := i8) (vp + 57#64) u ⋆ R2) m ∧
          Q (u.setWidth 32, ()) m
      else if hdr.tag = 6#8 then
        ∃ (vp : BitVec 64) (u : BitVec 8) (R1 R2 : Mem 64 → Prop),
          (cell64 (ci + 8#64) vp ⋆ R1) m ∧ (cell (t := i8) (vp + 48#64) u ⋆ R2) m ∧
          Q (u.setWidth 32, ()) m
      else if hdr.tag = 7#8 then
        ∃ (vp : BitVec 64) (u : BitVec 8) (R1 R2 : Mem 64 → Prop),
          (cell64 (ci + 8#64) vp ⋆ R1) m ∧ (cell (t := i8) (vp + 65#64) u ⋆ R2) m ∧
          Q (u.setWidth 32, ()) m
      else
        Q (0#32, ()) m

theorem lk_cinfo_is_unsafe_wp (Γ : Env)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hAx : Γ.Has "lk_ax_val_is_unsafe" (lkScalarU8GetSpec 8))
    (hSaf : Γ.Has "lk_defn_val_safety" (lkScalarU8GetSpec 32))
    (hOpq : Γ.Has "lk_opaque_val_is_unsafe" (lkScalarU8GetSpec 24))
    (hInd : Γ.Has "lk_induct_val_is_unsafe" (lkScalarU8GetSpec 49))
    (hCtr : Γ.Has "lk_ctor_val_is_unsafe" (lkScalarU8GetSpec 40))
    (hRec : Γ.Has "lk_rec_val_is_unsafe" (lkScalarU8GetSpec 57)) :
    ∀ xs m Q X, lkCinfoIsUnsafeSpec xs m Q X → Func.wp Γ lk_cinfo_is_unsafe.body xs m Q X := by
  dsimp [lk_cinfo_is_unsafe]; rintro ⟨ci, ⟨⟩⟩ m Q X ⟨hns, hdr, R, hm, hbr⟩
  unfold Func.wp lk_cinfo_is_unsafe_body
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val, lkObjTagSpec]
      rw [ite_eq_right (by rw [hns]; decide)]; refine ⟨hdr, R, hm, ?_⟩
      by_cases h0 : hdr.tag = 0#8
      · rw [ite_eq_left h0] at hbr; rcases hbr with ⟨vp, u, R1, R2, hc1, hc2, hQ⟩
        have ht0 : hdr.tag.setWidth 32 = 0#32 := by rw [h0]; rfl
        sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
          refine ⟨vp, R1, by simpa [bv_add_assoc_eq' ci 8#64 0#64 8#64 rfl] using hc1, ?_⟩
          sym => fsteps_nogrp; ftactic =>
            apply wp_call_of_spec; apply hAx; dsimp only [vals, Arg.val, lkScalarU8GetSpec]
            exact ⟨u, R2, hc2, hQ⟩
      · have hn0 : hdr.tag.setWidth 32 ≠ 0#32 := fun he => h0 ((bv8_sw32_eq_iff _ _).mp he)
        rw [ite_eq_right h0] at hbr
        by_cases h1 : hdr.tag = 1#8
        · rw [ite_eq_left h1] at hbr; rcases hbr with ⟨vp, s, R1, R2, hc1, hc2, hQ⟩
          have ht1 : hdr.tag.setWidth 32 = 1#32 := by rw [h1]; rfl
          sym => fsteps; ftactic =>
            apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
            refine ⟨vp, R1, by simpa [bv_add_assoc_eq' ci 8#64 0#64 8#64 rfl] using hc1, ?_⟩
            sym => fsteps; ftactic =>
              apply wp_call_of_spec; apply hSaf; dsimp only [vals, Arg.val, lkScalarU8GetSpec]
              refine ⟨s, R2, hc2, ?_⟩
              by_cases hs : s = 0#8
              · subst hs; simp only [↓reduceIte] at hQ; sym => fsteps
              · have hsne : s.setWidth 32 ≠ 0#32 := (bv8_sw32_ne_zero_iff s).mpr hs
                rw [ite_eq_right hs] at hQ; sym => fsteps
        · have hn1 : hdr.tag.setWidth 32 ≠ 1#32 := fun he => h1 ((bv8_sw32_eq_iff _ _).mp he)
          rw [ite_eq_right h1] at hbr
          by_cases h3 : hdr.tag = 3#8
          · rw [ite_eq_left h3] at hbr; rcases hbr with ⟨vp, u, R1, R2, hc1, hc2, hQ⟩
            have ht3 : hdr.tag.setWidth 32 = 3#32 := by rw [h3]; rfl
            sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
              refine ⟨vp, R1, by simpa [bv_add_assoc_eq' ci 8#64 0#64 8#64 rfl] using hc1, ?_⟩
              sym => fsteps_nogrp; ftactic =>
                apply wp_call_of_spec; apply hOpq; dsimp only [vals, Arg.val, lkScalarU8GetSpec]
                exact ⟨u, R2, hc2, hQ⟩
          · have hn3 : hdr.tag.setWidth 32 ≠ 3#32 := fun he => h3 ((bv8_sw32_eq_iff _ _).mp he)
            rw [ite_eq_right h3] at hbr
            by_cases h5 : hdr.tag = 5#8
            · rw [ite_eq_left h5] at hbr; rcases hbr with ⟨vp, u, R1, R2, hc1, hc2, hQ⟩
              have ht5 : hdr.tag.setWidth 32 = 5#32 := by rw [h5]; rfl
              sym => fsteps_nogrp; ftactic =>
                apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
                refine ⟨vp, R1, by simpa [bv_add_assoc_eq' ci 8#64 0#64 8#64 rfl] using hc1, ?_⟩
                sym => fsteps_nogrp; ftactic =>
                  apply wp_call_of_spec; apply hInd; dsimp only [vals, Arg.val, lkScalarU8GetSpec]
                  exact ⟨u, R2, hc2, hQ⟩
            · have hn5 : hdr.tag.setWidth 32 ≠ 5#32 := fun he => h5 ((bv8_sw32_eq_iff _ _).mp he)
              rw [ite_eq_right h5] at hbr
              by_cases h6 : hdr.tag = 6#8
              · rw [ite_eq_left h6] at hbr; rcases hbr with ⟨vp, u, R1, R2, hc1, hc2, hQ⟩
                have ht6 : hdr.tag.setWidth 32 = 6#32 := by rw [h6]; rfl
                sym => fsteps_nogrp; ftactic =>
                  apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
                  refine ⟨vp, R1, by simpa [bv_add_assoc_eq' ci 8#64 0#64 8#64 rfl] using hc1, ?_⟩
                  sym => fsteps_nogrp; ftactic =>
                    apply wp_call_of_spec; apply hCtr; dsimp only [vals, Arg.val, lkScalarU8GetSpec]
                    exact ⟨u, R2, hc2, hQ⟩
              · have hn6 : hdr.tag.setWidth 32 ≠ 6#32 := fun he => h6 ((bv8_sw32_eq_iff _ _).mp he)
                rw [ite_eq_right h6] at hbr
                by_cases h7 : hdr.tag = 7#8
                · rw [ite_eq_left h7] at hbr; rcases hbr with ⟨vp, u, R1, R2, hc1, hc2, hQ⟩
                  have ht7 : hdr.tag.setWidth 32 = 7#32 := by rw [h7]; rfl
                  sym => fsteps_nogrp; ftactic =>
                    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
                    refine ⟨vp, R1, by simpa [bv_add_assoc_eq' ci 8#64 0#64 8#64 rfl] using hc1, ?_⟩
                    sym => fsteps_nogrp; ftactic =>
                      apply wp_call_of_spec; apply hRec
                      dsimp only [vals, Arg.val, lkScalarU8GetSpec]; exact ⟨u, R2, hc2, hQ⟩
                · have hn7 : hdr.tag.setWidth 32 ≠ 7#32 :=
                    fun he => h7 ((bv8_sw32_eq_iff _ _).mp he)
                  rw [ite_eq_right h7] at hbr; sym => fsteps

@[expose] def lkDeclIsUnsafeSpec : Spec [i64] [i32] :=
  fun (d, ()) m Q _ =>
    if d = 9#64 then Q (0#32, ()) m
    else
      isTaggedScalar d = false ∧
      ∃ (hdr : LeanObjHdr) (R : Mem 64 → Prop),
        (LeanObjHdr.bytesRep.atPtr d hdr ⋆ R) m ∧
        if hdr.tag = 0#8 then
          ∃ (vp : BitVec 64) (u : BitVec 8) (R1 R2 : Mem 64 → Prop),
            (cell64 (d + 8#64) vp ⋆ R1) m ∧ (cell (t := i8) (vp + 16#64) u ⋆ R2) m ∧
            Q (if u ≠ 0#8 then 1#32 else 0#32, ()) m
        else if hdr.tag = 1#8 then
          ∃ (vp : BitVec 64) (s : BitVec 8) (R1 R2 : Mem 64 → Prop),
            (cell64 (d + 8#64) vp ⋆ R1) m ∧ (cell (t := i8) (vp + 40#64) s ⋆ R2) m ∧
            Q (if s = 0#8 then 1#32 else 0#32, ()) m
        else if hdr.tag = 3#8 then
          ∃ (vp : BitVec 64) (u : BitVec 8) (R1 R2 : Mem 64 → Prop),
            (cell64 (d + 8#64) vp ⋆ R1) m ∧ (cell (t := i8) (vp + 32#64) u ⋆ R2) m ∧
            Q (if u ≠ 0#8 then 1#32 else 0#32, ()) m
        else if hdr.tag = 5#8 then
          Q (1#32, ()) m
        else if hdr.tag = 6#8 then
          ∃ (u : BitVec 8) (Ru : Mem 64 → Prop),
            (cell (t := i8) (d + 32#64) u ⋆ Ru) m ∧
            Q (if u ≠ 0#8 then 1#32 else 0#32, ()) m
        else
          Q (0#32, ()) m

theorem lk_decl_is_unsafe_wp (Γ : Env)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hGetU8 : Γ.Has "lk_ctor_get_uint8" lkCtorGetU8Spec)
    (hAx : Γ.Has "lk_ax_val_is_unsafe" (lkScalarU8GetSpec 8))
    (hSaf : Γ.Has "lk_defn_val_safety" (lkScalarU8GetSpec 32))
    (hOpq : Γ.Has "lk_opaque_val_is_unsafe" (lkScalarU8GetSpec 24)) :
    ∀ xs m Q X, lkDeclIsUnsafeSpec xs m Q X → Func.wp Γ lk_decl_is_unsafe.body xs m Q X := by
  dsimp [lk_decl_is_unsafe]; rintro ⟨d, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_decl_is_unsafe_body; dsimp only [lkDeclIsUnsafeSpec] at hspec
  by_cases hq : d = 9#64
  · rw [ite_eq_left hq] at hspec; subst hq
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val, lkObjTagSpec]
      rw [ite_eq_left (by decide)]; unfold lkUnbox; sym => fsteps
  · rw [ite_eq_right hq] at hspec; rcases hspec with ⟨hns, hdr, R, hm, hbr⟩
    sym =>
      fsteps_nogrp
      ftactic =>
        apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val, lkObjTagSpec]
        rw [ite_eq_right (by rw [hns]; decide)]; refine ⟨hdr, R, hm, ?_⟩
        by_cases h0 : hdr.tag = 0#8
        · rw [ite_eq_left h0] at hbr; rcases hbr with ⟨vp, u, R1, R2, hc1, hc2, hQ⟩
          have ht0 : hdr.tag.setWidth 32 = 0#32 := by rw [h0]; rfl
          sym => fsteps; ftactic =>
            apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
            refine ⟨vp, R1, by simpa [bv_add_assoc_eq' d 8#64 0#64 8#64 rfl] using hc1, ?_⟩
            sym => fsteps; ftactic =>
              apply wp_call_of_spec; apply hAx; dsimp only [vals, Arg.val, lkScalarU8GetSpec]
              refine ⟨u, R2, hc2, ?_⟩
              by_cases hu : u = 0#8
              · subst hu; simp only [not_true_eq_false, ↓reduceIte] at hQ; sym => fsteps
              · have hne : u.setWidth 32 ≠ 0#32 := (bv8_sw32_ne_zero_iff u).mpr hu
                rw [ite_eq_left hu] at hQ; sym => fsteps
        · have hn0 : hdr.tag.setWidth 32 ≠ 0#32 := fun he => h0 ((bv8_sw32_eq_iff _ _).mp he)
          rw [ite_eq_right h0] at hbr
          by_cases h1 : hdr.tag = 1#8
          · rw [ite_eq_left h1] at hbr; rcases hbr with ⟨vp, s, R1, R2, hc1, hc2, hQ⟩
            have ht1 : hdr.tag.setWidth 32 = 1#32 := by rw [h1]; rfl
            sym => fsteps; ftactic =>
              apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
              refine ⟨vp, R1, by simpa [bv_add_assoc_eq' d 8#64 0#64 8#64 rfl] using hc1, ?_⟩
              sym => fsteps; ftactic =>
                apply wp_call_of_spec; apply hSaf; dsimp only [vals, Arg.val, lkScalarU8GetSpec]
                refine ⟨s, R2, hc2, ?_⟩
                by_cases hs : s = 0#8
                · subst hs; simp only [↓reduceIte] at hQ; sym => fsteps
                · have hsne : s.setWidth 32 ≠ 0#32 := (bv8_sw32_ne_zero_iff s).mpr hs
                  rw [ite_eq_right hs] at hQ; sym => fsteps
          · have hn1 : hdr.tag.setWidth 32 ≠ 1#32 := fun he => h1 ((bv8_sw32_eq_iff _ _).mp he)
            rw [ite_eq_right h1] at hbr
            by_cases h3 : hdr.tag = 3#8
            · rw [ite_eq_left h3] at hbr; rcases hbr with ⟨vp, u, R1, R2, hc1, hc2, hQ⟩
              have ht3 : hdr.tag.setWidth 32 = 3#32 := by rw [h3]; rfl
              sym => fsteps; ftactic =>
                apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
                refine ⟨vp, R1, by simpa [bv_add_assoc_eq' d 8#64 0#64 8#64 rfl] using hc1, ?_⟩
                sym => fsteps; ftactic =>
                  apply wp_call_of_spec; apply hOpq; dsimp only [vals, Arg.val, lkScalarU8GetSpec]
                  refine ⟨u, R2, hc2, ?_⟩
                  by_cases hu : u = 0#8
                  · subst hu; simp only [not_true_eq_false, ↓reduceIte] at hQ; sym => fsteps
                  · have hne : u.setWidth 32 ≠ 0#32 := (bv8_sw32_ne_zero_iff u).mpr hu
                    rw [ite_eq_left hu] at hQ; sym => fsteps
            · have hn3 : hdr.tag.setWidth 32 ≠ 3#32 := fun he => h3 ((bv8_sw32_eq_iff _ _).mp he)
              rw [ite_eq_right h3] at hbr
              by_cases h5 : hdr.tag = 5#8
              · rw [ite_eq_left h5] at hbr
                have ht5 : hdr.tag.setWidth 32 = 5#32 := by rw [h5]; rfl
                sym => fsteps
              · have hn5 : hdr.tag.setWidth 32 ≠ 5#32 :=
                  fun he => h5 ((bv8_sw32_eq_iff _ _).mp he)
                rw [ite_eq_right h5] at hbr
                by_cases h6 : hdr.tag = 6#8
                · rw [ite_eq_left h6] at hbr; rcases hbr with ⟨u, Ru, hcu, hQ⟩
                  have ht6 : hdr.tag.setWidth 32 = 6#32 := by rw [h6]; rfl
                  sym => fsteps; ftactic =>
                    apply wp_call_of_spec; apply hGetU8; dsimp only [vals, Arg.val, lkCtorGetU8Spec]
                    refine ⟨u, Ru, by simpa [bv_add_assoc_eq' d 8#64 24#64 32#64 rfl] using hcu, ?_⟩
                    by_cases hu : u = 0#8
                    · subst hu; simp only [not_true_eq_false, ↓reduceIte] at hQ
                      sym => fsteps
                    · have hne : u.setWidth 32 ≠ 0#32 := (bv8_sw32_ne_zero_iff u).mpr hu
                      rw [ite_eq_left hu] at hQ; sym => fsteps
                · have hn6 : hdr.tag.setWidth 32 ≠ 6#32 :=
                    fun he => h6 ((bv8_sw32_eq_iff _ _).mp he)
                  rw [ite_eq_right h6] at hbr; sym => fsteps

/-- Read-only `Nat` value witness compatible with `lkNatToU64SatSpec`. -/
@[expose] def lkNatSatValAt (o u : BitVec 64) (m : Mem 64) : Prop :=
  ∀ Q X, Q (u, ()) m → lkNatToU64SatSpec (o, ()) m Q X

@[expose] def lkRecValFirstMinorIdxSpec : Spec [i64] [i64] :=
  fun (v, ()) m Q _ =>
    ∃ (npp nmp u1 u2 : BitVec 64) (R1 R2 : Mem 64 → Prop),
      (cell64 (v + 24#64) npp ⋆ R1) m ∧ (cell64 (v + 40#64) nmp ⋆ R2) m ∧
      lkNatSatValAt npp u1 m ∧ lkNatSatValAt nmp u2 m ∧
      Q (u1 + u2, ()) m

theorem lk_rec_val_get_first_minor_idx_wp (Γ : Env)
    (hNp : Γ.Has "lk_rec_val_nparams" (lkFieldGetSpec 2))
    (hNm : Γ.Has "lk_rec_val_nmotives" (lkFieldGetSpec 4))
    (hSat : Γ.Has "lk_nat_to_u64_sat" lkNatToU64SatSpec) :
    ∀ xs m Q X, lkRecValFirstMinorIdxSpec xs m Q X →
      Func.wp Γ lk_rec_val_get_first_minor_idx.body xs m Q X := by
  dsimp [lk_rec_val_get_first_minor_idx]
  rintro ⟨v, ⟨⟩⟩ m Q X ⟨npp, nmp, u1, u2, R1, R2, hc1, hc2, hs1, hs2, hQ⟩
  unfold Func.wp lk_rec_val_get_first_minor_idx_body
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec; apply hNp; dsimp only [vals, Arg.val, lkFieldGetSpec]
      refine ⟨npp, R1, hc1, ?_⟩
      sym =>
        fsteps_nogrp
        ftactic =>
          apply wp_call_of_spec; apply hSat; dsimp only [vals, Arg.val]
          refine hs1 _ _ ?_
          sym =>
            fsteps_nogrp
            ftactic =>
              apply wp_call_of_spec; apply hNm; dsimp only [vals, Arg.val, lkFieldGetSpec]
              refine ⟨nmp, R2, hc2, ?_⟩
              sym =>
                fsteps_nogrp
                ftactic =>
                  apply wp_call_of_spec; apply hSat; dsimp only [vals, Arg.val]
                  refine hs2 _ _ ?_
                  sym => fsteps

@[expose] def lkRecValFirstIndexIdxSpec : Spec [i64] [i64] :=
  fun (v, ()) m Q _ =>
    ∃ (npp nmp nminp u1 u2 u3 : BitVec 64) (R1 R2 R3 : Mem 64 → Prop),
      (cell64 (v + 24#64) npp ⋆ R1) m ∧ (cell64 (v + 40#64) nmp ⋆ R2) m ∧
      (cell64 (v + 48#64) nminp ⋆ R3) m ∧
      lkNatSatValAt npp u1 m ∧ lkNatSatValAt nmp u2 m ∧ lkNatSatValAt nminp u3 m ∧
      Q (u1 + u2 + u3, ()) m

theorem lk_rec_val_get_first_index_idx_wp (Γ : Env)
    (hFm : Γ.Has "lk_rec_val_get_first_minor_idx" lkRecValFirstMinorIdxSpec)
    (hNmin : Γ.Has "lk_rec_val_nminors" (lkFieldGetSpec 5))
    (hSat : Γ.Has "lk_nat_to_u64_sat" lkNatToU64SatSpec) :
    ∀ xs m Q X, lkRecValFirstIndexIdxSpec xs m Q X →
      Func.wp Γ lk_rec_val_get_first_index_idx.body xs m Q X := by
  dsimp [lk_rec_val_get_first_index_idx]
  rintro ⟨v, ⟨⟩⟩ m Q X ⟨npp, nmp, nminp, u1, u2, u3, R1, R2, R3, hc1, hc2, hc3, hs1, hs2, hs3, hQ⟩
  unfold Func.wp lk_rec_val_get_first_index_idx_body
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec; apply hFm; dsimp only [vals, Arg.val, lkRecValFirstMinorIdxSpec]
      refine ⟨npp, nmp, u1, u2, R1, R2, hc1, hc2, hs1, hs2, ?_⟩
      sym =>
        fsteps_nogrp
        ftactic =>
          apply wp_call_of_spec; apply hNmin; dsimp only [vals, Arg.val, lkFieldGetSpec]
          refine ⟨nminp, R3, hc3, ?_⟩
          sym =>
            fsteps_nogrp
            ftactic =>
              apply wp_call_of_spec; apply hSat; dsimp only [vals, Arg.val]
              refine hs3 _ _ ?_
              sym => fsteps

@[expose] def lkRecValMajorIdxSpec : Spec [i64] [i64] :=
  fun (v, ()) m Q _ =>
    ∃ (npp nmp nminp nip u1 u2 u3 u4 : BitVec 64) (R1 R2 R3 R4 : Mem 64 → Prop),
      (cell64 (v + 24#64) npp ⋆ R1) m ∧ (cell64 (v + 40#64) nmp ⋆ R2) m ∧
      (cell64 (v + 48#64) nminp ⋆ R3) m ∧ (cell64 (v + 32#64) nip ⋆ R4) m ∧
      lkNatSatValAt npp u1 m ∧ lkNatSatValAt nmp u2 m ∧
      lkNatSatValAt nminp u3 m ∧ lkNatSatValAt nip u4 m ∧
      Q (u1 + u2 + u3 + u4, ()) m

theorem lk_rec_val_get_major_idx_wp (Γ : Env)
    (hFi : Γ.Has "lk_rec_val_get_first_index_idx" lkRecValFirstIndexIdxSpec)
    (hNi : Γ.Has "lk_rec_val_nindices" (lkFieldGetSpec 3))
    (hSat : Γ.Has "lk_nat_to_u64_sat" lkNatToU64SatSpec) :
    ∀ xs m Q X, lkRecValMajorIdxSpec xs m Q X →
      Func.wp Γ lk_rec_val_get_major_idx.body xs m Q X := by
  dsimp [lk_rec_val_get_major_idx]
  rintro ⟨v, ⟨⟩⟩ m Q X
    ⟨npp, nmp, nminp, nip, u1, u2, u3, u4, R1, R2, R3, R4, hc1, hc2, hc3, hc4,
     hs1, hs2, hs3, hs4, hQ⟩
  unfold Func.wp lk_rec_val_get_major_idx_body
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec; apply hFi; dsimp only [vals, Arg.val, lkRecValFirstIndexIdxSpec]
      refine ⟨npp, nmp, nminp, u1, u2, u3, R1, R2, R3, hc1, hc2, hc3, hs1, hs2, hs3, ?_⟩
      sym =>
        fsteps_nogrp
        ftactic =>
          apply wp_call_of_spec; apply hNi; dsimp only [vals, Arg.val, lkFieldGetSpec]
          refine ⟨nip, R4, hc4, ?_⟩
          sym =>
            fsteps_nogrp
            ftactic =>
              apply wp_call_of_spec; apply hSat; dsimp only [vals, Arg.val]
              refine hs4 _ _ ?_
              sym => fsteps

/-- Read-only binder-peeling chain matching `lk_rec_val_get_major_induct`: peels `n`
`forallE`/`lam` binders from `e` to reach `eOut` (returning `none` on non-binder). -/
@[expose] def lkBinderPeelAt : Nat → BitVec 64 → Option (BitVec 64) → Mem 64 → Prop
  | 0, e, res, _ => res = some e
  | n + 1, e, res, m =>
    if e = 0#64 ∨ isTaggedScalar e = true then res = none
    else
      ∃ (hdr : LeanObjHdr) (R : Mem 64 → Prop),
        (LeanObjHdr.bytesRep.atPtr e hdr ⋆ R) m ∧
        if hdr.tag = 7#8 ∨ hdr.tag = 6#8 then
          ∃ (bd : BitVec 64) (Rb : Mem 64 → Prop),
            (cell64 (e + 24#64) bd ⋆ Rb) m ∧ lkBinderPeelAt n bd res m
        else
          res = none

/-- Read-only `App`-spine head peel matching `lk_rec_val_get_major_induct`. -/
@[expose] def lkAppHeadConstAt : Nat → BitVec 64 → BitVec 64 → Mem 64 → Prop
  | 0, dom, out, m =>
    if dom = 0#64 ∨ isTaggedScalar dom = true then out = 1#64
    else
      ∃ (hdr : LeanObjHdr) (R : Mem 64 → Prop),
        (LeanObjHdr.bytesRep.atPtr dom hdr ⋆ R) m ∧
        hdr.tag ≠ 5#8 ∧
        if hdr.tag = 4#8 then
          ∃ (nm : BitVec 64) (Rn : Mem 64 → Prop),
            (cell64 (dom + 8#64) nm ⋆ Rn) m ∧ out = nm
        else out = 1#64
  | k + 1, dom, out, m =>
    dom ≠ 0#64 ∧ isTaggedScalar dom = false ∧
    ∃ (hdr : LeanObjHdr) (fn : BitVec 64) (R1 R2 : Mem 64 → Prop),
      hdr.tag = 5#8 ∧ (LeanObjHdr.bytesRep.atPtr dom hdr ⋆ R1) m ∧
      (cell64 (dom + 8#64) fn ⋆ R2) m ∧ lkAppHeadConstAt k fn out m

@[expose] def lkRecValMajorInductSpec : Spec [i64] [i64] :=
  fun (v, ()) m Q _ =>
    ∃ (npp nmp nminp nip u1 u2 u3 u4 cv ty : BitVec 64)
      (R1 R2 R3 R4 Rc Rt : Mem 64 → Prop),
      (cell64 (v + 24#64) npp ⋆ R1) m ∧ (cell64 (v + 40#64) nmp ⋆ R2) m ∧
      (cell64 (v + 48#64) nminp ⋆ R3) m ∧ (cell64 (v + 32#64) nip ⋆ R4) m ∧
      lkNatSatValAt npp u1 m ∧ lkNatSatValAt nmp u2 m ∧
      lkNatSatValAt nminp u3 m ∧ lkNatSatValAt nip u4 m ∧
      (cell64 (v + 8#64) cv ⋆ Rc) m ∧ (cell64 (cv + 24#64) ty ⋆ Rt) m ∧
      ∃ (peeled : Option (BitVec 64)),
        lkBinderPeelAt (u1 + u2 + u3 + u4).toNat ty peeled m ∧
        match peeled with
        | none => Q (1#64, ()) m
        | some e =>
          if e = 0#64 ∨ isTaggedScalar e = true then Q (1#64, ()) m
          else
            ∃ (hdr : LeanObjHdr) (Re : Mem 64 → Prop),
              (LeanObjHdr.bytesRep.atPtr e hdr ⋆ Re) m ∧
              if hdr.tag = 7#8 ∨ hdr.tag = 6#8 then
                ∃ (dom out : BitVec 64) (k : Nat) (Rd : Mem 64 → Prop),
                  (cell64 (e + 16#64) dom ⋆ Rd) m ∧ lkAppHeadConstAt k dom out m ∧ Q (out, ()) m
              else Q (1#64, ()) m

theorem lk_rec_val_get_major_induct_wp (Γ : Env)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hCvTy : Γ.Has "lk_cval_type" (lkFieldGetSpec 2))
    (hMaj : Γ.Has "lk_rec_val_get_major_idx" lkRecValMajorIdxSpec) :
    ∀ xs m Q X, lkRecValMajorInductSpec xs m Q X →
      Func.wp Γ lk_rec_val_get_major_induct.body xs m Q X := by
  dsimp [lk_rec_val_get_major_induct]
  rintro ⟨v, ⟨⟩⟩ m Q X
    ⟨npp, nmp, nminp, nip, u1, u2, u3, u4, cv, ty, R1, R2, R3, R4, Rc, Rt,
     hc1, hc2, hc3, hc4, hs1, hs2, hs3, hs4, hcv, hty, peeled, hpeel, hpost⟩
  let idx := u1 + u2 + u3 + u4
  unfold Func.wp lk_rec_val_get_major_induct_body
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec; apply hMaj; dsimp only [vals, Arg.val, lkRecValMajorIdxSpec]
      refine ⟨npp, nmp, nminp, nip, u1, u2, u3, u4, R1, R2, R3, R4,
        hc1, hc2, hc3, hc4, hs1, hs2, hs3, hs4, ?_⟩
      sym =>
        fsteps_nogrp
        ftactic =>
          apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
          refine ⟨cv, Rc, by simpa [bv_add_assoc_eq' v 8#64 0#64 8#64 rfl] using hcv, ?_⟩
          sym =>
            fsteps_nogrp
            ftactic =>
              apply wp_call_of_spec; apply hCvTy; dsimp only [vals, Arg.val, lkFieldGetSpec]
              refine ⟨ty, Rt, hty, ?_⟩
              sym =>
                fsteps_nogrp
                ftactic =>
                  refine wp_while_record (ts := [i64, i64]) (α := BitVec 64 × BitVec 64)
                    (fun s => (s.1, s.2, ())) (fun s => idx.toNat - s.2.toNat)
                    (fun s => s.2.toNat ≤ idx.toNat ∧
                      lkBinderPeelAt (idx.toNat - s.2.toNat) s.1 peeled m)
                    (fun _ => Eq m) emp
                    (fun _L hL => hL (ty, 0#64) m ⟨Nat.zero_le _, by
                      rw [show (0#64 : BitVec 64).toNat = 0 from rfl, Nat.sub_zero]; exact hpeel⟩
                      (by rw [sep_emp]))
                    fun _L ⟨cur, i⟩ m1 ⟨hile, hpcur⟩ hm1 ih => ?_
                  rw [sep_emp] at hm1; subst hm1
                  dsimp only [Blocks.get] at hile hpcur ⊢
                  by_cases hilt : i.toNat < idx.toNat
                  · have hult : i.ult idx = true := by simp [BitVec.ult, hilt]
                    have hrem : idx.toNat - i.toNat = (idx.toNat - (i.toNat + 1)) + 1 := by omega
                    rw [hrem] at hpcur; unfold lkBinderPeelAt at hpcur
                    by_cases hbad : cur = 0#64 ∨ isTaggedScalar cur = true
                    · rw [ite_eq_left hbad] at hpcur; subst hpcur
                      dsimp only at hpost
                      rcases hbad with rfl | hsc
                      · sym => fsteps
                      · have hand := (isTaggedScalar_iff_and1_ne' cur).mp hsc
                        by_cases h0 : cur = 0#64
                        · subst h0; exact absurd rfl hand
                        · sym => fsteps
                    · rw [ite_eq_right hbad] at hpcur
                      have ⟨hc0, hsc_ne⟩ := not_or.mp hbad
                      have hns : isTaggedScalar cur = false := Bool.eq_false_iff.mpr hsc_ne
                      have hand0 := (isTaggedScalar_false_iff_and1_eq' cur).mp hns
                      rcases hpcur with ⟨hdr, Rcur, hmcur, hbr⟩
                      sym =>
                        fsteps
                        ftactic =>
                          apply wp_call_of_spec; apply hTag
                          dsimp only [vals, Arg.val, lkObjTagSpec]
                          rw [ite_eq_right hsc_ne]; refine ⟨hdr, Rcur, hmcur, ?_⟩
                          by_cases h7 : hdr.tag = 7#8
                          · rw [ite_eq_left (Or.inl h7)] at hbr
                            rcases hbr with ⟨bd, Rbd, hcbd, hpbd⟩
                            have ht7 : hdr.tag.setWidth 32 = 7#32 := by rw [h7]; rfl
                            have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
                              rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                                Nat.mod_eq_of_lt (by have := idx.isLt; omega)]
                            sym => fsteps; ftactic =>
                              apply wp_call_of_spec; apply hGet
                              dsimp only [vals, Arg.val, lkCtorGetSpec]
                              refine ⟨bd, Rbd,
                                by simpa [bv_add_assoc_eq' cur 8#64 16#64 24#64 rfl] using hcbd, ?_⟩
                              sym => fsteps; tactic =>
                                exact ih (bd, i + 1#64) m (by dsimp only; rw [hi1]; omega)
                                  ⟨by rw [hi1]; omega, by dsimp only; rw [hi1]; exact hpbd⟩
                                  (by rw [sep_emp])
                          · have hn7 : hdr.tag.setWidth 32 ≠ 7#32 :=
                              fun he => h7 ((bv8_sw32_eq_iff _ _).mp he)
                            by_cases h6 : hdr.tag = 6#8
                            · rw [ite_eq_left (Or.inr h6)] at hbr
                              rcases hbr with ⟨bd, Rbd, hcbd, hpbd⟩
                              have ht6 : hdr.tag.setWidth 32 = 6#32 := by rw [h6]; rfl
                              have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
                                rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                                  Nat.mod_eq_of_lt (by have := idx.isLt; omega)]
                              sym => fsteps; ftactic =>
                                apply wp_call_of_spec; apply hGet
                                dsimp only [vals, Arg.val, lkCtorGetSpec]
                                refine ⟨bd, Rbd,
                                  by simpa [bv_add_assoc_eq' cur 8#64 16#64 24#64 rfl] using hcbd,
                                  ?_⟩
                                sym => fsteps; tactic =>
                                  exact ih (bd, i + 1#64) m (by dsimp only; rw [hi1]; omega)
                                    ⟨by rw [hi1]; omega, by dsimp only; rw [hi1]; exact hpbd⟩
                                    (by rw [sep_emp])
                            · have hn6 : hdr.tag.setWidth 32 ≠ 6#32 :=
                                fun he => h6 ((bv8_sw32_eq_iff _ _).mp he)
                              have hn67 : ¬ (hdr.tag = 7#8 ∨ hdr.tag = 6#8) := fun h => h.elim h7 h6
                              rw [ite_eq_right hn67] at hbr; subst hbr
                              dsimp only at hpost
                              sym => fsteps
                  · have hult : i.ult idx = false := by simp [BitVec.ult, hilt]
                    have hz : idx.toNat - i.toNat = 0 := by omega
                    rw [hz] at hpcur; unfold lkBinderPeelAt at hpcur; subst hpcur
                    dsimp only at hpost
                    by_cases hbad : cur = 0#64 ∨ isTaggedScalar cur = true
                    · rw [ite_eq_left hbad] at hpost
                      rcases hbad with rfl | hsc
                      · sym => fsteps
                      · have hand := (isTaggedScalar_iff_and1_ne' cur).mp hsc
                        by_cases h0 : cur = 0#64
                        · subst h0; exact absurd rfl hand
                        · sym => fsteps
                    · rw [ite_eq_right hbad] at hpost
                      have ⟨hc0, hsc_ne⟩ := not_or.mp hbad
                      have hns : isTaggedScalar cur = false := Bool.eq_false_iff.mpr hsc_ne
                      have hand0 := (isTaggedScalar_false_iff_and1_eq' cur).mp hns
                      rcases hpost with ⟨hdr, Re, hme, hbr⟩
                      sym =>
                        fsteps
                        ftactic =>
                          apply wp_call_of_spec; apply hTag
                          dsimp only [vals, Arg.val, lkObjTagSpec]
                          rw [ite_eq_right hsc_ne]; refine ⟨hdr, Re, hme, ?_⟩
                          by_cases h67 : hdr.tag = 7#8 ∨ hdr.tag = 6#8
                          · rw [ite_eq_left h67] at hbr
                            rcases hbr with ⟨dom0, out, k0, Rd, hcdom, happ0, hQ⟩
                            rcases h67 with h7 | h6
                            · have ht7 : hdr.tag.setWidth 32 = 7#32 := by rw [h7]; rfl
                              sym =>
                                fsteps
                                ftactic =>
                                  apply wp_call_of_spec; apply hGet
                                  dsimp only [vals, Arg.val, lkCtorGetSpec]
                                  refine ⟨dom0, Rd,
                                    by simpa [bv_add_assoc_eq' cur 8#64 8#64 16#64 rfl] using hcdom,
                                    ?_⟩
                                  sym =>
                                    fsteps_nogrp
                                    ftactic =>
                                      refine wp_while_record (ts := [i64]) (α := BitVec 64 × Nat)
                                        (fun s => (s.1, ())) (fun s => s.2)
                                        (fun s => lkAppHeadConstAt s.2 s.1 out m)
                                        (fun _ => Eq m) emp
                                        (fun _L hL => hL (dom0, k0) m happ0 (by rw [sep_emp]))
                                        fun _L ⟨d, rem⟩ m2 hd hm2 ih2 => ?_
                                      rw [sep_emp] at hm2; subst hm2
                                      dsimp only [Blocks.get] at hd ⊢
                                      cases rem with
                                      | zero =>
                                        unfold lkAppHeadConstAt at hd
                                        by_cases hdb : d = 0#64 ∨ isTaggedScalar d = true
                                        · rw [ite_eq_left hdb] at hd; subst hd
                                          rcases hdb with rfl | hsc
                                          · sym => fsteps
                                          · have hand := (isTaggedScalar_iff_and1_ne' d).mp hsc
                                            by_cases hd0 : d = 0#64
                                            · subst hd0; exact absurd rfl hand
                                            · sym => fsteps
                                        · rw [ite_eq_right hdb] at hd
                                          have ⟨hd0, hdsc_ne⟩ := not_or.mp hdb
                                          have hdns : isTaggedScalar d = false :=
                                            Bool.eq_false_iff.mpr hdsc_ne
                                          have hdand0 :=
                                            (isTaggedScalar_false_iff_and1_eq' d).mp hdns
                                          rcases hd with ⟨dhdr, Rdh, hmdh, hne5, hbr4⟩
                                          have htne5 : dhdr.tag.setWidth 32 ≠ 5#32 :=
                                            fun he => hne5 ((bv8_sw32_eq_iff _ _).mp he)
                                          sym =>
                                            fsteps
                                            ftactic =>
                                              apply wp_call_of_spec; apply hTag
                                              dsimp only [vals, Arg.val, lkObjTagSpec]
                                              rw [ite_eq_right hdsc_ne]
                                              refine ⟨dhdr, Rdh, hmdh, ?_⟩
                                              sym =>
                                                fsteps
                                                ftactic =>
                                                  apply wp_call_of_spec; apply hTag
                                                  dsimp only [vals, Arg.val, lkObjTagSpec]
                                                  rw [ite_eq_right hdsc_ne]
                                                  refine ⟨dhdr, Rdh, hmdh, ?_⟩
                                                  by_cases h4 : dhdr.tag = 4#8
                                                  · rw [ite_eq_left h4] at hbr4
                                                    rcases hbr4 with ⟨nm, Rn, hcnm, hout⟩
                                                    subst hout
                                                    have ht4 : dhdr.tag.setWidth 32 = 4#32 := by
                                                      rw [h4]; rfl
                                                    sym => fsteps_nogrp; ftactic =>
                                                      apply wp_call_of_spec; apply hGet
                                                      dsimp only [vals, Arg.val, lkCtorGetSpec]
                                                      exact ⟨out, Rn,
                                                        by simpa [bv_add_assoc_eq' d 8#64 0#64
                                                            8#64 rfl] using hcnm,
                                                        hQ⟩
                                                  · have htne4 : dhdr.tag.setWidth 32 ≠ 4#32 :=
                                                      fun he => h4 ((bv8_sw32_eq_iff _ _).mp he)
                                                    rw [ite_eq_right h4] at hbr4; subst hbr4
                                                    sym => fsteps
                                      | succ r =>
                                        rcases hd with ⟨hd0, hdns, dhdr, fn, Rd1, Rd2, ht5,
                                          hmd1, hcfn, hfn⟩
                                        have hdsc_ne : ¬ isTaggedScalar d = true := by
                                          rw [hdns]; decide
                                        have hdand0 := (isTaggedScalar_false_iff_and1_eq' d).mp hdns
                                        have hdt5 : dhdr.tag.setWidth 32 = 5#32 := by rw [ht5]; rfl
                                        sym =>
                                          fsteps
                                          ftactic =>
                                            apply wp_call_of_spec; apply hTag
                                            dsimp only [vals, Arg.val, lkObjTagSpec]
                                            rw [ite_eq_right hdsc_ne]; refine ⟨dhdr, Rd1, hmd1, ?_⟩
                                            sym =>
                                              fsteps_nogrp
                                              ftactic =>
                                                apply wp_call_of_spec; apply hGet
                                                dsimp only [vals, Arg.val, lkCtorGetSpec]
                                                refine ⟨fn, Rd2,
                                                  by simpa [bv_add_assoc_eq' d 8#64 0#64
                                                      8#64 rfl] using hcfn,
                                                  ?_⟩
                                                exact ih2 (fn, r) m (by dsimp only; omega) hfn
                                                  (by rw [sep_emp])
                            · have ht6 : hdr.tag.setWidth 32 = 6#32 := by rw [h6]; rfl
                              sym =>
                                fsteps
                                ftactic =>
                                  apply wp_call_of_spec; apply hGet
                                  dsimp only [vals, Arg.val, lkCtorGetSpec]
                                  refine ⟨dom0, Rd,
                                    by simpa [bv_add_assoc_eq' cur 8#64 8#64 16#64 rfl] using hcdom,
                                    ?_⟩
                                  sym =>
                                    fsteps_nogrp
                                    ftactic =>
                                      refine wp_while_record (ts := [i64]) (α := BitVec 64 × Nat)
                                        (fun s => (s.1, ())) (fun s => s.2)
                                        (fun s => lkAppHeadConstAt s.2 s.1 out m)
                                        (fun _ => Eq m) emp
                                        (fun _L hL => hL (dom0, k0) m happ0 (by rw [sep_emp]))
                                        fun _L ⟨d, rem⟩ m2 hd hm2 ih2 => ?_
                                      rw [sep_emp] at hm2; subst hm2
                                      dsimp only [Blocks.get] at hd ⊢
                                      cases rem with
                                      | zero =>
                                        unfold lkAppHeadConstAt at hd
                                        by_cases hdb : d = 0#64 ∨ isTaggedScalar d = true
                                        · rw [ite_eq_left hdb] at hd; subst hd
                                          rcases hdb with rfl | hsc
                                          · sym => fsteps
                                          · have hand := (isTaggedScalar_iff_and1_ne' d).mp hsc
                                            by_cases hd0 : d = 0#64
                                            · subst hd0; exact absurd rfl hand
                                            · sym => fsteps
                                        · rw [ite_eq_right hdb] at hd
                                          have ⟨hd0, hdsc_ne⟩ := not_or.mp hdb
                                          have hdns : isTaggedScalar d = false :=
                                            Bool.eq_false_iff.mpr hdsc_ne
                                          have hdand0 :=
                                            (isTaggedScalar_false_iff_and1_eq' d).mp hdns
                                          rcases hd with ⟨dhdr, Rdh, hmdh, hne5, hbr4⟩
                                          have htne5 : dhdr.tag.setWidth 32 ≠ 5#32 :=
                                            fun he => hne5 ((bv8_sw32_eq_iff _ _).mp he)
                                          sym =>
                                            fsteps
                                            ftactic =>
                                              apply wp_call_of_spec; apply hTag
                                              dsimp only [vals, Arg.val, lkObjTagSpec]
                                              rw [ite_eq_right hdsc_ne]
                                              refine ⟨dhdr, Rdh, hmdh, ?_⟩
                                              sym =>
                                                fsteps
                                                ftactic =>
                                                  apply wp_call_of_spec; apply hTag
                                                  dsimp only [vals, Arg.val, lkObjTagSpec]
                                                  rw [ite_eq_right hdsc_ne]
                                                  refine ⟨dhdr, Rdh, hmdh, ?_⟩
                                                  by_cases h4 : dhdr.tag = 4#8
                                                  · rw [ite_eq_left h4] at hbr4
                                                    rcases hbr4 with ⟨nm, Rn, hcnm, hout⟩
                                                    subst hout
                                                    have ht4 : dhdr.tag.setWidth 32 = 4#32 := by
                                                      rw [h4]; rfl
                                                    sym => fsteps_nogrp; ftactic =>
                                                      apply wp_call_of_spec; apply hGet
                                                      dsimp only [vals, Arg.val, lkCtorGetSpec]
                                                      exact ⟨out, Rn,
                                                        by simpa [bv_add_assoc_eq' d 8#64 0#64
                                                            8#64 rfl] using hcnm,
                                                        hQ⟩
                                                  · have htne4 : dhdr.tag.setWidth 32 ≠ 4#32 :=
                                                      fun he => h4 ((bv8_sw32_eq_iff _ _).mp he)
                                                    rw [ite_eq_right h4] at hbr4; subst hbr4
                                                    sym => fsteps
                                      | succ r =>
                                        rcases hd with ⟨hd0, hdns, dhdr, fn, Rd1, Rd2, ht5,
                                          hmd1, hcfn, hfn⟩
                                        have hdsc_ne : ¬ isTaggedScalar d = true := by
                                          rw [hdns]; decide
                                        have hdand0 := (isTaggedScalar_false_iff_and1_eq' d).mp hdns
                                        have hdt5 : dhdr.tag.setWidth 32 = 5#32 := by rw [ht5]; rfl
                                        sym =>
                                          fsteps
                                          ftactic =>
                                            apply wp_call_of_spec; apply hTag
                                            dsimp only [vals, Arg.val, lkObjTagSpec]
                                            rw [ite_eq_right hdsc_ne]; refine ⟨dhdr, Rd1, hmd1, ?_⟩
                                            sym =>
                                              fsteps_nogrp
                                              ftactic =>
                                                apply wp_call_of_spec; apply hGet
                                                dsimp only [vals, Arg.val, lkCtorGetSpec]
                                                refine ⟨fn, Rd2,
                                                  by simpa [bv_add_assoc_eq' d 8#64 0#64
                                                      8#64 rfl] using hcfn,
                                                  ?_⟩
                                                exact ih2 (fn, r) m (by dsimp only; omega) hfn
                                                  (by rw [sep_emp])
                          · have ⟨hn7, hn6⟩ := not_or.mp h67
                            have htne7 : hdr.tag.setWidth 32 ≠ 7#32 :=
                              fun he => hn7 ((bv8_sw32_eq_iff _ _).mp he)
                            have htne6 : hdr.tag.setWidth 32 ≠ 6#32 :=
                              fun he => hn6 ((bv8_sw32_eq_iff _ _).mp he)
                            rw [ite_eq_right h67] at hbr; sym => fsteps

@[expose] def lkInductValNumCtorsSpec : Spec [i64] [i64] :=
  fun (v, ()) m Q _ =>
    ∃ (ctors : BitVec 64) (n : Nat) (R : Mem 64 → Prop),
      (cell64 (v + 40#64) ctors ⋆ R) m ∧ lkListChainAt n ctors m ∧ Q (BitVec.ofNat 64 n, ()) m

theorem lk_induct_val_num_ctors_wp (Γ : Env)
    (hCtors : Γ.Has "lk_induct_val_ctors" (lkFieldGetSpec 4))
    (hLen : Γ.Has "lk_list_length" lkListLengthSpec) :
    ∀ xs m Q X, lkInductValNumCtorsSpec xs m Q X →
      Func.wp Γ lk_induct_val_num_ctors.body xs m Q X := by
  dsimp [lk_induct_val_num_ctors]; rintro ⟨v, ⟨⟩⟩ m Q X ⟨ctors, n, R, hc, hch, hQ⟩
  unfold Func.wp lk_induct_val_num_ctors_body
  sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hCtors; dsimp only [vals, Arg.val, lkFieldGetSpec]
    refine ⟨ctors, R, hc, ?_⟩
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hLen; dsimp only [vals, Arg.val, lkListLengthSpec]
      exact ⟨n, hch, hQ⟩

@[expose] def lkInductValIsNonRecStructSpec : Spec [i64] [i32] :=
  fun (v, ()) m Q _ =>
    ∃ (isRec : BitVec 8) (R1 : Mem 64 → Prop),
      (cell (t := i8) (v + 56#64) isRec ⋆ R1) m ∧
      if isRec ≠ 0#8 then Q (0#32, ()) m
      else
        ∃ (nind : BitVec 64) (R2 : Mem 64 → Prop),
          (cell64 (v + 24#64) nind ⋆ R2) m ∧
          if nind ≠ 1#64 then Q (0#32, ()) m
          else
            ∃ (ctors : BitVec 64) (n : Nat) (R3 : Mem 64 → Prop),
              (cell64 (v + 40#64) ctors ⋆ R3) m ∧ lkListChainAt n ctors m ∧
              Q (if BitVec.ofNat 64 n = 1#64 then 1#32 else 0#32, ()) m

theorem lk_induct_val_is_non_rec_structure_wp (Γ : Env)
    (hRec : Γ.Has "lk_induct_val_is_rec" (lkScalarU8GetSpec 48))
    (hNind : Γ.Has "lk_induct_val_nindices" (lkFieldGetSpec 2))
    (hNum : Γ.Has "lk_induct_val_num_ctors" lkInductValNumCtorsSpec) :
    ∀ xs m Q X, lkInductValIsNonRecStructSpec xs m Q X →
      Func.wp Γ lk_induct_val_is_non_rec_structure.body xs m Q X := by
  dsimp [lk_induct_val_is_non_rec_structure]; rintro ⟨v, ⟨⟩⟩ m Q X ⟨isRec, R1, hc1, hbr1⟩
  unfold Func.wp lk_induct_val_is_non_rec_structure_body
  sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hRec; dsimp only [vals, Arg.val, lkScalarU8GetSpec]
    refine ⟨isRec, R1, hc1, ?_⟩
    by_cases hr : isRec = 0#8
    · subst hr; simp only [not_true_eq_false, ↓reduceIte] at hbr1
      rcases hbr1 with ⟨nind, R2, hc2, hbr2⟩
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hNind; dsimp only [vals, Arg.val, lkFieldGetSpec]
        refine ⟨nind, R2, hc2, ?_⟩
        by_cases hni : nind = 1#64
        · subst hni; simp only [not_true_eq_false, ↓reduceIte] at hbr2
          rcases hbr2 with ⟨ctors, n, R3, hc3, hch, hQ⟩
          sym => fsteps; ftactic =>
            apply wp_call_of_spec; apply hNum; dsimp only [vals, Arg.val, lkInductValNumCtorsSpec]
            refine ⟨ctors, n, R3, hc3, hch, ?_⟩
            by_cases hn1 : BitVec.ofNat 64 n = 1#64
            · rw [ite_eq_left hn1] at hQ; sym => fsteps
            · rw [ite_eq_right hn1] at hQ; sym => fsteps
        · rw [ite_eq_left hni] at hbr2; sym => fsteps
    · have hrne : isRec.setWidth 32 ≠ 0#32 := (bv8_sw32_ne_zero_iff isRec).mpr hr
      rw [ite_eq_left hr] at hbr1; sym => fsteps

end

end LeanQbe.T.Examples.LeanKernel.Env.ProofsDeclExtra
