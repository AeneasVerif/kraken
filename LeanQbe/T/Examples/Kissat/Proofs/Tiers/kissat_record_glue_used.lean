/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Tiers
public import LeanQbe.T.Examples.Kissat.Spec.Tiers.kissat_record_glue_used
public import LeanQbe.T.Examples.Kissat.Proofs.Tiers.Basic
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Array
import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# FrameCalc WP Proof of `kissat_record_glue_used` (`Proofs.Tiers.kissat_record_glue_used`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Tiers

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Src.Tiers
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Config
open LeanQbe.T.Examples.Kissat.Spec.Tiers

public theorem kissat_record_glue_used_wp_gen (Γ : Env)
    {W2b : List (BitVec 64) → List (BitVec 64) → Prop}
    {Ok : BitVec 64 → FullHdr → (Mem 64 → Prop) → Prop}
    (hEnsure : EnsureWithCall Γ Ok (fun _ _ _ => True))
    (hW2b : W2bPresLaws W2b) :
    ∀ (hp glue : BitVec 64) (h : FullHdr) (ext : List (BitVec 64)) (R : Mem 64 → Prop),
      M6Geom hp ext → Ok hp h R →
      ∀ (m : Mem 64) (Q : Post []) (X : XPost),
        (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ R) m →
        (∀ (ext' : List (BitVec 64)) (m' : Mem 64),
          M6Geom hp ext' → M6ExtInitOk ext' → (M6ExtInitOk ext → W2b ext ext') →
          (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ R) m' → Q () m') →
        Func.wp Γ kissat_record_glue_used_body (hp, glue, ()) m Q X := by
  intro hp glue h ext R hgeom hok m Q X hm hQ
  let stFlag : BitVec 64 := if h.stable = 0#64 then 0#64 else 1#64
  have hstFlag_le : stFlag.toNat ≤ 1 := by
    dsimp only [stFlag]; split <;> decide
  let g : BitVec 64 := if glue.toNat < 128 then glue else 127#64
  have hg_lt : g.toNat < 128 := by
    dsimp only [g]; split
    · omega
    · decide
  let base : BitVec 64 := if stFlag = 0#64 then 32#64 else 160#64
  have hbase_le : base.toNat ≤ 160 ∧ 32 ≤ base.toNat := by
    dsimp only [base]; split <;> decide
  have hidx_base : 8 ≤ ((base + g) * 8#64).toNat / 8 ∧ ((base + g) * 8#64).toNat / 8 < 288 := by
    rw [BitVec.toNat_mul, BitVec.toNat_add, show (8#64).toNat = 8 from rfl]
    omega
  have hidx_14 : 8 ≤ ((14#64 + stFlag) * 8#64).toNat / 8 ∧
      ((14#64 + stFlag) * 8#64).toNat / 8 < 288 := by
    rw [BitVec.toNat_mul, BitVec.toNat_add, show (14#64).toNat = 14 from rfl,
      show (8#64).toNat = 8 from rfl]
    omega
  let Inv : List (BitVec 64) → Mem 64 → Prop := fun ext' m' =>
    M6Geom hp ext' ∧ M6ExtInitOk ext' ∧ (M6ExtInitOk ext → W2b ext ext') ∧
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ R) m'
  unfold Func.wp kissat_record_glue_used_body
  sym =>
    ftactic => (
      c0_hcall hEnsure
      refine ⟨h, ext, R, hgeom, hok, by framecalc, ?_⟩
      intro ext1 m1 hgeom1 hi1 heq1 _ hm1
      have hlen1 : ext1.length = 288 := hgeom1.len
      sym =>
        fsteps_nogrp
        ftactic => (
          refine wp_val_group (stFlag, ()) ?_ ?_
          · intro J0
            rw [Blocks.get_here]
            sym =>
              fsteps_nogrp
              ftactic => (
                refine wp_val_group (g, ()) ?_ ?_
                · intro J
                  rw [Blocks.get_here]
                  sym =>
                    fsteps_nogrp
                    ftactic => (
                      refine wp_val_group (base, ()) ?_ ?_
                      · intro J2
                        rw [Blocks.get_here]
                        sym =>
                          fsteps_nogrp
                          ftactic => (
                            refine wp_join_group (fun _ m_c => ∃ ext_c, Inv ext_c m_c) ?_ ?_
                            · rintro J3 _ m_c ⟨ext_c, hgeom_c, hi_c, hpres_c, hm_c⟩
                              rw [Blocks.get_here]
                              have hlen_c : ext_c.length = 288 := hgeom_c.len
                              sym =>
                                fsteps_nogrp
                                ftactic => (
                                  refine wp_join_group (fun _ m_d => ∃ ext_d, Inv ext_d m_d) ?_ ?_
                                  · rintro J4 _ m_d ⟨ext_d, hgeom_d, hi_d, hpres_d, hm_d⟩
                                    rw [Blocks.get_here]
                                    sym =>
                                      fsteps_nogrp
                                      ftactic => exact hQ ext_d m_d hgeom_d hi_d hpres_d hm_d
                                  · intro J4 hJ4
                                    sym =>
                                      fsteps_nogrp
                                      · ftactic => (
                                          rename_i _ pk pk_h _ _
                                          refine ⟨pk, ⟨hgeom_c.cfg, by omega⟩, ?_, ?_, by framecalc⟩
                                          · rw [pk_h]
                                            exact m6ExtInitOk_set_pos hi_c
                                              (Nat.lt_of_lt_of_le (by decide) hidx_14.1) _
                                          · intro hi
                                            rw [pk_h]
                                            exact hW2b.trans (hpres_c hi)
                                              (hW2b.set_ge8 _ hidx_14.1 _))
                                      · ftactic =>
                                          exact ⟨ext_c, hgeom_c, hi_c, hpres_c, hm_c⟩)
                            · intro J3 hJ3
                              sym =>
                                fsteps_nogrp
                                · ftactic => (
                                    rename_i _ pk pk_h _ _
                                    refine ⟨pk, ⟨hgeom.cfg, by omega⟩, ?_, ?_, by framecalc⟩
                                    · rw [pk_h]
                                      exact m6ExtInitOk_set_pos hi1
                                        (Nat.lt_of_lt_of_le (by decide) hidx_base.1) _
                                    · intro hi
                                      rw [pk_h]
                                      exact hW2b.trans
                                        (by rw [heq1 hi]; exact hW2b.refl ext)
                                        (hW2b.set_ge8 _ hidx_base.1 _))
                                · ftactic => (
                                    refine ⟨ext1, hgeom1, hi1, ?_, by framecalc⟩
                                    intro hi; rw [heq1 hi]; exact hW2b.refl ext))
                      · intro J2 hJ2
                        by_cases hst : h.stable = 0#64
                        · sym =>
                            fsteps_nogrp
                            all_goals ftactic => (
                              first
                              | (rw [show base = 32#64 from by
                                   dsimp only [base, stFlag]
                                   simp only [hst, ↓reduceIte]; try rfl] at hJ2
                                 exact hJ2)
                              | (exfalso; have hst0 : stFlag = 0 := by
                                   dsimp only [stFlag]; simp only [hst, ↓reduceIte]; try rfl
                                 exact absurd hst0 (by assumption)))
                        · sym =>
                            fsteps_nogrp
                            all_goals ftactic => (
                              first
                              | (rw [show base = 160#64 from by
                                   dsimp only [base, stFlag]
                                   simp only [hst, ↓reduceIte]; rfl] at hJ2
                                 exact hJ2)
                              | (exfalso; simp_all [stFlag])))
                · intro J hJ
                  by_cases hgl : glue.toNat < 128
                  · sym =>
                      fsteps_nogrp
                      all_goals ftactic => (
                        simp only [g, hgl, ↓reduceIte] at hJ ⊢
                        first
                        | exact hJ
                        | (exfalso; have hle : 128 ≤ glue.toNat := by assumption; omega))
                  · sym =>
                      fsteps_nogrp
                      all_goals ftactic => (
                        simp only [g, hgl, ↓reduceIte] at hJ ⊢
                        first
                        | exact hJ
                        | (exfalso
                           have hlt : glue.toNat < 128 :=
                             Nat.lt_of_not_le (show ¬ 128 ≤ glue.toNat from by assumption)
                           exact hgl hlt)))
          · intro J0 hJ0
            by_cases hst : h.stable = 0#64
            · sym =>
                fsteps_nogrp
                all_goals ftactic => (
                  simp only [stFlag, hst, ↓reduceIte] at hJ0 ⊢
                  first | exact hJ0 | contradiction)
            · sym =>
                fsteps_nogrp
                all_goals ftactic => (
                  simp only [stFlag, hst, ↓reduceIte] at hJ0 ⊢
                  first | exact hJ0 | contradiction)))

public theorem kissat_record_glue_used_wp (Γ : Env)
    (hEnsure : Γ.Has "kissat_tiers_ensure_init" tiersEnsureInitSpec) :
    ∀ xs m Q X, recordGlueUsedSpec xs m Q X → Func.wp Γ kissat_record_glue_used_body xs m Q X := by
  rintro ⟨hp, glue, ⟨⟩⟩ m Q X ⟨h, ext, R, hgeom, hm, hQ⟩
  exact kissat_record_glue_used_wp_gen Γ (ensureCall_of_spec hEnsure).toWithTrue specTiersW2bLaws
    hp glue h ext R hgeom trivial m Q X hm hQ

end LeanQbe.T.Examples.Kissat.Proofs.Tiers
