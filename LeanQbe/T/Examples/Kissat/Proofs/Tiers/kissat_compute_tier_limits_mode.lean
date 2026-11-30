module

public import LeanQbe.T.Examples.Kissat.Src.Tiers
public import LeanQbe.T.Examples.Kissat.Spec.Float64.f64u_from_u64
public import LeanQbe.T.Examples.Kissat.Spec.Float64.f64u_mul
public import LeanQbe.T.Examples.Kissat.Spec.Float64.f64u_to_u64
public import LeanQbe.T.Examples.Kissat.Spec.Tiers.kissat_sync_tier_limits
public import LeanQbe.T.Examples.Kissat.Spec.Tiers.kissat_compute_tier_limits_mode
public import LeanQbe.T.Examples.Kissat.Proofs.Tiers.Basic
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Array
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Tiers

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Src.Tiers
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Config
open LeanQbe.T.Examples.Kissat.Spec.Float64
open LeanQbe.T.Examples.Kissat.Spec.Tiers

public theorem kissat_compute_tier_limits_mode_wp_gen (Γ : Env)
    {W2b : List (BitVec 64) → List (BitVec 64) → Prop}
    {Ok : BitVec 64 → FullHdr → (Mem 64 → Prop) → Prop}
    {Upd : FullHdr → (Mem 64 → Prop) → FullHdr → (Mem 64 → Prop) → Prop}
    (hEnsure : EnsureWithCall Γ Ok (fun _ _ _ => True))
    (hSync : SyncCall Γ W2b Ok Upd)
    (hFromU64 : Γ.Has "f64u_from_u64" f64uFromU64Spec)
    (hMul : Γ.Has "f64u_mul" f64uMulSpec)
    (hToU64 : Γ.Has "f64u_to_u64" f64uToU64Spec)
    (hW2b : W2bPresLaws W2b) :
    ∀ hp st h ext R, M6Geom hp ext → Ok hp h R →
      ∀ m Q X, (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ R) m →
        (∀ h' R' ext' m', Upd h R h' R' → M6Geom hp ext' → M6ExtInitOk ext' →
          (M6ExtInitOk ext → W2b ext ext') →
          (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ R') m' → Q () m') →
        Func.wp Γ kissat_compute_tier_limits_mode_body (hp, st, ()) m Q X := by
  intro hp st h ext R hgeom hok m Q X hm hQ
  let stFlag : BitVec 64 := if st = 0#64 then 0#64 else 1#64
  have hstFlag_le : stFlag.toNat ≤ 1 := by
    dsimp only [stFlag]; split <;> decide
  let base : BitVec 64 := if stFlag = 0#64 then 32#64 else 160#64
  have hbase_le : base.toNat ≤ 160 ∧ 32 ≤ base.toNat := by
    dsimp only [base]; split <;> decide
  have hidx_14 : 8 ≤ ((14#64 + stFlag) * 8#64).toNat / 8 ∧
      ((14#64 + stFlag) * 8#64).toNat / 8 < 288 := by
    rw [BitVec.toNat_mul, BitVec.toNat_add, show (14#64).toNat = 14 from rfl,
      show (8#64).toNat = 8 from rfl]
    omega
  have hidx_8 : 8 ≤ ((8#64 + stFlag) * 8#64).toNat / 8 ∧
      ((8#64 + stFlag) * 8#64).toNat / 8 < 288 := by
    rw [BitVec.toNat_mul, BitVec.toNat_add, show (8#64).toNat = 8 from rfl]
    omega
  have hidx_10 : 8 ≤ ((10#64 + stFlag) * 8#64).toNat / 8 ∧
      ((10#64 + stFlag) * 8#64).toNat / 8 < 288 := by
    rw [BitVec.toNat_mul, BitVec.toNat_add, show (10#64).toNat = 10 from rfl,
      show (8#64).toNat = 8 from rfl]
    omega
  have h1_bv : BitVec.toNat (1 : BitVec 64) = 1 := rfl
  unfold Func.wp kissat_compute_tier_limits_mode_body
  sym =>
    ftactic => (
      c0_hcall hEnsure
      refine ⟨h, ext, R, hgeom, hok, by framecalc, ?_⟩
      intro ext1 m1 hgeom1 hi1 heq1 _ hm1
      have hlen1 : ext1.length = 288 := hgeom1.len
      sym =>
        fsteps_nogrp
        ftactic => (
      refine wp_val_group (ts := [i64]) (stFlag, PUnit.unit) ?_ ?_
      · intro J0
        rw [Blocks.get_here]
        sym =>
          fsteps_nogrp
          ftactic => (
            refine wp_val_group (ts := [i64]) (base, PUnit.unit) ?_ ?_
            · intro J1
              rw [Blocks.get_here]
              sym =>
                fsteps_nogrp
                ftactic => (
                  let Loop1Inv : Tup Val [i64, i64] → Mem 64 → Prop := fun p m' =>
                    p.2.1.toNat ≤ 128 ∧ (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext1 ⋆ R) m'
                  let μ1 : Tup Val [i64, i64] → Mem 64 → Nat := fun p _ => 128 - p.2.1.toNat
                  refine wp_loop_inv Loop1Inv μ1 ?_ ?_
                  · intro J2 hJ2
                    sym =>
                      fsteps_nogrp
                      ftactic => exact ⟨by simp, by framecalc⟩
                  · intro J2 xs2 m2 ⟨hle2, hm2⟩ hrec2
                    by_cases hlt2 : xs2.2.1.toNat < 128
                    · have hidx2 : ((base + xs2.2.1) * 8#64).toNat / 8 < 288 := by
                        rw [BitVec.toNat_mul, BitVec.toNat_add, show (8#64).toNat = 8 from rfl]
                        omega
                      sym =>
                        fsteps_nogrp
                        all_goals ftactic => (
                          first
                          | (exfalso; rw [BitVec.lt_def] at *; contradiction)
                          | (refine wp_pure_group ?_ ?_
                             · intro J2_in xs_in
                               rw [Blocks.get_here]
                               sym =>
                                 fsteps_nogrp
                                 · ftactic => (
                                     dsimp only [μ1]
                                     rw [BitVec.toNat_add, h1_bv]
                                     omega)
                                 · ftactic => (
                                     refine ⟨by rw [BitVec.toNat_add, h1_bv]; omega, by framecalc⟩)
                             · intro J2_in hJ2_in
                               sym =>
                                 fsteps_nogrp
                                 all_goals try ftactic => exact hJ2_in _))
                    · have hidx14 : ((14#64 + stFlag) * 8#64).toNat / 8 < 288 := hidx_14.2
                      sym =>
                        fsteps_nogrp
                        all_goals ftactic => (
                          first
                          | (exfalso; rw [BitVec.lt_def] at *; contradiction)
                          | (rename_i _ ext2 h_ext2 _ _
                             have hlen2 : ext2.length = 288 := by rw [h_ext2]; simp [hlen1]
                             have hi2 : M6ExtInitOk ext2 := by
                               rw [h_ext2]
                               exact m6ExtInitOk_set_pos hi1
                                 (Nat.lt_of_lt_of_le (by decide) hidx_14.1) _
                             have hpres2 : M6ExtInitOk ext → W2b ext ext2 := fun hi => by
                               rw [h_ext2]
                               exact hW2b.trans
                                 (by rw [heq1 hi]; exact hW2b.refl ext)
                                 (hW2b.set_ge8 _ hidx_14.1 _)
                             refine wp_join_group (ts := [i64, i64, i64]) (fun _ m_t =>
                               (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext2 ⋆ R) m_t) ?_ ?_
                             · intro J3 xs3 m_t hm_t
                               rw [Blocks.get_here]
                               sym =>
                                 fsteps_nogrp
                                 ftactic => (
                                   refine wp_join_group (ts := [i64]) (fun _ m_u =>
                                     (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext2 ⋆ R) m_u) ?_ ?_
                                   · intro J4 xs4 m_u hm_u
                                     rw [Blocks.get_here]
                                     sym =>
                                       fsteps_nogrp
                                       ftactic => (
                                         rename_i _ pk8 h_pk8 _ _ _ pk10 h_pk10 _ _
                                         have hlen_pk8 : pk8.length = 288 := by
                                           rw [h_pk8]; simp [hlen2]
                                         have hlen_pk10 : pk10.length = 288 := by
                                           rw [h_pk10]; simp [hlen_pk8]
                                         have hi_pk8 : M6ExtInitOk pk8 := by
                                           rw [h_pk8]
                                           exact m6ExtInitOk_set_pos hi2
                                             (Nat.lt_of_lt_of_le (by decide) hidx_8.1) _
                                         have hi_pk10 : M6ExtInitOk pk10 := by
                                           rw [h_pk10]
                                           exact m6ExtInitOk_set_pos hi_pk8
                                             (Nat.lt_of_lt_of_le (by decide) hidx_10.1) _
                                         c0_hcall hSync
                                         refine ⟨h, pk10, R, ⟨hgeom.cfg, hlen_pk10⟩,
                                           hi_pk10, hok, ?_, ?_⟩
                                         · framecalc
                                         · intro h' R' ext' m' hupd hg' hi' hpr' hm'
                                           refine hQ h' R' ext' m' hupd hg' hi' ?_ hm'
                                           intro hi
                                           have h1 : W2b ext ext2 := hpres2 hi
                                           have h2 : W2b ext2 pk8 := by
                                             rw [h_pk8]; exact hW2b.set_ge8 _ hidx_8.1 _
                                           have h3 : W2b pk8 pk10 := by
                                             rw [h_pk10]; exact hW2b.set_ge8 _ hidx_10.1 _
                                           exact hW2b.trans h1 (hW2b.trans h2 (hW2b.trans h3 hpr')))
                                   · intro J4 hJ4
                                     sym => (fsteps_nogrp; all_goals ftactic => framecalc))
                             · intro J3 hJ3
                               sym =>
                                 fsteps_nogrp
                                 · ftactic => (
                                     c0_hcall hFromU64
                                     dsimp only [f64uFromU64Spec]
                                     intro _rf
                                     sym =>
                                       fsteps_nogrp
                                       ftactic => (
                                         c0_hcall hMul
                                         dsimp only [f64uMulSpec]
                                         intro _rm
                                         sym =>
                                           fsteps_nogrp
                                           ftactic => (
                                             c0_hcall hToU64
                                             dsimp only [f64uToU64Spec]
                                             intro _limit2
                                             sym =>
                                               fsteps_nogrp
                                               ftactic => (
                                                 refine wp_pure_group ?_ ?_
                                                 · intro J5 xs5
                                                   rw [Blocks.get_here]
                                                   sym =>
                                                     fsteps_nogrp
                                                     ftactic => (
                                                       refine wp_pure_group ?_ ?_
                                                       · intro J5b xs5b
                                                         rw [Blocks.get_here]
                                                         sym =>
                                                           fsteps_nogrp
                                                           ftactic => framecalc
                                                       · intro J5b hJ5b
                                                         sym =>
                                                           fsteps_nogrp
                                                           all_goals try ftactic => (
                                                             refine wp_pure_group ?_ ?_
                                                             · intro J5c xs5c
                                                               rw [Blocks.get_here]
                                                               sym =>
                                                                 fsteps_nogrp
                                                                 all_goals try ftactic =>
                                                                   exact hJ5b _
                                                             · intro J5c hJ5c
                                                               sym =>
                                                                 fsteps_nogrp
                                                                 all_goals try ftactic =>
                                                                   exact hJ5c _))
                                                 · intro J5 hJ5
                                                   sym =>
                                                     fsteps_nogrp
                                                     ftactic => (
          let Loop2Inv : Tup Val [i64, i64, i64, Ty.bool] → Mem 64 → Prop := fun p m' =>
            p.1.toNat ≤ 128 ∧
            (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext2 ⋆ R) m' ∧ (∀ xs, J5 xs m')
          let μ2 : Tup Val [i64, i64, i64, Ty.bool] → Mem 64 → Nat :=
            fun p _ => 128 - p.1.toNat
          refine wp_loop_inv Loop2Inv μ2 ?_ ?_
          · intro J6 hJ6
            sym =>
              fsteps_nogrp
              ftactic => exact ⟨by decide, by framecalc, hJ5⟩
          · intro J6 xs6 m6 ⟨hle6, hm6, hJ5_m6⟩ hrec6
            by_cases hlt6 : xs6.1.toNat < 128
            · have hidx6 : ((base + xs6.1) * 8#64).toNat / 8 < 288 := by
                rw [BitVec.toNat_mul, BitVec.toNat_add, show (8#64).toNat = 8 from rfl]
                omega
              sym =>
                fsteps_nogrp
                all_goals ftactic => (
                  first
                  | (exfalso; rw [BitVec.lt_def] at *; contradiction)
                  | (refine wp_pure_group ?_ ?_
                     · intro J7 xs7
                       rw [Blocks.get_here]
                       sym =>
                         fsteps_nogrp
                         ftactic => (
                           refine wp_pure_group ?_ ?_
                           · intro J8 xs8
                             rw [Blocks.get_here]
                             sym =>
                               fsteps_nogrp
                               ftactic => (
                                 refine wp_pure_group ?_ ?_
                                 · intro J9 xs9
                                   rw [Blocks.get_here]
                                   sym =>
                                     fsteps_nogrp
                                     · ftactic => (
                                         dsimp only [μ2]
                                         rw [BitVec.toNat_add, h1_bv]
                                         omega)
                                     · ftactic => (
                                         refine ⟨by rw [BitVec.toNat_add, h1_bv]; omega,
                                           by framecalc, hJ5_m6⟩)
                                 · intro J9 hJ9
                                   sym =>
                                     fsteps_nogrp
                                     all_goals ftactic => exact hJ5_m6 _)
                           · intro J8 hJ8
                             sym =>
                               fsteps_nogrp
                               all_goals try ftactic => exact hJ8 _)
                     · intro J7 hJ7
                       sym =>
                         fsteps_nogrp
                         all_goals try ftactic => exact hJ7 _))
            · sym =>
                fsteps_nogrp
                all_goals ftactic => (
                  first
                  | (exfalso; rw [BitVec.lt_def] at *; contradiction)
                  | exact hJ5_m6 _))))))
                                 · ftactic => framecalc)))
            · intro J1 hJ1
              by_cases hst : st = 0#64
              · sym =>
                  fsteps_nogrp
                  all_goals ftactic => (
                    first
                    | (rw [show base = 32#64 from by
                         dsimp only [base, stFlag]; simp only [hst, ↓reduceIte]; try rfl] at hJ1
                       exact hJ1)
                    | (exfalso; have hst0 : stFlag = 0 := by
                         dsimp only [stFlag]; simp only [hst, ↓reduceIte]; try rfl
                       exact absurd hst0 (by assumption)))
              · sym =>
                  fsteps_nogrp
                  all_goals ftactic => (
                    first
                    | (rw [show base = 160#64 from by
                         dsimp only [base, stFlag]; simp only [hst, ↓reduceIte]; try rfl] at hJ1
                       exact hJ1)
                    | (exfalso; simp_all [stFlag])))
      · intro J0 hJ0
        by_cases hst : st = 0#64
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

public theorem kissat_compute_tier_limits_mode_wp (Γ : Env)
    (hEnsure : Γ.Has "kissat_tiers_ensure_init" tiersEnsureInitSpec)
    (hSync : Γ.Has "kissat_sync_tier_limits" syncTierLimitsSpec)
    (hFromU64 : Γ.Has "f64u_from_u64" f64uFromU64Spec)
    (hMul : Γ.Has "f64u_mul" f64uMulSpec)
    (hToU64 : Γ.Has "f64u_to_u64" f64uToU64Spec) :
    ∀ xs m Q X, computeTierLimitsModeSpec xs m Q X →
      Func.wp Γ kissat_compute_tier_limits_mode_body xs m Q X := by
  rintro ⟨hp, st, ⟨⟩⟩ m Q X ⟨h, ext, R, hgeom, hm, hQ⟩
  refine kissat_compute_tier_limits_mode_wp_gen Γ (Ok := fun _ _ _ => True) (Upd := TierHdrUpdR)
    (ensureCall_of_spec hEnsure).toWithTrue (syncCall_of_spec hSync) hFromU64 hMul hToU64
    specTiersW2bLaws hp st h ext R hgeom True.intro m Q X hm ?_
  · rintro h' R' ext' m' ⟨⟨t1', t2', rfl⟩, rfl⟩ hg' hi' hpr' hm'
    exact hQ t1' t2' ext' m' hg' hi' hpr' hm'

end LeanQbe.T.Examples.Kissat.Proofs.Tiers
