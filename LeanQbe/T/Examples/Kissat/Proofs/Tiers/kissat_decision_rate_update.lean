module

public import LeanQbe.T.Examples.Kissat.Src.Tiers
public import LeanQbe.T.Examples.Kissat.Spec.Float64.f64u_from_u64
public import LeanQbe.T.Examples.Kissat.Spec.Float64.f64u_sub
public import LeanQbe.T.Examples.Kissat.Spec.Float64.f64u_mul
public import LeanQbe.T.Examples.Kissat.Spec.Float64.f64u_add
public import LeanQbe.T.Examples.Kissat.Spec.Tiers.kissat_decision_rate_init
public import LeanQbe.T.Examples.Kissat.Spec.Tiers.kissat_decision_rate_update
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

public theorem kissat_decision_rate_update_wp_gen (Γ : Env)
    {W2a : List (BitVec 64) → List (BitVec 64) → Prop}
    {Ok : BitVec 64 → FullHdr → (Mem 64 → Prop) → Prop}
    (hDrInit : DrInitCall Γ W2a Ok Eq)
    (hFromU64 : Γ.Has "f64u_from_u64" f64uFromU64Spec)
    (hSub : Γ.Has "f64u_sub" f64uSubSpec)
    (hMul : Γ.Has "f64u_mul" f64uMulSpec)
    (hAdd : Γ.Has "f64u_add" f64uAddSpec)
    (hW2a : W2aPresLaws W2a) :
    ∀ hp h ext R, M6Geom hp ext → Ok hp h R →
      ∀ m Q X, (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ R) m →
        (∀ ext' m', M6Geom hp ext' → M6ExtInitOk ext' →
          (M6ExtInitOk ext → W2a ext ext') →
          (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ R) m' → Q () m') →
        Func.wp Γ kissat_decision_rate_update_body (hp, ()) m Q X := by
  intro hp h ext R hgeom hok m Q X hm hQ
  let stFlag : BitVec 64 := if h.stable = 0#64 then 0#64 else 1#64
  have hstFlag_le : stFlag.toNat ≤ 1 := by
    dsimp only [stFlag]; split <;> decide
  let Inv : List (BitVec 64) → Mem 64 → Prop := fun ext' m' =>
    M6Geom hp ext' ∧ M6ExtInitOk ext' ∧ (M6ExtInitOk ext → W2a ext ext') ∧
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ R) m'
  unfold Func.wp kissat_decision_rate_update_body
  sym =>
    ftactic => (
      c0_hcall hDrInit
      refine ⟨h, ext, R, hgeom, hok, hm, ?_⟩
      intro h' ext1 m1 heqh hgeom1 hi1 hpres1 hm1
      subst heqh
      have hlen1 : ext1.length = 288 := hgeom1.len
      sym =>
        fsteps_nogrp
        ftactic => (
          refine wp_val_group (ts := [i64]) (stFlag, PUnit.unit) ?_ ?_
          · intro J0
            rw [Blocks.get_here]
            sym =>
              fsteps_nogrp
              · ftactic => (
                  rename_i _ pk1 h_pk1 _ _ _ pk2 h_pk2 _ _
                  have hidx2 : 1 ≤ ((2#64 + stFlag) * 8#64).toNat / 8 ∧
                      ((2#64 + stFlag) * 8#64).toNat / 8 < 8 := by
                    rw [BitVec.toNat_mul, BitVec.toNat_add, show (2#64).toNat = 2 from rfl,
                      show (8#64).toNat = 8 from rfl]
                    omega
                  have hlen_pk1 : pk1.length = 288 := by rw [h_pk1]; simp [hlen1]
                  have hlen_pk2 : pk2.length = 288 := by rw [h_pk2]; simp [hlen_pk1]
                  have hi_pk1 : M6ExtInitOk pk1 := by
                    rw [h_pk1]; exact m6ExtInitOk_set_pos hi1 (by decide) _
                  have hi_pk2 : M6ExtInitOk pk2 := by
                    rw [h_pk2]; exact m6ExtInitOk_set_pos hi_pk1
                                  (Nat.lt_of_lt_of_le (by decide) hidx2.1) _
                  exact hQ pk2 _ ⟨hgeom1.cfg, hlen_pk2⟩ hi_pk2 (fun hi => by
                    rw [h_pk2, h_pk1]
                    exact hW2a.trans (hpres1 hi)
                      (hW2a.trans (hW2a.set_dr _ (by decide) (by decide) _)
                        (hW2a.set_dr _ hidx2.1 hidx2.2 _)))
                    (by framecalc))
              · ftactic => (
                  rename_i _ pk2 h_pk2 _ hm2
                  have hidx2 : 1 ≤ ((2#64 + stFlag) * 8#64).toNat / 8 ∧
                      ((2#64 + stFlag) * 8#64).toNat / 8 < 8 := by
                    rw [BitVec.toNat_mul, BitVec.toNat_add, show (2#64).toNat = 2 from rfl,
                      show (8#64).toNat = 8 from rfl]
                    omega
                  have hidx4 : 1 ≤ ((4#64 + stFlag) * 8#64).toNat / 8 ∧
                      ((4#64 + stFlag) * 8#64).toNat / 8 < 8 := by
                    rw [BitVec.toNat_mul, BitVec.toNat_add, show (4#64).toNat = 4 from rfl,
                      show (8#64).toNat = 8 from rfl]
                    omega
                  have hidx6 : 1 ≤ ((6#64 + stFlag) * 8#64).toNat / 8 ∧
                      ((6#64 + stFlag) * 8#64).toNat / 8 < 8 := by
                    rw [BitVec.toNat_mul, BitVec.toNat_add, show (6#64).toNat = 6 from rfl,
                      show (8#64).toNat = 8 from rfl]
                    omega
                  have hlen_pk2 : pk2.length = 288 := by rw [h_pk2]; simp [hlen1]
                  have hi_pk2 : M6ExtInitOk pk2 := by
                    rw [h_pk2]; exact m6ExtInitOk_set_pos hi1
                                  (Nat.lt_of_lt_of_le (by decide) hidx2.1) _
                  have hpres_pk2 : M6ExtInitOk ext → W2a ext pk2 := fun hi => by
                    rw [h_pk2]
                    exact hW2a.trans (hpres1 hi) (hW2a.set_dr _ hidx2.1 hidx2.2 _)
                  refine wp_pure_group ?_ ?_
                  · intro J1 xs1
                    rw [Blocks.get_here]
                    sym =>
                      ftactic => (
                        c0_hcall hFromU64
                        dsimp only [f64uFromU64Spec]
                        intro _r1
                        sym =>
                          fsteps_nogrp
                          ftactic => (
                            refine wp_pure_group ?_ ?_
                            · intro J2 xs2
                              rw [Blocks.get_here]
                              sym =>
                                fsteps_nogrp
                                ftactic => (
                                  refine wp_pure_group ?_ ?_
                                  · intro J3 xs3
                                    rw [Blocks.get_here]
                                    sym =>
                                      fsteps_nogrp
                                      ftactic => (
                                        rename_i _ pk4 h_pk4 _ _ _ pk6 h_pk6 _ _
                                        have hlen_pk4 : pk4.length = 288 := by
                                          rw [h_pk4]; simp [hlen_pk2]
                                        have hlen_pk6 : pk6.length = 288 := by
                                          rw [h_pk6]; simp [hlen_pk4]
                                        have hi_pk4 : M6ExtInitOk pk4 := by
                                          rw [h_pk4]; exact m6ExtInitOk_set_pos hi_pk2
                                                        (Nat.lt_of_lt_of_le (by decide) hidx4.1) _
                                        have hi_pk6 : M6ExtInitOk pk6 := by
                                          rw [h_pk6]; exact m6ExtInitOk_set_pos hi_pk4
                                                        (Nat.lt_of_lt_of_le (by decide) hidx6.1) _
                                        exact hQ pk6 _ ⟨hgeom1.cfg, hlen_pk6⟩ hi_pk6 (fun hi => by
                                          rw [h_pk6, h_pk4]
                                          exact hW2a.trans (hpres_pk2 hi)
                                            (hW2a.trans (hW2a.set_dr _ hidx4.1 hidx4.2 _)
                                              (hW2a.set_dr _ hidx6.1 hidx6.2 _)))
                                          (by framecalc))
                                  · intro J3 hJ3
                                    sym =>
                                      fsteps_nogrp
                                      · ftactic => (
                                          c0_hcall hMul
                                          dsimp only [f64uMulSpec]
                                          intro _r_w
                                          sym =>
                                            fsteps_nogrp
                                            ftactic => (
                                              refine wp_pure_group ?_ ?_
                                              · intro J4 xs4
                                                rw [Blocks.get_here]
                                                sym => fsteps_nogrp
                                              · intro J4 hJ4
                                                sym => fsteps_nogrp)))
                            · intro J2 hJ2
                              sym =>
                                fsteps_nogrp
                                all_goals ftactic => (
                                  c0_hcall hSub
                                  dsimp only [f64uSubSpec]
                                  intro _r_s1
                                  sym =>
                                    fsteps_nogrp
                                    ftactic => (
                                      c0_hcall hMul
                                      dsimp only [f64uMulSpec]
                                      intro _r_m1
                                      sym =>
                                        fsteps_nogrp
                                        ftactic => (
                                          first
                                          | (c0_hcall hAdd; dsimp only [f64uAddSpec];
                                             intro _r_a; sym => fsteps_nogrp)
                                          | (c0_hcall hSub; dsimp only [f64uSubSpec];
                                             intro _r_s2; sym => fsteps_nogrp))))))
                  · intro J1 hJ1
                    sym => fsteps_nogrp)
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

public theorem kissat_decision_rate_update_wp (Γ : Env)
    (hDrInit : Γ.Has "kissat_decision_rate_init" decisionRateInitSpec)
    (hFromU64 : Γ.Has "f64u_from_u64" f64uFromU64Spec)
    (hSub : Γ.Has "f64u_sub" f64uSubSpec)
    (hMul : Γ.Has "f64u_mul" f64uMulSpec)
    (hAdd : Γ.Has "f64u_add" f64uAddSpec) :
    ∀ xs m Q X, decisionRateUpdateSpec xs m Q X →
      Func.wp Γ kissat_decision_rate_update_body xs m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, ext, R, hgeom, hm, hQ⟩
  refine kissat_decision_rate_update_wp_gen Γ (Ok := fun _ _ _ => True) ?_
    hFromU64 hSub hMul hAdd specTiersW2aLaws hp h ext R hgeom True.intro m Q X hm hQ
  intro xs m' Q' X' ⟨h', ext', R', hgeom', _, hm', hQ'⟩
  exact hDrInit xs m' Q' X' ⟨h', ext', R', hgeom', hm',
    fun ext'' m'' hg hi hp' hm'' => hQ' h' ext'' m'' rfl hg hi hp' hm''⟩

end LeanQbe.T.Examples.Kissat.Proofs.Tiers
