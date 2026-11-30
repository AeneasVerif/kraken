module

public import LeanQbe.T.Examples.Kissat.Src.Tiers
public import LeanQbe.T.Examples.Kissat.Spec.Float64.f64u_sub
public import LeanQbe.T.Examples.Kissat.Spec.Float64.f64u_div
public import LeanQbe.T.Examples.Kissat.Spec.Tiers.kissat_decision_rate_allow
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

public theorem kissat_decision_rate_allow_wp_gen (Γ : Env)
    {Ok : BitVec 64 → FullHdr → (Mem 64 → Prop) → Prop}
    (hEnsure : EnsureWithCall Γ Ok (fun _ _ _ => True))
    (hSub : Γ.Has "f64u_sub" f64uSubSpec)
    (hDiv : Γ.Has "f64u_div" f64uDivSpec) :
    ∀ hp h ext R, M6Geom hp ext → Ok hp h R →
      ∀ m Q X, (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ R) m →
        (∀ (r : Bool) ext' m', M6Geom hp ext' → M6ExtInitOk ext' →
          (M6ExtInitOk ext → ext' = ext) →
          (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ R) m' → Q (r, ()) m') →
        Func.wp Γ kissat_decision_rate_allow_body (hp, ()) m Q X := by
  intro hp h ext R hgeom hok m Q X hm hQ
  let stFlag : BitVec 64 := if h.stable = 0#64 then 0#64 else 1#64
  have hstFlag_le : stFlag.toNat ≤ 1 := by
    dsimp only [stFlag]; split <;> decide
  unfold Func.wp kissat_decision_rate_allow_body
  sym =>
    ftactic => (
      c0_hcall hEnsure
      refine ⟨h, ext, R, hgeom, hok, by framecalc, ?_⟩
      intro ext1 m1 hgeom1 hi1 heq1 _ hm1
      have hlen1 : ext1.length = 288 := hgeom1.len
      sym =>
        fsteps_nogrp
        · ftactic => (
            apply hQ true ext1 _ hgeom1 hi1 heq1 (by framecalc))
        · ftactic => (
            refine wp_val_group (ts := [i64]) (stFlag, PUnit.unit) ?_ ?_
            · intro J0
              rw [Blocks.get_here]
              sym =>
                fsteps_nogrp
                ftactic => (
                  refine wp_pure_group ?_ ?_
                  · intro J1 xs1
                    rw [Blocks.get_here]
                    sym =>
                      fsteps_nogrp
                      ftactic => (
                        apply hQ _ ext1 _ hgeom1 hi1 heq1 (by framecalc))
                  · intro J1 hJ1
                    sym =>
                      fsteps_nogrp
                      ftactic => (
                        c0_hcall hSub
                        dsimp only [f64uSubSpec]
                        intro r1
                        sym =>
                          fsteps_nogrp
                          · ftactic => (
                              apply hQ true ext1 _ hgeom1 hi1 heq1 (by framecalc))
                          · ftactic => (
                              c0_hcall hDiv
                              dsimp only [f64uDivSpec]
                              intro r2
                              sym =>
                                fsteps_nogrp
                                all_goals try ftactic => exact hJ1 _)))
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

public theorem kissat_decision_rate_allow_wp (Γ : Env)
    (hEnsure : Γ.Has "kissat_tiers_ensure_init" tiersEnsureInitSpec)
    (hSub : Γ.Has "f64u_sub" f64uSubSpec)
    (hDiv : Γ.Has "f64u_div" f64uDivSpec) :
    ∀ xs m Q X, decisionRateAllowSpec xs m Q X →
      Func.wp Γ kissat_decision_rate_allow_body xs m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, ext, R, hgeom, hm, hQ⟩
  exact kissat_decision_rate_allow_wp_gen Γ (ensureCall_of_spec hEnsure).toWithTrue
    hSub hDiv hp h ext R hgeom True.intro m Q X hm hQ

end LeanQbe.T.Examples.Kissat.Proofs.Tiers
