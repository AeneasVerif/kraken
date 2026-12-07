/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Decide
public import LeanQbe.T.Examples.Kissat.Spec.Decide.kissat_next_random_decision
public import LeanQbe.T.Examples.Kissat.Spec.Decide.kissat_next_random_decision_level
public import LeanQbe.T.Examples.Kissat.Proofs.Decide.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Decide.Deps
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude

/-!
# FrameCalc WP Proof of `kissat_next_random_decision`
(`Proofs.Decide.kissat_next_random_decision`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Decide

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
open LeanQbe.T.Examples.Kissat.Src.Decide
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Decide

/-- Framed soundness proof of `kissat_next_random_decision` against `randecVarSpecWith`. -/
public theorem kissat_next_random_decision_wp_framed (PHdr : FullHdr → FullHdr → Prop)
    (HInv : BitVec 64 → FullHdr → ArrVals → (Mem 64 → Prop) → Prop) (Γ : Env)
    (hLvl : Γ.Has "kissat_next_random_decision_level" (randecVarLvlSpecWith PHdr HInv)) :
    ∀ xs m Q X, randecVarSpecWith PHdr HInv xs m Q X →
      Func.wp Γ kissat_next_random_decision_body xs m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, vs, F, R, hok, hInv, hm, hQ⟩
  unfold Func.wp kissat_next_random_decision_body
  sym =>
    ftactic => (
      refine wp_call_of_spec _ _ ?_
      dsimp only [LeanQbe.T.vals, Arg.val]
      apply hLvl
      exact ⟨h, vs, F, R, hok, hInv, hm, hQ⟩)

/-- Soundness proof of `kissat_next_random_decision` against `randecVarSpec`. -/
public theorem kissat_next_random_decision_wp (Γ : Env)
    (hLvl : Γ.Has "kissat_next_random_decision_level" randecVarLvlSpec) :
    ∀ xs m Q X, randecVarSpec xs m Q X →
      Func.wp Γ kissat_next_random_decision_body xs m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, vs, R, hok, hm, hQ⟩
  refine kissat_next_random_decision_wp_framed
    (fun h h' => ∃ rng', h' = h.set_rng_state rng') (fun _ _ _ F => F = emp) Γ
    (randecVarLvl_of_small hLvl) (hp, ()) m Q X
    ⟨h, vs, emp, R, hok, rfl, by framecalc, fun h' gu' r F' m' _ hph hl hpre hrv hF hm' => by
      rcases hph with ⟨rng', rfl⟩; subst hF; exact hQ rng' gu' r m' hl hpre hrv (by framecalc)⟩

end LeanQbe.T.Examples.Kissat.Proofs.Decide
