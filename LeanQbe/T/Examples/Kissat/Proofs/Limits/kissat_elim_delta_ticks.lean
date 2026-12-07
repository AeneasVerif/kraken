/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Limits
public import LeanQbe.T.Examples.Kissat.Spec.Limits.kissat_elim_delta_ticks
public import LeanQbe.T.Examples.Kissat.Spec.Limits.kissat_max_u64
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude

/-!
# FrameCalc WP Proof of `kissat_elim_delta_ticks` (`Proofs.Limits.kissat_elim_delta_ticks`)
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

public theorem kissat_elim_delta_ticks_wp (Γ : Env)
    (hMax : Γ.Has "kissat_max_u64" maxU64Spec) :
    ∀ a m Q X, elimDeltaTicksSpec a m Q X →
      Func.wp Γ kissat_elim_delta_ticks_body a m Q X := by
  intro (hp, initial, ()) m Q X ⟨h, ext, R, hgeom, hm, hQ⟩
  have hlen : ext.length = 288 := hgeom.len
  unfold Func.wp kissat_elim_delta_ticks_body
  sym =>
    fsteps
    all_goals ftactic => (
      rw [Blocks.get_here]
      fcall hMax
      unfold elimDeltaTicksVal at hQ
      have h0 : ext[0]? = some ext[0] := List.getElem?_eq_getElem (by omega)
      have h28 : ext[28]? = some ext[28] := List.getElem?_eq_getElem (by omega)
      simp_all [BitVec.lt_def, m6Magic]
      try exact hQ)

end LeanQbe.T.Examples.Kissat.Proofs.Limits
