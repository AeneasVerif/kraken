/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Limits
public import LeanQbe.T.Examples.Kissat.Spec.Limits.kissat_scale_delta_probe
public import LeanQbe.T.Examples.Kissat.Spec.Float64.f64u_log10_u64
public import LeanQbe.T.Examples.Kissat.Spec.Float64.f64u_sub
public import LeanQbe.T.Examples.Kissat.Spec.Float64.f64u_mul
public import LeanQbe.T.Examples.Kissat.Spec.Float64.f64u_add
public import LeanQbe.T.Examples.Kissat.Spec.Float64.f64u_from_u64
public import LeanQbe.T.Examples.Kissat.Spec.Float64.f64u_to_u64
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# FrameCalc WP Proof of `kissat_scale_delta_probe` (`Proofs.Limits.kissat_scale_delta_probe`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Limits

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Src.Limits
open LeanQbe.T.Examples.Kissat.Spec.Float64
open LeanQbe.T.Examples.Kissat.Spec.Limits

public theorem kissat_scale_delta_probe_wp (Γ : Env)
    (hLog10 : Γ.Has "f64u_log10_u64" f64uLog10U64Spec)
    (hSub : Γ.Has "f64u_sub" f64uSubSpec)
    (hMul : Γ.Has "f64u_mul" f64uMulSpec)
    (hAdd : Γ.Has "f64u_add" f64uAddSpec)
    (hFromU64 : Γ.Has "f64u_from_u64" f64uFromU64Spec)
    (hToU64 : Γ.Has "f64u_to_u64" f64uToU64Spec) :
    ∀ a m Q X, scaleDeltaProbeSpec a m Q X →
      Func.wp Γ kissat_scale_delta_probe_body a m Q X := by
  intro (hp, delta, ()) m Q X ⟨h, R, hm, hQ⟩
  unfold Func.wp kissat_scale_delta_probe_body
  sym =>
    fsteps_nogrp
    ftactic => (
      refine wp_join_group (ts := [i64]) (fun _ ml => ml = m) ?_ ?_
      · rintro _ ⟨clauses, ⟨⟩⟩ ml hml
        rw [Blocks.get_here]; dsimp only
        sym =>
          fsteps_nogrp
          ftactic => (
            refine wp_join_group (ts := [i64]) (fun _ ml2 => ml2 = ml) ?_ ?_
            · rintro _ ⟨arg, ⟨⟩⟩ ml2 hml2
              rw [Blocks.get_here]; dsimp only
              sym =>
                fsteps_nogrp
                ftactic => (
                  c0_hcall hLog10; intro l0
                  sym =>
                    fsteps_nogrp
                    ftactic => (
                      refine wp_join_group (ts := [i64]) (fun _ ml3 => ml3 = ml2) ?_ ?_
                      · rintro _ ⟨l1, ⟨⟩⟩ ml3 hml3
                        rw [Blocks.get_here]; dsimp only
                        sym =>
                          fsteps_nogrp
                          ftactic => (
                            refine wp_join_group (ts := [i64]) (fun _ ml4 => ml4 = ml3) ?_ ?_
                            · rintro _ ⟨fabs, ⟨⟩⟩ ml4 hml4
                              rw [Blocks.get_here]; dsimp only
                              sym =>
                                fsteps_nogrp
                                ftactic => (
                                  c0_hcall hMul; intro _
                                  sym => fsteps_nogrp; ftactic => (
                                    c0_hcall hMul; intro _
                                    sym => fsteps_nogrp; ftactic => (
                                      c0_hcall hAdd; intro _
                                      sym => fsteps_nogrp; ftactic => (
                                        c0_hcall hFromU64; intro _
                                        sym => fsteps_nogrp; ftactic => (
                                          c0_hcall hMul; intro _
                                          sym => fsteps_nogrp; ftactic => (
                                            c0_hcall hToU64; intro res
                                            sym =>
                                              fsteps_nogrp
                                              ftactic => (
                                                rw [hml4, hml3, hml2, hml]
                                                exact hQ res)))))))
                            · intro _ hJ4
                              sym =>
                                fsteps_nogrp
                                all_goals ftactic => (
                                  c0_hcall hSub; intro _
                                  sym => fsteps_nogrp; ftactic => rfl))
                      · intro _ hJ3
                        sym => fsteps_nogrp; all_goals ftactic => rfl))
            · intro _ hJ2
              sym => fsteps_nogrp; all_goals ftactic => rfl)
      · intro _ hJ1
        sym => fsteps_nogrp; all_goals ftactic => rfl)

end LeanQbe.T.Examples.Kissat.Proofs.Limits
