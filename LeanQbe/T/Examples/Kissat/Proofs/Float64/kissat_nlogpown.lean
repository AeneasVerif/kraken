/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Float64.kissat_nlogpown
public import LeanQbe.T.Examples.Kissat.Spec.Float64.f64u_log10_u64
public import LeanQbe.T.Examples.Kissat.Spec.Float64.f64u_mul
public import LeanQbe.T.Examples.Kissat.Spec.Float64.f64u_from_u64
public import LeanQbe.T.Examples.Kissat.Src.Float64
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Float64.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.C0HeadStep

/-!
# WP Soundness Proof for `kissat_nlogpown` (`Proofs.Float64.kissat_nlogpown`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Float64

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec.Float64
open LeanQbe.T.Examples.Kissat.Src.Float64

public theorem kissat_nlogpown_wp (Γ : Env)
    (hLog : Γ.Has "f64u_log10_u64" f64uLog10U64Spec)
    (hMul : Γ.Has "f64u_mul" f64uMulSpec)
    (hFrom : Γ.Has "f64u_from_u64" f64uFromU64Spec) :
    ∀ a m Q X, kissatNlogpownSpec a m Q X → Func.wp Γ kissat_nlogpown_body a m Q X := by
  rintro ⟨count, exponent, ⟨⟩⟩ m Q X hQ
  unfold Func.wp kissat_nlogpown_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_pure_group (fun _ _ => ?_) (fun _ _ => ?_)
      · rw [Blocks.get_here]
        sym =>
          fsteps_nogrp
          ftactic =>
            c0_hcall hLog
            refine fun tmp => ?_
            sym =>
              fsteps_nogrp
              ftactic =>
                refine wp_loop_inv (ts := [i64, i64])
                  (fun (_, i, ()) m1 => m1 = m ∧ i.toNat ≤ exponent.toNat)
                  (fun (_, i, ()) _ => exponent.toNat - i.toNat) ?_ ?_
                · intro _ hLoop
                  sym =>
                    fsteps_nogrp
                    ftactic => exact ⟨rfl, Nat.zero_le _⟩
                · rintro _ ⟨factor, i, ⟨⟩⟩ m1 ⟨rfl, hile⟩ hLoop
                  rw [Blocks.get_here]; dsimp only
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have hlt : i.toNat < exponent.toNat := by assumption
                        c0_hcall hMul
                        refine fun factor1 => ?_
                        sym =>
                          fsteps_nogrp
                          · ftactic => bv_omega
                          · ftactic => exact ⟨rfl, by bv_omega⟩
                    · ftactic =>
                        c0_hcall hFrom
                        refine fun _ => ?_
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            c0_hcall hMul
                            refine fun r => hQ r
      · sym => fsteps_nogrp

end LeanQbe.T.Examples.Kissat.Proofs.Float64
