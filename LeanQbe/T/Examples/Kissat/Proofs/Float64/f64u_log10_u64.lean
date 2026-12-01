/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Float64.f64u_log10_u64
public import LeanQbe.T.Examples.Kissat.Spec.Float64.f64u_msb64
public import LeanQbe.T.Examples.Kissat.Spec.Float64.u64_mul128
public import LeanQbe.T.Examples.Kissat.Spec.Float64.f64u_round_pack
public import LeanQbe.T.Examples.Kissat.Src.Float64
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Float64.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.C0HeadStep

/-!
# WP Soundness Proof for `f64u_log10_u64` (`Proofs.Float64.f64u_log10_u64`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Float64

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec.Float64
open LeanQbe.T.Examples.Kissat.Src.Float64

local macro "f64_step" : grind =>
  `(grind| (
    fsteps_nogrp
    all_goals try fcall
    all_goals try ftactic =>
      refine wp_pure_group (fun _ _ => ?_) (fun _ _ => ?_) <;> try rw [Blocks.get_here]))

public theorem f64u_log10_u64_wp (Γ : Env)
    (hMsb : Γ.Has "f64u_msb64" f64uMsb64Spec)
    (hPack : Γ.Has "f64u_round_pack" f64uRoundPackSpec)
    (hMul128 : Γ.Has "u64_mul128" u64Mul128Spec) :
    ∀ a m Q X, f64uLog10U64Spec a m Q X → Func.wp Γ f64u_log10_u64_body a m Q X := by
  rintro ⟨x, ⟨⟩⟩ m Q X hQ
  unfold Func.wp f64u_log10_u64_body
  sym =>
    fsteps_nogrp
    ftactic =>
      c0_hcall hMsb
      refine fun k _ => ?_
      sym =>
        fsteps_nogrp
        ftactic =>
          refine wp_pure_group (fun _ _ => ?_) (fun _ _ => ?_)
          · rw [Blocks.get_here]
            sym =>
              fsteps_nogrp
              ftactic =>
                refine wp_loop_inv (ts := [i64, i64, i64])
                  (fun (_, _, i, ()) m1 => m1 = m ∧ i.toNat ≤ 64)
                  (fun (_, _, i, ()) _ => 64 - i.toNat) ?_ ?_
                · intro _ hLoop
                  sym =>
                    fsteps_nogrp
                    ftactic => exact ⟨rfl, by decide⟩
                · rintro _ ⟨m0, frac, i, ⟨⟩⟩ m1 ⟨rfl, hile⟩ hLoop
                  rw [Blocks.get_here]; dsimp only
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have hlt : i.toNat < 64 := by assumption
                        c0_hcall hMul128
                        refine fun lo hi => ?_
                        sym =>
                          f64_step
                          all_goals try f64_step
                          all_goals try f64_step
                          all_goals (try ftactic => first | exact ⟨rfl, by bv_omega⟩ | bv_omega)
                    · ftactic =>
                        c0_hcall hMul128
                        refine fun p_lo p_hi => ?_
                        sym =>
                          f64_step
                          all_goals try f64_step
                          all_goals try f64_step
                          all_goals try f64_step
                          all_goals try f64_step
                          all_goals try f64_step
          · sym => fsteps_nogrp

end LeanQbe.T.Examples.Kissat.Proofs.Float64
