/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Float64.f64u_msb64
public import LeanQbe.T.Examples.Kissat.Src.Float64
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Float64.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.C0HeadStep

/-!
# WP Soundness Proof for `f64u_msb64` (`Proofs.Float64.f64u_msb64`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Float64

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec.Float64
open LeanQbe.T.Examples.Kissat.Src.Float64

private theorem msb_step_join {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {bodies : Tup Cont [[i64, i64]] → Blocks Val Cont rs [[i64, i64]]}
    {entry : Tup Cont [[i64, i64]] → Expr Val Cont rs}
    (h : Nat) (x0 : BitVec 64)
    (hbody : ∀ (J : Cont [i64, i64]) x r, MsbInv h x0 x r →
      wp Γ Q X (Blocks.get (bodies (J, ())) .here (x, r, ())) m)
    (hentry : ∀ (J : Cont [i64, i64]),
      (∀ x r, MsbInv h x0 x r → J (x, r, ()) m) →
      wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (.group (sig := [[i64, i64]]) bodies entry) m :=
  wp_join_group (fun (x, r, ()) m1 => m1 = m ∧ MsbInv h x0 x r)
    (fun J (x, r, ()) _ ⟨hm, hinv⟩ => hm ▸ hbody J x r hinv)
    (fun J hJ => hentry J (fun x r hinv => hJ (x, r, ()) m ⟨rfl, hinv⟩))

public theorem f64u_msb64_wp (Γ : Env) :
    ∀ a m Q X, f64uMsb64Spec a m Q X → Func.wp Γ f64u_msb64_body a m Q X := by
  rintro ⟨x0, ⟨⟩⟩ m Q _ hQ
  unfold Func.wp f64u_msb64_body
  have h0 : MsbInv 64 x0 x0 0#64 := msb_inv_init x0
  sym =>
    fsteps_nogrp
    ftactic =>
      refine msb_step_join 32 x0 (fun _ x r hinv => ?_) (fun _ _ => ?_)
      · rw [Blocks.get_here]; dsimp only
        sym =>
          fsteps_nogrp
          ftactic =>
            refine msb_step_join 16 x0 (fun _ x r hinv => ?_) (fun _ _ => ?_)
            · rw [Blocks.get_here]; dsimp only
              sym =>
                fsteps_nogrp
                ftactic =>
                  refine msb_step_join 8 x0 (fun _ x r hinv => ?_) (fun _ _ => ?_)
                  · rw [Blocks.get_here]; dsimp only
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        refine msb_step_join 4 x0 (fun _ x r hinv => ?_) (fun _ _ => ?_)
                        · rw [Blocks.get_here]; dsimp only
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              refine msb_step_join 2 x0 (fun _ x r hinv => ?_) (fun _ _ => ?_)
                              · rw [Blocks.get_here]; dsimp only
                                sym =>
                                  fsteps
                                  · ftactic =>
                                      have hf := msb_inv_finish hinv
                                      simp [show 2#64 ≤ x from by assumption] at hf
                                      exact hf
                                  · ftactic =>
                                      have hf := msb_inv_finish hinv
                                      simp [show ¬ (2#64 ≤ x) from by assumption] at hf
                                      exact hf
                              · sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                      exact msb_step_ge (h := 2)
                                        (by omega) (by omega) hinv (by assumption)
                                  · ftactic => exact msb_step_lt (h := 2) hinv (by assumption)
                        · sym =>
                            fsteps_nogrp
                            · ftactic =>
                                exact msb_step_ge (h := 4)
                                  (by omega) (by omega) hinv (by assumption)
                            · ftactic => exact msb_step_lt (h := 4) hinv (by assumption)
                  · sym =>
                      fsteps_nogrp
                      · ftactic =>
                          exact msb_step_ge (h := 8)
                            (by omega) (by omega) hinv (by assumption)
                      · ftactic => exact msb_step_lt (h := 8) hinv (by assumption)
            · sym =>
                fsteps_nogrp
                · ftactic => exact msb_step_ge (h := 16) (by omega) (by omega) hinv (by assumption)
                · ftactic => exact msb_step_lt (h := 16) hinv (by assumption)
      · sym =>
          fsteps_nogrp
          · ftactic => exact msb_step_ge (h := 32) (by omega) (by omega) h0 (by assumption)
          · ftactic => exact msb_step_lt (h := 32) h0 (by assumption)

end LeanQbe.T.Examples.Kissat.Proofs.Float64
