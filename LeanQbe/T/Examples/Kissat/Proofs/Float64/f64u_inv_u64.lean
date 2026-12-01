/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Float64.f64u_inv_u64
public import LeanQbe.T.Examples.Kissat.Spec.Float64.f64u_msb64
public import LeanQbe.T.Examples.Kissat.Spec.Float64.f64u_round_pack
public import LeanQbe.T.Examples.Kissat.Src.Float64
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Float64.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.C0HeadStep

/-!
# WP Soundness Proof for `f64u_inv_u64` (`Proofs.Float64.f64u_inv_u64`)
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

local macro "f64_close4" : tactic =>
  `(tactic| (
    sym =>
      f64_step
      all_goals try f64_step
      all_goals try f64_step
      all_goals try f64_step))

public theorem f64u_inv_u64_wp (Γ : Env)
    (hMsb : Γ.Has "f64u_msb64" f64uMsb64Spec)
    (hPack : Γ.Has "f64u_round_pack" f64uRoundPackSpec) :
    ∀ a m Q X, f64uInvU64Spec a m Q X → Func.wp Γ f64u_inv_u64_body a m Q X := by
  rintro ⟨k, ⟨⟩⟩ m Q X hQ
  unfold Func.wp f64u_inv_u64_body
  sym =>
    fsteps_nogrp
    ftactic =>
      have hk0 : k ≠ 0#64 := by assumption
      c0_hcall hMsb
      refine fun msb hmsb => ?_
      have hmsb_b := hmsb hk0
      sym =>
        fsteps_nogrp
        ftactic =>
          refine wp_join_group (fun (_, d, _, ()) m1 => m1 = m ∧ d ≠ 0#64) ?_ ?_
          · rintro _ ⟨msb1, d, d_msb, ⟨⟩⟩ m1 ⟨rfl, hd0⟩
            rw [Blocks.get_here]; dsimp only
            sym =>
              fsteps_nogrp
              · ftactic => f64_close4
              · ftactic => f64_close4
              · ftactic =>
                  refine wp_loop_inv (ts := [i64, i64, i64])
                    (fun _ m2 => m2 = m1)
                    (fun (s2, _, _, ()) _ => s2.toNat) ?_ ?_
                  · intro _ hLoop
                    sym =>
                      fsteps_nogrp
                      ftactic => rfl
                  · rintro _ ⟨s2, q, rem, ⟨⟩⟩ m2 rfl hLoop
                    rw [Blocks.get_here]; dsimp only
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have hs2_pos : 0 < s2.toNat := by assumption
                          refine wp_join_group (fun (st, ()) m3 =>
                            m3 = m2 ∧ 1 ≤ st.toNat ∧ st.toNat ≤ s2.toNat) ?_ ?_
                          · rintro _ ⟨st, ⟨⟩⟩ m3 ⟨rfl, hst1, hst2⟩
                            rw [Blocks.get_here]; dsimp only
                            sym =>
                              fsteps_nogrp
                              · ftactic => bv_omega
                              · ftactic => rfl
                          · intro _ _
                            sym =>
                              fsteps_nogrp
                              · ftactic => refine ⟨rfl, by decide, by bv_omega⟩
                              · ftactic => refine ⟨rfl, by bv_omega, by bv_omega⟩
                      · ftactic => f64_close4
          · intro _ hOuter
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hgt52 : 52 < msb.toNat := by assumption
                  obtain ⟨hm0, hm1, hm2⟩ := inv_d_round_ne_zero hmsb_b.1 hmsb_b.2.1 hgt52
                  have hshlt : (msb - 52#64).toNat < 64 := by
                    have := hmsb_b.1
                    rw [BitVec.toNat_sub, show (52#64 : BitVec 64).toNat = 52 from rfl]
                    omega
                  have hmod : (msb - 52#64).toNat % 64 = (msb - 52#64).toNat :=
                    Nat.mod_eq_of_lt hshlt
                  have hm0' : k >>> ((msb - 52#64).toNat % 64) ≠ 0#64 := by rw [hmod]; exact hm0
                  have hm1' : k >>> ((msb - 52#64).toNat % 64) + 1#64 ≠ 0#64 := by
                    rw [hmod]; exact hm1
                  have hm2' : (k >>> ((msb - 52#64).toNat % 64) + 1#64) >>> 1 ≠ 0#64 := by
                    rw [hmod]; exact hm2
                  refine wp_join_group (fun (msb', m', ()) m1 => m1 = m ∧ m' ≠ 0#64) ?_ ?_
                  · rintro _ ⟨msb', m', ⟨⟩⟩ m1 ⟨rfl, hm'0⟩
                    rw [Blocks.get_here]; dsimp only
                    sym =>
                      fsteps_nogrp
                      ftactic => exact ⟨rfl, hm'0⟩
                  · intro _ hInner
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        refine wp_join0 (fun m1 => m1 = m) (fun _ m1 hm1eq => ?_) (fun _ hJ => ?_)
                        · rw [Blocks.get_here]; dsimp only
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              refine wp_join_group
                                (fun (_, m'', ()) m2 => m2 = m1 ∧ m'' ≠ 0#64) ?_ ?_
                              · rintro _ ⟨msb'', m'', ⟨⟩⟩ m2 ⟨rfl, hm''0⟩
                                rw [Blocks.get_here]; dsimp only
                                sym =>
                                  fsteps_nogrp
                                  ftactic => exact ⟨hm1eq, hm''0⟩
                              · intro _ _
                                sym =>
                                  fsteps_nogrp
                                  · ftactic => exact ⟨rfl, hm2'⟩
                                  · ftactic => exact ⟨rfl, hm1'⟩
                        · sym =>
                            fsteps_nogrp
                            · ftactic => rfl
                            · ftactic => rfl
                            · ftactic => exact ⟨rfl, hm0'⟩
                            · ftactic => exact ⟨rfl, hm0'⟩
              · ftactic => exact ⟨rfl, hk0⟩

end LeanQbe.T.Examples.Kissat.Proofs.Float64
