/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_def_kitten_watch
public import LeanQbe.T.Examples.Kissat.Src.Definition
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Definition.Fa1Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join

/-!
# FrameCalc WP Proof of `kissat_def_kitten_watch`
(`Proofs.Definition.kissat_def_kitten_watch`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Definition

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Definition
open LeanQbe.T.Examples.Kissat.Src.Definition

private theorem watch_idx_ne (mv x : BitVec 32) (k : Nat) {idx : Nat}
    (hmv : mv.toNat ≤ 8192) (hk1 : 11 ≤ k) (hk2 : k ≤ 21) (hx : x.toNat < 8 * mv.toNat)
    (hor : idx < 4224 + 11 * mv.toNat ∨ 4224 + 29 * mv.toNat ≤ idx) :
    (4224#32 + BitVec.ofNat 32 k * mv + x).toNat ≠ idx := by
  rw [fa1_k6_off_add mv x hmv (by omega) (by omega)]
  have h1 : 11 * mv.toNat ≤ k * mv.toNat := Nat.mul_le_mul_right mv.toNat hk1
  have h2 : k * mv.toNat ≤ 21 * mv.toNat := Nat.mul_le_mul_right mv.toNat hk2
  omega

/-- FrameCalc WP soundness proof of `kissat_def_kitten_watch` against `defKittenWatchSpec`. -/
public theorem kissat_def_kitten_watch_wp (Γ : Env) :
    ∀ a m Q X, defKittenWatchSpec a m Q X →
      Func.wp Γ kissat_def_kitten_watch_body a m Q X := by
  rintro ⟨hp, cid, l0, l1, sz, ⟨⟩⟩ m Q X ⟨h, scr, R, hok, hm, hQ⟩
  have hmv_lo : 256 ≤ (scr[fkhMaxV]?.getD 0#32).toNat := fidK6BufOk_mv_lo hok
  have hmv_hi : (scr[fkhMaxV]?.getD 0#32).toNat ≤ 8192 := fidK6BufOk_mv_hi hok
  have hfit : 4224 + 45 * (scr[fkhMaxV]?.getD 0#32).toNat + (scr[fkhAcap]?.getD 0#32).toNat ≤
      scr.length := fidK6BufOk_fit hok
  have h4214 : 4214 < scr.length := by unfold fkhMaxV at *; omega
  let mv := scr[4214]'h4214
  have hmv_eq : (scr[fkhMaxV]?.getD 0#32) = mv := by
    unfold fkhMaxV; rw [List.getElem?_eq_getElem h4214, Option.getD_some]
  rw [hmv_eq] at hmv_lo hmv_hi hfit
  have hret_noop : Q () m := hQ scr m rfl (fun _ _ _ => rfl) hm
  unfold Func.wp kissat_def_kitten_watch_body
  sym =>
    fsteps_nogrp
    · ftactic => exact hret_noop
    · ftactic => exact hret_noop
    · ftactic => exact hret_noop
    · ftactic =>
        have hcid_lt : cid.toNat < 4 * mv.toNat := by
          have hmc : (mv <<< 2#32).toNat = 4 * mv.toNat := fa1_bv32_shl2 (by omega)
          have hnot : ¬ (scr[16856 / 4] <<< 2#32).toNat ≤ cid.toNat := by assumption
          change ¬ (mv <<< 2#32).toNat ≤ cid.toNat at hnot
          omega
        have hl0_lt : l0.toNat < 2 * mv.toNat := by
          have h2 : (mv <<< 1#32).toNat = 2 * mv.toNat := fa1_bv32_shl1 (by omega)
          have hnot : ¬ (scr[16856 / 4] <<< 1#32).toNat ≤ l0.toNat := by assumption
          change ¬ (mv <<< 1#32).toNat ≤ l0.toNat at hnot
          omega
        have hl1_lt : l1.toNat < 2 * mv.toNat := by
          have h2 : (mv <<< 1#32).toNat = 2 * mv.toNat := fa1_bv32_shl1 (by omega)
          have hnot : ¬ (scr[16856 / 4] <<< 1#32).toNat ≤ l1.toNat := by assumption
          change ¬ (mv <<< 1#32).toNat ≤ l1.toNat at hnot
          omega
        have hw0_n : (cid <<< 1#32).toNat = 2 * cid.toNat := fa1_bv32_shl1 (by omega)
        have hw1_n : ((cid <<< 1#32) ||| 1#32).toNat = 2 * cid.toNat + 1 :=
          fa1_bv32_shl1_or1 (by omega)
        have hwb1 : (4224#32 + 21#32 * mv + (cid <<< 1#32 ||| 1#32)).toNat < scr.length := by
          rw [fa1_k6_off_add mv _ hmv_hi (by decide) (by omega), hw1_n]; omega
        have hwn1 : (4224#32 + 13#32 * mv + (cid <<< 1#32 ||| 1#32)).toNat < scr.length := by
          rw [fa1_k6_off_add mv _ hmv_hi (by decide) (by omega), hw1_n]; omega
        have hwh1 : (4224#32 + 11#32 * mv + l1).toNat < scr.length := by
          rw [fa1_k6_off_add mv _ hmv_hi (by decide) (by omega)]; omega
        refine wp_join_state_pure (ts := [i32]) (α := BitVec 32)
          (fun bf => (bf, ())) (fun _ => True)
          (fun _ bf _ => by
            sym =>
              fsteps
              ftactic =>
                refine hQ _ _ ?_ (fun idx hi hor => ?_) (by framecalc)
                · simp [*]
                · rw [hmv_eq] at hor
                  have h1 := watch_idx_ne mv l1 11 hmv_hi (by decide) (by decide) (by omega) hor
                  have h2 := watch_idx_ne mv (cid <<< 1#32 ||| 1#32) 13
                    hmv_hi (by decide) (by decide) (by omega) hor
                  have h3 := watch_idx_ne mv (cid <<< 1#32 ||| 1#32) 21
                    hmv_hi (by decide) (by decide) (by omega) hor
                  have h4 := watch_idx_ne mv l0 11 hmv_hi (by decide) (by decide) (by omega) hor
                  have h5 := watch_idx_ne mv (cid <<< 1#32) 13
                    hmv_hi (by decide) (by decide) (by omega) hor
                  have h6 := watch_idx_ne mv (cid <<< 1#32) 21
                    hmv_hi (by decide) (by decide) (by omega) hor
                  grind [List.getElem?_set_ne])
          (fun Jb hJb => by
            sym =>
              fsteps
              all_goals ftactic => trivial)

end LeanQbe.T.Examples.Kissat.Proofs.Definition