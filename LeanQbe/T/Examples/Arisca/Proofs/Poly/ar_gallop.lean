/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Spec.Poly.ar_gallop
public import LeanQbe.T.Examples.Arisca.Spec.Poly.ar_mcmp
public import LeanQbe.T.Examples.Arisca.Src.Poly
import LeanQbe.T.Examples.Arisca.Proofs.Poly.Poly1Helpers
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.C0StepRules
import LeanQbe.T.Examples.Arisca.Proofs.Lib.C0MemTactics
meta import LeanQbe.T.Examples.Arisca.Proofs.Lib.C0MemTactics
import LeanQbe.T.Logic.ProofKit
import LeanQbe.T.Logic.MemLemmas
import Kraken.Separation

/-!
# WP Soundness Proof for `ar_gallop` (`Arisca.Proofs.Poly.ar_gallop`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Arisca.Proofs.Poly

open Std
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.C0Step
open LeanQbe.T.ProofKit
open LeanQbe.T.ProofUtil
open LeanQbe.T.Examples.Arisca.Spec
open LeanQbe.T.Examples.Arisca.Spec.Poly
open LeanQbe.T.Examples.Arisca.Src.Poly

/-- WP soundness proof for `ar_gallop` against `arGallopSpec`. -/
public theorem ar_gallop_wp (Γ : T.Env)
    (hMcmp : ∀ xs m Q X,
      (fun ⟨aPtr, bPtr, ⟨⟩⟩ m Q _ => arMcmpSharedPre aPtr bPtr m Q) xs m Q X →
      Γ "ar_mcmp" [i64, i64] [i32] xs m Q X) :
    ∀ xs m Q X, arGallopSpec xs m Q X → Func.wp Γ ar_gallop_body xs m Q X := by
  rintro ⟨tmPtr, poolPtr, lo, n, qPtr, ⟨⟩⟩ m Q X
    ⟨tmArr, poolArr, qOff, R, hlo_le, hn_len, hqPtr, hqSlice, hqLt, hTmOk, hm, hQ⟩
  have hptr_eq : ∀ idx32 : BitVec 32,
      poolPtr + BitVec.setWidth 64 idx32 * 4 = poolPtr + BitVec.ofNat 64 (4 * idx32.toNat) := by
    intro idx32; congr 1; apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mul_comm _ 4]
  ar_hsteps
  refine wp_loop_group (fun rem ⟨base, step, ⟨⟩⟩ m' =>
      m' = m ∧ lo.toNat ≤ base.toNat ∧ base.toNat ≤ n.toNat ∧
      1 ≤ step.toNat ∧ step.toNat ≤ 2 * (n.toNat + 1) ∧
      rem = n.toNat - base.toNat)
    ?_ ?_
  · intro J rem ⟨base, step, ⟨⟩⟩ m' hrec ⟨hm_eq, hlo_b, hb_n, hstep1, hstep2, hrem⟩
    subst m'
    have hp_add : (base + step).toNat = base.toNat + step.toNat := by
      have := n.isLt; rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
    have hp_nat : (base + step - 1#64).toNat = base.toNat + step.toNat - 1 := by
      have hle : (1#64 : BitVec 64).toNat ≤ (base + step).toNat := by
        rw [hp_add, show (1#64 : BitVec 64).toNat = 1 from rfl]; omega
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hle), hp_add,
        show (1#64 : BitVec 64).toNat = 1 from rfl]
    try ar_hsteps
    · -- `p >= n` -> binary search `[base, n]`
      ar_hsteps
      refine wp_loop_group (fun lrem ⟨l, h, ⟨⟩⟩ m2 =>
          m2 = m ∧ lo.toNat ≤ l.toNat ∧ l.toNat ≤ h.toNat ∧ h.toNat ≤ n.toNat ∧
          lrem = h.toNat - l.toNat)
        ?_ ?_
      · intro J2 lrem ⟨l, h, ⟨⟩⟩ m2 hrec2 ⟨hm2, hlo_l, hl_h, hh_n, hlrem⟩
        subst m2
        try ar_hsteps
        · have hl_lt_h : l.toNat < h.toNat := hc
          have hmid_lt : (l + ((h - l) >>> 1#64)).toNat =
              l.toNat + (h.toNat - l.toNat) / 2 := by
            have h1 : (h - l).toNat = h.toNat - l.toNat := by c0_bv_omega [hl_lt_h]
            have h2 : ((h - l) >>> 1#64).toNat = (h.toNat - l.toNat) / 2 := by
              rw [bv_c0_toNat_ushiftRight_bv, h1, show (1#64 : BitVec 64).toNat = 1 from rfl,
                Nat.pow_one]
            have hhl : l.toNat + (h.toNat - l.toNat) / 2 < 2 ^ 64 := by
              have := n.isLt; omega
            rw [BitVec.toNat_add, h2, Nat.mod_eq_of_lt hhl]
          have hmid_n : (l + ((h - l) >>> 1#64)).toNat < n.toNat := by omega
          have hmid_tm : (l + ((h - l) >>> 1#64)).toNat < tmArr.length := by omega
          ar_hsteps
          have hmidOk := (hTmOk _ hmid_n).1
          have hmid_val : (tmArr[(l + ((h - l) >>> 1#64)).toNat]'hmid_tm).toNat =
              (tmArr.getD (l + ((h - l) >>> 1#64)).toNat 0#32).toNat := by
            rw [getD_eq_getElem tmArr 0#32 hmid_tm]
          refine wp_call_of_spec _ _ (hMcmp _ _ _ _
            ⟨poolPtr, poolArr, (tmArr.getD (l + ((h - l) >>> 1#64)).toNat 0#32).toNat,
              qOff, array (t := i32) tmPtr tmArr ⋆ R,
              ?_, ?_, hmidOk, hqSlice, (hTmOk _ hmid_n).2,
              (by framecalc), fun cmp _ => ?_⟩)
          · dsimp only [Arg.val]; rw [← hmid_val]; exact hptr_eq _
          · dsimp only [Arg.val]; exact hqPtr
          · sym =>
              fsteps
              · tactic =>
                  have hmidp1 : (l + ((h - l) >>> 1#64) + 1#64).toNat =
                      l.toNat + (h.toNat - l.toNat) / 2 + 1 := by
                    have := n.isLt
                    rw [BitVec.toNat_add, hmid_lt,
                      show (1#64 : BitVec 64).toNat = 1 from rfl,
                      Nat.mod_eq_of_lt (by omega)]
                  exact hrec2 (h.toNat - (l + ((h - l) >>> 1#64) + 1#64).toNat)
                    (l + ((h - l) >>> 1#64) + 1#64, h, ⟨⟩) m (by omega)
                    ⟨rfl, by omega, by omega, hh_n, rfl⟩
              · tactic =>
                  exact hrec2 (l.toNat + (h.toNat - l.toNat) / 2 - l.toNat)
                    (l, l + ((h - l) >>> 1#64), ⟨⟩) m (by omega)
                    ⟨rfl, hlo_l, by omega, by omega, by rw [hmid_lt]⟩
        · ar_hsteps
          have hl_ret : (l.setWidth 32).toNat = l.toNat := by
            have := n.isLt
            rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
          exact hQ (l.setWidth 32) (by omega) (by omega)
      · intro J2 hJ2
        ar_hsteps
        have hn64 : (n.setWidth 64).toNat = n.toNat := by
          have := n.isLt; rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
        exact hJ2 (n.toNat - base.toNat) (base, n.setWidth 64, ⟨⟩) m
          ⟨rfl, hlo_b, hb_n, by omega, by rw [hn64]⟩
    · -- `p < n`
      have hp_lt_n : (base + step - 1#64).toNat < n.toNat := by
        have := n.isLt
        have h1 : (2 ^ 64 - BitVec.toNat (1 : BitVec 64) +
            (base.toNat + step.toNat)) % 2 ^ 64 =
            base.toNat + step.toNat - 1 := by
          rw [show BitVec.toNat (1 : BitVec 64) = 1 from rfl]; omega
        have hlt := Nat.lt_of_not_le hc
        rw [h1] at hlt; omega
      have hp_tm : (base + step - 1#64).toNat < tmArr.length := by omega
      ar_hsteps
      have hpOk := (hTmOk _ hp_lt_n).1
      have hp_val : (tmArr[(base + step - 1#64).toNat]'hp_tm).toNat =
          (tmArr.getD (base + step - 1#64).toNat 0#32).toNat := by
        rw [getD_eq_getElem tmArr 0#32 hp_tm]
      refine wp_call_of_spec _ _ (hMcmp _ _ _ _
        ⟨poolPtr, poolArr, (tmArr.getD (base + step - 1#64).toNat 0#32).toNat,
          qOff, array (t := i32) tmPtr tmArr ⋆ R,
          ?_, ?_, hpOk, hqSlice, (hTmOk _ hp_lt_n).2,
          (by framecalc), fun cmp _ => ?_⟩)
      · dsimp only [Arg.val]; rw [← hp_val]; exact hptr_eq _
      · dsimp only [Arg.val]; exact hqPtr
      · ar_hsteps
        · have hp1 : (base + step - 1#64 + 1#64).toNat = base.toNat + step.toNat := by
            have := n.isLt
            rw [BitVec.toNat_add, hp_nat, show (1#64 : BitVec 64).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by omega)]
            omega
          have hshl : (step <<< 1#64).toNat = 2 * step.toNat := by
            have := n.isLt
            rw [bv_c0_toNat_shiftLeft_bv, show (1#64 : BitVec 64).toNat = 1 from rfl,
              Nat.pow_one, Nat.mod_eq_of_lt (by omega), Nat.mul_comm]
          refine hrec (n.toNat - (base.toNat + step.toNat))
            (base + step - 1#64 + 1#64, step <<< 1#64, ⟨⟩) m (by omega)
            ⟨rfl, ?_⟩
          rw [hp1, hshl]
          exact ⟨by omega, by omega, by omega, by omega, rfl⟩
        · -- `!(cmp < 0)` -> binary search `[base, p]`
          ar_hsteps
          refine wp_loop_group (fun lrem ⟨l, h, ⟨⟩⟩ m2 =>
              m2 = m ∧ lo.toNat ≤ l.toNat ∧ l.toNat ≤ h.toNat ∧ h.toNat ≤ n.toNat ∧
              lrem = h.toNat - l.toNat)
            ?_ ?_
          · intro J2 lrem ⟨l, h, ⟨⟩⟩ m2 hrec2 ⟨hm2, hlo_l, hl_h, hh_n, hlrem⟩
            subst m2
            try ar_hsteps
            · have hl_lt_h : l.toNat < h.toNat := hc
              have hmid_lt : (l + ((h - l) >>> 1#64)).toNat =
                  l.toNat + (h.toNat - l.toNat) / 2 := by
                have h1 : (h - l).toNat = h.toNat - l.toNat := by c0_bv_omega [hl_lt_h]
                have h2 : ((h - l) >>> 1#64).toNat = (h.toNat - l.toNat) / 2 := by
                  rw [bv_c0_toNat_ushiftRight_bv, h1,
                    show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.pow_one]
                have hhl : l.toNat + (h.toNat - l.toNat) / 2 < 2 ^ 64 := by
                  have := n.isLt; omega
                rw [BitVec.toNat_add, h2, Nat.mod_eq_of_lt hhl]
              have hmid_n : (l + ((h - l) >>> 1#64)).toNat < n.toNat := by omega
              have hmid_tm : (l + ((h - l) >>> 1#64)).toNat < tmArr.length := by omega
              ar_hsteps
              have hmidOk := (hTmOk _ hmid_n).1
              have hmid_val : (tmArr[(l + ((h - l) >>> 1#64)).toNat]'hmid_tm).toNat =
                  (tmArr.getD (l + ((h - l) >>> 1#64)).toNat 0#32).toNat := by
                rw [getD_eq_getElem tmArr 0#32 hmid_tm]
              refine wp_call_of_spec _ _ (hMcmp _ _ _ _
                ⟨poolPtr, poolArr,
                  (tmArr.getD (l + ((h - l) >>> 1#64)).toNat 0#32).toNat,
                  qOff, array (t := i32) tmPtr tmArr ⋆ R,
                  ?_, ?_, hmidOk, hqSlice, (hTmOk _ hmid_n).2,
                  (by framecalc), fun cmp _ => ?_⟩)
              · dsimp only [Arg.val]; rw [← hmid_val]; exact hptr_eq _
              · dsimp only [Arg.val]; exact hqPtr
              · sym =>
                  fsteps
                  · tactic =>
                      have hmidp1 : (l + ((h - l) >>> 1#64) + 1#64).toNat =
                          l.toNat + (h.toNat - l.toNat) / 2 + 1 := by
                        have := n.isLt
                        rw [BitVec.toNat_add, hmid_lt,
                          show (1#64 : BitVec 64).toNat = 1 from rfl,
                          Nat.mod_eq_of_lt (by omega)]
                      exact hrec2 (h.toNat - (l + ((h - l) >>> 1#64) + 1#64).toNat)
                        (l + ((h - l) >>> 1#64) + 1#64, h, ⟨⟩) m (by omega)
                        ⟨rfl, by omega, by omega, hh_n, rfl⟩
                  · tactic =>
                      exact hrec2 (l.toNat + (h.toNat - l.toNat) / 2 - l.toNat)
                        (l, l + ((h - l) >>> 1#64), ⟨⟩) m (by omega)
                        ⟨rfl, hlo_l, by omega, by omega, by rw [hmid_lt]⟩
            · ar_hsteps
              have hl_ret : (l.setWidth 32).toNat = l.toNat := by
                have := n.isLt
                rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
              exact hQ (l.setWidth 32) (by omega) (by omega)
          · intro J2 hJ2
            ar_hsteps
            exact hJ2 ((base.toNat + step.toNat - 1) - base.toNat)
              (base, base + step - 1#64, ⟨⟩) m
              ⟨rfl, hlo_b, by omega, by omega, by rw [hp_nat]⟩
    · exact absurd hc (by decide)
  · intro J hJ
    ar_hsteps
    have hlo64 : (lo.setWidth 64).toNat = lo.toNat := by
      have := lo.isLt; rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
    have h1_64 : (1#64 : BitVec 64).toNat = 1 := rfl
    exact hJ (n.toNat - lo.toNat) (lo.setWidth 64, 1#64, ⟨⟩) m
      ⟨rfl, by rw [hlo64]; exact le_refl _, by rw [hlo64]; exact hlo_le,
        by rw [h1_64]; exact le_refl _, by rw [h1_64]; omega, by rw [hlo64]⟩

end LeanQbe.T.Examples.Arisca.Proofs.Poly
