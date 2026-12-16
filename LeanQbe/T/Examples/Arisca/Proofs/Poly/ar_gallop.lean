/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Spec.Poly
public import LeanQbe.T.Examples.Arisca.Src.Poly
import LeanQbe.T.Examples.Arisca.Proofs.Poly.Poly1Helpers
import LeanQbe.T.Examples.Arisca.Proofs.Lib.TacticsPrelude
import LeanQbe.T.Logic.MemLemmas
import Kraken.Separation

/-!
# WP Soundness Proof for `ar_gallop` (`Arisca.Proofs.Poly.ar_gallop`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Arisca.Proofs.Poly

open Std
open LeanQbe.T
open LeanQbe.T.ProofUtil
open LeanQbe.T.Examples.Arisca.Proofs.Lib
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.FC.Ext
open scoped LeanQbe.T.C0Grind LeanQbe.T.Examples.Arisca.Proofs.Lib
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
    rw [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      show (4 : BitVec 64).toNat = 4 from rfl,
      Nat.mod_eq_of_lt (Nat.lt_trans idx32.isLt (by decide)), Nat.mul_comm]
  have hn64 : (n.setWidth 64).toNat = n.toNat := by
    have := n.isLt; rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
  sym => fsteps_nogrp; ftactic =>
      refine wp_join_group (fun (v : Tup Val [i64, i64, i64]) m1 =>
          m1 = m ∧ lo.toNat ≤ v.1.toNat ∧ v.1.toNat ≤ v.2.2.1.toNat ∧
          v.2.2.1.toNat ≤ n.toNat) ?_ ?_
      · rintro Jbrk ⟨base, _step, hi, ⟨⟩⟩ m1 ⟨hm1, hlo_b, hb_hi, hhi_n⟩
        subst m1
        refine wp_loop_group (fun lrem (v : Tup Val [i64, i64]) m2 =>
            let (l, h, _) := v
            m2 = m ∧ lo.toNat ≤ l.toNat ∧ l.toNat ≤ h.toNat ∧ h.toNat ≤ n.toNat ∧
            lrem = h.toNat - l.toNat) ?_ ?_
        · intro J2 lrem ⟨l, h, ⟨⟩⟩ m2 hrec2 ⟨hm2, hlo_l, hl_h, hh_n, _⟩
          subst m2
          sym =>
            peel_blocks; fstep; fstep
            · ftactic =>
                have hl_lt_h : l.toNat < h.toNat := BitVec.lt_def.mp ‹l < h›
                have hmid_lt : (l + ((h - l) >>> 1#64)).toNat =
                    l.toNat + (h.toNat - l.toNat) / 2 := by
                  have h1 := BitVec.toNat_sub_of_le (BitVec.le_def.mpr hl_h)
                  have h2 : ((h - l) >>> 1#64).toNat = (h.toNat - l.toNat) / 2 := by
                    rw [BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight,
                      show (1#64 : BitVec 64).toNat = 1 from rfl,
                      Nat.shiftRight_eq_div_pow, Nat.pow_one, h1]
                  have := n.isLt
                  rw [BitVec.toNat_add, h2, Nat.mod_eq_of_lt (by omega)]
                have hmid_n : (l + ((h - l) >>> 1#64)).toNat < n.toNat := by omega
                have hmid_tm : (l + ((h - l) >>> 1#64)).toNat < tmArr.length := by omega
                sym => fsteps; ftactic =>
                    refine FC.Head.head_wp_call rfl (hMcmp _ _ _ _
                      ⟨poolPtr, poolArr,
                        (tmArr.getD (l + ((h - l) >>> 1#64)).toNat 0#32).toNat,
                        qOff, array (t := i32) tmPtr tmArr ⋆ R,
                        ?_, hqPtr, (hTmOk _ hmid_n).1, hqSlice, (hTmOk _ hmid_n).2,
                        by rw [Std.ExtHashMap.sep_comm (p := array (t := i32) tmPtr tmArr),
                             Std.ExtHashMap.sep_assoc] at hm; exact hm, fun cmp _ => ?_⟩)
                    · dsimp only [Arg.val]; simp only [hmid_lt]
                      have htm' : l.toNat + (h.toNat - l.toNat) / 2 < tmArr.length := by
                        rw [← hmid_lt]; exact hmid_tm
                      rw [getD_eq_getElem tmArr 0#32 htm']; exact hptr_eq _
                    · sym =>
                        fsteps
                        · ftactic =>
                            have := n.isLt
                            have hmidp1 : (l + ((h - l) >>> 1#64) + 1#64).toNat =
                                l.toNat + (h.toNat - l.toNat) / 2 + 1 := by
                              rw [BitVec.toNat_add, hmid_lt,
                                show (1#64 : BitVec 64).toNat = 1 from rfl,
                                Nat.mod_eq_of_lt (by omega)]
                            exact hrec2 (h.toNat - (l + ((h - l) >>> 1#64) + 1#64).toNat)
                              (l + ((h - l) >>> 1#64) + 1#64, h, ⟨⟩) m (by omega)
                              ⟨rfl, by omega, by omega, hh_n, rfl⟩
                        · ftactic =>
                            exact hrec2 (l.toNat + (h.toNat - l.toNat) / 2 - l.toNat)
                              (l, l + ((h - l) >>> 1#64), ⟨⟩) m (by omega)
                              ⟨rfl, hlo_l, by omega, by omega, by rw [hmid_lt]⟩
            · fsteps
              · ftactic =>
                  have := n.isLt
                  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]; exact hlo_l
              · ftactic =>
                  have := n.isLt
                  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]; exact le_trans hl_h hh_n
        · intro J2 hJ2
          exact hJ2 (hi.toNat - base.toNat) (base, hi, ⟨⟩) m ⟨rfl, hlo_b, hb_hi, hhi_n, rfl⟩
      · intro Jbrk hJbrk
        refine wp_loop_group (fun rem (v : Tup Val [i64, i64]) m' =>
            let (base, step, _) := v
            m' = m ∧ lo.toNat ≤ base.toNat ∧ base.toNat ≤ n.toNat ∧
            1 ≤ step.toNat ∧ step.toNat ≤ 2 * (n.toNat + 1) ∧
            rem = n.toNat - base.toNat) ?_ ?_
        · intro J rem ⟨base, step, ⟨⟩⟩ m' hrec ⟨hm_eq, hlo_b, hb_n, hstep1, hstep2, _⟩
          subst m'
          have hp_add : (base + step).toNat = base.toNat + step.toNat := by
            have := n.isLt; rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
          have hp_nat : (base + step - 1#64).toNat = base.toNat + step.toNat - 1 := by
            have hle : (1#64 : BitVec 64).toNat ≤ (base + step).toNat := by
              rw [hp_add, show (1#64 : BitVec 64).toNat = 1 from rfl]; omega
            rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hle), hp_add]; rfl
          sym =>
            peel_blocks; fsteps
            · ftactic =>
                exact ⟨rfl, hlo_b, by rw [hn64]; exact hb_n, by rw [hn64]; exact le_refl _⟩
            · ftactic =>
                have hp_lt_n : (base + step - 1#64).toNat < n.toNat := by
                  have := n.isLt
                  have h1 : (2 ^ 64 - (1 : BitVec 64).toNat + (base.toNat + step.toNat)) % 2 ^ 64 =
                      base.toNat + step.toNat - 1 := by
                    rw [show (1 : BitVec 64).toNat = 1 from rfl]; omega
                  have hnot : ¬ n.toNat % 2 ^ 64 ≤
                      (2 ^ 64 - (1 : BitVec 64).toNat + (base.toNat + step.toNat)) % 2 ^ 64 := ‹_›
                  rw [Nat.mod_eq_of_lt (by omega), h1, ← hp_nat] at hnot; omega
                have hp_tm : (base + step - 1#64).toNat < tmArr.length := by omega
                sym => fsteps; ftactic =>
                    refine FC.Head.head_wp_call rfl (hMcmp _ _ _ _
                      ⟨poolPtr, poolArr, (tmArr.getD (base + step - 1#64).toNat 0#32).toNat,
                        qOff, array (t := i32) tmPtr tmArr ⋆ R,
                        ?_, hqPtr, (hTmOk _ hp_lt_n).1, hqSlice, (hTmOk _ hp_lt_n).2,
                        by rw [Std.ExtHashMap.sep_comm (p := array (t := i32) tmPtr tmArr),
                             Std.ExtHashMap.sep_assoc] at hm; exact hm, fun cmp _ => ?_⟩)
                    · dsimp only [Arg.val]; simp only [hp_nat]
                      have htm' : base.toNat + step.toNat - 1 < tmArr.length := by
                        rw [← hp_nat]; exact hp_tm
                      rw [getD_eq_getElem tmArr 0#32 htm']; exact hptr_eq _
                    · sym =>
                        fsteps
                        · ftactic =>
                            have := n.isLt
                            have hp1 : (base + step - 1#64 + 1#64).toNat =
                                base.toNat + step.toNat := by
                              rw [BitVec.toNat_add, hp_nat,
                                show (1#64 : BitVec 64).toNat = 1 from rfl,
                                Nat.mod_eq_of_lt (by omega)]; omega
                            have hshl : (step <<< 1#64).toNat = 2 * step.toNat := by
                              rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
                                show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.pow_one,
                                Nat.mod_eq_of_lt (by omega), Nat.mul_comm]
                            refine hrec (n.toNat - (base.toNat + step.toNat))
                              (base + step - 1#64 + 1#64, step <<< 1#64, ⟨⟩) m (by omega) ⟨rfl, ?_⟩
                            rw [hp1, hshl]; exact ⟨by omega, by omega, by omega, by omega, rfl⟩
                        · ftactic =>
                            exact ⟨rfl, hlo_b,
                              by change base.toNat ≤ (base + step - 1#64).toNat; omega,
                              le_of_lt hp_lt_n⟩
        · intro J hJ
          have hlo64 : (lo.setWidth 64).toNat = lo.toNat := by
            have := lo.isLt; rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
          exact hJ (n.toNat - lo.toNat) (lo.setWidth 64, 1#64, ⟨⟩) m
            ⟨rfl, by rw [hlo64]; exact le_refl _, by rw [hlo64]; exact hlo_le, by decide,
              by show 1 ≤ 2 * (n.toNat + 1)
                 exact Nat.le_trans (by decide) (Nat.le_mul_of_pos_right 2 (Nat.succ_pos _)),
              by rw [hlo64]⟩

end LeanQbe.T.Examples.Arisca.Proofs.Poly
