/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Sundance.Check.Validate
public import LeanQbe.T.Examples.Sundance.Proofs.Lib.HelperSpecs
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.C0

/-!
# FrameCalc WP Proofs: Structural Validators (`HelpersValidate2`)

Verifies (`set_option framecalc.check true`, `<= std3`, `0` sorry, `0` warnings) 5 structural
validation loops of `Sundance/Check/Validate.lean`:
- `sc_validate_sorts`
- `sc_validate_syms`
- `sc_validate_ids_lt`
- `sc_validate_prob_nodes`
- `sc_validate_dt`
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Sundance.Proofs.Check

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Sundance.Ref
open LeanQbe.T.Examples.Sundance.Spec
open LeanQbe.T.Examples.Sundance.Check
open LeanQbe.T.Examples.Sundance.Check.Validate
open LeanQbe.T.Examples.Sundance.Proofs.Lib
open scoped LeanQbe.T.FC

public section

private theorem rd32Bv64_and_255_toNat (bs : List UInt8) (off : Nat) :
    (rd32Bv64 bs off &&& 255#64).toNat = (rd32Bs bs off).toNat % 256 := by
  rw [BitVec.toNat_and, rd32Bv64_toNat, show (255#64 : BitVec 64).toNat = 2 ^ 8 - 1 by decide]
  exact Nat.and_two_pow_sub_one_eq_mod _ 8

private theorem rd32Bv64_and_65535_toNat (bs : List UInt8) (off : Nat) :
    (rd32Bv64 bs off &&& 65535#64).toNat = (rd32Bs bs off).toUInt16.toNat := by
  rw [BitVec.toNat_and, rd32Bv64_toNat, show (65535#64 : BitVec 64).toNat = 2 ^ 16 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod]
  exact (UInt32.toNat_toUInt16 (rd32Bs bs off)).symm

private theorem rd32Bv64_shr16_toNat (bs : List UInt8) (off : Nat) :
    (rd32Bv64 bs off >>> (16 : BitVec 64)).toNat = ((rd32Bs bs off) >>> 16).toUInt16.toNat := by
  have hlt : (rd32Bs bs off).toNat < 2 ^ 32 := rd32Bs_toNat_lt bs off
  rw [BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight, rd32Bv64_toNat,
      show (16 : BitVec 64).toNat = 16 from rfl, Nat.shiftRight_eq_div_pow,
      UInt32.toNat_toUInt16, UInt32.toNat_shiftRight]
  have h1 : (rd32Bs bs off).toNat >>> ((16 : UInt32).toNat % 32) =
      (rd32Bs bs off).toNat / 2 ^ 16 := by
    rw [show (16 : UInt32).toNat % 32 = 16 by decide, Nat.shiftRight_eq_div_pow]
  rw [h1, Nat.mod_eq_of_lt (by omega)]

/-- `sc_validate_sorts` satisfies `scValidateSortsSpec`. -/
theorem sc_validate_sorts_wp (Γ : Env) (hRd32 : Γ.Has "sc_rd32" scRd32Spec) :
    ∀ xs m Q X, scValidateSortsSpec xs m Q X → Func.wp Γ sc_validate_sorts_body xs m Q X := by
  rintro ⟨bufPtr, sortOff, baseIdx, nSorts, ⟨⟩⟩ mem Q X
    ⟨bs, R, hm, hfit, hbase, hlen60, hQ⟩
  unfold Func.wp sc_validate_sorts_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv (ts := [i64])
        (fun (i, ()) ml =>
          ml = mem ∧ i.toNat ≤ nSorts.toNat ∧
          ∀ k < i.toNat,
            let roff := sortOff.toNat + 16 * k
            let gid := baseIdx.toNat + k
            (rd32Bs bs roff).toNat = gid ∧
            (rd32Bs bs (roff + 4)).toNat ≤ 9 ∧
            ((rd32Bs bs (roff + 4)).toNat = 3 → 0 < (rd32Bs bs (roff + 8)).toNat) ∧
            ((rd32Bs bs (roff + 4)).toNat = 4 →
              (rd32Bs bs (roff + 8)).toNat < gid ∧ (rd32Bs bs (roff + 12)).toNat < gid) ∧
            ((rd32Bs bs (roff + 4)).toNat = 6 → (rd32Bs bs (roff + 8)).toNat < gid))
        (fun (i, ()) _ => nSorts.toNat - i.toNat)
        (fun J hJ => ?_) (fun J (i, ()) ml hi ih => ?_)
      · sym =>
          fsteps
          tactic => exact ⟨rfl, Nat.zero_le _, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩
      · rcases hi with ⟨rfl, hile, hprev⟩
        sym =>
          fsteps_nogrp
          · fcall hRd32
            fsteps_nogrp
            fcall hRd32
            fsteps_nogrp
            fcall hRd32
            fsteps_nogrp
            fcall hRd32
            fsteps_nogrp
            · tactic => exact Or.inl rfl
            · tactic => exact fun h => absurd h (by decide)
            · tactic => exact Or.inl rfl
            · tactic => exact fun h => absurd h (by decide)
            · ftactic =>
                have hiLt : i.toNat < nSorts.toNat := by bv_omega
                have hgid : (baseIdx + i).toNat = baseIdx.toNat + i.toNat := by bv_omega
                have hm0 : (sortOff.toNat + i.toNat * (16 : BitVec 64).toNat) % 2 ^ 64 =
                    sortOff.toNat + 16 * i.toNat := by bv_omega
                have hm4 : (sortOff.toNat + i.toNat * (16 : BitVec 64).toNat +
                    (4 : BitVec 64).toNat) % 2 ^ 64 =
                    sortOff.toNat + 16 * i.toNat + 4 := by bv_omega
                have hm8 : (sortOff.toNat + i.toNat * (16 : BitVec 64).toNat +
                    (8 : BitVec 64).toNat) % 2 ^ 64 =
                    sortOff.toNat + 16 * i.toNat + 8 := by bv_omega
                have hm12 : (sortOff.toNat + i.toNat * (16 : BitVec 64).toNat +
                    (12 : BitVec 64).toNat) % 2 ^ 64 =
                    sortOff.toNat + 16 * i.toNat + 12 := by bv_omega
                have hsid : (rd32Bs bs (sortOff.toNat + 16 * i.toNat)).toNat =
                    baseIdx.toNat + i.toNat := by
                  have h1 : rd32Bv64 bs ((sortOff.toNat + i.toNat * (16 : BitVec 64).toNat) %
                      2 ^ 64) = baseIdx + i := by assumption
                  have h2 := congrArg BitVec.toNat h1
                  rw [hm0, rd32Bv64_toNat, hgid] at h2; exact h2
                have hkind : (rd32Bs bs (sortOff.toNat + 16 * i.toNat + 4)).toNat ≤ 9 := by
                  have h1 : ¬ (9 : BitVec 64).toNat <
                      (rd32Bv64 bs ((sortOff.toNat + i.toNat * (16 : BitVec 64).toNat +
                        (4 : BitVec 64).toNat) % 2 ^ 64)).toNat := by assumption
                  rw [hm4, rd32Bv64_toNat] at h1
                  have : (9 : BitVec 64).toNat = 9 := rfl; omega
                refine wp_join_group
                  (fun _ m1 => m1 = ml ∧
                    ((rd32Bs bs (sortOff.toNat + 16 * i.toNat + 4)).toNat = 3 →
                      0 < (rd32Bs bs (sortOff.toNat + 16 * i.toNat + 8)).toNat))
                  (fun _ _ m1 ⟨hm1, hbv⟩ => ?_) (fun J1 hJ1 => ?_)
                · subst m1
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      refine wp_join_group
                        (fun _ m2 => m2 = ml ∧
                          ((rd32Bs bs (sortOff.toNat + 16 * i.toNat + 4)).toNat = 4 →
                            (rd32Bs bs (sortOff.toNat + 16 * i.toNat + 8)).toNat <
                              baseIdx.toNat + i.toNat ∧
                            (rd32Bs bs (sortOff.toNat + 16 * i.toNat + 12)).toNat <
                              baseIdx.toNat + i.toNat))
                        (fun _ _ m2 ⟨hm2, harr⟩ => ?_) (fun J2 hJ2 => ?_)
                      · subst m2
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            refine wp_join_group
                              (fun _ m3 => m3 = ml ∧
                                ((rd32Bs bs (sortOff.toNat + 16 * i.toNat + 4)).toNat = 6 →
                                  (rd32Bs bs (sortOff.toNat + 16 * i.toNat + 8)).toNat <
                                    baseIdx.toNat + i.toNat))
                              (fun _ _ m3 ⟨hm3, hseq⟩ => ?_) (fun J3 hJ3 => ?_)
                            · subst m3
                              sym =>
                                fsteps
                                · tactic => bv_omega
                                · tactic =>
                                    have hi1 : (i + 1).toNat = i.toNat + 1 := by bv_omega
                                    refine ⟨rfl, by omega, fun k hk => ?_⟩
                                    rw [hi1] at hk
                                    by_cases hki : k < i.toNat
                                    · exact hprev k hki
                                    · have hkeq : k = i.toNat := by omega
                                      subst hkeq
                                      exact ⟨hsid, hkind, hbv, harr, hseq⟩
                            · sym =>
                                fsteps
                                · tactic => exact Or.inl rfl
                                · tactic => exact fun h => absurd h (by decide)
                                · tactic =>
                                    refine ⟨rfl, fun _ => ?_⟩
                                    have h1 : (rd32Bv64 bs ((sortOff.toNat +
                                        i.toNat * (16 : BitVec 64).toNat +
                                        (8 : BitVec 64).toNat) % 2 ^ 64)).toNat <
                                        (baseIdx.toNat + i.toNat) % 2 ^ 64 := by bv_omega
                                    have hlt : baseIdx.toNat + i.toNat < 2 ^ 64 := by omega
                                    rw [hm8, rd32Bv64_toNat, Nat.mod_eq_of_lt hlt] at h1
                                    exact h1
                                · tactic =>
                                    refine ⟨rfl, fun hk6 => ?_⟩
                                    have h1 : ¬ rd32Bv64 bs ((sortOff.toNat +
                                        i.toNat * (16 : BitVec 64).toNat +
                                        (4 : BitVec 64).toNat) % 2 ^ 64) = 6#64 := by assumption
                                    exfalso; apply h1; apply BitVec.eq_of_toNat_eq
                                    rw [hm4, rd32Bv64_toNat]; exact hk6
                      · sym =>
                          fsteps
                          · tactic => exact Or.inl rfl
                          · tactic => exact fun h => absurd h (by decide)
                          · tactic => exact Or.inl rfl
                          · tactic => exact fun h => absurd h (by decide)
                          · tactic =>
                              refine ⟨rfl, fun _ => ⟨?_, ?_⟩⟩
                              · have h1 : (rd32Bv64 bs ((sortOff.toNat +
                                    i.toNat * (16 : BitVec 64).toNat +
                                    (8 : BitVec 64).toNat) % 2 ^ 64)).toNat <
                                    (baseIdx.toNat + i.toNat) % 2 ^ 64 := by bv_omega
                                rw [hm8, rd32Bv64_toNat,
                                    Nat.mod_eq_of_lt (by omega : baseIdx.toNat + i.toNat < 2 ^ 64)]
                                  at h1
                                exact h1
                              · have h1 : (rd32Bv64 bs ((sortOff.toNat +
                                    i.toNat * (16 : BitVec 64).toNat +
                                    (12 : BitVec 64).toNat) % 2 ^ 64)).toNat <
                                    (baseIdx.toNat + i.toNat) % 2 ^ 64 := by bv_omega
                                rw [hm12, rd32Bv64_toNat,
                                    Nat.mod_eq_of_lt (by omega : baseIdx.toNat + i.toNat < 2 ^ 64)]
                                  at h1
                                exact h1
                          · tactic =>
                              refine ⟨rfl, fun hk4 => ?_⟩
                              have h1 : ¬ rd32Bv64 bs ((sortOff.toNat +
                                  i.toNat * (16 : BitVec 64).toNat +
                                  (4 : BitVec 64).toNat) % 2 ^ 64) = 4#64 := by assumption
                              exfalso; apply h1; apply BitVec.eq_of_toNat_eq
                              rw [hm4, rd32Bv64_toNat]; exact hk4
                · sym =>
                    fsteps
                    · tactic => exact Or.inl rfl
                    · tactic => exact fun h => absurd h (by decide)
                    · tactic =>
                        refine ⟨rfl, fun _ => ?_⟩
                        have h1 : ¬ rd32Bv64 bs ((sortOff.toNat +
                            i.toNat * (16 : BitVec 64).toNat +
                            (8 : BitVec 64).toNat) % 2 ^ 64) = 0#64 := by assumption
                        have h2 : (rd32Bv64 bs ((sortOff.toNat +
                            i.toNat * (16 : BitVec 64).toNat +
                            (8 : BitVec 64).toNat) % 2 ^ 64)).toNat ≠ 0 :=
                          fun hz => h1 (BitVec.eq_of_toNat_eq hz)
                        rw [hm8, rd32Bv64_toNat] at h2; omega
                    · tactic =>
                        refine ⟨rfl, fun hk3 => ?_⟩
                        have h1 : ¬ rd32Bv64 bs ((sortOff.toNat +
                            i.toNat * (16 : BitVec 64).toNat +
                            (4 : BitVec 64).toNat) % 2 ^ 64) = 3#64 := by assumption
                        exfalso; apply h1; apply BitVec.eq_of_toNat_eq
                        rw [hm4, rd32Bv64_toNat]; exact hk3
          · tactic => exact Or.inr rfl
          · tactic =>
              have hieq : i.toNat = nSorts.toNat := by bv_omega
              rw [hieq] at hprev; exact fun _ => hprev

/-- `sc_validate_syms` satisfies `scValidateSymsSpec`. -/
theorem sc_validate_syms_wp (Γ : Env) (hRd32 : Γ.Has "sc_rd32" scRd32Spec) :
    ∀ xs m Q X, scValidateSymsSpec xs m Q X → Func.wp Γ sc_validate_syms_body xs m Q X := by
  rintro ⟨bufPtr, symOff, nSyms, ⟨⟩⟩ mem Q X ⟨bs, R, hm, hfit, hlen60, hQ⟩
  unfold Func.wp sc_validate_syms_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv (ts := [i64])
        (fun (i, ()) ml =>
          ml = mem ∧ i.toNat ≤ nSyms.toNat ∧
          ∀ k < i.toNat, (rd32Bs bs (symOff.toNat + 16 * k + 4)).toNat % 256 ≤ 3)
        (fun (i, ()) _ => nSyms.toNat - i.toNat)
        (fun J hJ => ?_) (fun J (i, ()) ml hi ih => ?_)
      · sym =>
          fsteps
          tactic => exact ⟨rfl, Nat.zero_le _, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩
      · rcases hi with ⟨rfl, hile, hprev⟩
        sym =>
          fsteps
          · fcall hRd32
            fsteps
            · tactic => exact Or.inl rfl
            · tactic => exact fun h => absurd h (by decide)
            · tactic => bv_omega
            · tactic =>
                have hiLt : i.toNat < nSyms.toNat := by bv_omega
                have hi1 : (i + 1).toNat = i.toNat + 1 := by bv_omega
                have hm4 : (symOff.toNat + i.toNat * (16 : BitVec 64).toNat +
                    (4 : BitVec 64).toNat) % 2 ^ 64 =
                    symOff.toNat + 16 * i.toNat + 4 := by bv_omega
                have hk3 : (rd32Bs bs (symOff.toNat + 16 * i.toNat + 4)).toNat % 256 ≤ 3 := by
                  have h1 : ¬ (3 : BitVec 64).toNat <
                      (rd32Bv64 bs ((symOff.toNat + i.toNat * (16 : BitVec 64).toNat +
                        (4 : BitVec 64).toNat) % 2 ^ 64) &&& 255#64).toNat := by assumption
                  rw [rd32Bv64_and_255_toNat, hm4] at h1
                  have : (3 : BitVec 64).toNat = 3 := rfl; omega
                refine ⟨rfl, by omega, fun k hk => ?_⟩
                rw [hi1] at hk
                by_cases hki : k < i.toNat
                · exact hprev k hki
                · have hkeq : k = i.toNat := by omega
                  subst hkeq; exact hk3
          · tactic => exact Or.inr rfl
          · tactic =>
              have hieq : i.toNat = nSyms.toNat := by bv_omega
              rw [hieq] at hprev; exact fun _ => hprev

/-- `sc_validate_ids_lt` satisfies `scValidateIdsLtSpec`. -/
theorem sc_validate_ids_lt_wp (Γ : Env) (hRd32 : Γ.Has "sc_rd32" scRd32Spec) :
    ∀ xs m Q X, scValidateIdsLtSpec xs m Q X → Func.wp Γ sc_validate_ids_lt_body xs m Q X := by
  rintro ⟨bufPtr, off, count, bound, ⟨⟩⟩ mem Q X ⟨bs, R, hm, hfit, hlen60, hQ⟩
  unfold Func.wp sc_validate_ids_lt_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv (ts := [i64])
        (fun (i, ()) ml =>
          ml = mem ∧ i.toNat ≤ count.toNat ∧
          ∀ k < i.toNat, (rd32Bs bs (off.toNat + 4 * k)).toNat < bound.toNat)
        (fun (i, ()) _ => count.toNat - i.toNat)
        (fun J hJ => ?_) (fun J (i, ()) ml hi ih => ?_)
      · sym =>
          fsteps
          tactic => exact ⟨rfl, Nat.zero_le _, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩
      · rcases hi with ⟨rfl, hile, hprev⟩
        sym =>
          fsteps
          · fcall hRd32
            fsteps
            · tactic => exact Or.inl rfl
            · tactic => exact fun h => absurd h (by decide)
            · tactic => bv_omega
            · tactic =>
                have hiLt : i.toNat < count.toNat := by bv_omega
                have hi1 : (i + 1).toNat = i.toNat + 1 := by bv_omega
                have hm0 : (off.toNat + i.toNat * (4 : BitVec 64).toNat) % 2 ^ 64 =
                    off.toNat + 4 * i.toNat := by bv_omega
                have hlt : (rd32Bs bs (off.toNat + 4 * i.toNat)).toNat < bound.toNat := by
                  have h1 : (rd32Bv64 bs ((off.toNat + i.toNat * (4 : BitVec 64).toNat) %
                      2 ^ 64)).toNat < bound.toNat := by bv_omega
                  rw [hm0, rd32Bv64_toNat] at h1; exact h1
                refine ⟨rfl, by omega, fun k hk => ?_⟩
                rw [hi1] at hk
                by_cases hki : k < i.toNat
                · exact hprev k hki
                · have hkeq : k = i.toNat := by omega
                  subst hkeq; exact hlt
          · tactic => exact Or.inr rfl
          · tactic =>
              have hieq : i.toNat = count.toNat := by bv_omega
              rw [hieq] at hprev; exact fun _ => hprev

private theorem prob_nodes_ar_eq {bs : List UInt8} {m roff v : Nat} (hm : m = roff + 8)
    (hv : v < 2 ^ 64)
    (h1 : rd32Bv64 bs m >>> (16 : BitVec 64) = BitVec.ofNat 64 v) :
    ((rd32Bs bs (roff + 8)) >>> 16).toUInt16.toNat = v := by
  have h := congrArg BitVec.toNat h1
  rw [rd32Bv64_shr16_toNat, hm, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv] at h
  exact h

private theorem prob_nodes_op_eq {bs : List UInt8} {m roff v : Nat} (hm : m = roff + 8)
    (hv : v < 2 ^ 64)
    (h1 : rd32Bv64 bs m &&& 65535#64 = BitVec.ofNat 64 v) :
    (rd32Bs bs (roff + 8)).toUInt16.toNat = v := by
  have h := congrArg BitVec.toNat h1
  rw [rd32Bv64_and_65535_toNat, hm, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv] at h
  exact h

private theorem prob_nodes_sum_le {bs : List UInt8} {m0 m4 roff nP : Nat}
    (hm0 : m0 = roff) (hm4 : m4 = roff + 4) (hnP : nP < 2 ^ 60)
    (h0 : ¬ nP < (rd32Bv64 bs m0).toNat)
    (h1 : ¬ (2 ^ 64 - (rd32Bv64 bs m0).toNat + nP) % 2 ^ 64 < (rd32Bv64 bs m4).toNat) :
    (rd32Bs bs roff).toNat + (rd32Bs bs (roff + 4)).toNat ≤ nP := by
  rw [hm0, rd32Bv64_toNat] at h0 h1
  rw [hm4, rd32Bv64_toNat] at h1
  have hsub : (2 ^ 64 - (rd32Bs bs roff).toNat + nP) % 2 ^ 64 =
      nP - (rd32Bs bs roff).toNat := by omega
  rw [hsub] at h1; omega

private theorem prob_nodes_quant_lt {bs : List UInt8} {m0 m4 roff pOff nP lim : Nat}
    (hm0 : m0 = roff) (hm4 : m4 = roff + 4) (hpFit : pOff + 4 * nP < 2 ^ 60)
    (hsum : (rd32Bs bs roff).toNat + (rd32Bs bs (roff + 4)).toNat ≤ nP)
    (hpos : (0 : BitVec 64).toNat < (rd32Bv64 bs m4).toNat)
    (hlt : ¬ lim ≤ (rd32Bv64 bs ((pOff +
      (2 ^ 64 - (1 : BitVec 64).toNat +
        ((rd32Bv64 bs m0).toNat + (rd32Bv64 bs m4).toNat)) %
        2 ^ 64 * (4 : BitVec 64).toNat) % 2 ^ 64)).toNat) :
    (rd32Bs bs (pOff + 4 * ((rd32Bs bs roff).toNat + (rd32Bs bs (roff + 4)).toNat - 1))).toNat <
      lim := by
  rw [hm4, rd32Bv64_toNat] at hpos
  have ha1 : 0 < (rd32Bs bs (roff + 4)).toNat := by
    have : (0 : BitVec 64).toNat = 0 := rfl; omega
  rw [hm0, hm4] at hlt
  simp only [rd32Bv64_toNat] at hlt
  have hoff : (pOff + (2 ^ 64 - (1 : BitVec 64).toNat +
      ((rd32Bs bs roff).toNat + (rd32Bs bs (roff + 4)).toNat)) % 2 ^ 64 *
      (4 : BitVec 64).toNat) % 2 ^ 64 =
      pOff + 4 * ((rd32Bs bs roff).toNat + (rd32Bs bs (roff + 4)).toNat - 1) := by bv_omega
  rw [hoff] at hlt; omega

/-- `sc_validate_prob_nodes` satisfies `scValidateProbNodesSpec`. -/
theorem sc_validate_prob_nodes_wp (Γ : Env)
    (hRd32 : Γ.Has "sc_rd32" scRd32Spec)
    (hOp : Γ.Has "sc_is_valid_node_op" scIsValidNodeOpSpec)
    (hIds : Γ.Has "sc_validate_ids_lt" scValidateIdsLtSpec) :
    ∀ xs m Q X, scValidateProbNodesSpec xs m Q X →
      Func.wp Γ sc_validate_prob_nodes_body xs m Q X := by
  rintro ⟨probPtr, nodeOff, poolOff, nSorts, nNodes, nPool, ⟨⟩⟩ mem Q X
    ⟨bs, R, hm, hnfit, hpfit, hsMax, hnMax, hpMax, hlen60, hQ⟩
  unfold Func.wp sc_validate_prob_nodes_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv (ts := [i64])
        (fun (i, ()) ml =>
          ml = mem ∧ i.toNat ≤ nNodes.toNat ∧
          ProbNodesWireValid bs nodeOff.toNat poolOff.toNat nSorts.toNat i.toNat nPool.toNat)
        (fun (i, ()) _ => nNodes.toNat - i.toNat)
        (fun J hJ => ?_) (fun J (i, ()) ml hi ih => ?_)
      · sym =>
          fsteps
          tactic => exact ⟨rfl, Nat.zero_le _, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩
      · rcases hi with ⟨rfl, hile, hprev⟩
        sym =>
          fsteps_nogrp
          · fcall hRd32
            fsteps_nogrp
            fcall hRd32
            fsteps_nogrp
            fcall hRd32
            fsteps_nogrp
            fcall hRd32
            fsteps_nogrp
            · tactic => exact Or.inl rfl
            · tactic => exact fun h => absurd h (by decide)
            · fcall hOp
              fsteps_nogrp
              · tactic => exact Or.inl rfl
              · tactic => exact fun h => absurd h (by decide)
              · tactic => exact Or.inl rfl
              · tactic => exact fun h => absurd h (by decide)
              · ftactic =>
                  have hiLt : i.toNat < nNodes.toNat := by bv_omega
                  have hr0 : (nodeOff + i * 16).toNat = nodeOff.toNat + 16 * i.toNat := by bv_omega
                  have hr4 : (nodeOff + i * 16 + 4).toNat =
                      nodeOff.toNat + 16 * i.toNat + 4 := by bv_omega
                  have hm0 : (nodeOff.toNat + i.toNat * (16 : BitVec 64).toNat) % 2 ^ 64 =
                      nodeOff.toNat + 16 * i.toNat := by bv_omega
                  have hm4 : (nodeOff.toNat + i.toNat * (16 : BitVec 64).toNat +
                      (4 : BitVec 64).toNat) % 2 ^ 64 =
                      nodeOff.toNat + 16 * i.toNat + 4 := by bv_omega
                  have hm8 : (nodeOff.toNat + i.toNat * (16 : BitVec 64).toNat +
                      (8 : BitVec 64).toNat) % 2 ^ 64 =
                      nodeOff.toNat + 16 * i.toNat + 8 := by bv_omega
                  have hm12 : (nodeOff.toNat + i.toNat * (16 : BitVec 64).toNat +
                      (12 : BitVec 64).toNat) % 2 ^ 64 =
                      nodeOff.toNat + 16 * i.toNat + 12 := by bv_omega
                  let roff := nodeOff.toNat + 16 * i.toNat
                  let a0 := (rd32Bs bs roff).toNat
                  let a1 := (rd32Bs bs (roff + 4)).toNat
                  let w2 := rd32Bs bs (roff + 8)
                  let op := w2.toUInt16.toNat
                  let ar := (w2 >>> 16).toUInt16.toNat
                  let sid := (rd32Bs bs (roff + 12)).toNat
                  have ha0Def : (rd32Bs bs (nodeOff.toNat + 16 * i.toNat)).toNat = a0 := rfl
                  have ha1Def : (rd32Bs bs (nodeOff.toNat + 16 * i.toNat + 4)).toNat = a1 := rfl
                  have ha0Lt32 : a0 < 2 ^ 32 := rd32Bs_toNat_lt bs roff
                  have ha1Lt32 : a1 < 2 ^ 32 := rd32Bs_toNat_lt bs (roff + 4)
                  have harLe : ar ≤ 6 := by
                    have h1 : ¬ (6 : BitVec 64).toNat <
                        (rd32Bv64 bs ((nodeOff.toNat + i.toNat * (16 : BitVec 64).toNat +
                          (8 : BitVec 64).toNat) % 2 ^ 64) >>> (16 : BitVec 64)).toNat :=
                      by assumption
                    rw [rd32Bv64_shr16_toNat, hm8] at h1
                    have h6 : (6 : BitVec 64).toNat = 6 := rfl
                    rw [h6] at h1
                    change (rd32Bs bs (nodeOff.toNat + 16 * i.toNat + 8) >>> 16).toUInt16.toNat ≤ 6
                    omega
                  have hopOk : scValidNodeOp op = true := by
                    have h1 : ¬ (if scValidNodeOp (rd32Bv64 bs ((nodeOff.toNat +
                        i.toNat * (16 : BitVec 64).toNat + (8 : BitVec 64).toNat) % 2 ^ 64) &&&
                        65535#64).toNat then 1#64 else 0#64) = 0#64 := by assumption
                    rw [rd32Bv64_and_65535_toNat, hm8] at h1
                    cases hc : scValidNodeOp op
                    · rw [hc] at h1; exact absurd rfl h1
                    · rfl
                  have hsidLt : sid < nSorts.toNat := by
                    have h1 : (rd32Bv64 bs ((nodeOff.toNat + i.toNat * (16 : BitVec 64).toNat +
                        (12 : BitVec 64).toNat) % 2 ^ 64)).toNat < nSorts.toNat := by bv_omega
                    rw [hm12, rd32Bv64_toNat] at h1; exact h1
                  refine wp_join_group
                    (fun _ m1 => m1 = ml ∧
                      (ar = 1 → a0 < i.toNat) ∧
                      (ar = 2 → a0 < i.toNat ∧ a1 < i.toNat) ∧
                      (ar = 3 → a0 + a1 ≤ nPool.toNat ∧
                        ((op = 0x00A0 ∨ op = 0x00A1) →
                          0 < a1 →
                          (rd32Bs bs (poolOff.toNat + 4 * (a0 + a1 - 1))).toNat < i.toNat) ∧
                        ((op ≠ 0x00A0 ∧ op ≠ 0x00A1) →
                          ∀ k < a1, (rd32Bs bs (poolOff.toNat + 4 * (a0 + k))).toNat < i.toNat)) ∧
                      (ar = 6 → a0 + a1 ≤ nPool.toNat ∧
                        ∀ k, 1 ≤ k → k < a1 →
                          (rd32Bs bs (poolOff.toNat + 4 * (a0 + k))).toNat < i.toNat))
                    (fun _ _ m1 ⟨hm1, h1, h2, h3, h6⟩ => ?_) (fun J1 hJ1 => ?_)
                  · subst m1
                    sym =>
                      fsteps
                      · tactic => bv_omega
                      · tactic =>
                          have hi1 : (i + 1).toNat = i.toNat + 1 := by bv_omega
                          refine ⟨rfl, by omega, fun k hk => ?_⟩
                          rw [hi1] at hk
                          by_cases hki : k < i.toNat
                          · exact hprev k hki
                          · have hkeq : k = i.toNat := by omega
                            subst hkeq
                            exact ⟨harLe, hopOk, hsidLt, h1, h2, h3, h6⟩
                  · sym =>
                      fsteps
                      · tactic => exact Or.inl rfl
                      · tactic => exact fun h => absurd h (by decide)
                      · tactic =>
                          have har1 : ar = 1 := by
                            have h1 : rd32Bv64 bs ((nodeOff.toNat +
                                i.toNat * (16 : BitVec 64).toNat +
                                (8 : BitVec 64).toNat) % 2 ^ 64) >>> (16 : BitVec 64) = 1#64 :=
                              by assumption
                            have := congrArg BitVec.toNat h1
                            rw [rd32Bv64_shr16_toNat, hm8] at this; exact this
                          have ha0Lt : a0 < i.toNat := by
                            have h1 : (rd32Bv64 bs ((nodeOff.toNat +
                                i.toNat * (16 : BitVec 64).toNat) % 2 ^ 64)).toNat < i.toNat :=
                              by bv_omega
                            rw [hm0, rd32Bv64_toNat] at h1; exact h1
                          exact ⟨rfl, fun _ => ha0Lt, fun h => by omega,
                            fun h => by omega, fun h => by omega⟩
                      · tactic => exact Or.inl rfl
                      · tactic => exact fun h => absurd h (by decide)
                      · tactic => exact Or.inl rfl
                      · tactic => exact fun h => absurd h (by decide)
                      · tactic =>
                          have har2 : ar = 2 := by
                            have h1 : rd32Bv64 bs ((nodeOff.toNat +
                                i.toNat * (16 : BitVec 64).toNat +
                                (8 : BitVec 64).toNat) % 2 ^ 64) >>> (16 : BitVec 64) = 2#64 :=
                              by assumption
                            have := congrArg BitVec.toNat h1
                            rw [rd32Bv64_shr16_toNat, hm8] at this; exact this
                          have ha0Lt : a0 < i.toNat := by
                            have h1 : (rd32Bv64 bs ((nodeOff.toNat +
                                i.toNat * (16 : BitVec 64).toNat) % 2 ^ 64)).toNat < i.toNat :=
                              by bv_omega
                            rw [hm0, rd32Bv64_toNat] at h1; exact h1
                          have ha1Lt : a1 < i.toNat := by
                            have h1 : (rd32Bv64 bs ((nodeOff.toNat +
                                i.toNat * (16 : BitVec 64).toNat +
                                (4 : BitVec 64).toNat) % 2 ^ 64)).toNat < i.toNat := by bv_omega
                            rw [hm4, rd32Bv64_toNat] at h1; exact h1
                          exact ⟨rfl, fun h => by omega, fun _ => ⟨ha0Lt, ha1Lt⟩,
                            fun h => by omega, fun h => by omega⟩
                      · tactic => exact Or.inl rfl
                      · tactic => exact fun h => absurd h (by decide)
                      · tactic => exact Or.inl rfl
                      · tactic => exact fun h => absurd h (by decide)
                      · fcall hRd32
                        fsteps
                        · tactic => exact Or.inl rfl
                        · tactic => exact fun h => absurd h (by decide)
                        · tactic =>
                            have har3 : ar = 3 := prob_nodes_ar_eq hm8 (by decide) (by assumption)
                            have hq : op = 0x00A0 :=
                              prob_nodes_op_eq hm8 (by decide) (by assumption)
                            have hsumLe : a0 + a1 ≤ nPool.toNat :=
                              prob_nodes_sum_le hm0 hm4 (by omega) (by assumption) (by assumption)
                            have hbLt : (rd32Bs bs (poolOff.toNat + 4 * (a0 + a1 - 1))).toNat <
                                i.toNat :=
                              prob_nodes_quant_lt hm0 hm4 (by omega) hsumLe (by assumption)
                                (by assumption)
                            exact ⟨rfl, fun h => by omega, fun h => by omega,
                              fun _ => ⟨hsumLe, fun _ _ => hbLt, fun hno => by omega⟩,
                              fun h => by omega⟩
                      · tactic =>
                          have har3 : ar = 3 := prob_nodes_ar_eq hm8 (by decide) (by assumption)
                          have hq : op = 0x00A0 := prob_nodes_op_eq hm8 (by decide) (by assumption)
                          have hsumLe : a0 + a1 ≤ nPool.toNat :=
                            prob_nodes_sum_le hm0 hm4 (by omega) (by assumption) (by assumption)
                          have ha10 : a1 = 0 := by
                            have h1 : ¬ (0 : BitVec 64).toNat < (rd32Bv64 bs ((nodeOff.toNat +
                                i.toNat * (16 : BitVec 64).toNat +
                                (4 : BitVec 64).toNat) % 2 ^ 64)).toNat := by assumption
                            rw [hm4, rd32Bv64_toNat, ha1Def] at h1
                            have : (0 : BitVec 64).toNat = 0 := rfl; omega
                          exact ⟨rfl, fun h => by omega, fun h => by omega,
                            fun _ => ⟨hsumLe, fun _ hp => by omega, fun hno => by omega⟩,
                            fun h => by omega⟩
                      · fcall hRd32
                        fsteps
                        · tactic => exact Or.inl rfl
                        · tactic => exact fun h => absurd h (by decide)
                        · tactic =>
                            have har3 : ar = 3 := prob_nodes_ar_eq hm8 (by decide) (by assumption)
                            have hq : op = 0x00A1 :=
                              prob_nodes_op_eq hm8 (by decide) (by assumption)
                            have hsumLe : a0 + a1 ≤ nPool.toNat :=
                              prob_nodes_sum_le hm0 hm4 (by omega) (by assumption) (by assumption)
                            have hbLt : (rd32Bs bs (poolOff.toNat + 4 * (a0 + a1 - 1))).toNat <
                                i.toNat :=
                              prob_nodes_quant_lt hm0 hm4 (by omega) hsumLe (by assumption)
                                (by assumption)
                            exact ⟨rfl, fun h => by omega, fun h => by omega,
                              fun _ => ⟨hsumLe, fun _ _ => hbLt, fun hno => by omega⟩,
                              fun h => by omega⟩
                      · tactic =>
                          have har3 : ar = 3 := prob_nodes_ar_eq hm8 (by decide) (by assumption)
                          have hq : op = 0x00A1 := prob_nodes_op_eq hm8 (by decide) (by assumption)
                          have hsumLe : a0 + a1 ≤ nPool.toNat :=
                            prob_nodes_sum_le hm0 hm4 (by omega) (by assumption) (by assumption)
                          have ha10 : a1 = 0 := by
                            have h1 : ¬ (0 : BitVec 64).toNat < (rd32Bv64 bs ((nodeOff.toNat +
                                i.toNat * (16 : BitVec 64).toNat +
                                (4 : BitVec 64).toNat) % 2 ^ 64)).toNat := by assumption
                            rw [hm4, rd32Bv64_toNat, ha1Def] at h1
                            have : (0 : BitVec 64).toNat = 0 := rfl; omega
                          exact ⟨rfl, fun h => by omega, fun h => by omega,
                            fun _ => ⟨hsumLe, fun _ hp => by omega, fun hno => by omega⟩,
                            fun h => by omega⟩
                      · fcall hIds
                        rename_i rcIds hrc01 hrcOk
                        fsteps
                        · tactic => exact Or.inl rfl
                        · tactic => exact fun h => absurd h (by decide)
                        · tactic =>
                            have har3 : ar = 3 := prob_nodes_ar_eq hm8 (by decide) (by assumption)
                            have hsumLe : a0 + a1 ≤ nPool.toNat :=
                              prob_nodes_sum_le hm0 hm4 (by omega) (by assumption) (by assumption)
                            have hrc1 : rcIds = 1#64 := by
                              rcases hrc01 with rfl | rfl
                              · exfalso; exact absurd rfl (by assumption)
                              · rfl
                            have hall := hrcOk hrc1
                            have hpoff :
                                (poolOff + rd32Bv64 bs (nodeOff + i * 16).toNat * 4).toNat =
                                poolOff.toNat + 4 * a0 := by
                              have e0 : (rd32Bv64 bs (nodeOff + i * 16).toNat).toNat = a0 := by
                                rw [hr0, rd32Bv64_toNat, ha0Def]
                              bv_omega
                            have hnoq : op ≠ 0x00A0 ∧ op ≠ 0x00A1 := by
                              have h1 : ¬ rd32Bv64 bs ((nodeOff.toNat +
                                  i.toNat * (16 : BitVec 64).toNat +
                                  (8 : BitVec 64).toNat) % 2 ^ 64) &&& 65535#64 = 160#64 :=
                                by assumption
                              have h2 : ¬ rd32Bv64 bs ((nodeOff.toNat +
                                  i.toNat * (16 : BitVec 64).toNat +
                                  (8 : BitVec 64).toNat) % 2 ^ 64) &&& 65535#64 = 161#64 :=
                                by assumption
                              constructor
                              · intro heq; apply h1; apply BitVec.eq_of_toNat_eq
                                rw [rd32Bv64_and_65535_toNat, hm8]; exact heq
                              · intro heq; apply h2; apply BitVec.eq_of_toNat_eq
                                rw [rd32Bv64_and_65535_toNat, hm8]; exact heq
                            refine ⟨rfl, fun h => by omega, fun h => by omega,
                              fun _ => ⟨hsumLe, fun hq => by omega, fun _ k hk => ?_⟩,
                              fun h => by omega⟩
                            have hk' : k < (rd32Bv64 bs (nodeOff + i * 16 + 4).toNat).toNat := by
                              rw [hr4, rd32Bv64_toNat, ha1Def]; exact hk
                            have hlt := hall k hk'
                            rw [hpoff] at hlt
                            rwa [show poolOff.toNat + 4 * a0 + 4 * k =
                              poolOff.toNat + 4 * (a0 + k) by omega] at hlt
                      · tactic => exact Or.inl rfl
                      · tactic => exact fun h => absurd h (by decide)
                      · tactic => exact Or.inl rfl
                      · tactic => exact fun h => absurd h (by decide)
                      · fcall hIds
                        rename_i rcIds hrc01 hrcOk
                        fsteps
                        · tactic => exact Or.inl rfl
                        · tactic => exact fun h => absurd h (by decide)
                        · tactic =>
                            have har6 : ar = 6 := prob_nodes_ar_eq hm8 (by decide) (by assumption)
                            have hsumLe : a0 + a1 ≤ nPool.toNat :=
                              prob_nodes_sum_le hm0 hm4 (by omega) (by assumption) (by assumption)
                            have hrc1 : rcIds = 1#64 := by
                              rcases hrc01 with rfl | rfl
                              · exfalso; exact absurd rfl (by assumption)
                              · rfl
                            have hall := hrcOk hrc1
                            have ha1Ge : 1 ≤ a1 := by
                              have h1 : (1 : BitVec 64).toNat ≤ (rd32Bv64 bs ((nodeOff.toNat +
                                  i.toNat * (16 : BitVec 64).toNat +
                                  (4 : BitVec 64).toNat) % 2 ^ 64)).toNat := by bv_omega
                              rw [hm4, rd32Bv64_toNat, ha1Def] at h1
                              have : (1 : BitVec 64).toNat = 1 := rfl; omega
                            have hpoff : (poolOff + (rd32Bv64 bs (nodeOff + i * 16).toNat + 1) *
                                4).toNat = poolOff.toNat + 4 * (a0 + 1) := by
                              have e0 : (rd32Bv64 bs (nodeOff + i * 16).toNat).toNat = a0 := by
                                rw [hr0, rd32Bv64_toNat, ha0Def]
                              bv_omega
                            refine ⟨rfl, fun h => by omega, fun h => by omega,
                              fun h => by omega, fun _ => ⟨hsumLe, fun k hk1 hk => ?_⟩⟩
                            have hk' : k - 1 <
                                (rd32Bv64 bs (nodeOff + i * 16 + 4).toNat - 1).toNat := by
                              have e1 : (rd32Bv64 bs (nodeOff + i * 16 + 4).toNat).toNat = a1 := by
                                rw [hr4, rd32Bv64_toNat, ha1Def]
                              bv_omega
                            have hlt := hall (k - 1) hk'
                            rw [hpoff] at hlt
                            rwa [show poolOff.toNat + 4 * (a0 + 1) + 4 * (k - 1) =
                              poolOff.toNat + 4 * (a0 + k) by omega] at hlt
                      · tactic =>
                          have har6 : ar = 6 := prob_nodes_ar_eq hm8 (by decide) (by assumption)
                          have hsumLe : a0 + a1 ≤ nPool.toNat :=
                            prob_nodes_sum_le hm0 hm4 (by omega) (by assumption) (by assumption)
                          have ha10 : a1 = 0 := by
                            have h1 : (rd32Bv64 bs ((nodeOff.toNat +
                                i.toNat * (16 : BitVec 64).toNat +
                                (4 : BitVec 64).toNat) % 2 ^ 64)).toNat < 1 := by bv_omega
                            rw [hm4, rd32Bv64_toNat, ha1Def] at h1; omega
                          exact ⟨rfl, fun h => by omega, fun h => by omega,
                            fun h => by omega, fun _ => ⟨hsumLe, fun k hk1 hk => by omega⟩⟩
                      · tactic =>
                          have hne1 : ar ≠ 1 := by
                            have h1 : ¬ rd32Bv64 bs ((nodeOff.toNat +
                                i.toNat * (16 : BitVec 64).toNat +
                                (8 : BitVec 64).toNat) % 2 ^ 64) >>> (16 : BitVec 64) = 1#64 :=
                              by assumption
                            intro heq; apply h1; apply BitVec.eq_of_toNat_eq
                            rw [rd32Bv64_shr16_toNat, hm8]; exact heq
                          have hne2 : ar ≠ 2 := by
                            have h1 : ¬ rd32Bv64 bs ((nodeOff.toNat +
                                i.toNat * (16 : BitVec 64).toNat +
                                (8 : BitVec 64).toNat) % 2 ^ 64) >>> (16 : BitVec 64) = 2#64 :=
                              by assumption
                            intro heq; apply h1; apply BitVec.eq_of_toNat_eq
                            rw [rd32Bv64_shr16_toNat, hm8]; exact heq
                          have hne3 : ar ≠ 3 := by
                            have h1 : ¬ rd32Bv64 bs ((nodeOff.toNat +
                                i.toNat * (16 : BitVec 64).toNat +
                                (8 : BitVec 64).toNat) % 2 ^ 64) >>> (16 : BitVec 64) = 3#64 :=
                              by assumption
                            intro heq; apply h1; apply BitVec.eq_of_toNat_eq
                            rw [rd32Bv64_shr16_toNat, hm8]; exact heq
                          have hne6 : ar ≠ 6 := by
                            have h1 : ¬ rd32Bv64 bs ((nodeOff.toNat +
                                i.toNat * (16 : BitVec 64).toNat +
                                (8 : BitVec 64).toNat) % 2 ^ 64) >>> (16 : BitVec 64) = 6#64 :=
                              by assumption
                            intro heq; apply h1; apply BitVec.eq_of_toNat_eq
                            rw [rd32Bv64_shr16_toNat, hm8]; exact heq
                          exact ⟨rfl, fun h => absurd h hne1, fun h => absurd h hne2,
                            fun h => absurd h hne3, fun h => absurd h hne6⟩
          · tactic => exact Or.inr rfl
          · tactic =>
              have hieq : i.toNat = nNodes.toNat := by bv_omega
              rw [hieq] at hprev; exact fun _ => hprev

/-- `sc_validate_dt` satisfies `scValidateDtSpec`. -/
theorem sc_validate_dt_wp (Γ : Env) (hRd32 : Γ.Has "sc_rd32" scRd32Spec) :
    ∀ xs m Q X, scValidateDtSpec xs m Q X → Func.wp Γ sc_validate_dt_body xs m Q X := by
  rintro ⟨probPtr, dtOff, nDt, ⟨⟩⟩ mem Q X ⟨bs, dtWs, R, hm, hfit, hmax, hlen60, hdec, hQ⟩
  obtain ⟨_, hsz, hget⟩ := decodeU32Array?_elim hdec
  have hgetD : ∀ k < nDt.toNat, dtWs.getD k 0 = rd32Bs bs (dtOff.toNat + 4 * k) := by
    intro k hk
    have h1 := hget k hk
    have hk' : k < dtWs.size := by omega
    rw [Array.getElem?_eq_getElem hk', Option.some.injEq] at h1
    simpa [Array.getD, hk'] using h1
  unfold Func.wp sc_validate_dt_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv (ts := [i64])
        (fun (pos, ()) ml =>
          ml = mem ∧ pos.toNat ≤ nDt.toNat ∧
          (DtValidFrom dtWs (nDt.toNat - pos.toNat) pos.toNat →
            DtValidFrom dtWs nDt.toNat 0))
        (fun (pos, ()) _ => nDt.toNat - pos.toNat)
        (fun J hJ => ?_) (fun J (pos, ()) ml hi ih => ?_)
      · sym =>
          fsteps
          tactic => exact ⟨rfl, Nat.zero_le _, fun h => by simpa using h⟩
      · rcases hi with ⟨rfl, hple, hcont⟩
        sym =>
          fsteps_nogrp
          · tactic => exact Or.inl rfl
          · tactic => exact fun h => absurd h (by decide)
          · fcall hRd32
            fsteps_nogrp
            ftactic =>
              have hp2 : pos.toNat + 2 ≤ nDt.toNat := by bv_omega
              have hncM : (dtOff.toNat + (pos.toNat + (1 : BitVec 64).toNat) % 2 ^ 64 *
                  (4 : BitVec 64).toNat) % 2 ^ 64 = dtOff.toNat + 4 * (pos.toNat + 1) :=
                by bv_omega
              let nCtorsBv := rd32Bv64 bs ((dtOff.toNat + (pos.toNat + (1 : BitVec 64).toNat) %
                  2 ^ 64 * (4 : BitVec 64).toNat) % 2 ^ 64)
              have hncVal : nCtorsBv.toNat = (dtWs.getD (pos.toNat + 1) 0).toNat := by
                show (rd32Bv64 bs _).toNat = _
                rw [hncM, rd32Bv64_toNat]; unfold Array.getD
                rw [hgetD (pos.toNat + 1) (by omega)]
              refine wp_loop_inv (ts := [i64, i64])
                (fun (pos', c, ()) ml2 =>
                  ml2 = ml ∧ c.toNat ≤ nCtorsBv.toNat ∧ pos.toNat + 2 ≤ pos'.toNat ∧
                  pos'.toNat ≤ nDt.toNat ∧
                  ∀ posEnd,
                    DtCtorsWireOk dtWs (nCtorsBv.toNat - c.toNat) pos'.toNat posEnd →
                    DtCtorsWireOk dtWs nCtorsBv.toNat (pos.toNat + 2) posEnd)
                (fun (_, c, ()) _ => nCtorsBv.toNat - c.toNat)
                (fun J2 hJ2 => ?_) (fun J2 (pos', c, ()) ml2 hi2 ih2 => ?_)
              · sym =>
                  fsteps
                  tactic =>
                    refine ⟨rfl, Nat.zero_le _, by bv_omega, by bv_omega, fun posEnd h => ?_⟩
                    have hp2b : (pos + 2).toNat = pos.toNat + 2 := by bv_omega
                    rw [hp2b, show (0 : BitVec 64).toNat = 0 from rfl, Nat.sub_zero] at h
                    exact h
              · rcases hi2 with ⟨rfl, hcle, hge2, hp'le, hccont⟩
                sym =>
                  fsteps_nogrp
                  · tactic => exact Or.inl rfl
                  · tactic => exact fun h => absurd h (by decide)
                  · fcall hRd32
                    fsteps
                    · tactic => exact Or.inl rfl
                    · tactic => exact fun h => absurd h (by decide)
                    · tactic => dsimp only [nCtorsBv] at *; bv_omega
                    · tactic =>
                        have hcLt : c.toNat < nCtorsBv.toNat := by
                          dsimp only [nCtorsBv] at *; bv_omega
                        have hp'2 : pos'.toNat + 2 ≤ nDt.toNat := by bv_omega
                        have hnsM : (dtOff.toNat + (pos'.toNat + (1 : BitVec 64).toNat) % 2 ^ 64 *
                            (4 : BitVec 64).toNat) % 2 ^ 64 =
                            dtOff.toNat + 4 * (pos'.toNat + 1) := by bv_omega
                        have hnsOff : (dtOff + (pos' + 1) * 4).toNat =
                            dtOff.toNat + 4 * (pos'.toNat + 1) := by bv_omega
                        have hnsVal :
                            (rd32Bv64 bs ((dtOff.toNat + (pos'.toNat + (1 : BitVec 64).toNat) %
                              2 ^ 64 * (4 : BitVec 64).toNat) % 2 ^ 64)).toNat =
                            (dtWs.getD (pos'.toNat + 1) 0).toNat := by
                          rw [hnsM, rd32Bv64_toNat]; unfold Array.getD
                          rw [hgetD (pos'.toNat + 1) (by omega)]
                        have hnsLe : (dtWs.getD (pos'.toNat + 1) 0).toNat ≤
                            nDt.toNat - (pos'.toNat + 2) := by
                          have h1 : ¬ (2 ^ 64 - (pos'.toNat + (2 : BitVec 64).toNat) % 2 ^ 64 +
                              nDt.toNat) % 2 ^ 64 <
                              (rd32Bv64 bs ((dtOff.toNat + (pos'.toNat + (1 : BitVec 64).toNat) %
                                2 ^ 64 * (4 : BitVec 64).toNat) % 2 ^ 64)).toNat := by assumption
                          rw [hnsVal] at h1
                          have hsub : (2 ^ 64 - (pos'.toNat + (2 : BitVec 64).toNat) % 2 ^ 64 +
                              nDt.toNat) % 2 ^ 64 = nDt.toNat - (pos'.toNat + 2) := by bv_omega
                          rw [hsub] at h1; omega
                        have hc1 : (c + 1).toNat = c.toNat + 1 := by bv_omega
                        have hpNext : (pos' + 2 +
                            rd32Bv64 bs (dtOff + (pos' + 1) * 4).toNat).toNat =
                            pos'.toNat + 2 + (dtWs.getD (pos'.toNat + 1) 0).toNat := by
                          have heq : (rd32Bv64 bs (dtOff + (pos' + 1) * 4).toNat).toNat =
                              (dtWs.getD (pos'.toNat + 1) 0).toNat := by
                            rw [hnsOff, rd32Bv64_toNat]; unfold Array.getD
                            rw [hgetD (pos'.toNat + 1) (by omega)]
                          bv_omega
                        refine ⟨rfl, by omega, by omega, by omega, fun posEnd hrest => ?_⟩
                        rw [hc1, hpNext] at hrest
                        apply hccont posEnd
                        have hsub : nCtorsBv.toNat - c.toNat =
                            (nCtorsBv.toNat - (c.toNat + 1)) + 1 := by omega
                        rw [hsub]
                        exact ⟨by omega, by omega, hrest⟩
                  · tactic => bv_omega
                  · tactic =>
                      have hceq : c.toNat = nCtorsBv.toNat := by
                        dsimp only [nCtorsBv] at *; bv_omega
                      have hctOk : DtCtorsWireOk dtWs (dtWs.getD (pos.toNat + 1) 0).toNat
                          (pos.toNat + 2) pos'.toNat := by
                        rw [← hncVal]
                        apply hccont pos'.toNat
                        rw [hceq, Nat.sub_self]
                        exact ⟨rfl, by omega⟩
                      obtain ⟨ctors, hct⟩ := decodeDtCtorsAux_of_wireOk dtWs
                        (dtWs.getD (pos.toNat + 1) 0).toNat (pos.toNat + 2) pos'.toNat [] hctOk
                      refine ⟨rfl, hp'le, fun hrest => hcont ?_⟩
                      have hfuel : nDt.toNat - pos.toNat =
                          (nDt.toNat - pos.toNat - 1) + 1 := by omega
                      rw [hfuel]
                      refine Or.inr ⟨by omega, pos'.toNat, by omega, by omega, ⟨ctors, hct⟩, ?_⟩
                      exact dtValidFrom_fuel_mono dtWs (nDt.toNat - pos'.toNat)
                        (nDt.toNat - pos.toNat - 1) pos'.toNat (by omega) hrest
          · tactic => exact Or.inr rfl
          · tactic =>
              intro _
              have hpeq : pos.toNat = nDt.toNat := by bv_omega
              have hv0 : DtValidFrom dtWs nDt.toNat 0 := by
                apply hcont
                rw [hpeq, Nat.sub_self]
                simp [DtValidFrom, hsz]
              have hvSz : DtValidFrom dtWs dtWs.size 0 := by rwa [hsz]
              exact decodeDtTableAux_of_dtValidFrom dtWs dtWs.size 0 [] hvSz

end

end LeanQbe.T.Examples.Sundance.Proofs.Check
