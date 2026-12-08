/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Sundance.Check.Validate
public import LeanQbe.T.Examples.Sundance.Proofs.Lib.HelperSpecs
public import LeanQbe.T.Examples.Sundance.Proofs.Check.WireView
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
open LeanQbe.T.Examples.Cpc.SmtLib2
open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Sundance.Ref
open LeanQbe.T.Examples.Sundance.Spec
open LeanQbe.T.Examples.Sundance.Check
open LeanQbe.T.Examples.Sundance.Check.Validate
open LeanQbe.T.Examples.Sundance.Proofs.Lib
open scoped LeanQbe.T.FC

public section

private theorem rd32Bv64_and_255_toNat_v2 (bs : List UInt8) (off : Nat) :
    (rd32Bv64 bs off &&& 255#64).toNat = (rd32Bs bs off).toNat % 256 := by
  rw [BitVec.toNat_and, rd32Bv64_toNat, show (255#64 : BitVec 64).toNat = 2 ^ 8 - 1 by decide]
  exact Nat.and_two_pow_sub_one_eq_mod _ 8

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

private theorem rd32Bv64_shr8_toNat_v2 (bs : List UInt8) (off : Nat) :
    (rd32Bv64 bs off >>> (8 : BitVec 64)).toNat = (rd32Bs bs off).toNat / 256 := by
  rw [BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight, rd32Bv64_toNat,
      show (8 : BitVec 64).toNat = 8 from rfl, Nat.shiftRight_eq_div_pow]

/-- `sc_validate_syms` satisfies `scValidateSymsSpec`. -/
theorem sc_validate_syms_wp (Γ : Env) (hRd32 : Γ.Has "sc_rd32" scRd32Spec) :
    ∀ xs m Q X, scValidateSymsSpec xs m Q X → Func.wp Γ sc_validate_syms_body xs m Q X := by
  rintro ⟨bufPtr, symOff, nSyms, nPool, ⟨⟩⟩ mem Q X ⟨bs, R, hm, hfit, hnpMax, hlen60, hQ⟩
  unfold Func.wp sc_validate_syms_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv (ts := [i64])
        (fun (i, ()) ml =>
          ml = mem ∧ i.toNat ≤ nSyms.toNat ∧
          ∀ k < i.toNat,
            (rd32Bs bs (symOff.toNat + 16 * k + 4)).toNat % 256 ≤ 3 ∧
            (rd32Bs bs (symOff.toNat + 16 * k + 12)).toNat +
              (rd32Bs bs (symOff.toNat + 16 * k + 4)).toNat / 256 ≤ nPool.toNat)
        (fun (i, ()) _ => nSyms.toNat - i.toNat)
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
            fsteps
            · tactic => exact Or.inl rfl
            · tactic => exact fun h => absurd h (by decide)
            · tactic => exact Or.inl rfl
            · tactic => exact fun h => absurd h (by decide)
            · tactic => exact Or.inl rfl
            · tactic => exact fun h => absurd h (by decide)
            · tactic => bv_omega
            · tactic =>
                have hiLt : i.toNat < nSyms.toNat := by bv_omega
                have hi1 : (i + 1).toNat = i.toNat + 1 := by bv_omega
                have hm4 : (symOff.toNat + i.toNat * (16 : BitVec 64).toNat +
                    (4 : BitVec 64).toNat) % 2 ^ 64 =
                    symOff.toNat + 16 * i.toNat + 4 := by bv_omega
                have hm12 : (symOff.toNat + i.toNat * (16 : BitVec 64).toNat +
                    (12 : BitVec 64).toNat) % 2 ^ 64 =
                    symOff.toNat + 16 * i.toNat + 12 := by bv_omega
                have hk3 : (rd32Bs bs (symOff.toNat + 16 * i.toNat + 4)).toNat % 256 ≤ 3 := by
                  have h1 : ¬ (3 : BitVec 64).toNat <
                      (rd32Bv64 bs ((symOff.toNat + i.toNat * (16 : BitVec 64).toNat +
                        (4 : BitVec 64).toNat) % 2 ^ 64) &&& 255#64).toNat := by assumption
                  rw [rd32Bv64_and_255_toNat_v2, hm4] at h1
                  have : (3 : BitVec 64).toNat = 3 := rfl; omega
                have hpl : (rd32Bs bs (symOff.toNat + 16 * i.toNat + 12)).toNat +
                    (rd32Bs bs (symOff.toNat + 16 * i.toNat + 4)).toNat / 256 ≤ nPool.toNat := by
                  have hp0 : ¬ nPool.toNat <
                      (rd32Bv64 bs ((symOff.toNat + i.toNat * (16 : BitVec 64).toNat +
                        (12 : BitVec 64).toNat) % 2 ^ 64)).toNat := by assumption
                  have hp1 : ¬ (2 ^ 64 - (rd32Bv64 bs ((symOff.toNat +
                      i.toNat * (16 : BitVec 64).toNat + (12 : BitVec 64).toNat) % 2 ^ 64)).toNat +
                      nPool.toNat) % 2 ^ 64 <
                      (rd32Bv64 bs ((symOff.toNat + i.toNat * (16 : BitVec 64).toNat +
                        (4 : BitVec 64).toNat) % 2 ^ 64) >>> (8 : BitVec 64)).toNat := by assumption
                  rw [hm12, rd32Bv64_toNat] at hp0 hp1
                  rw [rd32Bv64_shr8_toNat_v2, hm4] at hp1
                  have hsub : (2 ^ 64 - (rd32Bs bs (symOff.toNat + 16 * i.toNat + 12)).toNat +
                      nPool.toNat) % 2 ^ 64 =
                      nPool.toNat - (rd32Bs bs (symOff.toNat + 16 * i.toNat + 12)).toNat := by omega
                  rw [hsub] at hp1; omega
                refine ⟨rfl, by omega, fun k hk => ?_⟩
                rw [hi1] at hk
                by_cases hki : k < i.toNat
                · exact hprev k hki
                · have hkeq : k = i.toNat := by omega
                  subst hkeq; exact ⟨hk3, hpl⟩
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
                        ∀ k < a1, (rd32Bs bs (poolOff.toNat + 4 * (a0 + k))).toNat < i.toNat) ∧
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
                            refine ⟨rfl, fun h => by omega, fun h => by omega,
                              fun _ => ⟨hsumLe, fun k hk => ?_⟩, fun h => by omega⟩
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

/-! ## S4-04 Datatype Well-Foundedness Validators (`sc_dt_*`, `sc_validate_dt_decls`) -/

private theorem decodeDtCtorsAux_prefix {ws : Array UInt32} :
    ∀ {rem pos : Nat} {acc : List DtCtorWire} {ctors : Array DtCtorWire} {endPos : Nat},
      pos ≤ ws.size →
      decodeDtCtorsAux ws rem pos acc = some (ctors, endPos) →
      ctors.size = acc.length + rem ∧ pos ≤ endPos ∧ endPos ≤ ws.size ∧
      ctors.toList.take acc.length = acc.reverse
  | 0, pos, acc, ctors, endPos, hpos, h => by
    unfold decodeDtCtorsAux at h
    cases h
    exact ⟨by simp, Nat.le_refl _, hpos,
      by rw [← List.length_reverse (as := acc), List.take_length]⟩
  | rem + 1, pos, acc, ctors, endPos, _, h => by
    unfold decodeDtCtorsAux at h
    split at h
    · rename_i h1
      dsimp only at h
      unfold decodeSymSlice? at h
      by_cases hle : pos + 2 + ws[pos + 1].toNat ≤ ws.size
      · simp only [hle, ↓reduceIte] at h
        have ⟨hsz, hle1, hle2, htake⟩ := decodeDtCtorsAux_prefix hle h
        refine ⟨by simp at hsz; omega, by omega, hle2, ?_⟩
        rw [List.length_cons, List.reverse_cons] at htake
        have h1' := congrArg (List.take acc.length) htake
        rw [List.take_take, Nat.min_eq_left (Nat.le_succ _),
          List.take_append_of_le_length (by simp), ← List.length_reverse (as := acc),
          List.take_length] at h1'
        simpa using h1'
      · simp only [hle, ↓reduceIte] at h; cases h
    · cases h

private theorem decodeDtTableAux_prefix {ws : Array UInt32} :
    ∀ {fuel pos : Nat} {acc : List DtDeclWire} {dts : Array DtDeclWire},
      decodeDtTableAux ws fuel pos acc = some dts →
      acc.length ≤ dts.size ∧ pos ≤ ws.size ∧ dts.toList.take acc.length = acc.reverse
  | 0, pos, acc, dts, h => by
    unfold decodeDtTableAux at h
    split at h
    · rename_i heq
      cases h
      have hp : pos = ws.size := beq_iff_eq.mp heq
      exact ⟨by simp, by omega, by rw [← List.length_reverse (as := acc), List.take_length]⟩
    · cases h
  | fuel + 1, pos, acc, dts, h => by
    unfold decodeDtTableAux at h
    split at h
    · rename_i heq
      cases h
      have hp : pos = ws.size := beq_iff_eq.mp heq
      exact ⟨by simp, by omega, by rw [← List.length_reverse (as := acc), List.take_length]⟩
    · split at h
      · rename_i h1
        dsimp only at h
        cases hct : decodeDtCtorsAux ws ws[pos + 1].toNat (pos + 2) [] with
        | none => rw [hct] at h; cases h
        | some p =>
          rcases p with ⟨ctors, pos'⟩
          rw [hct] at h; dsimp only at h
          split at h
          · have ⟨hsz, _, htake⟩ := decodeDtTableAux_prefix h
            refine ⟨by simp at hsz; omega, by omega, ?_⟩
            rw [List.length_cons, List.reverse_cons] at htake
            have h1' := congrArg (List.take acc.length) htake
            rw [List.take_take, Nat.min_eq_left (Nat.le_succ _),
              List.take_append_of_le_length (by simp), ← List.length_reverse (as := acc),
              List.take_length] at h1'
            simpa using h1'
          · cases h
      · cases h

@[expose] def DtTableCursor (dtWs : Array UInt32) (dts : Array DtDeclWire) (pos d : Nat) : Prop :=
  d ≤ dts.size ∧ pos ≤ dtWs.size ∧
  ∃ fuel, decodeDtTableAux dtWs fuel pos (dts.toList.take d).reverse = some dts

@[expose] def DtCtorCursor (dtWs : Array UInt32) (ctors : Array DtCtorWire)
    (endPos pos c : Nat) : Prop :=
  c ≤ ctors.size ∧ pos ≤ endPos ∧ endPos ≤ dtWs.size ∧
  decodeDtCtorsAux dtWs (ctors.size - c) pos (ctors.toList.take c).reverse = some (ctors, endPos)

theorem dtTableCursor_init {probBytes : List UInt8} {prob : SundanceProb}
    (hprob : decodeProbBytes? probBytes = some prob) :
    DtTableCursor prob.dtRaw prob.dts 0 0 := by
  have he := decodeProbBytes?_elim hprob
  have hdt : decodeDtTable? prob.dtRaw = some prob.dts :=
    he.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  unfold decodeDtTable? at hdt
  exact ⟨Nat.zero_le _, Nat.zero_le _, prob.dtRaw.size, hdt⟩

theorem dtTableCursor_done {dtWs : Array UInt32} {dts : Array DtDeclWire} {d : Nat}
    (hc : DtTableCursor dtWs dts dtWs.size d) : d = dts.size := by
  obtain ⟨hd, _, fuel, hdec⟩ := hc
  cases fuel with
  | zero =>
    unfold decodeDtTableAux at hdec
    simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hdec
    have hsz := congrArg Array.size hdec
    simp only [List.size_toArray, List.length_reverse, List.length_take, Array.length_toList] at hsz
    omega
  | succ fuel' =>
    unfold decodeDtTableAux at hdec
    simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hdec
    have hsz := congrArg Array.size hdec
    simp only [List.size_toArray, List.length_reverse, List.length_take, Array.length_toList] at hsz
    omega

theorem dtTableCursor_step {dtWs : Array UInt32} {dts : Array DtDeclWire} {pos d : Nat}
    (hc : DtTableCursor dtWs dts pos d) (hlt : pos < dtWs.size) :
    ∃ (h1 : pos + 1 < dtWs.size) (dw : DtDeclWire) (pos' : Nat),
      d < dts.size ∧ dts[d]? = some dw ∧
      dw.sortId = dtWs[pos] ∧ dw.ctors.size = dtWs[pos + 1].toNat ∧
      pos + 2 ≤ pos' ∧ pos' ≤ dtWs.size ∧
      DtCtorCursor dtWs dw.ctors pos' (pos + 2) 0 ∧
      DtTableCursor dtWs dts pos' (d + 1) := by
  obtain ⟨hd, _, fuel, hdec⟩ := hc
  obtain ⟨fuel', h1, ctors, pos', hct, _, _, hnext⟩ := decodeDtTableAux_step hdec hlt
  have ⟨hctSz, hctLe1, hctLe2, _⟩ := decodeDtCtorsAux_prefix (by omega) hct
  have ⟨hd1, hpos'Le, htake⟩ := decodeDtTableAux_prefix hnext
  simp only [List.length_cons, List.length_reverse, List.length_take, Array.length_toList,
    Nat.min_eq_left hd] at hd1 htake
  have hdLt : d < dts.size := by omega
  let dw : DtDeclWire := ⟨dtWs[pos], ctors⟩
  have hget : dts[d]? = some dw := by
    have h1' : (dts.toList.take (d + 1))[d]? = some dw := by
      rw [htake]; simp [dw, Nat.min_eq_left hd]
    rw [List.getElem?_take_of_lt (Nat.lt_succ_self d), Array.getElem?_toList] at h1'
    exact h1'
  have hrev : dw :: (dts.toList.take d).reverse = (dts.toList.take (d + 1)).reverse := by
    rw [List.take_succ_eq_append_getElem (by simpa using hdLt), List.reverse_append]
    have hgd : dts.toList[d]'(by simpa using hdLt) = dw := by
      have := hget; rw [Array.getElem?_eq_getElem hdLt, Option.some.injEq] at this; simpa using this
    simp [hgd]
  rw [hrev] at hnext
  simp only [List.length_nil, Nat.zero_add] at hctSz
  refine ⟨h1, dw, pos', hdLt, hget, rfl, hctSz, hctLe1, hctLe2,
    ⟨Nat.zero_le _, hctLe1, hctLe2, by
      dsimp only [dw]; simp only [Nat.sub_zero, List.take_zero, List.reverse_nil]
      rw [hctSz]; exact hct⟩,
    ⟨by omega, hpos'Le, fuel', hnext⟩⟩

theorem dtCtorCursor_done {dtWs : Array UInt32} {ctors : Array DtCtorWire}
    {endPos pos : Nat} (hc : DtCtorCursor dtWs ctors endPos pos ctors.size) : pos = endPos := by
  obtain ⟨_, _, _, hdec⟩ := hc
  rw [Nat.sub_self] at hdec
  unfold decodeDtCtorsAux at hdec
  simp only [Option.some.injEq, Prod.mk.injEq] at hdec
  exact hdec.2

theorem dtCtorCursor_step {dtWs : Array UInt32} {ctors : Array DtCtorWire}
    {endPos pos c : Nat} (hc : DtCtorCursor dtWs ctors endPos pos c) (hlt : c < ctors.size) :
    ∃ (h1 : pos + 1 < dtWs.size) (cw : DtCtorWire),
      ctors[c]? = some cw ∧
      cw.ctorSym = dtWs[pos] ∧ cw.selSyms.size = dtWs[pos + 1].toNat ∧
      pos + 2 + cw.selSyms.size ≤ endPos ∧
      (∀ j < cw.selSyms.size, dtWs[pos + 2 + j]? = cw.selSyms[j]?) ∧
      DtCtorCursor dtWs ctors endPos (pos + 2 + cw.selSyms.size) (c + 1) := by
  obtain ⟨_, _, hendLe, hdec⟩ := hc
  have hsub : ctors.size - c = (ctors.size - (c + 1)) + 1 := by omega
  rw [hsub] at hdec
  obtain ⟨h1, hleWs, _, hnext⟩ := decodeDtCtorsAux_step hdec
  have ⟨_, hleEnd, _, htake⟩ := decodeDtCtorsAux_prefix hleWs hnext
  let ns := dtWs[pos + 1].toNat
  let cw : DtCtorWire := ⟨dtWs[pos], dtWs.extract (pos + 2) (pos + 2 + ns)⟩
  have hcwSz : cw.selSyms.size = ns := by simp [cw]; omega
  simp only [List.length_cons, List.length_reverse, List.length_take, Array.length_toList,
    Nat.min_eq_left (Nat.le_of_lt hlt)] at htake
  have hget : ctors[c]? = some cw := by
    have h1' : (ctors.toList.take (c + 1))[c]? = some cw := by
      rw [htake]; simp [cw, ns, Nat.min_eq_left (Nat.le_of_lt hlt)]
    rw [List.getElem?_take_of_lt (Nat.lt_succ_self c), Array.getElem?_toList] at h1'
    exact h1'
  have hrev : cw :: (ctors.toList.take c).reverse = (ctors.toList.take (c + 1)).reverse := by
    rw [List.take_succ_eq_append_getElem (by simpa using hlt), List.reverse_append]
    have hgd : ctors.toList[c]'(by simpa using hlt) = cw := by
      have := hget; rw [Array.getElem?_eq_getElem hlt, Option.some.injEq] at this; simpa using this
    simp [hgd]
  rw [hrev] at hnext
  refine ⟨h1, cw, hget, rfl, hcwSz, by omega, fun j hj => ?_,
    ⟨by omega, by omega, hendLe, by rwa [hcwSz]⟩⟩
  rw [hcwSz] at hj
  have hlt1 : pos + 2 + j < dtWs.size := by omega
  have hlt2 : j < cw.selSyms.size := by omega
  rw [Array.getElem?_eq_getElem hlt1, Array.getElem?_eq_getElem hlt2]
  simp [cw, Array.getElem_extract]

private theorem probSort_get_b {probBytes : List UInt8} {prob : SundanceProb}
    (hprob : decodeProbBytes? probBytes = some prob) {s : Nat} (hs : s < prob.sorts.size) :
    ∃ sr, prob.sorts[s]? = some sr ∧
      sr.b = rd32Bs probBytes (prob.hdr.layout.sortOff + 16 * s + 12) := by
  have he := decodeProbBytes?_elim hprob
  have hso := decodeSortRecs?_elim he.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hns : prob.sorts.size = prob.hdr.nSorts.toNat := he.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨sr, h1, _, _, _, hb⟩ := hso.2.2 s (by omega)
  exact ⟨sr, h1, hb⟩

/-- `sc_dt_has_dtid` satisfies `scDtHasDtidSpec`. -/
theorem sc_dt_has_dtid_wp (Γ : Env) (hRd32 : Γ.Has "sc_rd32" scRd32Spec) :
    ∀ xs m Q X, scDtHasDtidSpec xs m Q X → Func.wp Γ sc_dt_has_dtid_body xs m Q X := by
  rintro ⟨probPtr, sortOff, dtOff, nDt, wantDtid, ⟨⟩⟩ mem Q X
    ⟨prob, probBytes, R, hm, hprob, hso, hdo, hndt, hQ⟩
  have hv := ProbWireView.of_decode hprob
  have hlen60 := hv.len_lt; have hlen64 := hv.len_64
  have hsb := hv.sort_bound; have hdb := hv.dt_bound
  have hnsBv : (rd32Bv64 probBytes (8 : BitVec 64).toNat).toNat = prob.sorts.size := by
    rw [rd32Bv64_toNat]; exact hv.nSorts_eq
  unfold Func.wp sc_dt_has_dtid_body
  sym =>
    fsteps_nogrp
    fcall hRd32
    fsteps_nogrp
    ftactic =>
      generalize gns : rd32Bv64 probBytes (8 : BitVec 64).toNat = nSortsBv
      rw [gns] at hnsBv; clear gns
      refine wp_loop_inv (ts := [i64, i64])
        (fun (pos, d, ()) ml =>
          ml = mem ∧ DtTableCursor prob.dtRaw prob.dts pos.toNat d.toNat ∧
          d.toNat ≤ pos.toNat ∧
          ∀ j < d.toNat, ∀ dw' sr', prob.dts[j]? = some dw' →
            prob.sorts[dw'.sortId.toNat]? = some sr' → sr'.kind = .dt →
            sr'.a.toNat ≠ wantDtid.toNat)
        (fun (pos, _, ()) _ => prob.dtRaw.size - pos.toNat)
        (fun J hJ => ?_) (fun J (pos, d, ()) ml hi ih => ?_)
      · sym =>
          fsteps
          tactic => exact ⟨rfl, dtTableCursor_init hprob, Nat.le_refl _, fun _ hj => by bv_omega⟩
      · rcases hi with ⟨rfl, hcur, hdLePos, hprev⟩
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hposLt : pos.toNat < prob.dtRaw.size := by bv_omega
              obtain ⟨h1, dw, pos', hdLt, hdwGet, hdwSid, hdwNc, hge2, hpos'Le, hcc, hnextCur⟩ :=
                dtTableCursor_step hcur hposLt
              sym =>
                fcall hRd32
                fsteps_nogrp
                fcall hRd32
                ftactic =>
                  have hdsidEq : (rd32Bv64 probBytes (dtOff + pos * 4).toNat).toNat =
                      dw.sortId.toNat := by
                    have ho : (dtOff + pos * 4).toNat =
                        prob.hdr.layout.dtOff + 4 * pos.toNat := by bv_omega
                    have hdt := hv.dt_get pos.toNat hposLt
                    rw [Array.getElem?_eq_getElem hposLt, Option.some.injEq] at hdt
                    rw [rd32Bv64_toNat, ho, ← hdt, hdwSid]
                  have hncEq : (rd32Bv64 probBytes (dtOff + (pos + 1) * 4).toNat).toNat =
                      dw.ctors.size := by
                    have ho : (dtOff + (pos + 1) * 4).toNat =
                        prob.hdr.layout.dtOff + 4 * (pos.toNat + 1) := by bv_omega
                    have hdt := hv.dt_get (pos.toNat + 1) h1
                    rw [Array.getElem?_eq_getElem h1, Option.some.injEq] at hdt
                    rw [rd32Bv64_toNat, ho, ← hdt, hdwNc]
                  generalize gds : rd32Bv64 probBytes (dtOff + pos * 4).toNat = dsidBv
                  generalize gnc : rd32Bv64 probBytes (dtOff + (pos + 1) * 4).toNat = ncBv
                  rw [gds] at hdsidEq; rw [gnc] at hncEq; clear gds gnc
                  refine wp_join_grp_mem
                    (fun _ => ∀ sr', prob.sorts[dw.sortId.toNat]? = some sr' →
                      sr'.kind = .dt → sr'.a.toNat ≠ wantDtid.toNat)
                    (fun _ hnotMatch => ?_) (fun Jskip hJskip => ?_)
                  · sym =>
                      fsteps_nogrp
                      ftactic =>
                        refine wp_loop_inv (ts := [i64, i64])
                          (fun (pos2, c, ()) ml2 =>
                            ml2 = ml ∧ DtCtorCursor prob.dtRaw dw.ctors pos' pos2.toNat c.toNat)
                          (fun (_, c, ()) _ => dw.ctors.size - c.toNat)
                          (fun J2 hJ2 => ?_) (fun J2 (pos2, c, ()) ml2 hc2 ih2 => ?_)
                        · sym =>
                            fsteps
                            tactic =>
                              have hp2 : (pos + 2).toNat = pos.toNat + 2 := by bv_omega
                              exact ⟨rfl, by rwa [hp2]⟩
                        · rcases hc2 with ⟨rfl, hcc2⟩
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                have hcLt : c.toNat < dw.ctors.size := by bv_omega
                                obtain ⟨hc1, cw, _, _, hcwNs, hcwLe, _, hccNext⟩ :=
                                  dtCtorCursor_step hcc2 hcLt
                                have hpos2Lt : pos2.toNat + 1 < prob.dtRaw.size := by
                                  have := hcc2.2.2.1; omega
                                sym =>
                                  fcall hRd32
                                  fsteps
                                  · tactic => bv_omega
                                  · tactic =>
                                      have hnsEq : (rd32Bv64 probBytes
                                          (dtOff + (pos2 + 1) * 4).toNat).toNat =
                                          cw.selSyms.size := by
                                        have ho : (dtOff + (pos2 + 1) * 4).toNat =
                                            prob.hdr.layout.dtOff + 4 * (pos2.toNat + 1) := by
                                          bv_omega
                                        have hdt := hv.dt_get (pos2.toNat + 1) hc1
                                        rw [Array.getElem?_eq_getElem hc1, Option.some.injEq] at hdt
                                        rw [rd32Bv64_toNat, ho, ← hdt, hcwNs]
                                      have hpN : (pos2 + 2 +
                                          rd32Bv64 probBytes (dtOff + (pos2 + 1) * 4).toNat).toNat =
                                          pos2.toNat + 2 + cw.selSyms.size := by bv_omega
                                      have hc1' : (c + 1).toNat = c.toNat + 1 := by bv_omega
                                      refine ⟨rfl, ?_⟩
                                      rwa [hpN, hc1']
                            · tactic =>
                                have hcle := hcc2.1
                                have hcEq : c.toNat = dw.ctors.size := by bv_omega
                                rw [hcEq] at hcc2
                                have hpEq : pos2.toNat = pos' := dtCtorCursor_done hcc2
                                bv_omega
                            · tactic =>
                                have hcle := hcc2.1
                                have hcEq : c.toNat = dw.ctors.size := by bv_omega
                                rw [hcEq] at hcc2
                                have hpEq : pos2.toNat = pos' := dtCtorCursor_done hcc2
                                have hd1 : (d + 1).toNat = d.toNat + 1 := by bv_omega
                                refine ⟨rfl, by rwa [hpEq, hd1], by omega, fun j hj => ?_⟩
                                rw [hd1] at hj
                                by_cases hjd : j < d.toNat
                                · exact hprev j hjd
                                · have hjeq : j = d.toNat := by omega
                                  subst hjeq
                                  intro dw' sr' hdw'
                                  rw [hdwGet, Option.some.injEq] at hdw'; subst hdw'
                                  exact hnotMatch sr'
                  · sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have hsidLt : dw.sortId.toNat < prob.sorts.size := by bv_omega
                          obtain ⟨sr, hsr, hsrK, hsrA⟩ := hv.sort_get dw.sortId.toNat hsidLt
                          sym =>
                            fcall hRd32
                            ftactic =>
                              have hkEq :
                                  (rd32Bv64 probBytes (sortOff + dsidBv * 16 + 4).toNat).toNat =
                                  sr.kind.toUInt32.toNat := by
                                have ho : (sortOff + dsidBv * 16 + 4).toNat =
                                    prob.hdr.layout.sortOff + 16 * dw.sortId.toNat + 4 := by
                                  bv_omega
                                rw [rd32Bv64_toNat, ho, ← hsrK]
                              generalize gsk :
                                rd32Bv64 probBytes (sortOff + dsidBv * 16 + 4).toNat = skBv
                              rw [gsk] at hkEq; clear gsk
                            fsteps_nogrp
                            · fcall hRd32
                              ftactic =>
                                have haEq :
                                    (rd32Bv64 probBytes (sortOff + dsidBv * 16 + 8).toNat).toNat =
                                    sr.a.toNat := by
                                  have ho : (sortOff + dsidBv * 16 + 8).toNat =
                                      prob.hdr.layout.sortOff + 16 * dw.sortId.toNat + 8 := by
                                    bv_omega
                                  rw [rd32Bv64_toNat, ho, ← hsrA]
                                generalize gsa :
                                  rd32Bv64 probBytes (sortOff + dsidBv * 16 + 8).toNat = saBv
                                rw [gsa] at haEq; clear gsa
                              fsteps
                              · tactic => intro h0; exfalso; bv_omega
                              · tactic =>
                                  intro _
                                  have hkDt : sr.kind = .dt := sortKind_eq_dt (by
                                    have h1 : skBv = 9#64 := by assumption
                                    rw [← hkEq, h1]; rfl)
                                  have haW : sr.a.toNat = wantDtid.toNat := by bv_omega
                                  exact ⟨d.toNat, hdLt, by bv_omega, dw, sr, hdwGet, hsr,
                                    hkDt, haW, hprev⟩
                              · tactic =>
                                  intro sr' hsr' _
                                  rw [hsr, Option.some.injEq] at hsr'; subst hsr'
                                  intro heq
                                  have hne : ¬ saBv = wantDtid := by assumption
                                  apply hne; apply BitVec.eq_of_toNat_eq; rw [haEq, heq]
                            · tactic =>
                                intro sr' hsr' hkDt
                                rw [hsr, Option.some.injEq] at hsr'; subst hsr'
                                have hne : ¬ skBv = 9#64 := by assumption
                                exfalso; apply hne; apply BitVec.eq_of_toNat_eq
                                rw [hkEq, hkDt]; rfl
                      · tactic =>
                          intro sr' hsr' _
                          have hge : prob.sorts.size ≤ dw.sortId.toNat := by bv_omega
                          rw [Array.getElem?_eq_none hge] at hsr'; cases hsr'
          · tactic =>
              have hple := hcur.2.1
              have hpEq : pos.toNat = prob.dtRaw.size := by bv_omega
              rw [hpEq] at hcur
              have hdEq : d.toNat = prob.dts.size := dtTableCursor_done hcur
              intro _ dw hdw sr hsr hk
              obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hdw)
              exact hprev j (by omega) _ sr (Array.getElem?_eq_getElem hj) hsr hk
          · tactic => intro h; exact absurd rfl h

private def ctorSymsList (cw : DtCtorWire) : List Nat :=
  cw.ctorSym.toNat :: cw.selSyms.toList.map UInt32.toNat

private def declSymsList (dw : DtDeclWire) : List Nat :=
  dw.ctors.toList.flatMap ctorSymsList

private def dtSymsPrefix (dts : Array DtDeclWire) (d : Nat) : List Nat :=
  (dts.toList.take d).flatMap declSymsList

private def ctorSymsPrefix (ctors : Array DtCtorWire) (c : Nat) : List Nat :=
  (ctors.toList.take c).flatMap ctorSymsList

private theorem list_count_append {α : Type} [BEq α] (xs ys : List α) (a : α) :
    (xs ++ ys).count a = xs.count a + ys.count a := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.cons_append, List.count_cons, ih]
    omega

private theorem dtSymsPrefix_succ {dts : Array DtDeclWire} {d : Nat} {dw : DtDeclWire}
    (hd : d < dts.size) (hget : dts[d]? = some dw) (t : Nat) :
    (dtSymsPrefix dts (d + 1)).count t =
      (dtSymsPrefix dts d).count t + (declSymsList dw).count t := by
  unfold dtSymsPrefix
  rw [List.take_succ_eq_append_getElem (by simpa using hd)]
  have hgd : dts.toList[d]'(by simpa using hd) = dw := by
    rw [Array.getElem?_eq_getElem hd, Option.some.injEq] at hget; simpa using hget
  simp [hgd, List.flatMap_append]

private theorem ctorSymsPrefix_succ {ctors : Array DtCtorWire} {c : Nat} {cw : DtCtorWire}
    (hc : c < ctors.size) (hget : ctors[c]? = some cw) (t : Nat) :
    (ctorSymsPrefix ctors (c + 1)).count t =
      (ctorSymsPrefix ctors c).count t + (ctorSymsList cw).count t := by
  unfold ctorSymsPrefix
  rw [List.take_succ_eq_append_getElem (by simpa using hc)]
  have hgc : ctors.toList[c]'(by simpa using hc) = cw := by
    rw [Array.getElem?_eq_getElem hc, Option.some.injEq] at hget; simpa using hget
  simp [hgc, List.flatMap_append]

private theorem selSyms_take_succ {sels : Array UInt32} {j : Nat} {s : UInt32}
    (hj : j < sels.size) (hget : sels[j]? = some s) (t : Nat) :
    ((sels.toList.take (j + 1)).map UInt32.toNat).count t =
      ((sels.toList.take j).map UInt32.toNat).count t + (if s.toNat = t then 1 else 0) := by
  rw [List.take_succ_eq_append_getElem (by simpa using hj)]
  have hgs : sels.toList[j]'(by simpa using hj) = s := by
    rw [Array.getElem?_eq_getElem hj, Option.some.injEq] at hget; simpa using hget
  rw [hgs, List.map_append, List.map_singleton, list_count_append]
  simp only [List.count_cons, List.count_nil, Nat.zero_add, beq_iff_eq]

/-- `sc_dt_sym_count` satisfies `scDtSymCountSpec`. -/
theorem sc_dt_sym_count_wp (Γ : Env) (hRd32 : Γ.Has "sc_rd32" scRd32Spec) :
    ∀ xs m Q X, scDtSymCountSpec xs m Q X → Func.wp Γ sc_dt_sym_count_body xs m Q X := by
  rintro ⟨probPtr, dtOff, nDt, targetSym, ⟨⟩⟩ mem Q X ⟨prob, probBytes, R, hm, hprob, hdo, hndt, hQ⟩
  have hv := ProbWireView.of_decode hprob
  have hlen60 := hv.len_lt; have hdb := hv.dt_bound
  unfold Func.wp sc_dt_sym_count_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv (ts := [i64, i64])
        (fun (pos, cnt, ()) ml =>
          ml = mem ∧ ∃ d, DtTableCursor prob.dtRaw prob.dts pos.toNat d ∧
            cnt.toNat = min 2 ((dtSymsPrefix prob.dts d).count targetSym.toNat))
        (fun (pos, _, ()) _ => prob.dtRaw.size - pos.toNat)
        (fun J hJ => ?_) (fun J (pos, cnt, ()) ml hi ih => ?_)
      · sym =>
          fsteps
          tactic => exact ⟨rfl, 0, dtTableCursor_init hprob, by simp [dtSymsPrefix]⟩
      · rcases hi with ⟨rfl, d, hcur, hcnt⟩
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hposLt : pos.toNat < prob.dtRaw.size := by bv_omega
              obtain ⟨h1, dw, pos', hdLt, hdwGet, _, hdwNc, hge2, hpos'Le, hcc, hnextCur⟩ :=
                dtTableCursor_step hcur hposLt
              sym =>
                fcall hRd32
                ftactic =>
                  have hncEq : (rd32Bv64 probBytes (dtOff + (pos + 1) * 4).toNat).toNat =
                      dw.ctors.size := by
                    have ho : (dtOff + (pos + 1) * 4).toNat =
                        prob.hdr.layout.dtOff + 4 * (pos.toNat + 1) := by bv_omega
                    have hdt := hv.dt_get (pos.toNat + 1) h1
                    rw [Array.getElem?_eq_getElem h1, Option.some.injEq] at hdt
                    rw [rd32Bv64_toNat, ho, ← hdt, hdwNc]
                  generalize gnc : rd32Bv64 probBytes (dtOff + (pos + 1) * 4).toNat = ncBv
                  rw [gnc] at hncEq; clear gnc
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      refine wp_loop_inv (ts := [i64, i64, i64])
                        (fun (pos2, cnt2, c, ()) ml2 =>
                          ml2 = ml ∧ DtCtorCursor prob.dtRaw dw.ctors pos' pos2.toNat c.toNat ∧
                          cnt2.toNat = min 2 ((dtSymsPrefix prob.dts d).count targetSym.toNat +
                            (ctorSymsPrefix dw.ctors c.toNat).count targetSym.toNat))
                        (fun (_, _, c, ()) _ => dw.ctors.size - c.toNat)
                        (fun J2 hJ2 => ?_) (fun J2 (pos2, cnt2, c, ()) ml2 hc2 ih2 => ?_)
                      · sym =>
                          fsteps
                          tactic =>
                            have hp2 : (pos + 2).toNat = pos.toNat + 2 := by bv_omega
                            exact ⟨rfl, by rwa [hp2], by simp [ctorSymsPrefix, hcnt]⟩
                      · rcases hc2 with ⟨rfl, hcc2, hcnt2⟩
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              have hcLt : c.toNat < dw.ctors.size := by bv_omega
                              obtain ⟨hc1, cw, hcwGet, hcwSym, hcwNs, hcwLe, hcwSels, hccNext⟩ :=
                                dtCtorCursor_step hcc2 hcLt
                              have hpos2Lt : pos2.toNat < prob.dtRaw.size := by omega
                              sym =>
                                fcall hRd32
                                fsteps_nogrp
                                fcall hRd32
                                ftactic =>
                                  have hcsymEq : (rd32Bv64 probBytes
                                      (dtOff + pos2 * 4).toNat).toNat = cw.ctorSym.toNat := by
                                    have ho : (dtOff + pos2 * 4).toNat =
                                        prob.hdr.layout.dtOff + 4 * pos2.toNat := by bv_omega
                                    have hdt := hv.dt_get pos2.toNat hpos2Lt
                                    rw [Array.getElem?_eq_getElem hpos2Lt, Option.some.injEq] at hdt
                                    rw [rd32Bv64_toNat, ho, ← hdt, hcwSym]
                                  have hnsEq : (rd32Bv64 probBytes
                                      (dtOff + (pos2 + 1) * 4).toNat).toNat = cw.selSyms.size := by
                                    have ho : (dtOff + (pos2 + 1) * 4).toNat =
                                        prob.hdr.layout.dtOff + 4 * (pos2.toNat + 1) := by bv_omega
                                    have hdt := hv.dt_get (pos2.toNat + 1) hc1
                                    rw [Array.getElem?_eq_getElem hc1, Option.some.injEq] at hdt
                                    rw [rd32Bv64_toNat, ho, ← hdt, hcwNs]
                                  generalize gcs :
                                    rd32Bv64 probBytes (dtOff + pos2 * 4).toNat = csymBv
                                  generalize gns :
                                    rd32Bv64 probBytes (dtOff + (pos2 + 1) * 4).toNat = nsBv
                                  rw [gcs] at hcsymEq; rw [gns] at hnsEq; clear gcs gns
                                  let base0 := (dtSymsPrefix prob.dts d).count targetSym.toNat +
                                    (ctorSymsPrefix dw.ctors c.toNat).count targetSym.toNat
                                  let base1 := base0 +
                                    (if cw.ctorSym.toNat = targetSym.toNat then 1 else 0)
                                  refine wp_join_group (ts := [i64])
                                    (fun (cnt3, ()) m3 => m3 = ml2 ∧ cnt3.toNat = min 2 base1)
                                    (fun _ (cnt3, ()) m3 ⟨hm3, hcnt3⟩ => ?_) (fun Jc hJc => ?_)
                                  · subst m3
                                    sym =>
                                      fsteps_nogrp
                                      ftactic =>
                                        refine wp_loop_inv (ts := [i64, i64])
                                          (fun (cnt4, j, ()) ml3 =>
                                            ml3 = ml2 ∧ j.toNat ≤ cw.selSyms.size ∧
                                            cnt4.toNat = min 2 (base1 +
                                              ((cw.selSyms.toList.take j.toNat).map
                                                UInt32.toNat).count targetSym.toNat))
                                          (fun (_, j, ()) _ => cw.selSyms.size - j.toNat)
                                          (fun J3 hJ3 => ?_)
                                          (fun J3 (cnt4, j, ()) ml3 hj3 ih3 => ?_)
                                        · sym =>
                                            fsteps
                                            tactic => exact ⟨rfl, Nat.zero_le _, by simp [hcnt3]⟩
                                        · rcases hj3 with ⟨rfl, hjle, hcnt4⟩
                                          sym =>
                                            fsteps_nogrp
                                            · ftactic =>
                                                have hjLt : j.toNat < cw.selSyms.size := by bv_omega
                                                have hdtIdx : pos2.toNat + 2 + j.toNat <
                                                    prob.dtRaw.size := by
                                                  have := hcc2.2.2.1; omega
                                                refine wp_join_group (ts := [i64])
                                                  (fun (cnt5, ()) m5 => m5 = ml3 ∧
                                                    cnt5.toNat = min 2 (base1 +
                                                      ((cw.selSyms.toList.take (j.toNat + 1)).map
                                                        UInt32.toNat).count targetSym.toNat))
                                                  (fun _ (cnt5, ()) m5 ⟨hm5, hcnt5⟩ => ?_)
                                                  (fun Js hJs => ?_)
                                                · subst m5
                                                  sym =>
                                                    fsteps
                                                    · tactic => bv_omega
                                                    · tactic =>
                                                        have hj1 : (j + 1).toNat = j.toNat + 1 := by
                                                          bv_omega
                                                        exact ⟨rfl, by omega, by rwa [hj1]⟩
                                                · sym =>
                                                    fsteps_nogrp
                                                    fcall hRd32
                                                    ftactic =>
                                                      have hselGet :
                                                          prob.dtRaw[pos2.toNat + 2 + j.toNat]? =
                                                          cw.selSyms[j.toNat]? :=
                                                        hcwSels j.toNat hjLt
                                                      have hselSome : cw.selSyms[j.toNat]? =
                                                          some (cw.selSyms[j.toNat]'hjLt) :=
                                                        Array.getElem?_eq_getElem hjLt
                                                      have hselEq : (rd32Bv64 probBytes
                                                          (dtOff + (pos2 + 2 + j) * 4).toNat).toNat
                                                          = (cw.selSyms[j.toNat]'hjLt).toNat := by
                                                        have ho :
                                                            (dtOff + (pos2 + 2 + j) * 4).toNat =
                                                            prob.hdr.layout.dtOff +
                                                              4 * (pos2.toNat + 2 + j.toNat) := by
                                                          bv_omega
                                                        have hdt := hv.dt_get
                                                          (pos2.toNat + 2 + j.toNat) hdtIdx
                                                        rw [hselGet, hselSome,
                                                          Option.some.injEq] at hdt
                                                        rw [rd32Bv64_toNat, ho, ← hdt]
                                                      generalize gsl : rd32Bv64 probBytes
                                                        (dtOff + (pos2 + 2 + j) * 4).toNat = selBv
                                                      rw [gsl] at hselEq; clear gsl
                                                    fsteps
                                                    · tactic =>
                                                        have heq :
                                                            (cw.selSyms[j.toNat]'hjLt).toNat =
                                                            targetSym.toNat := by bv_omega
                                                        have hstep := selSyms_take_succ hjLt
                                                          hselSome targetSym.toNat
                                                        have hlt2 : cnt4.toNat < 2 := by bv_omega
                                                        refine ⟨rfl, ?_⟩
                                                        rw [hstep]; simp only [heq, ↓reduceIte]
                                                        have hc1' : (cnt4 + 1).toNat =
                                                            cnt4.toNat + 1 := by bv_omega
                                                        omega
                                                    · tactic =>
                                                        have hge2' : ¬ cnt4.toNat < 2 := by bv_omega
                                                        have hstep := selSyms_take_succ hjLt
                                                          hselSome targetSym.toNat
                                                        refine ⟨rfl, ?_⟩
                                                        rw [hstep]; omega
                                                    · tactic =>
                                                        have hne :
                                                            (cw.selSyms[j.toNat]'hjLt).toNat ≠
                                                            targetSym.toNat := by
                                                          intro heq
                                                          have hneq : ¬ selBv = targetSym :=
                                                            by assumption
                                                          apply hneq; apply BitVec.eq_of_toNat_eq
                                                          rw [hselEq, heq]
                                                        have hstep := selSyms_take_succ hjLt
                                                          hselSome targetSym.toNat
                                                        refine ⟨rfl, ?_⟩
                                                        rw [hstep]
                                                        simp only [hne, ↓reduceIte, Nat.add_zero]
                                                        exact hcnt4
                                            · tactic => bv_omega
                                            · tactic =>
                                                have hjEq : j.toNat = cw.selSyms.size := by bv_omega
                                                have hposN : (pos2 + 2 + nsBv).toNat =
                                                    pos2.toNat + 2 + cw.selSyms.size := by bv_omega
                                                have hc1' : (c + 1).toNat = c.toNat + 1 := by
                                                  bv_omega
                                                refine ⟨rfl, by rwa [hposN, hc1'], ?_⟩
                                                rw [hc1',
                                                  ctorSymsPrefix_succ hcLt hcwGet targetSym.toNat]
                                                rw [hjEq, ← Array.length_toList,
                                                  List.take_length] at hcnt4
                                                have hcs : (ctorSymsList cw).count targetSym.toNat =
                                                    (if cw.ctorSym.toNat = targetSym.toNat then 1
                                                      else 0) +
                                                    (cw.selSyms.toList.map UInt32.toNat).count
                                                      targetSym.toNat := by
                                                  simp [ctorSymsList, List.count_cons, beq_iff_eq]
                                                  omega
                                                rw [hcs, hcnt4]
                                                congr 1; dsimp only [base1, base0]; omega
                                  · sym =>
                                      fsteps
                                      · tactic =>
                                          have heq : cw.ctorSym.toNat = targetSym.toNat := by
                                            bv_omega
                                          have hlt2 : cnt2.toNat < 2 := by bv_omega
                                          have hc1' : (cnt2 + 1).toNat = cnt2.toNat + 1 := by
                                            bv_omega
                                          refine ⟨rfl, ?_⟩
                                          dsimp only [base1, base0]
                                          simp only [heq, ↓reduceIte]; omega
                                      · tactic =>
                                          have hge2' : ¬ cnt2.toNat < 2 := by bv_omega
                                          refine ⟨rfl, ?_⟩
                                          dsimp only [base1, base0]; omega
                                      · tactic =>
                                          have hne : cw.ctorSym.toNat ≠ targetSym.toNat := by
                                            intro heq
                                            have hneq : ¬ csymBv = targetSym := by assumption
                                            apply hneq; apply BitVec.eq_of_toNat_eq
                                            rw [hcsymEq, heq]
                                          refine ⟨rfl, ?_⟩
                                          dsimp only [base1, base0]
                                          simp only [hne, ↓reduceIte, Nat.add_zero]
                                          exact hcnt2
                          · tactic =>
                              have hcle := hcc2.1
                              have hcEq : c.toNat = dw.ctors.size := by bv_omega
                              rw [hcEq] at hcc2
                              have hpEq : pos2.toNat = pos' := dtCtorCursor_done hcc2
                              bv_omega
                          · tactic =>
                              have hcle := hcc2.1
                              have hcEq : c.toNat = dw.ctors.size := by bv_omega
                              rw [hcEq] at hcc2
                              have hpEq : pos2.toNat = pos' := dtCtorCursor_done hcc2
                              refine ⟨rfl, d + 1, by rwa [hpEq], ?_⟩
                              rw [dtSymsPrefix_succ hdLt hdwGet targetSym.toNat]
                              rw [hcEq] at hcnt2
                              have hcp : ctorSymsPrefix dw.ctors dw.ctors.size =
                                  declSymsList dw := by
                                unfold ctorSymsPrefix declSymsList
                                rw [← Array.length_toList, List.take_length]
                              rwa [hcp] at hcnt2
          · tactic =>
              have hple := hcur.2.1
              have hpEq : pos.toNat = prob.dtRaw.size := by bv_omega
              rw [hpEq] at hcur
              have hdEq : d = prob.dts.size := dtTableCursor_done hcur
              intro h1
              rw [hdEq] at hcnt
              have hall : dtSymsPrefix prob.dts prob.dts.size = allDtSyms prob := by
                unfold dtSymsPrefix allDtSyms declSymsList ctorSymsList
                rw [← Array.length_toList, List.take_length]
              rw [hall] at hcnt
              have hc1 : cnt.toNat = 1 := by rw [h1]; rfl
              omega

private theorem symKind_ctor_of_toNat {k : SymKind} (h : k.toUInt8.toNat = 2) : k = .ctorSym := by
  cases k <;> simp [SymKind.toUInt8] at h ⊢

private theorem symKind_sel_of_toNat {k : SymKind} (h : k.toUInt8.toNat = 3) : k = .selSym := by
  cases k <;> simp [SymKind.toUInt8] at h ⊢

private theorem checkSels_of_all (prob : SundanceProb) (dtId : Nat) :
    ∀ (j : Nat) (sels : List UInt32) (argSorts : List SmtSort)
      (hlen : sels.length = argSorts.length),
      (∀ k (hk : k < sels.length),
        ∃ selSr : SymRec, prob.syms[sels[k].toNat]? = some selSr ∧
          selSr.kind = .selSym ∧ selSr.arity = 1 ∧
          selSr.argPoolOff.toNat + 1 ≤ prob.pool.size ∧
          resolveSortList prob.sorts prob.pool selSr.argPoolOff.toNat 1 = some [.dt dtId] ∧
          resolveSort prob.sorts selSr.retSort.toNat = some (argSorts[k]'(hlen ▸ hk))) →
      validateDtCtorSorts?.checkSels prob dtId j sels argSorts = true
  | _, [], [], _, _ => by unfold validateDtCtorSorts?.checkSels; rfl
  | j, sel :: srest, a :: arest, hlen, hall => by
    obtain ⟨selSr, hget, hk, har, hpl, hdom, hret⟩ := hall 0 (by simp)
    simp only [List.getElem_cons_zero] at hget hret
    unfold validateDtCtorSorts?.checkSels
    simp only [hget, hk, har, hpl, hdom, hret, decide_true, beq_self_eq_true, Bool.true_and]
    exact checkSels_of_all prob dtId (j + 1) srest arest (by simp at hlen; omega)
      (fun k hk => hall (k + 1) (by simp; omega))

private theorem u32_ofNat_eq_of_toNat {u : UInt32} {n : Nat} (h : u.toNat = n) :
    u = UInt32.ofNat n := by
  apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  rw [show (UInt32.ofNat n).toBitVec.toNat = n % 2 ^ 32 from by
    simp [UInt32.toNat_ofNat']]
  have hlt : n < 2 ^ 32 := h ▸ u.toNat_lt
  rw [Nat.mod_eq_of_lt hlt]; exact h

private theorem dt_validate_ctor_done {prob : SundanceProb} {dsid : BitVec 64}
    {sr : SortRec} {cw : DtCtorWire} {csr : SymRec}
    (hwf : DagWf (probToDag prob)) (hcsr : prob.syms[cw.ctorSym.toNat]? = some csr)
    (hcsrKind : csr.kind = .ctorSym) (hcsrRetEq : csr.retSort = UInt32.ofNat dsid.toNat)
    (hcsrArEq : csr.arity.toNat = cw.selSyms.size)
    (hcPoolLe : csr.argPoolOff.toNat + csr.arity.toNat ≤ prob.pool.size)
    (hcsymUniq : (allDtSyms prob).count cw.ctorSym.toNat = 1)
    (hprev : ∀ k < cw.selSyms.size,
      ∃ asid : UInt32, prob.pool[csr.argPoolOff.toNat + k]? = some asid ∧
        asid.toNat < prob.sorts.size ∧
        ∃ selId : UInt32, cw.selSyms[k]? = some selId ∧
          (allDtSyms prob).count selId.toNat = 1 ∧
          ∃ selSr : SymRec, prob.syms[selId.toNat]? = some selSr ∧
            selSr.kind = .selSym ∧ selSr.arity = 1 ∧
            selSr.argPoolOff.toNat + 1 ≤ prob.pool.size ∧
            resolveSortList prob.sorts prob.pool selSr.argPoolOff.toNat 1 =
              some [.dt sr.a.toNat] ∧
            selSr.retSort = asid) :
    (∃ argSorts, validateDtCtorSorts? prob (UInt32.ofNat dsid.toNat) sr.a.toNat cw =
      some argSorts) ∧
    (allDtSyms prob).count cw.ctorSym.toNat = 1 ∧
    ∀ sel ∈ cw.selSyms.toList, (allDtSyms prob).count sel.toNat = 1 := by
  obtain ⟨argSorts, hresList, hlenAs, hgetAs⟩ :=
    resolveSortList_of_valid (dag := probToDag prob) hwf
      csr.argPoolOff.toNat csr.arity.toNat hcPoolLe
      (fun k hk => by
        obtain ⟨asid, hasidGet, hasidLt, _⟩ := hprev k (by omega)
        exact ⟨asid, hasidGet, hasidLt⟩)
  dsimp only [probToDag] at hresList hgetAs
  have hval : validateDtCtorSorts? prob (UInt32.ofNat dsid.toNat) sr.a.toNat cw =
      some argSorts := by
    unfold validateDtCtorSorts?
    have hnot : (decide (csr.kind ≠ .ctorSym) ||
        csr.retSort != UInt32.ofNat dsid.toNat ||
        csr.arity.toNat != cw.selSyms.size ||
        decide (csr.argPoolOff.toNat + csr.arity.toNat > prob.pool.size)) = false := by
      simp [hcsrKind, hcsrRetEq, hcsrArEq]; omega
    simp only [hcsr, Option.bind_eq_bind, Option.bind_some, hnot,
      Bool.false_eq_true, ↓reduceIte, hresList]
    have hcs : validateDtCtorSorts?.checkSels prob sr.a.toNat 0
        cw.selSyms.toList argSorts = true := by
      apply checkSels_of_all prob sr.a.toNat 0 cw.selSyms.toList argSorts
        (by simp [hlenAs, hcsrArEq])
      intro k hk
      have hkLt : k < cw.selSyms.size := by simpa using hk
      obtain ⟨asid, hasidGet, _, selId, hselSome, _, selSr, hselSr,
        hselKind, hselAr1, hselPl, hdomRes, hselRetEq⟩ := hprev k hkLt
      obtain ⟨asid', hasidGet', hresAs⟩ := hgetAs k (by omega)
      rw [hasidGet, Option.some.injEq] at hasidGet'; subst hasidGet'
      have hselAt : cw.selSyms.toList[k]'hk = selId := by
        rw [Array.getElem?_eq_getElem hkLt, Option.some.injEq] at hselSome
        simpa using hselSome
      rw [hselAt]
      exact ⟨selSr, hselSr, hselKind, hselAr1, hselPl, hdomRes, by rwa [hselRetEq]⟩
    simp [hcs]
  refine ⟨⟨argSorts, hval⟩, hcsymUniq, fun sel hselMem => ?_⟩
  obtain ⟨k, hk, rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hselMem)
  obtain ⟨_, _, _, selId, hselSome, hselUniq, _⟩ := hprev k hk
  rw [Array.getElem?_eq_getElem hk, Option.some.injEq] at hselSome
  rwa [hselSome]

/-- `sc_dt_validate_ctor` satisfies `scDtValidateCtorSpec`. -/
theorem sc_dt_validate_ctor_wp (Γ : Env)
    (hRd32 : Γ.Has "sc_rd32" scRd32Spec)
    (hProbSec : Γ.Has "sc_prob_section_off" scProbSectionOffSpec)
    (hSymCnt : Γ.Has "sc_dt_sym_count" scDtSymCountSpec) :
    ∀ xs m Q X, scDtValidateCtorSpec xs m Q X → Func.wp Γ sc_dt_validate_ctor_body xs m Q X := by
  rintro ⟨probPtr, dtOff, dsid, cpos, ⟨⟩⟩ mem Q X
    ⟨prob, probBytes, sr, cw, R, hm, hprob, hwf, hdo, hsr, hsrDt, hcpLe, hdt0, hdt1, hdtSels, hQ⟩
  have hv := ProbWireView.of_decode hprob
  have hret0 : Q (0#64, ()) mem := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  have hlen60 := hv.len_lt; have hlen64 := hv.len_64
  have hsb := hv.sort_bound; have hymb := hv.sym_bound
  have hpb := hv.pool_bound; have hdb := hv.dt_bound
  have hdsidLt : dsid.toNat < prob.sorts.size := by
    cases Nat.lt_or_ge dsid.toNat prob.sorts.size with
    | inl h => exact h
    | inr h => rw [Array.getElem?_eq_none h] at hsr; cases hsr
  obtain ⟨sr', hsr', _, hsrA⟩ := hv.sort_get dsid.toNat hdsidLt
  rw [hsr, Option.some.injEq] at hsr'; subst hsr'
  have hcwLenLt : cw.selSyms.size < 2 ^ 32 := by
    have hnd := hv.nDt_eq
    have hlt32 := rd32Bs_toNat_lt probBytes 36
    omega
  unfold Func.wp sc_dt_validate_ctor_body
  sym =>
    fsteps_nogrp
    fcall hRd32
    fsteps_nogrp
    fcall hRd32
    fsteps_nogrp
    fcall hRd32
    fsteps_nogrp
    fcall hRd32
    fsteps_nogrp
    fcall hProbSec
    fsteps_nogrp
    fcall hProbSec
    fsteps_nogrp
    fcall hProbSec
    ftactic =>
      have hnSorts : (rd32Bv64 probBytes (8 : BitVec 64).toNat).toNat = prob.sorts.size := by
        rw [rd32Bv64_toNat]; exact hv.nSorts_eq
      have hnSyms : (rd32Bv64 probBytes (12 : BitVec 64).toNat).toNat = prob.syms.size := by
        rw [rd32Bv64_toNat]; exact hv.nSyms_eq
      have hnPool : (rd32Bv64 probBytes (20 : BitVec 64).toNat).toNat = prob.pool.size := by
        rw [rd32Bv64_toNat]; exact hv.nPool_eq
      have hnDt : (rd32Bv64 probBytes (36 : BitVec 64).toNat).toNat = prob.dtRaw.size := by
        rw [rd32Bv64_toNat]; exact hv.nDt_eq
      have hsortOff : (BitVec.ofNat 64 (probSecOff (probHdrFromBs probBytes).layout
          (0 : BitVec 64).toNat)).toNat = prob.hdr.layout.sortOff := by
        rw [hv.hdr_eq]; change (BitVec.ofNat 64 prob.hdr.layout.sortOff).toNat = _
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hsymOff : (BitVec.ofNat 64 (probSecOff (probHdrFromBs probBytes).layout
          (1 : BitVec 64).toNat)).toNat = prob.hdr.layout.symOff := by
        rw [hv.hdr_eq]; change (BitVec.ofNat 64 prob.hdr.layout.symOff).toNat = _
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hpoolOff : (BitVec.ofNat 64 (probSecOff (probHdrFromBs probBytes).layout
          (3 : BitVec 64).toNat)).toNat = prob.hdr.layout.poolOff := by
        rw [hv.hdr_eq]; change (BitVec.ofNat 64 prob.hdr.layout.poolOff).toNat = _
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      generalize gns : rd32Bv64 probBytes (8 : BitVec 64).toNat = nSortsBv
      generalize gny : rd32Bv64 probBytes (12 : BitVec 64).toNat = nSymsBv
      generalize gnp : rd32Bv64 probBytes (20 : BitVec 64).toNat = nPoolBv
      generalize gnd : rd32Bv64 probBytes (36 : BitVec 64).toNat = nDtBv
      generalize gso : BitVec.ofNat 64
        (probSecOff (probHdrFromBs probBytes).layout (0 : BitVec 64).toNat) = sortOffBv
      generalize gyo : BitVec.ofNat 64
        (probSecOff (probHdrFromBs probBytes).layout (1 : BitVec 64).toNat) = symOffBv
      generalize gpo : BitVec.ofNat 64
        (probSecOff (probHdrFromBs probBytes).layout (3 : BitVec 64).toNat) = poolOffBv
      rw [gns] at hnSorts; rw [gny] at hnSyms; rw [gnp] at hnPool; rw [gnd] at hnDt
      rw [gso] at hsortOff; rw [gyo] at hsymOff; rw [gpo] at hpoolOff
      clear gns gny gnp gnd gso gyo gpo
      sym =>
        fsteps_nogrp
        fcall hRd32
        fsteps_nogrp
        fcall hRd32
        fsteps_nogrp
        fcall hRd32
        ftactic =>
          have hdtidEq : (rd32Bv64 probBytes (sortOffBv + dsid * 16 + 8).toNat).toNat =
              sr.a.toNat := by
            have ho : (sortOffBv + dsid * 16 + 8).toNat =
                prob.hdr.layout.sortOff + 16 * dsid.toNat + 8 := by bv_omega
            rw [rd32Bv64_toNat, ho, ← hsrA]
          have hcsymEq : (rd32Bv64 probBytes (dtOff + cpos * 4).toNat).toNat =
              cw.ctorSym.toNat := by
            have ho : (dtOff + cpos * 4).toNat = prob.hdr.layout.dtOff + 4 * cpos.toNat := by
              bv_omega
            have hdt := hv.dt_get cpos.toNat (by omega)
            rw [hdt0, Option.some.injEq] at hdt
            rw [rd32Bv64_toNat, ho, ← hdt]
          have hnsEq : (rd32Bv64 probBytes (dtOff + (cpos + 1) * 4).toNat).toNat =
              cw.selSyms.size := by
            have ho : (dtOff + (cpos + 1) * 4).toNat =
                prob.hdr.layout.dtOff + 4 * (cpos.toNat + 1) := by bv_omega
            have hdt := hv.dt_get (cpos.toNat + 1) (by omega)
            rw [hdt1, Option.some.injEq] at hdt
            rw [rd32Bv64_toNat, ho, ← hdt, UInt32.toNat_ofNat', Nat.mod_eq_of_lt hcwLenLt]
          generalize gdi : rd32Bv64 probBytes (sortOffBv + dsid * 16 + 8).toNat = dtidBv
          generalize gcs : rd32Bv64 probBytes (dtOff + cpos * 4).toNat = csymBv
          generalize gns' : rd32Bv64 probBytes (dtOff + (cpos + 1) * 4).toNat = nsBv
          rw [gdi] at hdtidEq; rw [gcs] at hcsymEq; rw [gns'] at hnsEq
          clear gdi gcs gns'
          sym =>
            fsteps_nogrp
            · tactic => exact hret0
            · fcall hSymCnt
              rename_i cCnt hcCntOk
              fsteps_nogrp
              · tactic => exact hret0
              · ftactic =>
                  have hcsymLt : cw.ctorSym.toNat < prob.syms.size := by bv_omega
                  have hcsymUniq : (allDtSyms prob).count cw.ctorSym.toNat = 1 := by
                    have h1 : cCnt = 1#64 := by assumption
                    have hres := hcCntOk h1
                    rwa [hcsymEq] at hres
                  obtain ⟨csr, hcsr, hcsrK, hcsrAr, hcsrRet, hcsrOff⟩ :=
                    hv.sym_get cw.ctorSym.toNat hcsymLt
                  sym =>
                    fcall hRd32
                    fsteps_nogrp
                    fcall hRd32
                    fsteps_nogrp
                    fcall hRd32
                    ftactic =>
                      have hckEq : (rd32Bv64 probBytes (symOffBv + csymBv * 16 + 4).toNat &&&
                          255#64).toNat = csr.kind.toUInt8.toNat := by
                        have ho : (symOffBv + csymBv * 16 + 4).toNat =
                            prob.hdr.layout.symOff + 16 * cw.ctorSym.toNat + 4 := by bv_omega
                        rw [rd32Bv64_and_255_toNat, ho, ← hcsrK]
                      have hcarEq : (rd32Bv64 probBytes (symOffBv + csymBv * 16 + 4).toNat >>>
                          (8 : Nat)).toNat = csr.arity.toNat := by
                        have ho : (symOffBv + csymBv * 16 + 4).toNat =
                            prob.hdr.layout.symOff + 16 * cw.ctorSym.toNat + 4 := by bv_omega
                        have hsh : (rd32Bv64 probBytes (symOffBv + csymBv * 16 + 4).toNat >>>
                            (8 : Nat)).toNat =
                            ((rd32Bs probBytes
                              (symOffBv + csymBv * 16 + 4).toNat) >>> 8).toNat := by
                          rw [BitVec.toNat_ushiftRight, rd32Bv64_toNat, Nat.shiftRight_eq_div_pow,
                              UInt32.toNat_shiftRight, show (8 : UInt32).toNat % 32 = 8 by decide,
                              Nat.shiftRight_eq_div_pow]
                        rw [hsh, ho, ← hcsrAr]
                      have hcretEq : (rd32Bv64 probBytes (symOffBv + csymBv * 16 + 8).toNat).toNat =
                          csr.retSort.toNat := by
                        have ho : (symOffBv + csymBv * 16 + 8).toNat =
                            prob.hdr.layout.symOff + 16 * cw.ctorSym.toNat + 8 := by bv_omega
                        rw [rd32Bv64_toNat, ho, ← hcsrRet]
                      have hcpoffEq : (rd32Bv64 probBytes
                          (symOffBv + csymBv * 16 + 12).toNat).toNat = csr.argPoolOff.toNat := by
                        have ho : (symOffBv + csymBv * 16 + 12).toNat =
                            prob.hdr.layout.symOff + 16 * cw.ctorSym.toNat + 12 := by bv_omega
                        rw [rd32Bv64_toNat, ho, ← hcsrOff]
                      generalize gcw1 :
                        rd32Bv64 probBytes (symOffBv + csymBv * 16 + 4).toNat = cw1Bv
                      generalize gcret :
                        rd32Bv64 probBytes (symOffBv + csymBv * 16 + 8).toNat = cretBv
                      generalize gcpo :
                        rd32Bv64 probBytes (symOffBv + csymBv * 16 + 12).toNat = cpoffBv
                      rw [gcw1] at hckEq hcarEq; rw [gcret] at hcretEq; rw [gcpo] at hcpoffEq
                      clear gcw1 gcret gcpo
                      sym =>
                        fsteps_nogrp
                        · tactic => exact hret0
                        · tactic => exact hret0
                        · tactic => exact hret0
                        · tactic => exact hret0
                        · tactic => exact hret0
                        · ftactic =>
                            have hcsrKind : csr.kind = .ctorSym :=
                              symKind_ctor_of_toNat (by bv_omega)
                            have hcsrRetEq : csr.retSort = UInt32.ofNat dsid.toNat :=
                              u32_ofNat_eq_of_toNat (by bv_omega)
                            have hcsrArEq : csr.arity.toNat = cw.selSyms.size := by
                              have h1 : cw1Bv >>> (8 : Nat) = nsBv := by assumption
                              have h2 := congrArg BitVec.toNat h1
                              rw [hcarEq, hnsEq] at h2; exact h2
                            have hsubLe :
                                (cw1Bv >>> (8 : Nat)).toNat ≤ (nPoolBv - cpoffBv).toNat := by
                              bv_omega
                            rw [hcarEq] at hsubLe
                            have hcPoolLe : csr.argPoolOff.toNat + csr.arity.toNat ≤
                                prob.pool.size := by bv_omega
                            refine wp_loop_inv (ts := [i64])
                              (fun (j, ()) ml =>
                                ml = mem ∧ j.toNat ≤ cw.selSyms.size ∧
                                (∀ k < j.toNat, ∃ asid,
                                  prob.pool[csr.argPoolOff.toNat + k]? = some asid ∧
                                  asid.toNat < prob.sorts.size ∧
                                  ∃ selId, cw.selSyms[k]? = some selId ∧
                                  (allDtSyms prob).count selId.toNat = 1 ∧
                                  ∃ selSr : SymRec, prob.syms[selId.toNat]? = some selSr ∧
                                    selSr.kind = .selSym ∧ selSr.arity = 1 ∧
                                    selSr.argPoolOff.toNat + 1 ≤ prob.pool.size ∧
                                    resolveSortList prob.sorts prob.pool selSr.argPoolOff.toNat 1 =
                                      some [.dt sr.a.toNat] ∧
                                    selSr.retSort = asid))
                              (fun (j, ()) _ => cw.selSyms.size - j.toNat)
                              (fun J hJ => ?_) (fun J (j, ()) ml hj ih => ?_)
                            · sym =>
                                fsteps
                                tactic => exact ⟨rfl, Nat.zero_le _, fun _ hk => by bv_omega⟩
                            · rcases hj with ⟨rfl, hjle, hprev⟩
                              sym =>
                                fsteps_nogrp
                                · ftactic =>
                                    have hjLt : j.toNat < cw.selSyms.size := by bv_omega
                                    have hdtIdx : cpos.toNat + 2 + j.toNat < prob.dtRaw.size := by
                                      omega
                                    sym =>
                                      fcall hRd32
                                      ftactic =>
                                        let asid := rd32Bs probBytes
                                          (prob.hdr.layout.poolOff +
                                            4 * (csr.argPoolOff.toNat + j.toNat))
                                        have hasidEq : (rd32Bv64 probBytes
                                            (poolOffBv + (cpoffBv + j) * 4).toNat).toNat =
                                            asid.toNat := by
                                          have ho : (poolOffBv + (cpoffBv + j) * 4).toNat =
                                              prob.hdr.layout.poolOff +
                                                4 * (csr.argPoolOff.toNat + j.toNat) := by
                                            bv_omega
                                          rw [rd32Bv64_toNat, ho]
                                        have hasidGet : prob.pool[csr.argPoolOff.toNat + j.toNat]? =
                                            some asid :=
                                          hv.pool_get (csr.argPoolOff.toNat + j.toNat) (by omega)
                                        generalize gas : rd32Bv64 probBytes
                                          (poolOffBv + (cpoffBv + j) * 4).toNat = argSidBv
                                        rw [gas] at hasidEq; clear gas
                                      fsteps_nogrp
                                      · tactic => exact hret0
                                      · fcall hRd32
                                        ftactic =>
                                          have hselGet : prob.dtRaw[cpos.toNat + 2 + j.toNat]? =
                                              cw.selSyms[j.toNat]? := hdtSels j.toNat hjLt
                                          have hselSome : cw.selSyms[j.toNat]? =
                                              some (cw.selSyms[j.toNat]'hjLt) :=
                                            Array.getElem?_eq_getElem hjLt
                                          let selId := cw.selSyms[j.toNat]'hjLt
                                          have hselEq : (rd32Bv64 probBytes
                                              (dtOff + (cpos + 2 + j) * 4).toNat).toNat =
                                              selId.toNat := by
                                            have ho : (dtOff + (cpos + 2 + j) * 4).toNat =
                                                prob.hdr.layout.dtOff +
                                                  4 * (cpos.toNat + 2 + j.toNat) := by bv_omega
                                            have hdt := hv.dt_get
                                              (cpos.toNat + 2 + j.toNat) hdtIdx
                                            rw [hselGet, hselSome, Option.some.injEq] at hdt
                                            rw [rd32Bv64_toNat, ho, ← hdt]
                                          generalize gsl : rd32Bv64 probBytes
                                            (dtOff + (cpos + 2 + j) * 4).toNat = selIdBv
                                          rw [gsl] at hselEq; clear gsl
                                        fsteps_nogrp
                                        · tactic => exact hret0
                                        · fcall hSymCnt
                                          rename_i sCnt hsCntOk
                                          fsteps_nogrp
                                          · tactic => exact hret0
                                          · ftactic =>
                                              have hasidLt : asid.toNat < prob.sorts.size := by
                                                bv_omega
                                              have hselLt : selId.toNat < prob.syms.size := by
                                                bv_omega
                                              have hselUniq :
                                                  (allDtSyms prob).count selId.toNat = 1 := by
                                                have h1 : sCnt = 1#64 := by assumption
                                                have hres := hsCntOk h1
                                                rwa [hselEq] at hres
                                              obtain ⟨selSr, hselSr, hselK, hselAr, hselRet,
                                                hselOff⟩ := hv.sym_get selId.toNat hselLt
                                            fcall hRd32
                                            fsteps_nogrp
                                            fcall hRd32
                                            fsteps_nogrp
                                            fcall hRd32
                                            ftactic =>
                                              have hskEq : (rd32Bv64 probBytes
                                                  (symOffBv + selIdBv * 16 + 4).toNat &&&
                                                  255#64).toNat = selSr.kind.toUInt8.toNat := by
                                                have ho : (symOffBv + selIdBv * 16 + 4).toNat =
                                                    prob.hdr.layout.symOff +
                                                      16 * selId.toNat + 4 := by bv_omega
                                                rw [rd32Bv64_and_255_toNat, ho, ← hselK]
                                              have hsarEq : (rd32Bv64 probBytes
                                                  (symOffBv + selIdBv * 16 + 4).toNat >>>
                                                  (8 : Nat)).toNat = selSr.arity.toNat := by
                                                have ho : (symOffBv + selIdBv * 16 + 4).toNat =
                                                    prob.hdr.layout.symOff +
                                                      16 * selId.toNat + 4 := by bv_omega
                                                have hsh : (rd32Bv64 probBytes
                                                    (symOffBv + selIdBv * 16 + 4).toNat >>>
                                                    (8 : Nat)).toNat =
                                                    ((rd32Bs probBytes
                                                      (symOffBv + selIdBv * 16 + 4).toNat) >>>
                                                      8).toNat := by
                                                  rw [BitVec.toNat_ushiftRight, rd32Bv64_toNat,
                                                      Nat.shiftRight_eq_div_pow,
                                                      UInt32.toNat_shiftRight,
                                                      show (8 : UInt32).toNat % 32 = 8 by decide,
                                                      Nat.shiftRight_eq_div_pow]
                                                rw [hsh, ho, ← hselAr]
                                              have hsretEq : (rd32Bv64 probBytes
                                                  (symOffBv + selIdBv * 16 + 8).toNat).toNat =
                                                  selSr.retSort.toNat := by
                                                have ho : (symOffBv + selIdBv * 16 + 8).toNat =
                                                    prob.hdr.layout.symOff +
                                                      16 * selId.toNat + 8 := by bv_omega
                                                rw [rd32Bv64_toNat, ho, ← hselRet]
                                              have hspoffEq : (rd32Bv64 probBytes
                                                  (symOffBv + selIdBv * 16 + 12).toNat).toNat =
                                                  selSr.argPoolOff.toNat := by
                                                have ho : (symOffBv + selIdBv * 16 + 12).toNat =
                                                    prob.hdr.layout.symOff +
                                                      16 * selId.toNat + 12 := by bv_omega
                                                rw [rd32Bv64_toNat, ho, ← hselOff]
                                              generalize gsw1 : rd32Bv64 probBytes
                                                (symOffBv + selIdBv * 16 + 4).toNat = sw1Bv
                                              generalize gsret : rd32Bv64 probBytes
                                                (symOffBv + selIdBv * 16 + 8).toNat = sretBv
                                              generalize gspo : rd32Bv64 probBytes
                                                (symOffBv + selIdBv * 16 + 12).toNat = spoffBv
                                              rw [gsw1] at hskEq hsarEq; rw [gsret] at hsretEq
                                              rw [gspo] at hspoffEq
                                              clear gsw1 gsret gspo
                                            fsteps_nogrp
                                            · tactic => exact hret0
                                            · tactic => exact hret0
                                            · tactic => exact hret0
                                            · ftactic =>
                                                have hspoffLt : selSr.argPoolOff.toNat <
                                                    prob.pool.size := by bv_omega
                                              fcall hRd32
                                              ftactic =>
                                                let domSid := rd32Bs probBytes
                                                  (prob.hdr.layout.poolOff +
                                                    4 * selSr.argPoolOff.toNat)
                                                have hdomGet : prob.pool[selSr.argPoolOff.toNat]? =
                                                    some domSid :=
                                                  hv.pool_get selSr.argPoolOff.toNat hspoffLt
                                                have hdomEq : (rd32Bv64 probBytes
                                                    (poolOffBv + spoffBv * 4).toNat).toNat =
                                                    domSid.toNat := by
                                                  have ho : (poolOffBv + spoffBv * 4).toNat =
                                                      prob.hdr.layout.poolOff +
                                                        4 * selSr.argPoolOff.toNat := by bv_omega
                                                  rw [rd32Bv64_toNat, ho]
                                                generalize gdom : rd32Bv64 probBytes
                                                  (poolOffBv + spoffBv * 4).toNat = domSidBv
                                                rw [gdom] at hdomEq; clear gdom
                                              fsteps_nogrp
                                              · tactic => exact hret0
                                              · ftactic =>
                                                  have hdomLt : domSid.toNat < prob.sorts.size := by
                                                    bv_omega
                                                  obtain ⟨dsr, hdsr, hdsrK, hdsrA⟩ :=
                                                    hv.sort_get domSid.toNat hdomLt
                                                fcall hRd32
                                                ftactic =>
                                                  have hdskEq : (rd32Bv64 probBytes
                                                      (sortOffBv + domSidBv * 16 + 4).toNat).toNat =
                                                      dsr.kind.toUInt32.toNat := by
                                                    have ho :
                                                        (sortOffBv + domSidBv * 16 + 4).toNat =
                                                        prob.hdr.layout.sortOff +
                                                          16 * domSid.toNat + 4 := by bv_omega
                                                    rw [rd32Bv64_toNat, ho, ← hdsrK]
                                                  generalize gdsk : rd32Bv64 probBytes
                                                    (sortOffBv + domSidBv * 16 + 4).toNat = dskBv
                                                  rw [gdsk] at hdskEq; clear gdsk
                                                fsteps_nogrp
                                                · tactic => exact hret0
                                                · fcall hRd32
                                                  ftactic =>
                                                    have hdsaEq : (rd32Bv64 probBytes
                                                        (sortOffBv + domSidBv * 16 + 8).toNat).toNat
                                                        = dsr.a.toNat := by
                                                      have ho :
                                                          (sortOffBv + domSidBv * 16 + 8).toNat =
                                                          prob.hdr.layout.sortOff +
                                                            16 * domSid.toNat + 8 := by bv_omega
                                                      rw [rd32Bv64_toNat, ho, ← hdsrA]
                                                    generalize gdsa : rd32Bv64 probBytes
                                                      (sortOffBv + domSidBv * 16 + 8).toNat = dsaBv
                                                    rw [gdsa] at hdsaEq; clear gdsa
                                                  fsteps
                                                  · tactic => exact hret0
                                                  · tactic => exact hret0
                                                  · tactic => bv_omega
                                                  · tactic =>
                                                      have hj1 : (j + 1).toNat = j.toNat + 1 := by
                                                        bv_omega
                                                      refine ⟨rfl, by omega, fun k hk => ?_⟩
                                                      rw [hj1] at hk
                                                      by_cases hkj : k < j.toNat
                                                      · exact hprev k hkj
                                                      · have hkeq : k = j.toNat := by omega
                                                        subst hkeq
                                                        have hdsrKind : dsr.kind = .dt :=
                                                          sortKind_eq_dt (by bv_omega)
                                                        have hdsrAEq : dsr.a.toNat = sr.a.toNat :=
                                                          by bv_omega
                                                        have hdomRes : resolveSortList prob.sorts
                                                            prob.pool selSr.argPoolOff.toNat 1 =
                                                            some [.dt sr.a.toNat] := by
                                                          unfold resolveSortList
                                                          simp only [Option.bind_eq_bind, hdomGet,
                                                            resolveSort_kind_dt hdsr hdsrKind,
                                                            hdsrAEq, Option.bind_some]
                                                          rfl
                                                        have hselKind : selSr.kind = .selSym :=
                                                          symKind_sel_of_toNat (by bv_omega)
                                                        have hselAr1 : selSr.arity = 1 := by
                                                          apply UInt32.eq_of_toBitVec_eq
                                                          apply BitVec.eq_of_toNat_eq
                                                          have h1 : sw1Bv >>> (8 : Nat) = 1#64 :=
                                                            by assumption
                                                          have h2 := congrArg BitVec.toNat h1
                                                          rw [hsarEq] at h2; exact h2
                                                        have hselRetEq : selSr.retSort = asid := by
                                                          apply UInt32.eq_of_toBitVec_eq
                                                          apply BitVec.eq_of_toNat_eq
                                                          have h1 : sretBv = argSidBv :=
                                                            by assumption
                                                          have h2 := congrArg BitVec.toNat h1
                                                          rw [hsretEq, hasidEq] at h2; exact h2
                                                        exact ⟨asid, hasidGet, hasidLt, selId,
                                                          hselSome, hselUniq, selSr, hselSr,
                                                          hselKind, hselAr1, by omega, hdomRes,
                                                          hselRetEq⟩
                                · tactic =>
                                    apply hQ 1#64 (Or.inr rfl); intro _
                                    have hjEq : j.toNat = cw.selSyms.size := by bv_omega
                                    rw [hjEq] at hprev
                                    exact dt_validate_ctor_done hwf hcsr hcsrKind hcsrRetEq
                                      hcsrArEq hcPoolLe hcsymUniq hprev

private theorem sortKind_eq_array {k : SortKind} (h : k.toUInt32.toNat = 4) : k = .array := by
  cases k <;> simp [SortKind.toUInt32] at h ⊢

private theorem resolveSort_array_step {sorts : Array SortRec} {sid : Nat} {sr : SortRec}
    {σ : SmtSort}
    (hsr : sorts[sid]? = some sr) (hk : sr.kind = .array) (hres : resolveSort sorts sid = some σ) :
    sr.b.toNat < sid ∧ ∃ si se, σ = .array si se ∧ resolveSort sorts sr.b.toNat = some se := by
  unfold resolveSort at hres
  simp only [hsr, hk, Option.bind_eq_bind] at hres
  split at hres
  · split at hres
    · rename_i hltA hltB
      cases h1 : resolveSort sorts sr.a.toNat with
      | none => rw [h1] at hres; cases hres
      | some si =>
        rw [h1] at hres; simp only [Option.bind_some] at hres
        cases h2 : resolveSort sorts sr.b.toNat with
        | none => rw [h2] at hres; cases hres
        | some se =>
          rw [h2] at hres; simp only [Option.bind_some, Option.some.injEq] at hres
          exact ⟨hltB, si, se, hres.symm, rfl⟩
    · cases hres
  · cases hres

private theorem sortInhabitedWith_nonArray_nonDt {sorts : Array SortRec} {declared inhab : List Nat}
    {sid : Nat} {sr : SortRec} {σ : SmtSort}
    (hsr : sorts[sid]? = some sr) (hna : sr.kind ≠ .array) (hnd : sr.kind ≠ .dt)
    (hres : resolveSort sorts sid = some σ) :
    sortInhabitedWith declared inhab σ = true := by
  unfold resolveSort at hres
  simp only [hsr] at hres
  cases hk : sr.kind <;> simp only [hk] at hres hna hnd
  · cases hres; rfl
  · cases hres; rfl
  · cases hres; rfl
  · split at hres
    · cases hres; rfl
    · cases hres
  · exact absurd rfl hna
  · cases hres; rfl
  · split at hres
    · cases h1 : resolveSort sorts sr.a.toNat with
      | none => rw [h1] at hres; cases hres
      | some se => rw [h1] at hres; simp at hres; subst hres; rfl
    · cases hres
  · cases hres; rfl
  · cases hres; rfl
  · exact absurd rfl hnd

/-- `sc_dt_sort_inhab` satisfies `scDtSortInhabSpec`. -/
theorem sc_dt_sort_inhab_wp (Γ : Env)
    (hRd32 : Γ.Has "sc_rd32" scRd32Spec)
    (hHas : Γ.Has "sc_dt_has_dtid" scDtHasDtidSpec) :
    ∀ xs m Q X, scDtSortInhabSpec xs m Q X → Func.wp Γ sc_dt_sort_inhab_body xs m Q X := by
  rintro ⟨probPtr, sortOff, dtOff, nDt, sid, inhabMask, ⟨⟩⟩ mem Q X
    ⟨prob, probBytes, declared, inhab, R, hm, hprob, hwf, hso, hdo, hndt,
      hsidLt, hdtsLe, hdecl, hinhab, hQ⟩
  have hv := ProbWireView.of_decode hprob
  have hret0 : Q (0#64, ()) mem := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  have hlen60 := hv.len_lt; have hsb := hv.sort_bound
  obtain ⟨sr0, hsr0, hsr0K, _⟩ := hv.sort_get sid.toNat hsidLt
  unfold Func.wp sc_dt_sort_inhab_body
  sym =>
    fsteps_nogrp
    fcall hRd32
    ftactic =>
      have hk0Eq : (rd32Bv64 probBytes (sortOff + sid * 16 + 4).toNat).toNat =
          sr0.kind.toUInt32.toNat := by
        have ho : (sortOff + sid * 16 + 4).toNat =
            prob.hdr.layout.sortOff + 16 * sid.toNat + 4 := by bv_omega
        rw [rd32Bv64_toNat, ho, ← hsr0K]
      generalize gk0 : rd32Bv64 probBytes (sortOff + sid * 16 + 4).toNat = k0Bv
      rw [gk0] at hk0Eq; clear gk0
      sym =>
        fsteps_nogrp
        ftactic =>
          refine wp_loop_inv (ts := [i64, i64])
            (fun (s, k, ()) ml =>
              ml = mem ∧ s.toNat < prob.sorts.size ∧
              (∃ sr, prob.sorts[s.toNat]? = some sr ∧ k.toNat = sr.kind.toUInt32.toNat) ∧
              (∀ σ', resolveSort prob.sorts s.toNat = some σ' →
                sortInhabitedWith declared inhab σ' = true →
                ∀ σ, resolveSort prob.sorts sid.toNat = some σ →
                  sortInhabitedWith declared inhab σ = true))
            (fun (s, _, ()) _ => s.toNat)
            (fun J hJ => ?_) (fun J (s, k, ()) ml hs ih => ?_)
          · sym =>
              fsteps
              tactic => exact ⟨rfl, hsidLt, ⟨sr0, hsr0, hk0Eq⟩, fun _ h1 h2 _ h3 => by
                rw [h1, Option.some.injEq] at h3; subst h3; exact h2⟩
          · rcases hs with ⟨rfl, hsLt, ⟨sr, hsr, hkEq⟩, himp⟩
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hkArr : sr.kind = .array := sortKind_eq_array (by bv_omega)
                  obtain ⟨sr', hsr', hsrB⟩ := probSort_get_b hprob hsLt
                  rw [hsr, Option.some.injEq] at hsr'; subst hsr'
                  obtain ⟨σs, hσs, _⟩ := resolveSort_of_dagWf (dag := probToDag prob) hwf hsLt
                  dsimp only [probToDag] at hσs
                  obtain ⟨hbLt, si, se, hσArr, hse⟩ := resolveSort_array_step hsr hkArr hσs
                  have hbLtSz : sr.b.toNat < prob.sorts.size := Nat.lt_trans hbLt hsLt
                  obtain ⟨srb, hsrb, hsrbK, _⟩ := hv.sort_get sr.b.toNat hbLtSz
                  sym =>
                    fcall hRd32
                    fsteps_nogrp
                    ftactic =>
                      have hbEq : (rd32Bv64 probBytes (sortOff + s * 16 + 12).toNat).toNat =
                          sr.b.toNat := by
                        have ho : (sortOff + s * 16 + 12).toNat =
                            prob.hdr.layout.sortOff + 16 * s.toNat + 12 := by bv_omega
                        rw [rd32Bv64_toNat, ho, ← hsrB]
                      generalize gb : rd32Bv64 probBytes (sortOff + s * 16 + 12).toNat = s'Bv
                      rw [gb] at hbEq; clear gb
                      sym =>
                        fcall hRd32
                        fsteps
                        · tactic => bv_omega
                        · tactic =>
                            have hkbEq :
                                (rd32Bv64 probBytes (sortOff + s'Bv * 16 + 4).toNat).toNat =
                                srb.kind.toUInt32.toNat := by
                              have ho : (sortOff + s'Bv * 16 + 4).toNat =
                                  prob.hdr.layout.sortOff + 16 * sr.b.toNat + 4 := by bv_omega
                              rw [rd32Bv64_toNat, ho, ← hsrbK]
                            refine ⟨rfl, by omega, ⟨srb, by rwa [hbEq], hkbEq⟩,
                              fun σ' hσ' hinh' => ?_⟩
                            apply himp (.array si se) (hσArr ▸ hσs)
                            rw [hbEq, hse, Option.some.injEq] at hσ'; subst hσ'
                            exact hinh'
              · tactic =>
                  apply hQ 1#64 (Or.inr rfl); intro _ σ hσ
                  obtain ⟨σs, hσs, _⟩ := resolveSort_of_dagWf (dag := probToDag prob) hwf hsLt
                  dsimp only [probToDag] at hσs
                  have hna : sr.kind ≠ .array := by
                    intro h; have hne : ¬ k = 4#64 := by assumption
                    apply hne; apply BitVec.eq_of_toNat_eq; rw [hkEq, h]; rfl
                  have hnd : sr.kind ≠ .dt := by
                    intro h; have hne : ¬ k = 9#64 := by assumption
                    apply hne; apply BitVec.eq_of_toNat_eq; rw [hkEq, h]; rfl
                  exact himp σs hσs (sortInhabitedWith_nonArray_nonDt hsr hna hnd hσs) σ hσ
              · ftactic =>
                  have hkDt : sr.kind = .dt := sortKind_eq_dt (by bv_omega)
                  obtain ⟨sr', hsr', _, hsrA⟩ := hv.sort_get s.toNat hsLt
                  rw [hsr, Option.some.injEq] at hsr'; subst hsr'
                  sym =>
                    fcall hRd32
                    fsteps_nogrp
                    fcall hHas
                    rename_i k1 hk1Zero hk1Pos
                    fsteps
                    · tactic => exact hret0
                    · tactic =>
                        have hbit : (((inhabMask >>> ((k1 - 1).toNat % 64)) &&& 1#64) = 0#64 ∨
                            ((inhabMask >>> ((k1 - 1).toNat % 64)) &&& 1#64) = 1#64) := by
                          have hlt :
                              ((inhabMask >>> ((k1 - 1).toNat % 64)) &&& 1#64).toNat < 2 := by
                            rw [BitVec.toNat_and,
                              show (1#64 : BitVec 64).toNat = 2 ^ 1 - 1 by decide,
                              Nat.and_two_pow_sub_one_eq_mod]; omega
                          cases hv0 : ((inhabMask >>> ((k1 - 1).toNat % 64)) &&& 1#64).toNat with
                          | zero => left; apply BitVec.eq_of_toNat_eq; exact hv0
                          | succ n =>
                            right; apply BitVec.eq_of_toNat_eq
                            have : n = 0 := by omega
                            subst this; exact hv0
                        apply hQ _ hbit
                        intro h1 σ hσ
                        have hk1Ne : k1 ≠ 0#64 := by assumption
                        obtain ⟨d, hdLt, hk1Eq, dw, srD, hdwGet, hsrD, hsrDK, hsrDA, _⟩ :=
                          hk1Pos hk1Ne
                        have hdtiEq : (rd32Bv64 probBytes (sortOff + s * 16 + 8).toNat).toNat =
                            sr.a.toNat := by
                          have ho : (sortOff + s * 16 + 8).toNat =
                              prob.hdr.layout.sortOff + 16 * s.toNat + 8 := by bv_omega
                          rw [rd32Bv64_toNat, ho, ← hsrA]
                        rw [hdtiEq] at hsrDA
                        have hkm1 : (k1 - 1).toNat % 64 = d := by
                          have hkm1' : (k1 - 1).toNat = d := by bv_omega
                          rw [hkm1', Nat.mod_eq_of_lt (by omega)]
                        have hshEq : inhabMask >>> ((k1 - 1).toNat % 64) =
                            inhabMask >>> BitVec.ofNat 64 d := by
                          rw [hkm1, BitVec.ushiftRight_eq', BitVec.toNat_ofNat,
                            Nat.mod_eq_of_lt (by omega)]
                        rw [hshEq] at h1
                        obtain ⟨dw', srD', hdwGet', hsrD', _, hinInhab⟩ := hinhab d hdLt h1
                        rw [hdwGet, Option.some.injEq] at hdwGet'; subst hdwGet'
                        rw [hsrD, Option.some.injEq] at hsrD'; subst hsrD'
                        have hinDecl : srD.a.toNat ∈ declared :=
                          hdecl d hdLt dw srD hdwGet hsrD hsrDK
                        have hresS : resolveSort prob.sorts s.toNat = some (.dt sr.a.toNat) :=
                          resolveSort_kind_dt hsr hkDt
                        apply himp (.dt sr.a.toNat) hresS _ σ hσ
                        rw [← hsrDA]
                        simp only [sortInhabitedWith, Bool.and_eq_true, List.contains_iff_mem]
                        exact ⟨hinDecl, hinInhab⟩

/-- `sc_dt_ctor_inhab` satisfies `scDtCtorInhabSpec`. -/
theorem sc_dt_ctor_inhab_wp (Γ : Env)
    (hRd32 : Γ.Has "sc_rd32" scRd32Spec)
    (hProbSec : Γ.Has "sc_prob_section_off" scProbSectionOffSpec)
    (hSortInhab : Γ.Has "sc_dt_sort_inhab" scDtSortInhabSpec) :
    ∀ xs m Q X, scDtCtorInhabSpec xs m Q X → Func.wp Γ sc_dt_ctor_inhab_body xs m Q X := by
  rintro ⟨probPtr, sortOff, dtOff, nDt, csym, inhabMask, ⟨⟩⟩ mem Q X
    ⟨prob, probBytes, sym, declared, inhab, R, hm, hprob, hwf, hso, hdo, hndt,
      hsym, hpoolLe, hallArgs, hdtsLe, hdecl, hinhab, hQ⟩
  have hv := ProbWireView.of_decode hprob
  have hret0 : Q (0#64, ()) mem := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  have hlen60 := hv.len_lt; have hlen64 := hv.len_64
  have hymb := hv.sym_bound; have hpb := hv.pool_bound
  have hcsymLt : csym.toNat < prob.syms.size := by
    cases Nat.lt_or_ge csym.toNat prob.syms.size with
    | inl h => exact h
    | inr h => rw [Array.getElem?_eq_none h] at hsym; cases hsym
  obtain ⟨sym', hsym', _, hsymAr, _, hsymOff⟩ := hv.sym_get csym.toNat hcsymLt
  rw [hsym, Option.some.injEq] at hsym'; subst hsym'
  unfold Func.wp sc_dt_ctor_inhab_body
  sym =>
    fsteps_nogrp
    fcall hProbSec
    fsteps_nogrp
    fcall hProbSec
    ftactic =>
      have hsymOffEq : (BitVec.ofNat 64 (probSecOff (probHdrFromBs probBytes).layout
          (1 : BitVec 64).toNat)).toNat = prob.hdr.layout.symOff := by
        rw [hv.hdr_eq]; change (BitVec.ofNat 64 prob.hdr.layout.symOff).toNat = _
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hpoolOffEq : (BitVec.ofNat 64 (probSecOff (probHdrFromBs probBytes).layout
          (3 : BitVec 64).toNat)).toNat = prob.hdr.layout.poolOff := by
        rw [hv.hdr_eq]; change (BitVec.ofNat 64 prob.hdr.layout.poolOff).toNat = _
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      generalize gyo : BitVec.ofNat 64
        (probSecOff (probHdrFromBs probBytes).layout (1 : BitVec 64).toNat) = symOffBv
      generalize gpo : BitVec.ofNat 64
        (probSecOff (probHdrFromBs probBytes).layout (3 : BitVec 64).toNat) = poolOffBv
      rw [gyo] at hsymOffEq; rw [gpo] at hpoolOffEq; clear gyo gpo
      sym =>
        fsteps_nogrp
        fcall hRd32
        fsteps_nogrp
        fcall hRd32
        ftactic =>
          have hsarEq : (rd32Bv64 probBytes (symOffBv + csym * 16 + 4).toNat >>>
              (8 : Nat)).toNat = sym.arity.toNat := by
            have ho : (symOffBv + csym * 16 + 4).toNat =
                prob.hdr.layout.symOff + 16 * csym.toNat + 4 := by bv_omega
            have hsh : (rd32Bv64 probBytes (symOffBv + csym * 16 + 4).toNat >>>
                (8 : Nat)).toNat =
                ((rd32Bs probBytes (symOffBv + csym * 16 + 4).toNat) >>> 8).toNat := by
              rw [BitVec.toNat_ushiftRight, rd32Bv64_toNat, Nat.shiftRight_eq_div_pow,
                  UInt32.toNat_shiftRight, show (8 : UInt32).toNat % 32 = 8 by decide,
                  Nat.shiftRight_eq_div_pow]
            rw [hsh, ho, ← hsymAr]
          have hspoffEq : (rd32Bv64 probBytes (symOffBv + csym * 16 + 12).toNat).toNat =
              sym.argPoolOff.toNat := by
            have ho : (symOffBv + csym * 16 + 12).toNat =
                prob.hdr.layout.symOff + 16 * csym.toNat + 12 := by bv_omega
            rw [rd32Bv64_toNat, ho, ← hsymOff]
          generalize gsar :
            rd32Bv64 probBytes (symOffBv + csym * 16 + 4).toNat >>> (8 : Nat) = sarBv
          generalize gspo : rd32Bv64 probBytes (symOffBv + csym * 16 + 12).toNat = spoffBv
          rw [gsar] at hsarEq; rw [gspo] at hspoffEq; clear gsar gspo
          sym =>
            fsteps_nogrp
            ftactic =>
              refine wp_loop_inv (ts := [i64])
                (fun (j, ()) ml =>
                  ml = mem ∧ j.toNat ≤ sym.arity.toNat ∧
                  ∀ k < j.toNat, ∀ asid σ,
                    prob.pool[sym.argPoolOff.toNat + k]? = some asid →
                    resolveSort prob.sorts asid.toNat = some σ →
                    sortInhabitedWith declared inhab σ = true)
                (fun (j, ()) _ => sym.arity.toNat - j.toNat)
                (fun J hJ => ?_) (fun J (j, ()) ml hj ih => ?_)
              · sym =>
                  fsteps
                  tactic => exact ⟨rfl, Nat.zero_le _, fun _ hk => by bv_omega⟩
              · rcases hj with ⟨rfl, hjle, hprev⟩
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hjLt : j.toNat < sym.arity.toNat := by bv_omega
                      obtain ⟨asid, hasidGet, hasidLt⟩ := hallArgs j.toNat hjLt
                      sym =>
                        fcall hRd32
                        ftactic =>
                          have hasidEq : (rd32Bv64 probBytes
                              (poolOffBv + (spoffBv + j) * 4).toNat).toNat = asid.toNat := by
                            have ho : (poolOffBv + (spoffBv + j) * 4).toNat =
                                prob.hdr.layout.poolOff + 4 * (sym.argPoolOff.toNat + j.toNat) := by
                              bv_omega
                            have hp := hv.pool_get (sym.argPoolOff.toNat + j.toNat) (by omega)
                            rw [hasidGet, Option.some.injEq] at hp
                            rw [rd32Bv64_toNat, ho, ← hp]
                          generalize gas : rd32Bv64 probBytes
                            (poolOffBv + (spoffBv + j) * 4).toNat = argSidBv
                          rw [gas] at hasidEq; clear gas
                          sym =>
                            fcall hSortInhab
                            rename_i rcI hI01 hIOk
                            fsteps
                            · tactic => exact hret0
                            · tactic => bv_omega
                            · tactic =>
                                have h1 : rcI = 1#64 := by
                                  rcases hI01 with h0 | h1
                                  · exfalso
                                    have hne : ¬ rcI = 0#64 := by assumption
                                    exact hne h0
                                  · exact h1
                                have hj1 : (j + 1).toNat = j.toNat + 1 := by bv_omega
                                refine ⟨rfl, by omega, fun k hk asid' σ hasid' hσ => ?_⟩
                                rw [hj1] at hk
                                by_cases hkj : k < j.toNat
                                · exact hprev k hkj asid' σ hasid' hσ
                                · have hkeq : k = j.toNat := by omega
                                  subst hkeq
                                  rw [hasidGet, Option.some.injEq] at hasid'; subst hasid'
                                  exact hIOk h1 σ (by rwa [hasidEq])
                  · tactic =>
                      apply hQ 1#64 (Or.inr rfl); intro _ argSorts hresList
                      have hjEq : j.toNat = sym.arity.toNat := by bv_omega
                      rw [hjEq] at hprev
                      obtain ⟨argSorts', hresList', hlenAs, hgetAs⟩ :=
                        resolveSortList_of_valid (dag := probToDag prob) hwf
                          sym.argPoolOff.toNat sym.arity.toNat hpoolLe hallArgs
                      dsimp only [probToDag] at hresList' hgetAs
                      rw [hresList, Option.some.injEq] at hresList'; subst hresList'
                      rw [List.all_eq_true]
                      intro σ hσMem
                      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hσMem
                      obtain ⟨asid, hasidGet, hresAs⟩ := hgetAs k (by omega)
                      exact hprev k (by omega) asid _ hasidGet hresAs

end

end LeanQbe.T.Examples.Sundance.Proofs.Check
