/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_bsearch_u64
public import LeanQbe.T.Examples.Kissat.Src.Congruence
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Examples.Kissat.Proofs.Lib.KissatBvKit

/-!
# WP Soundness Proof for `kissat_congruence_bsearch_u64`
(`Proofs.Congruence.kissat_congruence_bsearch_u64`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true
set_option framecalc.rankHyps true

namespace LeanQbe.T.Examples.Kissat.Proofs.Congruence

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec.Congruence
open LeanQbe.T.Examples.Kissat.Src.Congruence

/-- Canonical WP soundness proof for `kissat_congruence_bsearch_u64`. -/
public theorem kissat_congruence_bsearch_u64_wp (Γ : Env) :
    ∀ a m Q X, congBsearchU64Spec a m Q X →
      Func.wp Γ kissat_congruence_bsearch_u64_body a m Q X := by
  rintro ⟨a, lo, hi, key, ⟨⟩⟩ m0 Q X ⟨xs, R, hlo, hhi, hlen, hsorted, hm0, hQ⟩
  unfold Func.wp kissat_congruence_bsearch_u64_body
  refine wp_while_state (ts := [i64, i64]) (α := BitVec 64 × BitVec 64)
    (fun (l, r) => (l, r, ())) (fun (l, r) => r.toNat - l.toNat)
    (fun (l, r) mg => mg = m0 ∧
      lo.toNat ≤ l.toNat ∧ l.toNat ≤ r.toNat ∧ r.toNat ≤ hi.toNat ∧
      (∀ idx, lo.toNat ≤ idx → idx < hi.toNat → xs[idx]? = some key →
        l.toNat ≤ idx ∧ idx < r.toNat))
    ?_ ?_
  · intro J hJ
    sym =>
      fsteps
      ftactic => exact hJ (lo, hi) m0 ⟨rfl, Nat.le_refl _, hlo, Nat.le_refl _,
        fun _ h1 h2 _ => ⟨h1, h2⟩⟩
  · rintro J ⟨lo', hi'⟩ mg ⟨rfl, h1, h2, h3, hcontain⟩ ih
    rw [Blocks.get_here]; dsimp only
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hlo_hi : lo'.toNat < hi'.toNat := by assumption
          have hmid_eq : xs[lo'.toNat + (hi'.toNat - lo'.toNat) / 2] = key := by assumption
          refine ⟨fun _ => ?_, fun _ => rfl⟩
          refine ⟨lo'.toNat + (hi'.toNat - lo'.toNat) / 2, by omega, by omega, ?_⟩
          rw [List.getElem?_eq_getElem (by omega), hmid_eq]
      · ftactic =>
          have hlo_hi : lo'.toNat < hi'.toNat := by assumption
          have hmid_ne : xs[lo'.toNat + (hi'.toNat - lo'.toNat) / 2] ≠ key := by assumption
          refine wp_join_state_pure (ts := [i64, i64]) (α := BitVec 64 × BitVec 64)
            (fun (l, r) => (l, r, ()))
            (fun (l, r) => r.toNat - l.toNat < hi'.toNat - lo'.toNat ∧
              lo.toNat ≤ l.toNat ∧ l.toNat ≤ r.toNat ∧ r.toNat ≤ hi.toNat ∧
              (∀ idx, lo.toNat ≤ idx → idx < hi.toNat → xs[idx]? = some key →
                l.toNat ≤ idx ∧ idx < r.toNat))
            ?_ ?_
          · rintro _ ⟨l2, r2⟩ ⟨hdec, hI⟩
            rw [Blocks.get_here]; dsimp only
            exact ih (l2, r2) mg hdec ⟨rfl, hI⟩
          · intro Js hJs
            have hdiff : (lo' + (hi' - lo') >>> (1 : Nat)).toNat =
                lo'.toNat + (hi'.toNat - lo'.toNat) / 2 := by
              have hsub : (hi' - lo').toNat = hi'.toNat - lo'.toNat := by
                rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega))]
              have hsh : ((hi' - lo') >>> (1 : Nat)).toNat = (hi'.toNat - lo'.toNat) / 2 := by
                rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hsub, Nat.pow_one]
              rw [BitVec.toNat_add, hsh, Nat.mod_eq_of_lt (by omega)]
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hlt_key : xs[lo'.toNat + (hi'.toNat - lo'.toNat) / 2]'(by omega) < key :=
                    BitVec.lt_def.mpr ‹_›
                  have hmid1 : (lo' + (hi' - lo') >>> (1 : Nat) + 1#64).toNat =
                      lo'.toNat + (hi'.toNat - lo'.toNat) / 2 + 1 := by bv_alg
                  refine hJs (lo' + (hi' - lo') >>> (1 : Nat) + 1#64, hi')
                    ⟨by omega, by omega, by omega, h3, fun idx hi1 hi2 hkey => ?_⟩
                  have ⟨_, hh⟩ := hcontain idx hi1 hi2 hkey
                  refine ⟨?_, hh⟩
                  exact Classical.byContradiction fun hlt => by
                    have hle : idx ≤ lo'.toNat + (hi'.toNat - lo'.toNat) / 2 := by omega
                    have hso := hsorted idx (lo'.toNat + (hi'.toNat - lo'.toNat) / 2)
                      hi1 hle (by omega)
                    rw [hkey, Option.getD_some,
                      List.getElem?_eq_getElem (by omega :
                        lo'.toNat + (hi'.toNat - lo'.toNat) / 2 < xs.length),
                      Option.getD_some] at hso
                    have hso_n := BitVec.le_def.mp hso
                    have hlt_n := BitVec.lt_def.mp hlt_key
                    omega
              · ftactic =>
                  have hle_key :
                      key.toNat ≤
                        (xs[lo'.toNat + (hi'.toNat - lo'.toNat) / 2]'(by omega)).toNat := by
                    assumption
                  refine hJs (lo', lo' + (hi' - lo') >>> (1 : Nat))
                    ⟨by omega, h1, by omega, by omega, fun idx hi1 hi2 hkey => ?_⟩
                  have ⟨hl, _⟩ := hcontain idx hi1 hi2 hkey
                  refine ⟨hl, ?_⟩
                  exact Classical.byContradiction fun hlt => by
                    have hle : lo'.toNat + (hi'.toNat - lo'.toNat) / 2 ≤ idx := by omega
                    have hso := hsorted (lo'.toNat + (hi'.toNat - lo'.toNat) / 2) idx
                      (by omega) hle (by omega)
                    rw [hkey, Option.getD_some,
                      List.getElem?_eq_getElem (by omega :
                        lo'.toNat + (hi'.toNat - lo'.toNat) / 2 < xs.length),
                      Option.getD_some] at hso
                    have hkey_lt :
                        key < xs[lo'.toNat + (hi'.toNat - lo'.toNat) / 2]'(by omega) :=
                      BitVec.lt_def.mpr (Nat.lt_of_le_of_ne hle_key
                        fun he => hmid_ne (BitVec.eq_of_toNat_eq he.symm))
                    have hso_n := BitVec.le_def.mp hso
                    have hlt_n := BitVec.lt_def.mp hkey_lt
                    omega
      · ftactic =>
          exact ⟨fun h => Bool.noConfusion h,
            fun ⟨idx, hi1, hi2, hkey⟩ => by have := hcontain idx hi1 hi2 hkey; omega⟩

end LeanQbe.T.Examples.Kissat.Proofs.Congruence
