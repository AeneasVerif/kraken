/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Gates
public import LeanQbe.T.Examples.Kissat.Spec.Gates.kissat_xor_gate_pattern
public import LeanQbe.T.Examples.Kissat.Proofs.Gates.Basic
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Array
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# FrameCalc WP Proof of `kissat_xor_gate_pattern`
(`Proofs.Gates.kissat_xor_gate_pattern`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Gates

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Src.Gates
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Gates

public theorem kissat_xor_gate_pattern_wp (Γ : Env) :
    ∀ a m Q X, xorGatePatternSpec a m Q X →
      Func.wp Γ kissat_xor_gate_pattern_body a m Q X := by
  intro (hp, v_lit, cr, k, ()) m0 Q X ⟨h, ar, vals, lm, nv, R, hvals, hlm, hcl, hk1, hk4, hm0, hQ⟩
  have ⟨hcr2_lt, hsz_eq⟩ := gateClauseOk_sz_lt hcl
  have hcr2_nat : (cr.toNat + 2) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4 = cr.toNat + 2 := by
    have := cr.isLt; omega
  let sz : BitVec 32 := ar[cr.toNat + 2]'hcr2_lt
  have hsz_nat : sz.toNat = (ar[cr.toNat + 2]?.getD 0#32).toNat := hsz_eq
  unfold Func.wp kissat_xor_gate_pattern_body
  sym =>
    fsteps_nogrp
    ftactic => (
      refine wp_loop_group (ts := [i32, i32, i32])
        (fun rem (pat, seen, i, ()) mi =>
          mi = m0 ∧ i.toNat ≤ sz.toNat ∧ rem = sz.toNat - i.toNat ∧ pat.toNat < 16)
        ?_ ?_
      · rintro L rem ⟨pat, seen, i, ⟨⟩⟩ mi hL ⟨rfl, hi_le, rfl, hpat_lt⟩
        sym =>
          fsteps_nogrp
          · ftactic => (
              have hi_lt : i.toNat < sz.toNat := by
                have hc' : i.toNat <
                    ar[(cr.toNat + 2) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4].toNat := by
                  assumption
                simpa only [sz, hcr2_nat] using hc'
              have ⟨hcri_lt, hli_lt⟩ := gateClauseOk_lit_lt hcl (i := i) (by omega)
              have hi1 : (i + 1#32).toNat = i.toNat + 1 := by
                rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
                  Nat.mod_eq_of_lt (by have := sz.isLt; omega)]
              sym =>
                fsteps_nogrp
                ftactic => (
                  refine wp_join_state_pure (ts := [i32, i32])
                    (α := BitVec 32 × BitVec 32)
                    (fun x => (x.1, x.2, ())) (fun x => x.1.toNat < 16) ?_ ?_
                  · rintro _ ⟨pat', seen'⟩ hpat'
                    rw [Blocks.get_here]; dsimp only
                    sym =>
                      fsteps
                      ftactic => (
                        exact hL (sz.toNat - (i + 1#32).toNat)
                          (pat', seen', i + 1#32, ()) mi (by omega) ⟨rfl, by omega, rfl, hpat'⟩)
                  · intro J hJ
                    sym =>
                      fsteps_nogrp
                      · ftactic => exact Or.inl rfl
                      · ftactic => (
                          refine wp_join_state_pure (ts := [i32, i32])
                            (α := BitVec 32 × BitVec 32)
                            (fun x => (x.1, x.2, ())) (fun x => x.1.toNat < 16) ?_ ?_
                          · rintro _ ⟨pat', seen'⟩ hp'
                            rw [Blocks.get_here]; dsimp only
                            simp only [wp_jump]
                            exact hJ (pat', seen') hp'
                          · intro _ hJi
                            sym =>
                              fsteps_nogrp
                              · ftactic => exact Or.inl rfl
                              · ftactic => exact Or.inl rfl
                              · ftactic => exact Or.inl rfl
                              · ftactic => (
                                  refine wp_join_state_pure (ts := [i32]) (α := BitVec 32)
                                    (fun x => (x, ())) (fun x => x.toNat < 16) ?_ ?_
                                  · rintro _ pat' hp'
                                    rw [Blocks.get_here]; dsimp only
                                    simp only [wp_jump]
                                    exact hJi (pat', seen ||| _) hp'
                                  · intro _ hJp
                                    sym =>
                                      fsteps
                                      · ftactic => (
                                          have hcri_n1 :
                                              ((cr.setWidth 64 + 3#64 + i.setWidth 64) *
                                                4#64).toNat / 4 = cr.toNat + 3 + i.toNat := by
                                            have := cr.isLt; have := i.isLt
                                            simp only [BitVec.toNat_mul, BitVec.toNat_add,
                                              zext32_toNat, BitVec.toNat_ofNat]
                                            omega
                                          have hcri_n2 :
                                              (cr.toNat + 3 + i.toNat) % 2 ^ 64 *
                                                (4 % 2 ^ 64) % 2 ^ 64 / 4 =
                                                cr.toNat + 3 + i.toNat := by
                                            have := cr.isLt; have := i.isLt; omega
                                          have hk_n : ¬ k.toNat ≤
                                              (((lm[(ar[(cr.toNat + 3 + i.toNat) % 2 ^ 64 *
                                                (4 % 2 ^ 64) % 2 ^ 64 / 4]'(by omega)).toNat]'(by
                                                  simp only [hcri_n2]; omega)).setWidth 32 -
                                                2#32) >>> (1 : Nat)).toNat := by assumption
                                          have hlt4 :
                                              (((lm[(ar[((cr.setWidth 64 + 3#64 + i.setWidth 64) *
                                                4#64).toNat / 4]'(by omega)).toNat]'(by
                                                  simp only [hcri_n1]; omega)).setWidth 32 -
                                                2#32) >>> (1 : Nat)).toNat < 4 := by
                                            have hlm_eq :
                                                lm[(ar[((cr.setWidth 64 + 3#64 + i.setWidth 64) *
                                                  4#64).toNat / 4]'(by omega)).toNat]'(by
                                                    simp only [hcri_n1]; omega) =
                                                lm[(ar[(cr.toNat + 3 + i.toNat) % 2 ^ 64 *
                                                  (4 % 2 ^ 64) % 2 ^ 64 / 4]'(by omega)).toNat]'(by
                                                    simp only [hcri_n2]; omega) :=
                                              getElem_congr (congrArg BitVec.toNat
                                                (getElem_congr (by omega) _ _)) _ _
                                            rw [hlm_eq]; omega
                                          rw [BitVec.toNat_or]
                                          refine Nat.or_lt_two_pow
                                            (show pat.toNat < 2 ^ 4 from hpat_lt) ?_
                                          exact m7_xor_bit_lt _ hlt4)
                                      · ftactic => exact hpat_lt)
                              · ftactic => exact hJi (pat, seen) hpat_lt)
                      · ftactic => exact hJ (pat, seen) hpat_lt))
          · ftactic => (
              refine wp_join_state_pure (ts := [i32]) (α := BitVec 32) (fun r => (r, ()))
                (fun r => r = 0xFFFFFFFF#32 ∨ r.toNat < 16) ?_ ?_
              · rintro _ r hr
                rw [Blocks.get_here]; dsimp only
                simp only [wp_ret]
                exact hQ r hr
              · intro _ hJ
                sym =>
                  fsteps
                  · ftactic => exact Or.inr hpat_lt
                  · ftactic => exact Or.inl rfl)
      · intro L hL
        simp only [wp_jump]
        exact hL sz.toNat (0#32, 0#32, 0#32, ()) m0 ⟨rfl, Nat.zero_le _, by simp, by decide⟩)

end LeanQbe.T.Examples.Kissat.Proofs.Gates
