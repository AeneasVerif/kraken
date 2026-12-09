/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Deduce.Basic
public import LeanQbe.T.Examples.Kissat.Spec.Deduce.kissat_reset_analyzed
public import LeanQbe.T.Examples.Kissat.Src.Deduce
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas

/-!
# WP Soundness Proof for `kissat_reset_analyzed`
(`Proofs.Deduce.kissat_reset_analyzed`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Deduce

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Deduce
open LeanQbe.T.Examples.Kissat.Src.Deduce

private theorem resetAna_arrSet_eq (h : FullHdr) (vs : ArrVals) :
    ArrSet h resetAnaArrs vs =
      (array (t := i8) h.mark vs.mark ⋆ array (t := i32) h.work_stk1 vs.work_stk1) := by
  simp only [resetAnaArrs, ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp]

private theorem list_idx_congr {α : Type _} {xs : List α} {i j : Nat}
    (hi : i < xs.length) (hj : j < xs.length) (h : i = j) :
    xs[i]'hi = xs[j]'hj := by
  subst h; rfl

/-- Canonical `Func.wp` proof for `kissat_reset_analyzed` (`analyze` / `deduce`). -/
public theorem kissat_reset_analyzed_wp (Γ : Env) :
    ∀ a m Q X, resetAnalyzedSpec a m Q X →
      Func.wp Γ kissat_reset_analyzed_body a m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, vs, R, hok, hm, hQ⟩
  have hmv32 := hok.max_vars_lt; unfold dimacsBound at hmv32
  have hcv_le := hok.cur_vars_le; have hmcl_le := hok.min_clr_len_le
  have hm_len := hok.mark_len; have hws_len := hok.work_stk1_len
  let LoopInv : BitVec 64 → List (BitVec 8) → Mem 64 → Prop := fun iv mrk' ml =>
    ∃ i : Nat,
      i ≤ h.min_clr_len.toNat ∧ iv = BitVec.ofNat 64 i ∧
      mrk'.length = h.max_vars.toNat ∧
      (∀ v < h.max_vars.toNat, vs.mark[v]?.getD 0#8 = 0#8 → mrk'[v]?.getD 0#8 = 0#8) ∧
      (∀ k < i, (vs.work_stk1[k]?.getD 0#32).toNat < h.cur_vars.toNat →
        mrk'[(vs.work_stk1[k]?.getD 0#32).toNat]?.getD 0#8 = 0#8) ∧
      (Eq (h.At hp) ⋆ array (t := i8) h.mark mrk' ⋆
        array (t := i32) h.work_stk1 vs.work_stk1 ⋆ R) ml
  rw [resetAna_arrSet_eq] at hm
  unfold kissat_reset_analyzed_body Func.wp
  sym =>
    fsteps
    ftactic =>
      refine wp_loop_group (fun r (iv, ()) ml => ∃ mrk',
        r = h.min_clr_len.toNat - iv.toNat ∧ LoopInv iv mrk' ml) ?_ ?_
      · rintro _ r ⟨iv, ⟨⟩⟩ ml ih ⟨mrk', rfl, i, hile, rfl, hml_l, hzero, hclr, hml⟩
        have hiv_toNat : (BitVec.ofNat 64 i).toNat = i := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        have hidx_bv : (BitVec.ofNat 64 i * 4#64).toNat / 4 = i := by
          rw [BitVec.toNat_mul, hiv_toNat, show (4#64 : BitVec 64).toNat = 4 from rfl,
            Nat.mod_eq_of_lt (by omega)]
          omega
        have hidx_nat : i % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4 = i := by
          rw [Nat.mod_eq_of_lt (by omega), show (4 : Nat) % 2 ^ 64 = 4 from rfl,
            Nat.mod_eq_of_lt (by omega)]
          omega
        sym =>
          fsteps
          · ftactic =>
              have hilt : i < h.min_clr_len.toNat := by
                have hlt_raw : i % 2 ^ 64 < h.min_clr_len.toNat := by assumption
                rwa [Nat.mod_eq_of_lt (by omega)] at hlt_raw
              have hws_lt : i < vs.work_stk1.length := by omega
              have hv_eq : (vs.work_stk1[i]?.getD 0#32).toNat =
                  (vs.work_stk1[i]'hws_lt).toNat := by
                rw [List.getElem?_eq_getElem hws_lt, Option.getD_some]
              have hcongr_nat : vs.work_stk1[i % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4]'(by
                  rw [hidx_nat]; exact hws_lt) = vs.work_stk1[i]'hws_lt :=
                list_idx_congr (by rw [hidx_nat]; exact hws_lt) hws_lt hidx_nat
              have hcongr_bv : vs.work_stk1[(BitVec.ofNat 64 i * 4#64).toNat / 4]'(by
                  rw [hidx_bv]; exact hws_lt) = vs.work_stk1[i]'hws_lt :=
                list_idx_congr (by rw [hidx_bv]; exact hws_lt) hws_lt hidx_bv
              have hv_lt : (vs.work_stk1[i]'hws_lt).toNat < h.cur_vars.toNat := by
                have hraw : (vs.work_stk1[i % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4]'(by
                    rw [hidx_nat]; exact hws_lt)).toNat % 2 ^ 64 < h.cur_vars.toNat := by
                  assumption
                rw [hcongr_nat, Nat.mod_eq_of_lt (by omega)] at hraw
                exact hraw
              have hm1_len : (mrk'.set (vs.work_stk1[i]'hws_lt).toNat 0#8).length =
                  h.max_vars.toNat := by simp [hml_l]
              have hstep_iv : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) := by
                apply BitVec.eq_of_toNat_eq; bv_omega
              have hiv1_toNat : (BitVec.ofNat 64 (i + 1)).toNat = i + 1 := by
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
              refine ih (h.min_clr_len.toNat - (i + 1)) (BitVec.ofNat 64 i + 1#64, ()) _
                (by rw [hiv_toNat]; omega) ⟨mrk'.set (vs.work_stk1[i]'hws_lt).toNat 0#8,
                  by rw [hstep_iv, hiv1_toNat], i + 1, by omega, hstep_iv, hm1_len, ?_, ?_, ?_⟩
              · intro v hv h0
                by_cases hveq : v = (vs.work_stk1[i]'hws_lt).toNat
                · rw [hveq, List.getElem?_set_self (by omega)]; rfl
                · rw [List.getElem?_set_ne (Ne.symm hveq)]; exact hzero v hv h0
              · intro k hk hkv
                by_cases hki : k = i
                · subst k; rw [hv_eq, List.getElem?_set_self (by omega)]; rfl
                · by_cases heq : (vs.work_stk1[k]?.getD 0#32).toNat =
                      (vs.work_stk1[i]'hws_lt).toNat
                  · rw [heq, List.getElem?_set_self (by omega)]; rfl
                  · rw [List.getElem?_set_ne (Ne.symm heq)]; exact hclr k (by omega) hkv
              · rename_i pk hpk _ hmem
                rw [hpk, hcongr_bv] at hmem
                framecalc
          · ftactic =>
              have hilt : i < h.min_clr_len.toNat := by
                have hlt_raw : i % 2 ^ 64 < h.min_clr_len.toNat := by assumption
                rwa [Nat.mod_eq_of_lt (by omega)] at hlt_raw
              have hws_lt : i < vs.work_stk1.length := by omega
              have hv_eq : (vs.work_stk1[i]?.getD 0#32).toNat =
                  (vs.work_stk1[i]'hws_lt).toNat := by
                rw [List.getElem?_eq_getElem hws_lt, Option.getD_some]
              have hcongr_nat : vs.work_stk1[i % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4]'(by
                  rw [hidx_nat]; exact hws_lt) = vs.work_stk1[i]'hws_lt :=
                list_idx_congr (by rw [hidx_nat]; exact hws_lt) hws_lt hidx_nat
              have hv_ge : ¬ (vs.work_stk1[i]'hws_lt).toNat < h.cur_vars.toNat := by
                have hraw : ¬ (vs.work_stk1[i % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4]'(by
                    rw [hidx_nat]; exact hws_lt)).toNat % 2 ^ 64 < h.cur_vars.toNat := by
                  assumption
                rw [hcongr_nat, Nat.mod_eq_of_lt (by omega)] at hraw
                exact hraw
              have hstep_iv : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) := by
                apply BitVec.eq_of_toNat_eq; bv_omega
              have hiv1_toNat : (BitVec.ofNat 64 (i + 1)).toNat = i + 1 := by
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
              refine ih (h.min_clr_len.toNat - (i + 1)) (BitVec.ofNat 64 i + 1#64, ()) _
                (by rw [hiv_toNat]; omega) ⟨mrk', by rw [hstep_iv, hiv1_toNat], i + 1, by omega,
                  hstep_iv, hml_l, hzero, ?_, ?_⟩
              · intro k hk hkv
                by_cases hki : k = i
                · subst k; rw [hv_eq] at hkv; exact absurd hkv hv_ge
                · exact hclr k (by omega) hkv
              · exact hml
          · ftactic =>
              have hge : ¬ i % 2 ^ 64 < h.min_clr_len.toNat := by assumption
              rw [Nat.mod_eq_of_lt (by omega)] at hge
              have hieq : i = h.min_clr_len.toNat := by omega
              subst hieq
              refine hQ mrk' _ hml_l hzero hclr ?_ ?_
              · intro hcov v hv
                by_cases hz : vs.mark[v]?.getD 0#8 = 0#8
                · exact hzero v hv hz
                · obtain ⟨k, hk, hkv⟩ := hcov.2.2.2 v hv hz
                  have hlt := (hcov.2.2.1 k hk).1
                  exact hkv ▸ hclr k hk hlt
              · rw [resetAna_arrSet_eq]
                have heq_m : (h.set_min_clr_len 0#64).mark = h.mark := by cases h; rfl
                have heq_w : (h.set_min_clr_len 0#64).work_stk1 = h.work_stk1 := by cases h; rfl
                rw [heq_m, heq_w]
                framecalc
      · intro _ hL
        exact hL h.min_clr_len.toNat (0#64, ()) m
          ⟨vs.mark, by simp, 0, Nat.zero_le _, rfl, hm_len, fun _ _ h0 => h0,
            fun _ hk => by omega, by framecalc⟩

end LeanQbe.T.Examples.Kissat.Proofs.Deduce
