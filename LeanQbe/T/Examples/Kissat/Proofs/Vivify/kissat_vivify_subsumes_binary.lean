/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Vivify.Basic
public import LeanQbe.T.Examples.Kissat.Spec.Vivify.kissat_vivify_subsumes_binary
public import LeanQbe.T.Examples.Kissat.Src.Vivify
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas

/-!
# WP Soundness Proof for `kissat_vivify_subsumes_binary`
(`Proofs.Vivify.kissat_vivify_subsumes_binary`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Vivify

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Vivify
open LeanQbe.T.Examples.Kissat.Src.Vivify
open LeanQbe.T.Examples.Kissat.Proofs.Common
open LeanQbe.T.Examples.Kissat.Proofs.Dense

private def VivSubLitOk (vs : ArrVals) (x : Nat) : Prop :=
  vs.lit_mark[x]?.getD 0#8 ≠ 0#8 ∨
  (vs.values[x]?.getD 0#8 = 0xFF#8 ∧ (vs.level[x / 2]?.getD 0#32).toNat = 0)

private theorem viv_sub_lit_of_lm {vs : ArrVals} {x : BitVec 32}
    (hlm : x.toNat < vs.lit_mark.length)
    (h0 : (vs.lit_mark[x.toNat]'hlm).setWidth 32 ≠ 0#32) :
    VivSubLitOk vs x.toNat := by
  refine Or.inl fun heq => h0 ?_
  rw [List.getElem?_eq_getElem hlm, Option.getD_some] at heq
  rw [heq]; rfl

private theorem viv_sub_lit_of_val {h : FullHdr} {vs : ArrVals} {x : BitVec 32}
    (hx : x.toNat < 2 * h.cur_vars.toNat) (hd : VivValsDomain h.cur_vars.toNat vs.values)
    (hv : x.toNat < vs.values.length) (hl : (x >>> 1#32).toNat < vs.level.length)
    (hslt : ((vs.values[x.toNat]'hv).signExtend 32).slt 0#32 = true)
    (hl0 : vs.level[(x >>> 1#32).toNat]'hl = 0#32) :
    VivSubLitOk vs x.toNat := by
  refine Or.inr ⟨?_, ?_⟩
  · have hdom := hd x.toNat hx
    rw [List.getElem?_eq_getElem hv, Option.getD_some] at hdom ⊢
    exact (bv8_sext32_slt0_iff hdom).mp hslt
  · have hdiv : (x >>> 1#32).toNat = x.toNat / 2 := by grind
    rw [← hdiv, List.getElem?_eq_getElem hl, Option.getD_some, hl0]; rfl

/-- FrameCalc WP soundness proof for `kissat_vivify_subsumes_binary`. -/
public theorem kissat_vivify_subsumes_binary_wp (Γ : Env) :
    ∀ a m Q X, vivSubsumesBinSpec a m Q X →
      Func.wp Γ kissat_vivify_subsumes_binary_body a m Q X := by
  rintro ⟨hp, a, b, ⟨⟩⟩ m Q X ⟨h, vs, R, hmv, hcv, ha, hb, hlen, hdom, hm, hQ⟩
  unfold dimacsBound at hmv
  have hlm_len : vs.lit_mark.length = 2 * h.max_vars.toNat := hlen .lit_mark (by decide)
  have hv_len : vs.values.length = 2 * h.max_vars.toNat := hlen .values (by decide)
  have hl_len : vs.level.length = h.max_vars.toNat := hlen .level (by decide)
  have ha_lm : a.toNat < vs.lit_mark.length := by omega
  have hb_lm : b.toNat < vs.lit_mark.length := by omega
  have ha_v : a.toNat < vs.values.length := by omega
  have hb_v : b.toNat < vs.values.length := by omega
  have ha_l : (a >>> 1#32).toNat < vs.level.length := by grind
  have hb_l : (b >>> 1#32).toNat < vs.level.length := by grind
  simp only [vivSubsumesBinArrs, ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc] at hm
  unfold Func.wp kissat_vivify_subsumes_binary_body
  sym =>
    fsteps
    all_goals ftactic =>
      intro htrue
      first
      | exact Bool.noConfusion htrue
      | exact ⟨viv_sub_lit_of_lm ha_lm (by assumption), viv_sub_lit_of_lm hb_lm (by assumption)⟩
      | exact ⟨viv_sub_lit_of_lm ha_lm (by assumption),
          viv_sub_lit_of_val hb hdom hb_v hb_l (by assumption) (by assumption)⟩
      | exact ⟨viv_sub_lit_of_val ha hdom ha_v ha_l (by assumption) (by assumption),
          viv_sub_lit_of_lm hb_lm (by assumption)⟩
      | exact ⟨viv_sub_lit_of_val ha hdom ha_v ha_l (by assumption) (by assumption),
          viv_sub_lit_of_val hb hdom hb_v hb_l (by assumption) (by assumption)⟩

end LeanQbe.T.Examples.Kissat.Proofs.Vivify
