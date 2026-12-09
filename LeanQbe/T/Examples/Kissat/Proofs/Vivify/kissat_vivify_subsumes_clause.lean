/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Vivify.Basic
public import LeanQbe.T.Examples.Kissat.Spec.Vivify.kissat_vivify_subsumes_clause
public import LeanQbe.T.Examples.Kissat.Src.Vivify
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas

/-!
# WP Soundness Proof for `kissat_vivify_subsumes_clause`
(`Proofs.Vivify.kissat_vivify_subsumes_clause`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Kissat.Proofs.Vivify

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Vivify
open LeanQbe.T.Examples.Kissat.Src.Vivify
open LeanQbe.T.Examples.Kissat.Proofs.Common
open LeanQbe.T.Examples.Kissat.Proofs.Dense

private def VivSubClLitOk (h : FullHdr) (vs : ArrVals) (skip_fixed : Bool) (l : Nat) : Prop :=
  l < 2 * h.cur_vars.toNat ∧
  (vs.lit_mark[l]?.getD 0#8 ≠ 0#8 ∨
    (skip_fixed = true ∧ vs.values[l]?.getD 0#8 = 0xFF#8 ∧
      (vs.level[l / 2]?.getD 0#32).toNat = 0))

private theorem viv_subcl_lit_lt {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    {rcr : BitVec 32} {j : BitVec 32}
    (ha : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena)
    (hal : h.arena_len.toNat ≤ vs.arena.length)
    (href : rcr.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hng : arenaClauseGarb vs.arena rcr.toNat = false)
    (hj : j.toNat < arenaClauseSize vs.arena rcr.toNat)
    (hidx : rcr.toNat + j.toNat + 3 < vs.arena.length) :
    (vs.arena[rcr.toNat + j.toNat + 3]'hidx).toNat < 2 * h.cur_vars.toNat := by
  have hwf := ha.refs_wf rcr.toNat href
  have hmem : (vs.arena[rcr.toNat + j.toNat + 3]'hidx).toNat ∈
      arenaClauseLits vs.arena rcr.toNat := by
    rw [arenaClauseLits_mem_iff (by omega)]
    refine ⟨j.toNat, hj, ?_⟩
    have heq : rcr.toNat + 3 + j.toNat = rcr.toNat + j.toNat + 3 := by omega
    rw [heq, List.getElem?_eq_getElem hidx, Option.getD_some]
  exact ha.lits_lt rcr.toNat href hng _ hmem

private theorem viv_subcl_step_lm {h : FullHdr} {vs : ArrVals} {skip_fixed : Bool}
    {sl : BitVec 32} (hsl : sl.toNat < 2 * h.cur_vars.toNat)
    (hlm : sl.toNat < vs.lit_mark.length)
    (h0 : (vs.lit_mark[sl.toNat]'hlm).setWidth 32 ≠ 0#32) :
    VivSubClLitOk h vs skip_fixed sl.toNat := by
  refine ⟨hsl, Or.inl fun heq => h0 ?_⟩
  rw [List.getElem?_eq_getElem hlm, Option.getD_some] at heq
  rw [heq]; rfl

private theorem viv_subcl_step_val {h : FullHdr} {vs : ArrVals} {skip_fixed : Bool}
    {sl : BitVec 32} (hsf : skip_fixed = true)
    (hsl : sl.toNat < 2 * h.cur_vars.toNat) (hd : VivValsDomain h.cur_vars.toNat vs.values)
    (hv : sl.toNat < vs.values.length) (hl : (sl >>> 1#32).toNat < vs.level.length)
    (hslt : ((vs.values[sl.toNat]'hv).signExtend 32).slt 0#32 = true)
    (hl0 : vs.level[(sl >>> 1#32).toNat]'hl = 0#32) :
    VivSubClLitOk h vs skip_fixed sl.toNat := by
  refine ⟨hsl, Or.inr ⟨hsf, ?_, ?_⟩⟩
  · have hdom := hd sl.toNat hsl
    rw [List.getElem?_eq_getElem hv, Option.getD_some] at hdom ⊢
    exact (bv8_sext32_slt0_iff hdom).mp hslt
  · have hdiv : (sl >>> 1#32).toNat = sl.toNat / 2 := by grind
    rw [← hdiv, List.getElem?_eq_getElem hl, Option.getD_some, hl0]; rfl

/-- FrameCalc WP soundness proof for `kissat_vivify_subsumes_clause`. -/
public theorem kissat_vivify_subsumes_clause_wp (Γ : Env) :
    ∀ a m Q X, vivSubsumesClSpec a m Q X →
      Func.wp Γ kissat_vivify_subsumes_clause_body a m Q X := by
  rintro ⟨hp, rcr, skip_fixed, ⟨⟩⟩ m Q X
    ⟨F_cur, h, vs, R, hmv, hac, hcv, hal, hlen, ha, hdom, href, hng, hm, hQ⟩
  unfold dimacsBound at hmv hac
  have har_len : vs.arena.length = h.arena_cap.toNat := hlen .arena (by decide)
  have hlm_len : vs.lit_mark.length = 2 * h.max_vars.toNat := hlen .lit_mark (by decide)
  have hv_len : vs.values.length = 2 * h.max_vars.toNat := hlen .values (by decide)
  have hl_len : vs.level.length = h.max_vars.toNat := hlen .level (by decide)
  have hwf := ha.refs_wf rcr.toNat href
  have hrcr2_lt : rcr.toNat + 2 < vs.arena.length := by omega
  let rsz := vs.arena[rcr.toNat + 2]'hrcr2_lt
  have hrsz_eq : rsz.toNat = arenaClauseSize vs.arena rcr.toNat := by
    unfold arenaClauseSize; dsimp only [rsz]
    rw [List.getElem?_eq_getElem hrcr2_lt, Option.getD_some]
  simp only [vivSubsumesClArrs, ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc] at hm
  unfold Func.wp kissat_vivify_subsumes_clause_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_while_state_pure (ts := [i32]) (α := BitVec 32)
        (fun j => (j, ())) (fun j => rsz.toNat - j.toNat)
        (fun j => j.toNat ≤ rsz.toNat ∧
          ∀ t < j.toNat, VivSubClLitOk h vs skip_fixed
            (vs.arena[rcr.toNat + 3 + t]?.getD 0#32).toNat) ?_ ?_
      · intro _ hJ
        sym =>
          fsteps_nogrp
          ftactic => exact ⟨Nat.zero_le _, fun _ ht => by simp at ht⟩
      · intro _ j ⟨hj_le, hpre⟩ ih
        rw [Blocks.get_here]; dsimp only
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hj_lt : j.toNat < rsz.toNat := by assumption
              have hj_sz : j.toNat < arenaClauseSize vs.arena rcr.toNat := hrsz_eq ▸ hj_lt
              have hj1 : (j + 1).toNat = j.toNat + 1 := by
                dsimp only [rsz] at hj_lt; rw [hrsz_eq] at hj_lt
                grind (instances := 0)
              have hidx_lt : rcr.toNat + j.toNat + 3 < vs.arena.length := by omega
              have hsl_lt := viv_subcl_lit_lt ha (by omega) href hng hj_sz hidx_lt
              let sl := vs.arena[rcr.toNat + j.toNat + 3]'hidx_lt
              have hsl_lm : sl.toNat < vs.lit_mark.length := by dsimp only [sl]; omega
              have hsl_v : sl.toNat < vs.values.length := by dsimp only [sl]; omega
              have hsl_l : (sl >>> 1#32).toNat < vs.level.length := by dsimp only [sl]; grind
              have hsl_eq : (vs.arena[rcr.toNat + 3 + j.toNat]?.getD 0#32).toNat = sl.toNat := by
                dsimp only [sl]
                have heq : rcr.toNat + 3 + j.toNat = rcr.toNat + j.toNat + 3 := by omega
                rw [heq, List.getElem?_eq_getElem hidx_lt, Option.getD_some]
              sym =>
                fsteps
                all_goals ftactic =>
                  first
                  | exact fun h => Bool.noConfusion h
                  | (rw [hj1]; omega)
                  | (refine ⟨by rw [hj1]; omega, fun t ht => ?_⟩
                     rw [hj1] at ht
                     rcases (by omega : t < j.toNat ∨ t = j.toNat) with ht' | rfl
                     · exact hpre t ht'
                     · rw [hsl_eq]
                       first
                       | exact viv_subcl_step_lm hsl_lt hsl_lm (by assumption)
                       | exact viv_subcl_step_val (by assumption) hsl_lt hdom hsl_v hsl_l
                           (by assumption) (by assumption))
          · ftactic =>
              have hge : rsz.toNat ≤ j.toNat := by dsimp only [rsz]; omega
              have hj_eq : j.toNat = arenaClauseSize vs.arena rcr.toNat := by omega
              intro _ l hl
              have hbd : rcr.toNat + 3 + arenaClauseSize vs.arena rcr.toNat ≤
                  vs.arena.length := by omega
              obtain ⟨t, ht, hteq⟩ := (arenaClauseLits_mem_iff hbd).mp hl
              have hres := hpre t (by omega)
              dsimp only [VivSubClLitOk] at hres
              rw [List.getElem?_eq_getElem (by omega), Option.getD_some] at hteq hres
              rwa [hteq] at hres

end LeanQbe.T.Examples.Kissat.Proofs.Vivify
