/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Vivify.SortHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Vivify.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Vivify.SiftTwoKey
public import LeanQbe.T.Examples.Kissat.Proofs.Vivify.SiftRedLoop1
public import LeanQbe.T.Examples.Kissat.Proofs.Vivify.SiftRedShell
public import LeanQbe.T.Examples.Kissat.Spec.Vivify.kissat_vivify_sort_sift
public import LeanQbe.T.Examples.Kissat.Src.Vivify
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas
import LeanQbe.T.Logic.FrameCalc.WnfLemmas
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# WP Soundness Proof for `kissat_vivify_sort_sift`
(`Proofs.Vivify.kissat_vivify_sort_sift`)

Dispatches between `sift_red_loop1_wp` + `sift_red_shell_wp` (`mode = 10#64`) and
`sift_twokey_wp` (`mode ≠ 10#64`).

`set_option framecalc.check true`, `set_option framecalc.canonAddr true`,
zero `public section`, zero `Proof.*` imports, zero `FullMem`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Kissat.Proofs.Vivify

open Std.Internal.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Vivify
open LeanQbe.T.Examples.Kissat.Proofs.Dense
open LeanQbe.T.Examples.Kissat.Src.Vivify

private theorem sift_arrset_redmem (h : FullHdr) (vs : ArrVals) :
    ArrSet h vivSortSiftArrs vs = RedMem h vs := by
  simp only [vivSortSiftArrs, ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp]; fperm

private theorem sift_set4_self (vs : ArrVals) :
    (((vs.set .arena vs.arena).set .tmp_lits vs.tmp_lits).set .red_refs vs.red_refs).set
      .scratch_buf vs.scratch_buf = vs := by
  cases vs; rfl

private theorem sift_arrLens_set4 {h : FullHdr} {vs : ArrVals}
    {ar' tmp' rr' scr' : List (BitVec 32)}
    (hlen : ArrLensOk h vivSortSiftArrs vs)
    (har : ar'.length = h.arena_cap.toNat) (htmp : tmp'.length = h.max_vars.toNat)
    (hrr : rr'.length = h.red_cap.toNat) (hsc : scr'.length = h.scratch_cap.toNat) :
    ArrLensOk h vivSortSiftArrs
      ((((vs.set .arena ar').set .tmp_lits tmp').set .red_refs rr').set .scratch_buf scr') := by
  intro a ha
  have h' := hlen a ha
  cases a <;> first
    | exact absurd ha (by decide)
    | (simp only [arrset_simp] at h' ⊢;
       first | exact har | exact htmp | exact hrr | exact hsc | exact h')

/-- Canonical small-footprint WP soundness proof for `kissat_vivify_sort_sift`. -/
public theorem kissat_vivify_sort_sift_wp (Γ : Env)
    (hSortCounts : Γ.Has "kissat_vivify_sort_by_counts" vivSortCountsSpec) :
    ∀ a m Q X, vivSortSiftSpec a m Q X →
      Func.wp Γ kissat_vivify_sort_sift_body a m Q X := by
  rintro ⟨hp, bn, mode, ⟨⟩⟩ m Q X
    ⟨F_cur, h, vs, R, hdb, hcb, hlen, ha, hnd, hbn_le, hmode, hmem0, hm, hQ⟩
  by_cases h10 : mode = 10#64
  · have hSC := vivSortCountsArrSetSpec_of_spec (as := vivSortSiftArrs)
      (by decide) (by decide) hSortCounts
    unfold Func.wp kissat_vivify_sort_sift_body; dsimp only
    sym =>
      fsteps_nogrp
      · ftactic =>
          exact hQ vs.arena vs.tmp_lits vs.red_refs vs.scratch_buf m
            (by rw [sift_set4_self]; exact hlen) ha hnd
            ⟨rfl, fun _ _ => ⟨rfl, rfl, .refl _⟩⟩ (fun hs => hs) hmem0
            (fun _ => ⟨rfl, rfl⟩) (by rw [sift_set4_self]; exact hm)
      · ftactic =>
          have hbn_gt1 : 1 < bn.toNat := by first | omega | wnf_omega
          sym =>
            fsteps_nogrp
            · ftactic =>
                refine sift_red_loop1_wp hSC hdb hcb hlen ha hnd hbn_le hmem0
                  (by rw [← sift_arrset_redmem]; exact hm)
                  fun ar1 tmp1 m1 hlen1 ha1 hnd1 hpe1 hsrch1 hmem1 hm1 => ?_
                let vs1 := { vs with arena := ar1, tmp_lits := tmp1 }
                sym =>
                  fstep
                  fstep
                  fstep
                  fstep
                  · ftactic =>
                      have hbn_sc : bn.toNat ≤ h.scratch_cap.toNat := by assumption
                      refine sift_red_merge_wp hdb hcb
                        (by dsimp only; rw [BitVec.ofNat_toNat]; exact BitVec.eq_of_toNat_eq rfl)
                        hlen1 ha1 hbn_le hbn_sc hmem1 hm1
                        fun rr2 scr2 m2 hrr2_len hscr2_len hmem2 hm2 => ?_
                      have hvs2_eq :
                          { vs1 with red_refs := rr2, scratch_buf := scr2 } =
                          (((vs.set .arena ar1).set .tmp_lits tmp1).set .red_refs rr2).set
                            .scratch_buf scr2 := by
                        cases vs; rfl
                      rw [hvs2_eq, ← sift_arrset_redmem] at hm2
                      have hrr2_cap : rr2.length = h.red_cap.toNat :=
                        hrr2_len.trans (hlen .red_refs (by decide))
                      have hscr2_cap : scr2.length = h.scratch_cap.toNat :=
                        hscr2_len.trans (hlen .scratch_buf (by decide))
                      exact hQ ar1 tmp1 rr2 scr2 m2
                        (sift_arrLens_set4 hlen (hlen1 .arena (by decide))
                          (hlen1 .tmp_lits (by decide)) hrr2_cap hscr2_cap)
                        ha1 hnd1 hpe1 hsrch1 hmem2 (fun hm10 => absurd h10 hm10) hm2
                  · ftactic =>
                      refine sift_red_shell_wp hdb hcb
                        (by dsimp only; rw [BitVec.ofNat_toNat]; exact BitVec.eq_of_toNat_eq rfl)
                        hlen1 ha1 hbn_le hbn_gt1 hmem1 hm1
                        fun rr2 m2 hrr2_len hmem2 hm2 => ?_
                      have hvs2_eq :
                          { vs1 with red_refs := rr2 } =
                          (((vs.set .arena ar1).set .tmp_lits tmp1).set .red_refs rr2).set
                            .scratch_buf vs.scratch_buf := by
                        cases vs; rfl
                      rw [hvs2_eq, ← sift_arrset_redmem] at hm2
                      have hrr2_cap : rr2.length = h.red_cap.toNat :=
                        hrr2_len.trans (hlen .red_refs (by decide))
                      exact hQ ar1 tmp1 rr2 vs.scratch_buf m2
                        (sift_arrLens_set4 hlen (hlen1 .arena (by decide))
                          (hlen1 .tmp_lits (by decide)) hrr2_cap (hlen .scratch_buf (by decide)))
                        ha1 hnd1 hpe1 hsrch1 hmem2 (fun hm10 => absurd h10 hm10) hm2
  · by_cases hbn1 : bn.toNat ≤ 1
    · unfold Func.wp kissat_vivify_sort_sift_body; dsimp only
      sym =>
        fsteps_nogrp
        ftactic =>
          exact hQ vs.arena vs.tmp_lits vs.red_refs vs.scratch_buf m
            (by rw [sift_set4_self]; exact hlen) ha hnd
            ⟨rfl, fun _ _ => ⟨rfl, rfl, .refl _⟩⟩ (fun hs => hs) hmem0
            (fun _ => ⟨rfl, rfl⟩) (by rw [sift_set4_self]; exact hm)
    · have hbn_gt1 : 1 < bn.toNat := by omega
      have hmode' : (mode = 1#64 ∧ 3 * bn.toNat ≤ h.red_cap.toNat) ∨
          (mode = 2#64 ∧ 2 * bn.toNat ≤ h.scratch_cap.toNat) := by
        rcases hmode with h1 | h2 | h10'
        · exact Or.inl h1
        · exact Or.inr h2
        · exact absurd h10' h10
      have hsub : ([.arena, .red_refs, .tarjan_reach, .scratch_buf] : List ArrayFieldTag) ⊆
          vivSortSiftArrs := by decide
      rw [ArrSet.carve (h := h) (as := vivSortSiftArrs) (vs := vs)
        [.arena, .red_refs, .tarjan_reach, .scratch_buf] hsub (by decide) (by decide)] at hm
      simp only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp] at hm
      refine sift_twokey_wp hcb hdb hlen ha hbn_le hbn_gt1 h10 hmode' hmem0
        (by fperm hm)
        fun rr' scr' m' hrr' hsc' hmem' hm' => ?_
      let vs' : ArrVals := { vs with red_refs := rr', scratch_buf := scr' }
      have hvs'_eq :
          vs' = (((vs.set .arena vs.arena).set .tmp_lits vs.tmp_lits).set .red_refs rr').set
            .scratch_buf scr' := by
        cases vs; rfl
      have hoth' : ∀ a, a ∉ [.arena, .red_refs, .tarjan_reach, .scratch_buf] → vs' a = vs a :=
        fun a ha' => by
          cases a <;> first | exact absurd (by decide) ha' | rfl
      have hm'' : (Eq (h.At hp) ⋆ ArrSet h vivSortSiftArrs vs' ⋆ R) m' := by
        rw [ArrSet.carve (h := h) (as := vivSortSiftArrs) (vs := vs')
          [.arena, .red_refs, .tarjan_reach, .scratch_buf] hsub (by decide) (by decide)]
        rw [← viv_arrSet_congr_unowned (h := h) (h' := h) (vs := vs) (vs' := vs') rfl hoth']
        simp only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp]
        fperm hm'
      exact hQ vs.arena vs.tmp_lits rr' scr' m'
        (sift_arrLens_set4 hlen (hlen .arena (by decide))
          (hlen .tmp_lits (by decide)) hrr' hsc')
        ha hnd ⟨rfl, fun _ _ => ⟨rfl, rfl, .refl _⟩⟩ (fun hs => hs) hmem'
        (fun _ => ⟨rfl, rfl⟩) (hvs'_eq ▸ hm'')

end LeanQbe.T.Examples.Kissat.Proofs.Vivify
