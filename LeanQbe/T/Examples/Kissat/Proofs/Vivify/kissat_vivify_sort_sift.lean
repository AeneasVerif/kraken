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

open Std.Sat Std.ExtHashMap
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

private theorem sift_arrset_eq (h : FullHdr) (vs : ArrVals) :
    ArrSet h vivSortSiftArrs vs =
      (array (t := i32) h.arena vs.arena ⋆ array (t := i8) h.values vs.values ⋆
        array (t := i32) h.level vs.level ⋆ array (t := i32) h.watch_vec vs.watch_vec ⋆
        array (t := i32) h.watch_stk vs.watch_stk ⋆ array (t := i32) h.wsort vs.wsort ⋆
        array (t := i32) h.tmp_lits vs.tmp_lits ⋆
        array (t := i32) h.tarjan_reach vs.tarjan_reach ⋆
        array (t := i32) h.red_refs vs.red_refs ⋆
        array (t := i32) h.scratch_buf vs.scratch_buf) := by
  simp only [vivSortSiftArrs, ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc]

private theorem sift_arrset_redmem (h : FullHdr) (vs : ArrVals) :
    ArrSet h vivSortSiftArrs vs = RedMem h vs :=
  sift_arrset_eq h vs

private theorem sift_twokey_arrLens {h : FullHdr} {vs : ArrVals}
    {rr' scr' : List (BitVec 32)}
    (hlen : ArrLensOk h vivSortSiftArrs vs)
    (hrr : rr'.length = h.red_cap.toNat) (hsc : scr'.length = h.scratch_cap.toNat) :
    ArrLensOk h vivSortSiftArrs { vs with red_refs := rr', scratch_buf := scr' } := by
  intro a ha
  have h' := hlen a ha
  simp only [ArrVals.get, expectedArrLen] at h' ⊢
  cases a <;> first
    | exact absurd ha (by decide)
    | exact hrr
    | exact hsc
    | exact h'

/-- Canonical small-footprint WP soundness proof for `kissat_vivify_sort_sift`. -/
public theorem kissat_vivify_sort_sift_wp (Γ : Env)
    (hSortCounts : Γ.Has "kissat_vivify_sort_by_counts" vivSortCountsSpec)
    (hWatchRank : Γ.Has "kissat_vivify_watch_rank" vivWatchRankSpec)
    (hUnwatch : Γ.Has "kissat_unwatch_large" unwatchLargeSpec)
    (hWatchPush : Γ.Has "kissat_push_watch" pushWatchSpec) :
    ∀ a m Q X, vivSortSiftSpec a m Q X →
      Func.wp Γ kissat_vivify_sort_sift_body a m Q X := by
  rintro ⟨hp, bn, mode, ⟨⟩⟩ m Q X
    ⟨F_cur, h, vs, R, hdb, hcb, hdm, hlen, ha, hnd, hw, hbn_le, hmode, hmem0, hm, hQ⟩
  have hself : h = ((h.set_wlen h.wlen).set_wusable h.wusable).set_oom h.oom := by cases h; rfl
  by_cases h10 : mode = 10#64
  · have hoom0 : h.oom = 0#64 := by
      rcases hmode with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩
      · exact absurd (h1.symm.trans h10) (by decide)
      · exact absurd (h1.symm.trans h10) (by decide)
      · exact h2
    have hSC := vivSortCountsArrSetSpec_of_spec (as := vivSortSiftArrs)
      (by decide) (by decide) hSortCounts
    have hWR := vivWatchRankArrSetSpec_of_spec (as := vivSortSiftArrs)
      (by decide) (by decide) hWatchRank
    have hUW := unwatchLargeArrSetSpec_of_spec (as := vivSortSiftArrs)
      (by decide) (by decide) hUnwatch
    have hWP := viv_pushWatchArrSetSpec_of_spec (as := vivSortSiftArrs)
      (by decide) (by decide) hWatchPush
    unfold Func.wp kissat_vivify_sort_sift_body; dsimp only
    sym =>
      fsteps_nogrp
      · ftactic =>
          exact hQ h vs m hself hdb.wlen_le hlen ha hnd hw
            ⟨rfl, fun _ _ => ⟨rfl, rfl, .refl _⟩⟩ (fun hs => hs) (fun hw0 => hw0)
            hmem0 (fun _ _ => rfl) rfl rfl
            (fun _ => ⟨vs.red_refs, vs.scratch_buf, hlen .red_refs (by decide),
              hlen .scratch_buf (by decide), rfl, rfl⟩) hm
      · ftactic =>
          have hbn_gt1 : 1 < bn.toNat := by grind (instances := 0)
          sym =>
            fsteps_nogrp
            · ftactic =>
                refine sift_red_loop1_wp hSC hWR hUW hWP hdb hcb hdm hoom0 hlen ha hnd hw
                  hbn_le hmem0 (by rw [← sift_arrset_redmem]; exact hm)
                  (fun h' vs' m' h'eq hwl' hlen' ha' hnd' hw' hpe' hsrch' hwat'
                      hmem' hoth' hm' =>
                    hQ h' vs' m' h'eq hwl' hlen' ha' hnd' hw' hpe' hsrch' hwat' hmem'
                      (fun a ha' => hoth' a (.inl ha'))
                      (hoth' .values (.inr (.inl rfl))) (hoth' .level (.inr (.inr rfl)))
                      (fun hm10 => absurd h10 hm10) hm')
                  fun h1 vs1 m1 h1eq hwl1 hlen1 ha1 hnd1 hw1 hpe1 hsrch1 hwat1
                      hmem1 hoth1 hm1 => ?_
                have hrr1 : h1.red_refs = h.red_refs := by rw [h1eq]; cases h; rfl
                have har1 : h1.arena = h.arena := by rw [h1eq]; cases h; rfl
                have htr1 : h1.tarjan_reach = h.tarjan_reach := by rw [h1eq]; cases h; rfl
                have hcv1 : h1.cur_vars = h.cur_vars := by rw [h1eq]; cases h; rfl
                rw [← hrr1, ← har1, ← htr1]
                refine sift_red_shell_wp hdb hcb h1eq
                  (by rw [hcv1]; grind (instances := 0))
                  hlen1 ha1 hbn_le hbn_gt1 hmem1 hm1
                  fun vs2 m2 hlen2 hmem2 hoth2 hm2 => ?_
                have har_eq : vs2.arena = vs1.arena := hoth2 .arena (by decide)
                have hwv_eq : vs2.watch_vec = vs1.watch_vec := hoth2 .watch_vec (by decide)
                have hws_eq : vs2.watch_stk = vs1.watch_stk := hoth2 .watch_stk (by decide)
                have hmem2' : ∀ k < bn.toNat, (vs2.red_refs[k]?.getD 0#32).toNat ∈
                    arenaClauseRefs vs2.arena h1.arena_len.toNat := by
                  rw [har_eq]; exact hmem2
                have hoth2' : ∀ a, a ∉ vivSortSiftArrs → vs2 a = vs a := fun a ha' =>
                  (hoth2 a (fun heq => by subst heq; exact ha' (by decide))).trans
                    (hoth1 a (.inl ha'))
                have hval2' : vs2.values = vs.values :=
                  (hoth2 .values (by decide)).trans (hoth1 .values (.inr (.inl rfl)))
                have hlvl2' : vs2.level = vs.level :=
                  (hoth2 .level (by decide)).trans (hoth1 .level (.inr (.inr rfl)))
                rw [← sift_arrset_redmem] at hm2
                exact hQ h1 vs2 m2 h1eq hwl1 hlen2 (har_eq ▸ ha1) (har_eq ▸ hnd1)
                  (har_eq ▸ hwv_eq ▸ hws_eq ▸ hw1) (har_eq ▸ hpe1)
                  (fun hs0 => har_eq ▸ hsrch1 hs0)
                  (fun hw0 => Dense.denseWatchLargeOk_congr (hwat1 hw0) rfl rfl rfl rfl
                    har_eq hwv_eq hws_eq)
                  hmem2' hoth2' hval2' hlvl2'
                  (fun hm10 => absurd h10 hm10) hm2
  · by_cases hbn1 : bn.toNat ≤ 1
    · unfold Func.wp kissat_vivify_sort_sift_body; dsimp only
      sym =>
        fsteps_nogrp
        ftactic =>
          exact hQ h vs m hself hdb.wlen_le hlen ha hnd hw
            ⟨rfl, fun _ _ => ⟨rfl, rfl, .refl _⟩⟩ (fun hs => hs) (fun hw0 => hw0)
            hmem0 (fun _ _ => rfl) rfl rfl
            (fun _ => ⟨vs.red_refs, vs.scratch_buf, hlen .red_refs (by decide),
              hlen .scratch_buf (by decide), rfl, rfl⟩) hm
    · have hbn_gt1 : 1 < bn.toNat := by omega
      have hmode' : (mode = 1#64 ∧ 3 * bn.toNat ≤ h.red_cap.toNat) ∨
          (mode = 2#64 ∧ 2 * bn.toNat ≤ h.scratch_cap.toNat) := by
        rcases hmode with h1 | h2 | h10'
        · exact Or.inl h1
        · exact Or.inr h2
        · exact absurd h10'.1 h10
      have hsub : ([.arena, .red_refs, .tarjan_reach, .scratch_buf] : List ArrayFieldTag) ⊆
          vivSortSiftArrs := by decide
      rw [ArrSet.carve (h := h) (as := vivSortSiftArrs) (vs := vs)
        [.arena, .red_refs, .tarjan_reach, .scratch_buf] hsub (by decide) (by decide)] at hm
      simp only [ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc] at hm
      refine sift_twokey_wp hcb hdb hlen ha hbn_le hbn_gt1 h10 hmode' hmem0
        (by simpa only [sep_assoc] using hm)
        fun rr' scr' m' hrr' hsc' hmem' hm' => ?_
      let vs' : ArrVals := { vs with red_refs := rr', scratch_buf := scr' }
      have hoth' : ∀ a, a ∉ [.arena, .red_refs, .tarjan_reach, .scratch_buf] → vs' a = vs a :=
        fun a ha' => by
          cases a <;> first | exact absurd (by decide) ha' | rfl
      have hm'' : (Eq (h.At hp) ⋆ ArrSet h vivSortSiftArrs vs' ⋆ R) m' := by
        rw [ArrSet.carve (h := h) (as := vivSortSiftArrs) (vs := vs')
          [.arena, .red_refs, .tarjan_reach, .scratch_buf] hsub (by decide) (by decide)]
        rw [← viv_arrSet_congr_unowned (h := h) (h' := h) (vs := vs) (vs' := vs') rfl hoth']
        simp only [ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc]
        simpa only [sep_assoc] using hm'
      exact hQ h vs' m' hself hdb.wlen_le (sift_twokey_arrLens hlen hrr' hsc') ha hnd hw
        ⟨rfl, fun _ _ => ⟨rfl, rfl, .refl _⟩⟩ (fun hs => hs)
        (fun hw0 => Dense.denseWatchLargeOk_congr hw0 rfl rfl rfl rfl rfl rfl rfl)
        hmem'
        (fun a ha' => by cases a <;> first | exact absurd (by decide) ha' | rfl) rfl rfl
        (fun _ => ⟨rr', scr', hrr', hsc', rfl, rfl⟩) hm''

end LeanQbe.T.Examples.Kissat.Proofs.Vivify
