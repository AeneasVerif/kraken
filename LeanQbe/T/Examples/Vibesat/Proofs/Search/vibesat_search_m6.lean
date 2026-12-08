/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Search.kissat_search
public import LeanQbe.T.Examples.Kissat.Spec.Search.kissat_simplify
public import LeanQbe.T.Examples.Kissat.Spec.Lucky.kissat_lucky
public import LeanQbe.T.Examples.Kissat.Spec.Reduce.kissat_reduce
public import LeanQbe.T.Examples.Kissat.Spec.Analyze.kissat_analyze
public import LeanQbe.T.Examples.Kissat.Spec.PropSearch.kissat_flush_trail
public import LeanQbe.T.Examples.Kissat.Spec.Eliminate.kissat_has_elim_candidates
public import LeanQbe.T.Examples.Kissat.Proofs.Search.Callees
public import LeanQbe.T.Examples.Vibesat.Src.Search
import LeanQbe.T.Examples.Kissat.Proofs.Search.SearchCalls
import LeanQbe.T.Examples.Kissat.Proofs.Search.SearchStages
import LeanQbe.T.Examples.Kissat.Proofs.Search.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Examples.Vibesat.Proofs.Lib.Rename
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr

/-!
# FrameCalc WP Soundness Proof for `vibesat_search_m6`
(`Vibesat.Proofs.Search.vibesat_search_m6`)

Verifies `vibesat_search_m6_body` against `searchSpecWith` / `searchSpec`, stepping the preamble
and main conflict/propagate loop directly and transporting
`Kissat.Proofs.Search.search_post_prop_wp` onto the `c0_subexpr!`-extracted post-propagate suffix
across `"kissat_simplify" -> "vibesat_simplify_m6"` (`0` legacy `Kissat` Proof imports, `0` hub
imports, `0` `public section`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Vibesat.Proofs.Search

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Compact
open LeanQbe.T.Examples.Kissat.Spec.Lucky
open LeanQbe.T.Examples.Kissat.Spec.Reduce
open LeanQbe.T.Examples.Kissat.Spec.Analyze
open LeanQbe.T.Examples.Kissat.Spec.Search
open LeanQbe.T.Examples.Kissat.Proofs.Search
open LeanQbe.T.Examples.Vibesat.Src.Search
open LeanQbe.T.Examples.Vibesat.Proofs.Lib

private structure SearchLoopSt where
  h : FullHdr
  ext : List (BitVec 64)
  vs : ArrVals
  nr : BitVec 64
  rc : BitVec 64
  ls : BitVec 64

private theorem cfgEq_of_searchView {h h' : FullHdr}
    (hv : searchView h' = searchView h) : h.CfgEq h' :=
  congrArg SearchCoreView.cfg hv

c0_subexpr! vibesatPostPropSub from vibesat_search_m6_body at [
  body 0, letSkip 1, loadSkip 1, callSkip 1, letSkip 1, storeSkip 1,
  letSkip 1, jnzF, letSkip 1, jnzF,
  letSkip 1, loadSkip 1, letSkip 1, storeSkip 1,
  callSkip 3, body 0, jnzT, entry,
  letSkip 1, loadSkip 1, letSkip 1, jnzF,
  letSkip 1, loadSkip 1, letSkip 1, jnzF,
  callSkip 1, letSkip 1, jnzF, entry,
  letSkip 1, jnzF,
  letSkip 1, loadSkip 1, letSkip 1, jnzF,
  letSkip 1, loadSkip 1, letSkip 1, jnzF]

private theorem vibesat_post_prop_rel (hp nr rc ls : Val i64) (Jb : Cont [i64, i64, i64]) :
    RenameCallRel "kissat_simplify" "vibesat_simplify_m6"
      (searchPostPropExpr hp nr rc ls Jb)
      (vibesatPostPropSub hp nr rc ls (Jb, ())) := by
  unfold searchPostPropExpr vibesatPostPropSub
  repeat (first
    | exact RenameCallRel.ret _
    | exact RenameCallRel.hlt
    | exact RenameCallRel.jump _ _
    | exact RenameCallRel.exit _ _
    | refine RenameCallRel.let_ _ (fun _ => ?_)
    | refine RenameCallRel.load _ (fun _ => ?_)
    | refine RenameCallRel.store _ _ ?_
    | refine RenameCallRel.jnz _ ?_ ?_
    | refine RenameCallRel.group (fun _ => ?_) (fun _ => ?_)
    | refine RenameCallRel.call _ _ _ rfl (fun _ => ?_)
    | exact RenameBlocksRel.nil
    | refine RenameBlocksRel.cons (fun _ => ?_) ?_)

private theorem has_rename_ne {Γ : Env} {f : Sym} {as bs : List Ty} {S : Spec as bs}
    (hne : f ≠ "kissat_simplify") (h : Γ.Has f S) :
    (renameEnv Γ "kissat_simplify" "vibesat_simplify_m6").Has f S := by
  intro xs m Q X hs
  have hbeq : (f == "kissat_simplify") = false := beq_false_of_ne hne
  simpa [renameEnv, hbeq] using h xs m Q X hs

private theorem has_rename_eq {Γ : Env} {as bs : List Ty} {S : Spec as bs}
    (h : Γ.Has "vibesat_simplify_m6" S) :
    (renameEnv Γ "kissat_simplify" "vibesat_simplify_m6").Has "kissat_simplify" S := by
  intro xs m Q X hs
  simpa [renameEnv] using h xs m Q X hs

/-- Frame-parameterized WP soundness proof for `vibesat_search_m6`. -/
public theorem vibesat_search_m6_wp_framed (Γ : Env)
    (F : BitVec 64 → FullHdr → Mem 64 → Prop) (hF : CompactCfgFrame F)
    (hFlush : Γ.Has "kissat_flush_trail" (searchFlushTrailSpecWith F))
    (hLucky : Γ.Has "kissat_lucky" (searchLuckySpecWith F))
    (hClassify : Γ.Has "kissat_classify" (searchM6ScalarSpecWith [] F))
    (hSetWm : Γ.Has "kissat_set_watermark" (searchM6ScalarSpecWith [i64, i64] F))
    (hProp : Γ.Has "kissat_search_propagate" (searchPropagateSrchSpecWith F))
    (hAnalyze : Γ.Has "kissat_analyze" (searchAnalyzeSpecWith F))
    (hReduce : Γ.Has "kissat_reduce" (searchReduceSpecWith F))
    (hSwitch : Γ.Has "kissat_switch_search_mode" (searchM6ScalarSpecWith [] F))
    (hRestarting : Γ.Has "kissat_restarting" (searchRestartingSpecWith F))
    (hRestart : Γ.Has "kissat_restart" (restartSpecWith F))
    (hReorder : Γ.Has "kissat_reorder" (reorderSpecWith F))
    (hRephase : Γ.Has "kissat_rephase" (rephaseSpecWith F))
    (hHasElim : Γ.Has "kissat_has_elim_candidates" (searchHasElimCandsSpecWith F))
    (hSimp : Γ.Has "vibesat_simplify_m6" (searchSimplifySpecWith F))
    (hDec : Γ.Has "kissat_decide" (decideSpecWith F)) :
    ∀ xs m Q X, searchSpecWith F xs m Q X → Func.wp Γ vibesat_search_m6_body xs m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨F0, h0, ext0, vs0, R, hm60, hb0, hl0, hsp0, hcl0, hm0, hQ⟩
  unfold Func.wp vibesat_search_m6_body
  let mkPost := fun (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals)
      (m' : Mem 64) (hm6' : M6Geom hp ext') (hcomp' : CompactCfgCompat h0 h')
      (hb' : SearchHdrBounds h') (hl' : ArrLensOk h' searchArrs vs')
      (hr : r = 0#64 ∨ r = 10#64 ∨ r = 20#64) (h20 : r = 20#64 → F0.Unsat)
      (h10 : r = 10#64 → h'.extend_len.toNat ≤ h'.extend_cap.toNat)
      (hm' : (SearchMem hp h' ext' vs' ⋆ F hp h' ⋆ R) m') =>
    hQ r h' ext' vs' m' hm6' hcomp' hb' hl' hr h20 h10 hm'
  have hm0_pre := hm0
  unfold SearchMem at hm0
  refine wp_join0 (fun mf => ∃ hf extf vsf,
      M6Geom hp extf ∧ CompactCfgCompat h0 hf ∧ SearchHdrBounds hf ∧
        ArrLensOk hf searchArrs vsf ∧ SearchSparseInv F0 hf vsf ∧
        (SearchMem hp hf extf vsf ⋆ F hp hf ⋆ R) mf) ?_ ?_
  · intro _ mf ⟨hf, extf, vsf, hm6f, hcompf, hbf, hlf, hspf, hmf⟩
    have hmf_pre := hmf
    unfold SearchMem at hmf
    sym => fsteps_nogrp; ftactic =>
    clear hmf
    refine wp_call_of_spec _ _ ?_
    dsimp only [vals, Arg.val]
    apply hLucky
    refine ⟨F0, hf, extf, vsf, R, hm6f, hbf, hlf, hspf, hmf_pre,
      fun r1 h1 ext1 vs1 m1 hm61 hce1 hb1 hl1 hr1 h20_1 h02_1 hex1 hm1 => ?_⟩
    have hcomp1 : CompactCfgCompat h0 h1 := hcompf.trans (.of_cfgEq hce1)
    let h1s := h1.set_search_ticks hf.search_ticks
    have hv1s : searchView h1s = searchView h1 := rfl
    have hcomp1s : CompactCfgCompat h0 h1s := hcomp1.trans (.of_cfgEq rfl)
    have hb1s := searchHdrBounds_of_view hv1s hb1
    have hl1s := arrLensOk_of_cfgEq rfl hl1
    unfold SearchMem at hm1
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hr1_eq : r1 = 10#64 := by assumption
          have hex1' := hex1 hr1_eq
          rw [hr1_eq]
          exact mkPost 10#64 h1s ext1 vs1 _ hm61 hcomp1s hb1s hl1s (.inr (.inl rfl))
            (fun h => absurd h (by decide)) (fun _ => hex1')
            (searchFrame_set_hdr hF h1 h1s rfl (by framecalc))
      · ftactic =>
          have hr1_eq : r1 = 20#64 := by assumption
          rw [hr1_eq]
          exact mkPost 20#64 h1s ext1 vs1 _ hm61 hcomp1s hb1s hl1s (.inr (.inr rfl))
            (fun _ => h20_1 hr1_eq) (fun h => absurd h (by decide))
            (searchFrame_set_hdr hF h1 h1s rfl (by framecalc))
      · ftactic =>
          have hr02 : r1 = 0#64 ∨ r1 = 2#64 := by
            rcases hr1 with rfl | rfl | rfl | rfl
            · exact .inl rfl
            · exact .inr rfl
            · exact absurd rfl (by assumption)
            · exact absurd rfl (by assumption)
          have ⟨hsp1, _⟩ := h02_1 hr02
          have hsp1s := searchSparseInv_of_view hv1s hsp1
          let h2 := h1s.set_mode_saved_ticks hf.search_ticks
          have hv2 : searchView h2 = searchView h1s := rfl
          have hb2 := searchHdrBounds_of_view hv2 hb1s
          have hl2 := arrLensOk_of_cfgEq rfl hl1s
          have hsp2 := searchSparseInv_of_view hv2 hsp1s
          refine wp_call_of_spec _ _ ?_
          dsimp only [vals, Arg.val]
          apply hClassify
          refine ⟨F0, h2, ext1, vs1, R, hm61, hb2, hl2, hsp2,
            searchFrame_set_hdr hF h1 h2 rfl (by framecalc), ?_⟩
          intro h3 ext3 vs3 m3 hm63 hv3 _ _ hl3 hsp3 hm3
          have hce3 : h2.CfgEq h3 := cfgEq_of_searchView hv3
          have hb3 := searchHdrBounds_of_view hv3 hb2
          refine wp_call_of_spec _ _ ?_
          dsimp only [vals, Arg.val]
          apply hSetWm
          refine ⟨F0, h3, ext3, vs3, R, hm63, hb3, hl3, hsp3, hm3, ?_⟩
          intro h4 ext4 vs4 m4 hm64 hv4 _ _ hl4 hsp4 hm4
          have hce4 : h3.CfgEq h4 := cfgEq_of_searchView hv4
          have hb4 := searchHdrBounds_of_view hv4 hb3
          refine wp_call_of_spec _ _ ?_
          dsimp only [vals, Arg.val]
          apply hSetWm
          refine ⟨F0, h4, ext4, vs4, R, hm64, hb4, hl4, hsp4, hm4, ?_⟩
          intro h5 ext5 vs5 m5 hm65 hv5 _ _ hl5 hsp5 hm5
          have hce5 : h4.CfgEq h5 := cfgEq_of_searchView hv5
          have hb5 := searchHdrBounds_of_view hv5 hb4
          have hcomp5 : CompactCfgCompat h0 h5 :=
            hcomp1.trans (.of_cfgEq (FullHdr.CfgEq.trans hce3 (FullHdr.CfgEq.trans hce4 hce5)))
          refine wp_while_state
            (fun st : SearchLoopSt => (st.nr, st.rc, st.ls, ()))
            (fun st => searchMeasure st.h)
            (fun st m' =>
              M6Geom hp st.ext ∧ CompactCfgCompat h0 st.h ∧ SearchHdrBounds st.h ∧
              ArrLensOk st.h searchArrs st.vs ∧ SearchSparseInv F0 st.h st.vs ∧
              (SearchMem hp st.h st.ext st.vs ⋆ F hp st.h ⋆ R) m')
            (fun _ hJ => hJ ⟨h5, ext5, vs5, 10000#64, 0#64,
              0xFFFFFFFFFFFFFFFF#64⟩ m5 ⟨hm65, hcomp5, hb5, hl5, hsp5, hm5⟩)
            (fun _ ⟨hs, exts, vss, nr, rc, ls⟩ m'
              ⟨hm6s, hcs, hbs, hls, hsps, hms⟩ ih => ?_)
          have hms_pre := hms
          unfold SearchMem at hms
          sym =>
            fsteps_nogrp
            ftactic =>
              refine wp_join0 (fun m'' => m'' = m') ?_ ?_
              · intro _ m'' hm_eq
                subst hm_eq
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    exact searchPostQ_set_stable hF hQ hm6s hcs hbs hls (.inl rfl)
                      (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
                      (by framecalc)
              · intro _ _
                sym =>
                  fsteps_nogrp
                  · ftactic => rfl
                  · ftactic => rfl
                  · ftactic =>
                      obtain ⟨F_cur, hws⟩ := hsps
                      refine wp_call_of_spec _ _ ?_
                      dsimp only [vals, Arg.val]
                      apply hProp
                      refine ⟨F0, F_cur, hs, exts, vss, R, hm6s, hbs, hls, hws, hms_pre,
                        fun rp hp_p extp vsp mp hm6p hcep hbp hlp hwp hflp htep hrp h1p
                          hmp => ?_⟩
                      have hcomp_p := hcs.trans (.of_cfgEq hcep)
                      have hspp : SearchSparseInv F0 hp_p vsp := ⟨F_cur, hwp⟩
                      have hmp_pre := hmp
                      unfold SearchMem at hmp
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            exact searchPostQ_set_stable hF hQ hm6p hcomp_p hbp hlp (.inl rfl)
                              (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
                              (by framecalc)
                        · ftactic =>
                            refine wp_join_state
                              (fun st : BitVec 64 × BitVec 64 × BitVec 64 =>
                                (st.1, st.2.1, st.2.2, ()))
                              (fun _ m'' => ∃ h' ext' vs',
                                M6Geom hp ext' ∧ CompactCfgCompat h0 h' ∧ SearchHdrBounds h' ∧
                                ArrLensOk h' searchArrs vs' ∧ SearchSparseInv F0 h' vs' ∧
                                searchMeasure h' < searchMeasure hs ∧
                                (SearchMem hp h' ext' vs' ⋆ F hp h' ⋆ R) m'') ?_ ?_
                            · intro _ ⟨nr', rc', ls'⟩ m''
                                ⟨h', ext', vs', hm6', hcomp', hb', hl', hsp', hlt, hm''⟩
                              exact ih ⟨h', ext', vs', nr', rc', ls'⟩ m'' hlt
                                ⟨hm6', hcomp', hb', hl', hsp', hm''⟩
                            · intro Jb hJb
                              sym =>
                                fsteps_nogrp
                                · ftactic =>
                                    have ⟨hfl_lt, hoom_p, hconfl⟩ := h1p (by assumption)
                                    refine wp_call_of_spec _ _ ?_
                                    dsimp only [vals, Arg.val]
                                    apply hAnalyze
                                    refine ⟨F0, F_cur, hp_p, extp, vsp, R, hm6p, hbp, hlp, hwp,
                                      hoom_p, hconfl, hmp_pre,
                                        fun ra ha exta vsa ma hm6a hcea hba hla hra
                                        hfla h20a h1a hma => ?_⟩
                                    have hcomp_a := hcomp_p.trans (.of_cfgEq hcea)
                                    have hma_pre := hma
                                    unfold SearchMem at hma
                                    sym =>
                                      fsteps_nogrp
                                      · ftactic =>
                                          exact searchPostQ_set_stable hF hQ hm6a hcomp_a hba hla
                                            (.inr (.inr rfl)) (fun _ => h20a (by assumption))
                                            (fun h => absurd h (by decide)) (by framecalc)
                                      · ftactic =>
                                          exact searchPostQ_set_stable hF hQ hm6a hcomp_a hba hla
                                            (.inl rfl) (fun h => absurd h (by decide))
                                            (fun h => absurd h (by decide)) (by framecalc)
                                      · ftactic =>
                                          have hr1a : ra = 1#64 := by assumption
                                          have hspa := h1a hr1a
                                          have hm_lt : searchMeasure ha < searchMeasure hs :=
                                            searchMeasure_lt_of_fuel
                                              (.of_cfgEq (FullHdr.CfgEq.trans hcep hcea))
                                              hba (Nat.lt_of_le_of_lt hfla hfl_lt)
                                          exact hJb (nr, rc, ls) ma
                                            ⟨ha, exta, vsa, hm6a, hcomp_a, hba, hla, hspa, hm_lt,
                                              hma_pre⟩
                                · ftactic =>
                                    exact searchPostQ_set_stable hF hQ hm6p hcomp_p hbp hlp
                                      (.inr (.inl rfl)) (fun h => absurd h (by decide))
                                      (fun _ => hwp.extend_len_le) (by framecalc)
                                · ftactic =>
                                    exact searchPostQ_set_stable hF hQ hm6p hcomp_p hbp hlp
                                      (.inl rfl) (fun h => absurd h (by decide))
                                      (fun h => absurd h (by decide)) (by framecalc)
                                · ftactic =>
                                    have hflp0 : hp_p.fuel ≠ 0#64 := by assumption
                                    have htep' : hs.cur_level = 0#64 ∨
                                        hs.trail_end.toNat ≤ hp_p.trail_end.toNat := by
                                      by_cases hcl0' : hs.cur_level = 0#64
                                      · exact Or.inl hcl0'
                                      · exact Or.inr (htep hcl0')
                                    refine (wp_renameCall
                                      (vibesat_post_prop_rel hp nr rc ls Jb)).1 ?_
                                    exact search_post_prop_wp hF
                                      (has_rename_ne (by decide) hDec)
                                      (has_rename_eq hSimp)
                                      (has_rename_ne (by decide) hHasElim)
                                      (has_rename_ne (by decide) hRephase)
                                      (has_rename_ne (by decide) hReorder)
                                      (has_rename_ne (by decide) hRestarting)
                                      (has_rename_ne (by decide) hRestart)
                                      (has_rename_ne (by decide) hSwitch)
                                      (has_rename_ne (by decide) hReduce)
                                      hcs hm6p hcomp_p hbp hlp hspp hflp0 hflp htep' hmp_pre
                                      (fun nr' rc' ls' h' ext' vs' m'' hm6' hcomp' hb' hl'
                                          hsp' hlt hm'' =>
                                        hJb (nr', rc', ls') m''
                                          ⟨h', ext', vs', hm6', hcomp', hb', hl', hsp', hlt,
                                            hm''⟩)
                                      (fun r' h' ext' vs' m'' hm6' hcomp' hb' hl' hr h20 h10
                                          hm'' =>
                                        hQ r' h' ext' vs' m'' hm6' hcomp' hb' hl' hr h20 h10
                                          hm'')
  · intro Jf hJf
    sym =>
      fsteps_nogrp
      ftactic =>
        refine wp_join0 (fun m' => m' = m) ?_ ?_
        · intro _ m' hm'
          subst m'
          refine wp_call_of_spec _ _ ?_
          dsimp only [vals, Arg.val]
          apply hFlush
          refine ⟨F0, h0, ext0, vs0, R, hm60, hb0, hl0, hsp0, hcl0, hm0_pre,
            fun rf hf extf vsf mf hm6f hcef hbf hlf hrf _ h20f hnef hmf => ?_⟩
          sym =>
            fsteps_nogrp
            · ftactic =>
                exact mkPost 20#64 hf extf vsf mf hm6f (.of_cfgEq hcef) hbf hlf
                  (.inr (.inr rfl)) (fun _ => h20f (by assumption))
                  (fun h => absurd h (by decide)) hmf
            · ftactic =>
                have ⟨hspf, _⟩ := hnef (by assumption)
                exact ⟨hf, extf, vsf, hm6f, .of_cfgEq hcef, hbf, hlf, hspf, hmf⟩
        · intro _ _
          sym =>
            fsteps_nogrp
            · ftactic => rfl
            · ftactic => rfl
            · ftactic => exact ⟨h0, ext0, vs0, hm60, .refl h0, hb0, hl0, hsp0, hm0_pre⟩

/-- WP soundness proof for `vibesat_search_m6` against `Kissat.Spec.Search.searchSpec`. -/
public theorem vibesat_search_m6_wp (Γ : Env)
    (hFlush : Γ.Has "kissat_flush_trail" Kissat.Spec.PropSearch.flushTrailSpec)
    (hLucky : Γ.Has "kissat_lucky" luckySpec)
    (hClassify : Γ.Has "kissat_classify" (m6ScalarUpdateSpec []))
    (hSetWm : Γ.Has "kissat_set_watermark" (m6ScalarUpdateSpec [i64, i64]))
    (hProp : Γ.Has "kissat_search_propagate" searchPropagateSpec)
    (hAnalyze : Γ.Has "kissat_analyze" analyzeSpec)
    (hReduce : Γ.Has "kissat_reduce" reduceSpec)
    (hSwitch : Γ.Has "kissat_switch_search_mode" (searchM6ScalarSpecWith [] empHdrFrame))
    (hRestarting : Γ.Has "kissat_restarting" restartingSpec)
    (hRestart : Γ.Has "kissat_restart" restartSpec)
    (hReorder : Γ.Has "kissat_reorder" reorderSpec)
    (hRephase : Γ.Has "kissat_rephase" rephaseSpec)
    (hHasElim : Γ.Has "kissat_has_elim_candidates"
      Kissat.Spec.Eliminate.hasElimCandidatesSpec)
    (hSimp : Γ.Has "vibesat_simplify_m6" simplifySpec)
    (hDec : Γ.Has "kissat_decide" decideSpec) :
    ∀ xs m Q X, searchSpec xs m Q X → Func.wp Γ vibesat_search_m6_body xs m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨F0, h0, ext0, vs0, R, hm60, hb0, hl0, hsp0, hcl0, hm0, hQ⟩
  have hm_e : (SearchMem hp h0 ext0 vs0 ⋆ empHdrFrame hp h0 ⋆ R) m := by
    unfold empHdrFrame; rw [sep_assoc, sep_comm emp R, ← sep_assoc, sep_emp]; exact hm0
  refine vibesat_search_m6_wp_framed Γ empHdrFrame empHdrFrame_ok
    (hFlush.of_le (searchFlushTrailSpecWith_of_spec empHdrFrame_ok))
    (hLucky.of_le (searchLuckySpecWith_of_spec empHdrFrame_ok))
    (hClassify.of_le (searchM6ScalarSpecWith_of_spec empHdrFrame_ok))
    (hSetWm.of_le (searchM6ScalarSpecWith_of_spec empHdrFrame_ok))
    (hProp.of_le (searchPropagateSrchSpecWith_of_spec empHdrFrame_ok))
    (hAnalyze.of_le (searchAnalyzeSpecWith_of_spec empHdrFrame_ok))
    (hReduce.of_le (searchReduceSpecWith_of_spec empHdrFrame_ok))
    hSwitch
    (hRestarting.of_le (searchRestartingSpecWith_of_spec empHdrFrame_ok))
    (hRestart.of_le (restartSpecWith_of_spec empHdrFrame_ok))
    (hReorder.of_le (reorderSpecWith_of_spec empHdrFrame_ok))
    (hRephase.of_le (rephaseSpecWith_of_spec empHdrFrame_ok))
    (hHasElim.of_le searchHasElimCandsSpecWith_of_spec)
    (hSimp.of_le (searchSimplifySpecWith_of_spec empHdrFrame_ok))
    (hDec.of_le (decideSpecWith_of_spec empHdrFrame_ok))
    (hp, ()) m Q X ⟨F0, h0, ext0, vs0, R, hm60, hb0, hl0, hsp0, hcl0, hm_e, ?_⟩
  intro r h' ext' vs' m' hm6' hc' hb' hl' hr h20 h10 hm'
  unfold empHdrFrame at hm'
  rw [sep_emp] at hm'
  exact hQ r h' ext' vs' m' hm6' hc' hb' hl' hr h20 h10 hm'

end LeanQbe.T.Examples.Vibesat.Proofs.Search
