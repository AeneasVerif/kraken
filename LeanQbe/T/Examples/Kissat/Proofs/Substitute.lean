/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Substitute
public import LeanQbe.T.Examples.Kissat.Spec.Arena
public import LeanQbe.T.Examples.Kissat.Spec.Backtrack
public import LeanQbe.T.Examples.Kissat.Spec.Clause
public import LeanQbe.T.Examples.Kissat.Spec.Collect
public import LeanQbe.T.Examples.Kissat.Spec.Extend
public import LeanQbe.T.Examples.Kissat.Spec.Float64
public import LeanQbe.T.Examples.Kissat.Spec.PropSearch
public import LeanQbe.T.Examples.Kissat.Spec.Tiers
public import LeanQbe.T.Examples.Kissat.Spec.Watch
public import LeanQbe.T.Examples.Kissat.Spec.Substitute
public import LeanQbe.T.Examples.Kissat.Proofs.Dense.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Substitute.Deps
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Substitute.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Substitute.kissat_tarjan_pop_scc
import LeanQbe.T.Examples.Kissat.Proofs.Substitute.kissat_determine_representatives
import LeanQbe.T.Examples.Kissat.Proofs.Substitute.kissat_substitute_eliminate_vars
import LeanQbe.T.Examples.Kissat.Proofs.Substitute.kissat_substitute_binaries
import LeanQbe.T.Examples.Kissat.Proofs.Substitute.kissat_substitute_clauses
import LeanQbe.T.Examples.Kissat.Proofs.Substitute.kissat_substitute
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas

/-!
# Canonical Upward-Only Certificate Hub for `Substitute` (`Proofs.Substitute`)

Assembles `SegCert deps Src.Substitute.fns Spec.Substitute.specs` from the `6` per-function
FrameCalc WP proofs under `LeanQbe.T.Examples.Kissat.Proofs.Substitute.*`
(`set_option framecalc.check true`, `0` `Proof.*` imports, `0` `FullMem`, `0` `public section`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Substitute

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Src.Substitute
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Extend
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Substitute
open LeanQbe.T.Examples.Kissat.Proofs.Dense

/-- Small-footprint upstream specification table covering all external callees of
`Src.Substitute`. -/
@[expose] public def deps : List SpecEntry :=
  Spec.Arena.specs ++ Spec.Extend.specs ++ Spec.Clause.specs ++ Spec.Watch.specs ++
    Spec.Collect.specs ++ Spec.PropSearch.specs ++ Spec.Float64.specs ++ Spec.Tiers.specs ++
    [ ⟨"kissat_deactivate_variable", [i64, i32, i32], [],
        Spec.Backtrack.kissatDeactivateVariableSpec, true⟩
    , ⟨"kissat_backtrack", [i64, i64], [], substBacktrackSpec, true⟩ ]

public theorem specs_sigs :
    Spec.Substitute.specs.map SpecEntry.sig = Src.Substitute.fns.map Fn.sig := by
  decide

public theorem specs_nodup :
    (Spec.Substitute.specs.map SpecEntry.name).Nodup := by
  decide

public theorem specs_noExit :
    Spec.Substitute.specs.all SpecEntry.noExit = true := rfl

private theorem tarjanSccCall_of_spec :
    (tarjanSccCallSpecWith substEmpFrame).Le tarjanSccSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨F0, F_cur, h, vs, R, hb, hlen, hsp, hwat, hl0, hm, hQ⟩
  have hm1 := substMem_carve_sub substArrs_nodup tarjanScc_sub_subst tarjanSccArrs_nodup
    hp h vs (substEmpFrame hp h ⋆ R) (by simpa only [sep_assoc] using hm)
  refine ⟨F_cur, h, vs.arena, vs,
    ArrSet h (substArrs.filter (· ∉ tarjanSccArrs)) vs ⋆ substEmpFrame hp h ⋆ R,
    hb.dense, arrLensOk_mono tarjanScc_sub_subst hlen,
    (by have hw := hsp.witness.watches; rw [hsp.dense_zero] at hw; exact hw),
    hsp.witness.inconsistent_sound, by simpa only [sep_assoc] using hm1, ?_⟩
  intro r tc' inc' rsz' asz' repr' tmk' trc' ws1' ws2' wsort' sstk' m' _ _ hl' hr_eq hr_le
    hincu hus hrep _ hm'
  let h' := (((h.set_tmp_cnt tc').set_inconsistent inc').set_res_sz rsz').set_ant_sz asz'
  let vs' : ArrVals :=
    { vs with
      repr := repr', tarjan_mark := tmk', tarjan_reach := trc'
      work_stk1 := ws1', work_stk2 := ws2', wsort := wsort', shrink_stk := sstk' }
  have hfr : DenseHdrFrame h h' := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hm2 := substMem_merge_sub substArrs_nodup tarjanScc_sub_subst tarjanSccArrs_nodup
    hp (h := h) (h' := h') rfl (vs := vs) (vs' := vs') (Rest := substEmpFrame hp h ⋆ R)
    (by simpa only [sep_assoc] using hm')
  have hvs_eq : mergeArrVals tarjanSccArrs vs' vs = vs' := by cases vs; rfl
  rw [hvs_eq] at hm2
  have hw' : CoreWitnessInv F0 F_cur h' vs' :=
    { hsp.witness with inconsistent_sound := hincu }
  have hsp' : SubstSparseInvW F0 F_cur h' vs' :=
    { hsp with witness := hw' }
  have hlen' : ArrLensOk h' substArrs vs' := by
    have hmrg := arrLensOk_merge_sub (h := h) (h' := h') (sub := tarjanSccArrs) rfl hl' hlen
    rwa [hvs_eq] at hmrg
  refine hQ r h' vs' m' (substHdrFrame_of_dense hfr)
    (substHdrBounds_of_denseFrame hfr { hb.dense with } hb) hlen' hsp'
    (denseWatchLargeOk_congr hwat rfl rfl rfl rfl rfl rfl rfl)
    hl0 rfl hr_le hus hrep (fun hpre l hl => hpre l hl) rfl ?_
  dsimp only [substEmpFrame] at hm2 ⊢
  framecalc using hm2

private theorem substElimVarsCall_of_spec :
    (substElimVarsCallSpecWith substEmpFrame).Le substElimVarsSpec := by
  rintro ⟨hp, ucnt, ⟨⟩⟩ m Q X
    ⟨F0, F_cur, h, ext, vs, R, hm6, hb, hlen, hsp, hwat, hl0, hrep, huc, hm, hQ⟩
  have hm1 := substM6Mem_carve_sub substArrs_nodup substElim_sub_subst substElimArrs_nodup
    hp h ext vs (substEmpFrame hp h ⋆ R) (by simpa only [sep_assoc] using hm)
  refine ⟨F0, F_cur, h, ext, vs,
    ArrSet h (substArrs.filter (· ∉ substElimArrs)) vs ⋆ substEmpFrame hp h ⋆ R,
    hm6, hb, arrLensOk_mono substElim_sub_subst hlen,
    ⟨hsp.witness, hl0, hsp.arena_nodup, hsp.dense_zero⟩, hwat, hrep, huc,
    by simpa only [sep_assoc] using hm1, ?_⟩
  intro ok h' ext' vs' m' hm6' hm6r' hfr' hb' hlen' hcore' hwat' hfl' hal' hrefs' hrep' hfail
    hnol hgu hm'
  let vs'' := mergeArrVals substElimArrs vs' vs
  have hm2 := substM6Mem_merge_sub substArrs_nodup substElim_sub_subst substElimArrs_nodup
    hp hfr'.cfg (Rest := substEmpFrame hp h ⋆ R) (by simpa only [sep_assoc] using hm')
  have e_wv : vs''.watch_vec = vs'.watch_vec := mergeArrVals_mem (a := .watch_vec) (by decide)
  have e_ar : vs''.arena = vs'.arena := mergeArrVals_mem (a := .arena) (by decide)
  have e_ws : vs''.watch_stk = vs'.watch_stk := mergeArrVals_mem (a := .watch_stk) (by decide)
  have hw'' : CoreWitnessInv F0 F_cur h' vs'' :=
    coreWitnessInv_congr_vals
      (mergeArrVals_mem (a := .values) (by decide)) (mergeArrVals_mem (a := .level) (by decide))
      (mergeArrVals_mem (a := .reason) (by decide)) (mergeArrVals_mem (a := .trail) (by decide))
      (mergeArrVals_mem (a := .trail_pos) (by decide))
      (mergeArrVals_mem (a := .frame_trail) (by decide)) e_wv e_ar e_ws hcore'.witness
  have hwat'' : DenseWatchLargeOk h' vs'' :=
    denseWatchLargeOk_congr hwat' rfl rfl rfl rfl e_ar e_wv e_ws
  have hmv : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hfr'.cfg
  have hlm'' : vs''.lit_mark = vs.lit_mark := mergeArrVals_not_mem (a := .lit_mark) (by decide)
  have hll'' : vs''.last_learned = vs.last_learned :=
    mergeArrVals_not_mem (a := .last_learned) (by decide)
  have hrp'' : vs''.repr = vs'.repr := mergeArrVals_mem (a := .repr) (by decide)
  have hgu'' : vs''.glue_used = vs'.glue_used := mergeArrVals_mem (a := .glue_used) (by decide)
  have hsp'' : SubstSparseInvW F0 F_cur h' vs'' :=
    { witness := hw''
      lit_mark_zero := fun l hl => by rw [hlm'']; exact hsp.lit_mark_zero l (hmv ▸ hl)
      arena_nodup := by rw [e_ar]; exact hcore'.arena_nodup
      last_learned := by
        rw [e_ar, hll'']; exact lastLearnedWf_of_refs_eq hrefs' hsp.last_learned
      dense_zero := hcore'.dense_zero }
  refine hQ ok h' ext' vs'' m' hm6' hm6r' hfr' hb'
    (arrLensOk_merge_sub hfr'.cfg hlen' hlen) hsp'' hwat'' hcore'.cur_level_zero hfl'
    (by rw [hrp'']; exact hrep') hfail
    (fun hpre l hl => by rw [e_ws, e_wv]; exact hnol hpre l hl)
    (by rw [hgu'']; exact hgu) ?_
  dsimp only [substEmpFrame] at hm2 ⊢
  framecalc using hm2

private theorem substBinsCall_of_spec :
    (substBinsCallSpecWith substEmpFrame).Le substBinsSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨F0, F_cur, h, ext, vs, R, hm6, hb, hlen, hsp, hwat, hl0, hrep, hm, hQ⟩
  have hm1 := substM6Mem_carve_sub substArrs_nodup substBins_sub_subst substBinsArrs_nodup
    hp h ext vs (substEmpFrame hp h ⋆ R) (by simpa only [sep_assoc] using hm)
  refine ⟨F0, F_cur, h, ext, vs,
    ArrSet h (substArrs.filter (· ∉ substBinsArrs)) vs ⋆ substEmpFrame hp h ⋆ R,
    hm6, hb, arrLensOk_mono substBins_sub_subst hlen,
    ⟨⟨hsp.witness, hl0, hsp.arena_nodup, hsp.dense_zero⟩, hsp.lit_mark_zero⟩, hwat, hrep,
    by simpa only [sep_assoc] using hm1, ?_⟩
  intro ok h' ext' vs' m' hm6' hm6r' hfr' hb' hlen' hrw' hwat' hfl' hal' har' hrep' hfail hnol
    hgu hm'
  let vs'' := mergeArrVals substBinsArrs vs' vs
  have hm2 := substM6Mem_merge_sub substArrs_nodup substBins_sub_subst substBinsArrs_nodup
    hp hfr'.cfg (Rest := substEmpFrame hp h ⋆ R) (by simpa only [sep_assoc] using hm')
  have e_wv : vs''.watch_vec = vs'.watch_vec := mergeArrVals_mem (a := .watch_vec) (by decide)
  have e_ar : vs''.arena = vs'.arena := mergeArrVals_mem (a := .arena) (by decide)
  have e_ws : vs''.watch_stk = vs'.watch_stk := mergeArrVals_mem (a := .watch_stk) (by decide)
  have hw'' : CoreWitnessInv F0 F_cur h' vs'' :=
    coreWitnessInv_congr_vals
      (mergeArrVals_mem (a := .values) (by decide)) (mergeArrVals_mem (a := .level) (by decide))
      (mergeArrVals_mem (a := .reason) (by decide)) (mergeArrVals_mem (a := .trail) (by decide))
      (mergeArrVals_mem (a := .trail_pos) (by decide))
      (mergeArrVals_mem (a := .frame_trail) (by decide)) e_wv e_ar e_ws hrw'.core.witness
  have hwat'' : DenseWatchLargeOk (h'.set_oom 1#64) vs'' :=
    denseWatchLargeOk_congr hwat' rfl rfl rfl rfl e_ar e_wv e_ws
  have hlm'' : vs''.lit_mark = vs'.lit_mark := mergeArrVals_mem (a := .lit_mark) (by decide)
  have hll'' : vs''.last_learned = vs.last_learned :=
    mergeArrVals_not_mem (a := .last_learned) (by decide)
  have hrp'' : vs''.repr = vs'.repr := mergeArrVals_mem (a := .repr) (by decide)
  have hgu'' : vs''.glue_used = vs'.glue_used := mergeArrVals_mem (a := .glue_used) (by decide)
  have hsp'' : SubstSparseInvW F0 F_cur h' vs'' :=
    { witness := hw''
      lit_mark_zero := by rw [hlm'']; exact hrw'.lit_mark_zero
      arena_nodup := by rw [e_ar]; exact hrw'.core.arena_nodup
      last_learned := by
        rw [e_ar, hll'']; exact lastLearnedWf_of_refs_eq har' hsp.last_learned
      dense_zero := hrw'.core.dense_zero }
  refine hQ ok h' ext' vs'' m' hm6' hm6r' (substHdrFrame_of_dense hfr') hb'
    (arrLensOk_merge_sub hfr'.cfg hlen' hlen) hsp'' hwat''
    hrw'.core.cur_level_zero hfl' (by rw [hrp'']; exact hrep') hfail
    (fun hok hoom l hl => by rw [e_ws, e_wv]; exact hnol hok hoom l hl)
    (by rw [hgu'']; exact hgu) ?_
  dsimp only [substEmpFrame] at hm2 ⊢
  framecalc using hm2

private theorem substClausesCall_of_spec :
    (substClausesCallSpecWith substEmpFrame).Le substClausesSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X
    ⟨F0, F_cur, h, ext, vs, R, hm6, hb, hlen, hsp, hwat, hnol0, hl0, hrep, hm, hQ⟩
  have hm1 := substM6Mem_carve_sub substArrs_nodup substClauses_sub_subst substClausesArrs_nodup
    hp h ext vs (substEmpFrame hp h ⋆ R) (by simpa only [sep_assoc] using hm)
  refine ⟨F0, F_cur, h, ext, vs,
    ArrSet h (substArrs.filter (· ∉ substClausesArrs)) vs ⋆ substEmpFrame hp h ⋆ R,
    hm6, hb, arrLensOk_mono substClauses_sub_subst hlen,
    ⟨⟨hsp.witness, hl0, hsp.arena_nodup, hsp.dense_zero⟩, hsp.lit_mark_zero⟩, hwat, hnol0, hrep,
    by simpa only [sep_assoc] using hm1, ?_⟩
  intro ok h' ext' vs' m' hm6' hm6r' hfr' hb' hlen' hrw' hwat' hfl' _ hrefs' hrep' hfail hnol hgu
    hm'
  let vs'' := mergeArrVals substClausesArrs vs' vs
  have hm2 := substM6Mem_merge_sub substArrs_nodup substClauses_sub_subst substClausesArrs_nodup
    hp hfr'.cfg (Rest := substEmpFrame hp h ⋆ R) (by simpa only [sep_assoc] using hm')
  have e_wv : vs''.watch_vec = vs'.watch_vec := mergeArrVals_mem (a := .watch_vec) (by decide)
  have e_ar : vs''.arena = vs'.arena := mergeArrVals_mem (a := .arena) (by decide)
  have e_ws : vs''.watch_stk = vs'.watch_stk := mergeArrVals_mem (a := .watch_stk) (by decide)
  have hw'' : CoreWitnessInv F0 F_cur h' vs'' :=
    coreWitnessInv_congr_vals
      (mergeArrVals_mem (a := .values) (by decide)) (mergeArrVals_mem (a := .level) (by decide))
      (mergeArrVals_mem (a := .reason) (by decide)) (mergeArrVals_mem (a := .trail) (by decide))
      (mergeArrVals_mem (a := .trail_pos) (by decide))
      (mergeArrVals_mem (a := .frame_trail) (by decide)) e_wv e_ar e_ws hrw'.core.witness
  have hwat'' : DenseWatchLargeOk (h'.set_oom 1#64) vs'' :=
    denseWatchLargeOk_congr hwat' rfl rfl rfl rfl e_ar e_wv e_ws
  have hlm'' : vs''.lit_mark = vs'.lit_mark := mergeArrVals_mem (a := .lit_mark) (by decide)
  have hll'' : vs''.last_learned = vs.last_learned :=
    mergeArrVals_not_mem (a := .last_learned) (by decide)
  have hrp'' : vs''.repr = vs'.repr := mergeArrVals_mem (a := .repr) (by decide)
  have hgu'' : vs''.glue_used = vs'.glue_used := mergeArrVals_mem (a := .glue_used) (by decide)
  have hsp'' : SubstSparseInvW F0 F_cur h' vs'' :=
    { witness := hw''
      lit_mark_zero := by rw [hlm'']; exact hrw'.lit_mark_zero
      arena_nodup := by rw [e_ar]; exact hrw'.core.arena_nodup
      last_learned := by
        rw [e_ar, hll'']; exact lastLearnedWf_of_refs_eq hrefs' hsp.last_learned
      dense_zero := hrw'.core.dense_zero }
  refine hQ ok h' ext' vs'' m' hm6' hm6r' (substHdrFrame_of_dense hfr') hb'
    (arrLensOk_merge_sub hfr'.cfg hlen' hlen) hsp'' hwat''
    hrw'.core.cur_level_zero hfl' (by rw [hrp'']; exact hrep') hfail
    (fun hpre l hl => by rw [e_ws, e_wv]; exact hnol hpre l hl)
    (by rw [hgu'']; exact hgu) ?_
  dsimp only [substEmpFrame] at hm2 ⊢
  framecalc using hm2

public theorem cert : SegCert deps Src.Substitute.fns Spec.Substitute.specs := by
  intro Γ hDeps hOwn
  have hArena : Γ.Sat Spec.Arena.specs := fun e he => hDeps e (by simp [deps, he])
  have hExtend : Γ.Sat Spec.Extend.specs := fun e he => hDeps e (by simp [deps, he])
  have hPropSearch : Γ.Sat Spec.PropSearch.specs := fun e he => hDeps e (by simp [deps, he])
  have hFloat64 : Γ.Sat Spec.Float64.specs := fun e he => hDeps e (by simp [deps, he])
  have hTiers : Γ.Sat Spec.Tiers.specs := fun e he => hDeps e (by simp [deps, he])
  have hArenaNext : Γ.Has "kissat_arena_next" arenaNextSpec :=
    Spec.Arena.has_kissat_arena_next hArena
  have hWeakenBin : Γ.Has "kissat_weaken_binary" weakenBinarySpec :=
    hExtend.has (e := ⟨"kissat_weaken_binary", [i64, i32, i32], [.bool], weakenBinarySpec, true⟩)
      Spec.Extend.mem_kissat_weaken_binary weakenBinarySpec_xfree
  have hDeact : Γ.Has "kissat_deactivate_variable" Spec.Backtrack.kissatDeactivateVariableSpec :=
    hDeps.has (e := ⟨"kissat_deactivate_variable", [i64, i32, i32], [],
        Spec.Backtrack.kissatDeactivateVariableSpec, true⟩)
      (by simp [deps]) (by xfree)
  have hAssignUnit : Γ.Has "kissat_assign_unit" Spec.Clause.assignUnitSpec :=
    hDeps.has (e := ⟨"kissat_assign_unit", [i64, i32], [.bool],
        Spec.Clause.assignUnitSpec, true⟩)
      (by simp [deps, Spec.Clause.specs]) (by xfree)
  have hAddBinRaw : Γ.Has "kissat_new_binary_clause_raw" Spec.Clause.addBinRawSpec :=
    hDeps.has (e := ⟨"kissat_new_binary_clause_raw", [i64, i32, i32], [i64],
        Spec.Clause.addBinRawSpec, true⟩)
      (by simp [deps, Spec.Clause.specs]) (by xfree)
  have hPushWatch : Γ.Has "kissat_push_watch" Spec.Watch.pushWatchSpec :=
    hDeps.has (e := ⟨"kissat_push_watch", [i64, i32, i32, i32, i32], [.bool],
        Spec.Watch.pushWatchSpec, true⟩)
      (by simp [deps, Spec.Watch.specs]) (by xfree)
  have hDefrag : Γ.Has "kissat_defrag_vectors" Spec.Watch.defragVectorsSpec :=
    hDeps.has (e := ⟨"kissat_defrag_vectors", [i64], [],
        Spec.Watch.defragVectorsSpec, true⟩)
      (by simp [deps, Spec.Watch.specs]) (by xfree)
  have hBacktrack : Γ.Has "kissat_backtrack" substBacktrackSpec :=
    hDeps.has (e := ⟨"kissat_backtrack", [i64, i64], [], substBacktrackSpec, true⟩)
      (by simp [deps]) substBacktrackSpec_xfree
  have hWatchLarge : Γ.Has "kissat_watch_large_clauses" Spec.Collect.watchLargeClausesSpec :=
    hDeps.has (e := ⟨"kissat_watch_large_clauses", [i64], [],
        Spec.Collect.watchLargeClausesSpec, true⟩)
      (by simp [deps, Spec.Collect.specs]) Spec.Collect.watchLargeClausesSpec_xfree
  have hProp := Spec.PropSearch.has_kissat_search_propagate hPropSearch
  have hFlushTrail := Spec.PropSearch.has_kissat_flush_trail hPropSearch
  have hGetWm4 := Spec.Float64.has_kissat_get_watermark4 hFloat64
  have hSetWm4 := Spec.Float64.has_kissat_set_watermark4 hFloat64
  have hF64From := Spec.Float64.has_f64u_from_u64 hFloat64
  have hF64Mul := Spec.Float64.has_f64u_mul hFloat64
  have hF64To := Spec.Float64.has_f64u_to_u64 hFloat64
  have hGetWm := Spec.Tiers.has_kissat_get_watermark hTiers
  have hPop : Γ.Has "kissat_tarjan_pop_scc" tarjanPopSccSpec :=
    hOwn.has (e := ⟨"kissat_tarjan_pop_scc", [i64, i32, i32, i32], [.bool],
        tarjanPopSccSpec, true⟩)
      (by simp [Spec.Substitute.specs]) tarjanPopSccSpec_xfree
  have hTarjan : Γ.Has "kissat_determine_representatives" tarjanSccSpec :=
    hOwn.has (e := ⟨"kissat_determine_representatives", [i64], [i64], tarjanSccSpec, true⟩)
      (by simp [Spec.Substitute.specs]) tarjanSccSpec_xfree
  have hElim : Γ.Has "kissat_substitute_eliminate_vars" substElimVarsSpec :=
    hOwn.has (e := ⟨"kissat_substitute_eliminate_vars", [i64, i64], [.bool],
        substElimVarsSpec, true⟩)
      (by simp [Spec.Substitute.specs]) substElimVarsSpec_xfree
  have hBins : Γ.Has "kissat_substitute_binaries" substBinsSpec :=
    hOwn.has (e := ⟨"kissat_substitute_binaries", [i64], [.bool], substBinsSpec, true⟩)
      (by simp [Spec.Substitute.specs]) substBinsSpec_xfree
  have hClauses : Γ.Has "kissat_substitute_clauses" substClausesSpec :=
    hOwn.has (e := ⟨"kissat_substitute_clauses", [i64], [.bool], substClausesSpec, true⟩)
      (by simp [Spec.Substitute.specs]) substClausesSpec_xfree
  simp only [Src.Substitute.fns, Spec.Substitute.specs]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_tarjan_pop_scc_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_determine_representatives_wp Γ hPop⟩
  · exact ⟨⟨rfl, rfl, rfl⟩,
      kissat_substitute_eliminate_vars_wp Γ hAssignUnit hProp hWeakenBin hDeact⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_substitute_binaries_wp Γ
      (fun a m Q X hs => hPushWatch a m Q X
        (substPushWatchSpecWith_of_spec substBinsArrs_nodup watchPush_sub_substBins a m Q X hs))
      (fun a m Q X hs => hDefrag a m Q X
        (defragVectorsSpecWith_of_spec substBinsArrs_nodup watchPush_sub_substBins a m Q X hs))
      (fun a m Q X hs => hAssignUnit a m Q X
        (assignUnitSpecWith_of_spec substBinsArrs_nodup assignUnit_sub_substBins a m Q X hs))
      (fun a m Q X hs => hProp a m Q X
        (propSearchSpecWith_of_spec substBinsArrs_nodup propSearch_sub_substBins (by decide)
          a m Q X hs))⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_substitute_clauses_wp Γ
      (fun a m Q X hs => hArenaNext a m Q X
        (arenaNextSpecWith_of_spec substClausesArrs_nodup (by decide) a m Q X hs))
      (fun a m Q X hs => hAssignUnit a m Q X
        (assignUnitSpecWith_of_spec substClausesArrs_nodup assignUnit_sub_substClauses a m Q X hs))
      (fun a m Q X hs => hAddBinRaw a m Q X
        (addBinRawSpecWith_of_spec substClausesArrs_nodup addBinRaw_sub_substClauses a m Q X hs))
      (fun a m Q X hs => hProp a m Q X
        (propSearchSpecWith_of_spec substClausesArrs_nodup propSearch_sub_substClauses (by decide)
          a m Q X hs))⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_substitute_wp Γ
      (fun a m Q X hs => hGetWm4 a m Q X (substGetWm4SpecWith_of_spec a m Q X hs))
      (fun a m Q X hs => hSetWm4 a m Q X (substSetWm4SpecWith_of_spec a m Q X hs))
      (fun a m Q X hs => hBacktrack a m Q X (backtrackSpecWith_of_spec a m Q X hs))
      (fun a m Q X hs => hGetWm a m Q X (substGetWmSpecWith_of_spec a m Q X hs))
      hF64From hF64Mul hF64To
      (fun a m Q X hs => hTarjan a m Q X (tarjanSccCall_of_spec a m Q X hs))
      (fun a m Q X hs => hElim a m Q X (substElimVarsCall_of_spec a m Q X hs))
      (fun a m Q X hs => hBins a m Q X (substBinsCall_of_spec a m Q X hs))
      (fun a m Q X hs => hClauses a m Q X (substClausesCall_of_spec a m Q X hs))
      (fun a m Q X hs => hWatchLarge a m Q X (substWatchLargeSpecWith_of_spec a m Q X hs))
      (fun a m Q X hs => hProp a m Q X
        (propSearchSpecWith_of_spec substArrs_nodup propSearch_sub_subst (by decide) a m Q X hs))
      (fun a m Q X hs => hFlushTrail a m Q X (substFlushTrailSpecWith_of_spec a m Q X hs))⟩

end LeanQbe.T.Examples.Kissat.Proofs.Substitute
