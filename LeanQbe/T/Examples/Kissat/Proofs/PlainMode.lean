/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Examples.Kissat.Src.PlainMode
public import LeanQbe.T.Examples.Kissat.Src.InlPolicy
public import LeanQbe.T.Examples.Kissat.Spec.Config
public import LeanQbe.T.Examples.Kissat.Spec.PlainMode
public import LeanQbe.T.Examples.Kissat.Spec.UnsatPkg
public import LeanQbe.T.Examples.Kissat.Proofs.Full
public import LeanQbe.T.Examples.Kissat.Proofs.PlainMode.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Config
import LeanQbe.T.Examples.Kissat.Proofs.Internal.kissat_init_state_impl
import LeanQbe.T.Examples.Kissat.Proofs.Internal.kissat_init_state
import LeanQbe.T.Examples.Kissat.Proofs.Internal.kissat_init_workspace
import LeanQbe.T.Examples.Kissat.Proofs.Deduce
import LeanQbe.T.Examples.Kissat.Proofs.Reduce
import LeanQbe.T.Examples.Kissat.Proofs.Learn
import LeanQbe.T.Examples.Kissat.Proofs.Analyze
import LeanQbe.T.Examples.Kissat.Proofs.Search
import LeanQbe.T.Examples.Kissat.Proofs.Full.Adapters1
import LeanQbe.T.Examples.Kissat.Proofs.Full.Adapters2
import LeanQbe.T.Examples.Kissat.Proofs.Full.Adapters3Part1
import LeanQbe.T.Examples.Kissat.Proofs.Full.Adapters3
import LeanQbe.T.Examples.Kissat.Proofs.Full.AdaptersPropSearch
import LeanQbe.T.Examples.Kissat.Proofs.PlainMode.kissat_solve_bytes_cfg
import LeanQbe.T.Examples.Kissat.Proofs.UnsatPkg
import LeanQbe.T.Examples.Kissat.Proofs.Lib.SubsystemCert
import LeanQbe.T.Examples.Kissat.Proofs.Lib.CertTactics
import LeanQbe.T.FlatLemmas

/-!
# Closed `462`-Function Kissat + `Config` + `--plain` Certificate (`Proofs.PlainMode`)

Assembles `Src.PlainMode.kissatCfgModule` (`462` functions = `418` `Full.kissatFns` + `17`
`Config.fns` + `27` `PlainMode.fns`) into:
1. `fullCfg_moduleOk : ModuleOk fullCfgEnv kissatCfgModule` (`<= std3`, `0` `sorry`, `0` exits).
2. `kissatPlainDualPkg : KissatDualPkg` & `kissatPlainUnsatPkg : KissatUnsatPkg` for the 5-arg
   `"kissat_solve_bytes_plain"` entry (`cfgIdPlain = 1#64`).
3. `fullCfgEnv_solve_bytes_cfg_of` & `fullCfg_solve_bytes_cfg_plain_sound`: end-to-end dual
   SAT+UNSAT + 13-option `PlainOptions13Ok` soundness for `kissat_solve_bytes_cfg`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.PlainMode

open Std.Internal.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Src
open LeanQbe.T.Examples.Kissat.Src.Full
open LeanQbe.T.Examples.Kissat.Src.PlainMode
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Config
open LeanQbe.T.Examples.Kissat.Spec.PlainMode
open LeanQbe.T.Examples.Kissat.Proofs.Lib
open LeanQbe.T.Examples.Kissat.Proofs.Full

/-! ## 1. `27`-Row `plainSpecs` & `462`-Row `fullCfgSpecs` -/

/-- Canonical `27`-row specification table matching `Src.PlainMode.fns` 1-to-1. -/
@[expose] public def plainSpecs : List SpecEntry :=
  [ ⟨"kissat_plain_calc_extend_cap", [i64], [i64], Spec.Internal.kissatCalcExtendCapSpec, true⟩
  , ⟨"kissat_plain_init_state_impl", [i64, i64, i64, i64, i64], [.bool],
      Spec.Internal.kissatInitStateImplSpec, true⟩
  , ⟨"kissat_plain_init_state", [i64, i64, i64, i64, i64], [.bool],
      Spec.Internal.kissatInitStateSpec, true⟩
  , ⟨"kissat_plain_init_workspace", [i64, i64, i64, i64, i64], [i64],
      Spec.Internal.kissatInitWorkspaceFullSpec, true⟩
  , ⟨"kissat_plain_delaying", [i64, i64], [.bool], Spec.Tiers.delayingSpec, true⟩
  , ⟨"kissat_plain_no_compact", [i64], [.bool], Spec.Compact.compactNeededSpec, true⟩
  , ⟨"kissat_plain_no_eager_subsume", [i64, i64], [], Spec.Learn.eagerSubsumeSpec, true⟩
  , ⟨"kissat_plain_no_bin_otfs", [i64, i32, i32], [.bool], Spec.Deduce.binaryOtfsSpec, true⟩
  , ⟨"kissat_plain_no_large_otfs", [i64, i32, i32], [.bool], Spec.Deduce.largeOtfsSpec, true⟩
  , ⟨"kissat_plain_classify", [i64], [], Proofs.Reduce.classifySpec, true⟩
  , ⟨"kissat_plain_switch_mode", [i64], [],
      Proofs.Search.searchM6ScalarSpecWith [] Proofs.Search.empHdrFrame, true⟩
  , ⟨"kissat_plain_restart", [i64], [], Proofs.Search.restartSpec, true⟩
  , ⟨"kissat_plain_reorder", [i64, i64], [i64], Proofs.Search.reorderSpec, true⟩
  , ⟨"kissat_plain_rephase", [i64], [], Proofs.Search.rephaseSpec, true⟩
  , ⟨"kissat_plain_simplify", [i64, .bool, .bool], [i64], Spec.Search.simplifySpec, true⟩
  , ⟨"kissat_plain_deduce_uip", [i64], [i64], Spec.Deduce.deduceFirstUipSpec, true⟩
  , ⟨"kissat_plain_reduce", [i64, .bool], [i64], Spec.Reduce.reduceSpec, true⟩
  , ⟨"kissat_plain_learn_clause", [i64, i64], [i64], Spec.Learn.learnClauseSpec, true⟩
  , ⟨"kissat_plain_analyze_reasons", [i64], [], Spec.Analyze.analyzeReasonsSpec, true⟩
  , ⟨"kissat_plain_analyze_failed", [i64], [i64], Spec.Analyze.anaFailedLitSpec, true⟩
  , ⟨"kissat_plain_analyze_core", [i64], [i64], Spec.Analyze.analyzeCoreSpec, true⟩
  , ⟨"kissat_plain_analyze", [i64], [i64], Spec.Analyze.analyzeSpec, true⟩
  , ⟨"kissat_plain_preprocess", [i64], [i64], Spec.Search.preprocessSpec, true⟩
  , ⟨"kissat_plain_search", [i64], [i64], Spec.Search.searchSpec, true⟩
  , ⟨"kissat_plain_solve_bytes_seeded", [i64, i64, i64, i64, i64, i64], [i64],
      Solver.solveBytesSeededDualSpec, true⟩
  , ⟨"kissat_solve_bytes_plain", [i64, i64, i64, i64, i64], [i64],
      Solver.solveBytesDualSpec, true⟩
  , ⟨"kissat_solve_bytes_cfg", [i64, i64, i64, i64, i64, i64], [i64],
      solveBytesCfgDualSpec, true⟩
  ]

/-- Combined `462`-row specification table matching `Src.PlainMode.kissatCfgFns` 1-to-1. -/
@[expose] public def fullCfgSpecs : List SpecEntry :=
  Full.fullSpecs ++ Spec.Config.specs ++ plainSpecs

/-- Canonical `462`-function environment for `Src.PlainMode.kissatCfgModule`. -/
@[expose] public def fullCfgEnv : Env :=
  Env.ofTable fullCfgSpecs

public theorem plainSpecs_sigs :
    plainSpecs.map SpecEntry.sig = Src.PlainMode.fns.map Fn.sig := by
  decide

public theorem plainSpecs_noExit :
    plainSpecs.all SpecEntry.noExit = true := rfl

public theorem fullCfgSpecs_sigs :
    fullCfgSpecs.map SpecEntry.sig = kissatCfgModule.fns.map Fn.sig := by
  rw [kissatCfgModule_fns]
  unfold fullCfgSpecs kissatCfgFns
  simp only [List.map_append, Full.fullSpecs_sigs, kissatModule_fns,
    Proofs.Config.specs_sigs, plainSpecs_sigs]

public theorem fullCfgSpecs_names :
    fullCfgSpecs.map SpecEntry.name = kissatCfgModule.fns.map Fn.name :=
  names_eq_of_sigs_eq fullCfgSpecs_sigs

public theorem kissatCfgModule_checkAcyclicTrie :
    kissatCfgModule.checkAcyclicTrie = true := by
  t_kernel_rfl

private theorem allFns_of_forall {P : Fn → Prop} :
    ∀ {fs : List Fn}, (∀ f ∈ fs, P f) → AllFns P fs
  | [], _ => trivial
  | _ :: _, h =>
      ⟨h _ List.mem_cons_self, allFns_of_forall (fun _ hf => h _ (List.mem_cons_of_mem _ hf))⟩

public theorem kissatCfgModule_allWf : AllFns Fn.Wf kissatCfgModule.fns :=
  allFns_of_forall kissatCfgModule_wf

public theorem fullCfgSpecs_nodup : (fullCfgSpecs.map SpecEntry.name).Nodup :=
  nodup_of_checkAcyclicTrie kissatCfgModule_checkAcyclicTrie fullCfgSpecs_names

public theorem fullCfgSpecs_noExit : ∀ e ∈ fullCfgSpecs, e.noExit = true := by
  intro e he
  rcases List.mem_append.mp he with hFC | hP
  · rcases List.mem_append.mp hFC with hF | hC
    · exact Full.fullSpecs_noExit e hF
    · exact List.all_eq_true.mp Proofs.Config.specs_noExit e hC
  · exact List.all_eq_true.mp plainSpecs_noExit e hP

public theorem fullCfgEnv_noExit :
    ∀ f ∈ kissatCfgModule.fns, ∀ args m Q X X',
      fullCfgEnv f.name f.as f.rs args m Q X → fullCfgEnv f.name f.as f.rs args m Q X' :=
  fun f _ args m Q X X' h =>
    Env.ofTable_noExit fullCfgSpecs_noExit f.name f.as f.rs args m Q X X' h

/-! ## 2. Lifting `TableImpl (renameEnv Γ plainRen)` & Proving `plainTableImpl` -/

private theorem sat_rename_of_fixed {Γ : Env} {tbl : List SpecEntry}
    (hSat : Γ.Sat tbl) (hFix : ∀ e ∈ tbl, plainRen e.name = e.name) :
    (renameEnv Γ plainRen).Sat tbl := by
  intro e he xs m Q X hs
  dsimp only [renameEnv]
  rw [hFix e he]
  exact hSat e he xs m Q X hs

private theorem has_rename_of_eq {Γ : Env} {f : Sym} {as bs : List Ty} {S : Spec as bs}
    (h : Γ.Has (plainRen f) S) : (renameEnv Γ plainRen).Has f S :=
  fun xs m Q X hs => h xs m Q X hs

private theorem eff_of_has {Γ : Env} {orig : Sym} {as rs : List Ty} {S : Spec as rs}
    (p : Γ.Has (plainRen orig) S) (hX : S.XFree) :
    (renameEnv Γ plainRen).Has orig (⟨orig, as, rs, S, true⟩ : SpecEntry).eff :=
  fun xs m Q X hs => p xs m Q X (hX xs m Q _ X hs)

private theorem impl_of_tableImpl_at {Γ : Env} {f : Fn} {S : Spec f.as f.rs} (hX : S.XFree) :
    ∀ {fns : List Fn} {specs : List SpecEntry} (k : Nat),
      TableImpl Γ fns specs → fns[k]? = some f →
      specs[k]? = some ⟨f.name, f.as, f.rs, S, true⟩ →
      ∀ xs m Q X, S xs m Q X → Func.wp Γ f.body xs m Q X
  | _ :: _, _ :: _, 0, ⟨⟨⟨_, h1, h2⟩, hwp⟩, _⟩, rfl, rfl => by
      dsimp only at h1 h2 hwp
      cases h1; cases h2
      intro xs m Q X hs
      exact hwp xs m Q X (hX xs m Q X _ hs)
  | _ :: _, _ :: _, k + 1, ⟨_, tl⟩, hf, he =>
      impl_of_tableImpl_at hX k tl hf he

private theorem tiers_wmGet_le : Spec.Tiers.wmGetSpec.Le Spec.Tiers.getWatermarkSpec := by
  rintro ⟨h, kind, ⟨⟩⟩ m Q X hs
  have hk : kind.toNat < 8 := by obtain ⟨_, _, _, _, hk0, _⟩ := hs; exact hk0
  dsimp only [Spec.Tiers.getWatermarkSpec]
  split
  · exact hs
  · rename_i hnk; exact absurd hk hnk

private theorem configDeps_sat {Γ : Env} (hFull : Γ.Sat Full.fullSpecs) :
    Γ.Sat Proofs.Config.deps := by
  have hLeaf : Γ.Sat Full.fullLeafSpecs := hFull.left
  have hPre : Γ.Sat FullLeaf.prePropLeafSpecs := hLeaf.left.left
  sat_deps [hPre] using [tiers_wmGet_le, tiers_wmSet_le]

private theorem reduceDeps_sat_orig {Γ : Env} (hLeaf : Γ.Sat Full.fullLeafSpecs) :
    Γ.Sat Proofs.Reduce.deps := by
  have hPre : Γ.Sat FullLeaf.prePropLeafSpecs := hLeaf.left.left
  have hProp : Γ.Sat Spec.PropSearch.specs := hLeaf.left.right
  have hPost : Γ.Sat FullLeaf.postPropLeafSpecs := hLeaf.right
  sat_deps [hPre, hProp, hPost] using [
    tiers_wmSet_le, reduce_decClauseCount_le, reduce_isqrt_le, reduce_backtrack_le,
    reduce_searchPropagate_le, reduce_tierLimits_le, reduce_log10_le, reduce_sub_le,
    reduce_div_le, reduce_toU64_le, reduce_mul_le, reduce_fromU64_le,
    reduce_sparseCollectReduce_le, reduce_sparseCollect_le, reduce_classify_le
  ]

private theorem deduceWatchDeps_sat_orig {Γ : Env} (hPre : Γ.Sat FullLeaf.prePropLeafSpecs) :
    Γ.Sat Proofs.Deduce.watchDeps := by
  sat_deps [hPre] using [
    deduce_defragVectors_le, deduce_pushWatch_le, deduce_unwatchLarge_le
  ]

private theorem learnExtDeps_sat_orig {Γ : Env} (hPre : Γ.Sat FullLeaf.prePropLeafSpecs) :
    Γ.Sat (Proofs.Learn.deps.drop Spec.Reduce.specs.length) := by
  change Γ.Sat
    [ ⟨"kissat_backtrack_after_conflict", [i64, i64], [],
        Proofs.Learn.backtrackAfterConflictSpec, true⟩
    , ⟨"kissat_assign_at_level", [i64, i32, i32, i32], [],
        Proofs.Learn.assignAtLevelSpec, true⟩
    , ⟨"kissat_defrag_vectors", [i64], [], Proofs.Learn.defragVectorsSpec, true⟩
    , ⟨"kissat_push_watch", [i64, i32, i32, i32, i32], [.bool],
        Proofs.Learn.pushWatchSpec, true⟩
    , ⟨"kissat_unwatch_large", [i64, i32, i32], [], Proofs.Learn.unwatchLargeSpec, true⟩
    , ⟨"kissat_new_clause", [i64, i32, i32, .bool], [i64],
        Proofs.Learn.newClauseSpec, true⟩ ]
  sat_deps [hPre] using [
    learn_backtrackAfterConflict_le, learn_assignAtLevel_le, learn_defragVectors_le,
    learn_pushWatch_le, learn_unwatchLarge_le, learn_newClause_le
  ]

private theorem analyzeDeps_sat_orig {Γ : Env} (hLeaf : Γ.Sat Full.fullLeafSpecs) :
    Γ.Sat Proofs.Analyze.deps := by
  have hPre : Γ.Sat FullLeaf.prePropLeafSpecs := hLeaf.left.left
  have hPost : Γ.Sat FullLeaf.postPropLeafSpecs := hLeaf.right
  sat_deps [hPre, hPost] using [
    analyze_resetAnalyzed_le, analyze_bumpAnalyzed_le, analyze_btAfterConfl0_le,
    analyze_assignAtLevel0_le, analyze_tickReluctant_le, analyze_updateSmooth_le,
    analyze_delaying_le, analyze_decisionRateAllow_le, analyze_bumpDelay_le,
    analyze_reduceDelay_le, analyze_deduce1uip_le, analyze_updateTierLimits_le,
    analyze_drUpdate_le
  ]

private theorem plainTableImpl (Γ : Env) (hFull : Γ.Sat Full.fullSpecs)
    (hCfg : Γ.Sat Spec.Config.specs) (hPlain : Γ.Sat plainSpecs) :
    TableImpl Γ Src.PlainMode.fns plainSpecs := by
  let Γ' := renameEnv Γ plainRen
  have hLeaf : Γ.Sat Full.fullLeafSpecs := hFull.left
  have hSearchOrig : Γ.Sat Spec.Search.dualSpecs := hFull.right
  have hPre : Γ.Sat FullLeaf.prePropLeafSpecs := hLeaf.left.left
  have hPost : Γ.Sat FullLeaf.postPropLeafSpecs := hLeaf.right
  have hSDepsOrig : Γ.Sat Proofs.Search.deps := Full.leafSat_searchDeps hLeaf
  -- Extract plainSpecs rows 0..25
  have p0 : Γ.Has "kissat_plain_calc_extend_cap" Spec.Internal.kissatCalcExtendCapSpec :=
    SpecTable.has_at hPlain 0 rfl (by unfold Spec.Internal.kissatCalcExtendCapSpec; xfree)
  have p1 : Γ.Has "kissat_plain_init_state_impl" Spec.Internal.kissatInitStateImplSpec :=
    SpecTable.has_at hPlain 1 rfl (by xfree)
  have p2 : Γ.Has "kissat_plain_init_state" Spec.Internal.kissatInitStateSpec :=
    SpecTable.has_at hPlain 2 rfl (by xfree)
  have p3 : Γ.Has "kissat_plain_init_workspace" Spec.Internal.kissatInitWorkspaceFullSpec :=
    SpecTable.has_at hPlain 3 rfl (by xfree)
  have p4 : Γ.Has "kissat_plain_delaying" Spec.Tiers.delayingSpec :=
    SpecTable.has_at hPlain 4 rfl (by unfold Spec.Tiers.delayingSpec; xfree)
  have p5 : Γ.Has "kissat_plain_no_compact" Spec.Compact.compactNeededSpec :=
    SpecTable.has_at hPlain 5 rfl (by unfold Spec.Compact.compactNeededSpec; xfree)
  have p6 : Γ.Has "kissat_plain_no_eager_subsume" Spec.Learn.eagerSubsumeSpec :=
    SpecTable.has_at hPlain 6 rfl (by unfold Spec.Learn.eagerSubsumeSpec; xfree)
  have p7 : Γ.Has "kissat_plain_no_bin_otfs" Spec.Deduce.binaryOtfsSpec :=
    SpecTable.has_at hPlain 7 rfl (by unfold Spec.Deduce.binaryOtfsSpec; xfree)
  have p8 : Γ.Has "kissat_plain_no_large_otfs" Spec.Deduce.largeOtfsSpec :=
    SpecTable.has_at hPlain 8 rfl (by unfold Spec.Deduce.largeOtfsSpec; xfree)
  have p9 : Γ.Has "kissat_plain_classify" Proofs.Reduce.classifySpec :=
    SpecTable.has_at hPlain 9 rfl (by unfold Proofs.Reduce.classifySpec; xfree)
  have p10 : Γ.Has "kissat_plain_switch_mode"
      (Proofs.Search.searchM6ScalarSpecWith [] Proofs.Search.empHdrFrame) :=
    SpecTable.has_at hPlain 10 rfl (by unfold Proofs.Search.searchM6ScalarSpecWith; xfree)
  have p11 : Γ.Has "kissat_plain_restart" Proofs.Search.restartSpec :=
    SpecTable.has_at hPlain 11 rfl (by unfold Proofs.Search.restartSpec; xfree)
  have p12 : Γ.Has "kissat_plain_reorder" Proofs.Search.reorderSpec :=
    SpecTable.has_at hPlain 12 rfl (by unfold Proofs.Search.reorderSpec; xfree)
  have p13 : Γ.Has "kissat_plain_rephase" Proofs.Search.rephaseSpec :=
    SpecTable.has_at hPlain 13 rfl (by unfold Proofs.Search.rephaseSpec; xfree)
  have p14 : Γ.Has "kissat_plain_simplify" Spec.Search.simplifySpec :=
    SpecTable.has_at hPlain 14 rfl Spec.Search.simplifySpec_xfree
  have p15 : Γ.Has "kissat_plain_deduce_uip" Spec.Deduce.deduceFirstUipSpec :=
    SpecTable.has_at hPlain 15 rfl (by unfold Spec.Deduce.deduceFirstUipSpec; xfree)
  have p16 : Γ.Has "kissat_plain_reduce" Spec.Reduce.reduceSpec :=
    SpecTable.has_at hPlain 16 rfl Spec.Reduce.reduceSpec_xfree
  have p17 : Γ.Has "kissat_plain_learn_clause" Spec.Learn.learnClauseSpec :=
    SpecTable.has_at hPlain 17 rfl (by unfold Spec.Learn.learnClauseSpec; xfree)
  have p18 : Γ.Has "kissat_plain_analyze_reasons" Spec.Analyze.analyzeReasonsSpec :=
    SpecTable.has_at hPlain 18 rfl (by unfold Spec.Analyze.analyzeReasonsSpec; xfree)
  have p19 : Γ.Has "kissat_plain_analyze_failed" Spec.Analyze.anaFailedLitSpec :=
    SpecTable.has_at hPlain 19 rfl (by unfold Spec.Analyze.anaFailedLitSpec; xfree)
  have p20 : Γ.Has "kissat_plain_analyze_core" Spec.Analyze.analyzeCoreSpec :=
    SpecTable.has_at hPlain 20 rfl (by unfold Spec.Analyze.analyzeCoreSpec; xfree)
  have p21 : Γ.Has "kissat_plain_analyze" Spec.Analyze.analyzeSpec :=
    SpecTable.has_at hPlain 21 rfl Spec.Analyze.analyzeSpec_xfree
  have p22 : Γ.Has "kissat_plain_preprocess" Spec.Search.preprocessSpec :=
    SpecTable.has_at hPlain 22 rfl Spec.Search.preprocessSpec_xfree
  have p23 : Γ.Has "kissat_plain_search" Spec.Search.searchSpec :=
    SpecTable.has_at hPlain 23 rfl Spec.Search.searchSpec_xfree
  have p24 : Γ.Has "kissat_plain_solve_bytes_seeded" Solver.solveBytesSeededDualSpec :=
    SpecTable.has_at hPlain 24 rfl
      (by unfold Solver.solveBytesSeededDualSpec Spec.Lib.FnContract.toSpec; xfree)
  have p25 : Γ.Has "kissat_solve_bytes_plain" Solver.solveBytesDualSpec :=
    SpecTable.has_at hPlain 25 rfl
      (by unfold Solver.solveBytesDualSpec Spec.Lib.FnContract.toSpec; xfree)
  -- Leaf callee capabilities in Γ
  have hFloatOrig : Γ.Sat Spec.Float64.specs := by sat_proj hPre
  have hDimacsOrig : Γ.Sat Spec.Dimacs.specs := by sat_proj hPre
  have hTiersOrig : Γ.Sat Spec.Tiers.specs := by sat_proj hPre
  have hIntOrig : Γ.Sat Spec.Internal.fullSpecs := by sat_proj hPre
  have hRedDepsOrig := reduceDeps_sat_orig hLeaf
  have hClsOrig : Γ.Has "kissat_classify" Proofs.Reduce.classifySpec :=
    SpecTable.has_at hRedDepsOrig.right 15 rfl (by unfold Proofs.Reduce.classifySpec; xfree)
  have hGetWm4 : Γ.Has "kissat_get_watermark4" Spec.Float64.getWatermark4Spec :=
    SpecTable.has_at hFloatOrig 14 rfl (by xfree)
  have hSetWm4 : Γ.Has "kissat_set_watermark4" Spec.Float64.setWatermark4Spec :=
    SpecTable.has_at hFloatOrig 15 rfl (by xfree)
  have hSwOrig : Γ.Has "kissat_switch_search_mode"
      (Proofs.Search.searchM6ScalarSpecWith [] Proofs.Search.empHdrFrame) :=
    SpecTable.has_at hSDepsOrig.right 12 rfl
      (by unfold Proofs.Search.searchM6ScalarSpecWith; xfree)
  have hBackOrig : Γ.Has "kissat_backtrack" Proofs.Search.backtrackSpec :=
    SpecTable.has_at hSDepsOrig.right 8 rfl (by unfold Proofs.Search.backtrackSpec; xfree)
  have hPropOrig : Γ.Has "kissat_search_propagate" Proofs.Search.searchPropagateSpec :=
    SpecTable.has_at hSDepsOrig.right 4 rfl (by unfold Proofs.Search.searchPropagateSpec; xfree)
  have hSetCfg : Γ.Has "kissat_set_configuration" setConfigurationSpec :=
    SpecTable.has_at hCfg 16 rfl (by xfree)
  have hCfgFlag : Γ.Has "kissat_config_flag" configFlagSpec :=
    SpecTable.has_at hCfg 6 rfl (by xfree)
  have hSolveOrig : Γ.Has "kissat_solve_bytes" Solver.solveBytesDualSpec :=
    Spec.Search.has_kissat_solve_bytes_dual hSearchOrig
  -- 1. Internal renamed functions (direct WP lift)
  have wp1 := wp_renameFuncCalls (Proofs.Internal.kissat_init_state_impl_wp Γ'
    (has_rename_of_eq (Spec.Dimacs.has_kissat_parse_header hDimacsOrig))
    (has_rename_of_eq (SpecTable.has_at hIntOrig 2 rfl (by xfree)))
    (has_rename_of_eq (SpecTable.has_at hIntOrig 5 rfl (by xfree)))
    (has_rename_of_eq p0)
    (has_rename_of_eq (SpecTable.has_at hIntOrig 7 rfl (by xfree)))
    (has_rename_of_eq (SpecTable.has_at hIntOrig 8 rfl (by xfree)))
    (has_rename_of_eq (SpecTable.has_at hIntOrig 4 rfl (by xfree)))
    (has_rename_of_eq (SpecTable.has_at hIntOrig 0 rfl (by xfree)))
    (has_rename_of_eq (SpecTable.has_at hIntOrig 1 rfl (by xfree))))
  have wp2 := wp_renameFuncCalls (Proofs.Internal.kissat_init_state_wp Γ' (has_rename_of_eq p1))
  have wp3 := wp_renameFuncCalls (Proofs.Internal.kissat_init_workspace_full_wp Γ'
    (has_rename_of_eq p2) (has_rename_of_eq (SpecTable.has_at hTiersOrig 0 rfl (by xfree))))
  -- 2. Deduce (`Proofs.Deduce.cert Γ'`)
  have hTiers' : Γ'.Sat Spec.Tiers.specs := by
    intro e he
    have he0 := he
    simp only [Spec.Tiers.specs, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact eff_of_has p4 (by unfold Spec.Tiers.delayingSpec; xfree)
      | exact hTiersOrig _ he0
  have hDedDeps' : Γ'.Sat Proofs.Deduce.deps := by
    have hAr' : Γ'.Sat Spec.Arena.specs := sat_rename_of_fixed (by sat_proj hPre) (by decide)
    have hWt' : Γ'.Sat Proofs.Deduce.watchDeps :=
      sat_rename_of_fixed (deduceWatchDeps_sat_orig hPre) (by decide)
    have hLimOrig : Γ.Sat Spec.Limits.specs := by sat_proj hPre
    have hExt' : Γ'.Sat
        [ ⟨"kissat_dec_clause_count", [i64, i32], [], Spec.Limits.decClauseCountSpec, true⟩
        , ⟨"kissat_mark_added_literal", [i64, i32], [], Spec.Limits.markAddedLiteralSpec, true⟩ ] :=
      sat_rename_of_fixed (by sat_deps [hLimOrig]) (by decide)
    exact ((hAr'.append hTiers').append hWt').append hExt'
  have hDedOrig : Γ.Sat Spec.Deduce.specs := by sat_proj hPost
  have hDedOwn' : Γ'.Sat Spec.Deduce.specs := by
    intro e he
    have he0 := he
    simp only [Spec.Deduce.specs, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hDedOrig _ he0
    · exact hDedOrig _ he0
    · exact hDedOrig _ he0
    · exact eff_of_has p8 (by unfold Spec.Deduce.largeOtfsSpec; xfree)
    · exact eff_of_has p7 (by unfold Spec.Deduce.binaryOtfsSpec; xfree)
    · exact hDedOrig _ he0
    · exact eff_of_has p15 (by unfold Spec.Deduce.deduceFirstUipSpec; xfree)
  have hDedCert := Proofs.Deduce.cert Γ' hDedDeps' hDedOwn'
  have wp15 := wp_renameFuncCalls
    (impl_of_tableImpl_at (f := Src.Deduce.kissat_deduce_first_uip_clause)
      (by unfold Spec.Deduce.deduceFirstUipSpec; xfree) 6 hDedCert rfl rfl)
  -- 3. Reduce (`Proofs.Reduce.cert Γ'`)
  have hCompOrig : Γ.Sat Spec.Compact.specs := by sat_proj hPost
  have hComp' : Γ'.Sat Spec.Compact.specs := by
    intro e he
    have he0 := he
    simp only [Spec.Compact.specs, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact eff_of_has p5 (by unfold Spec.Compact.compactNeededSpec; xfree)
    all_goals exact hCompOrig _ he0
  have hRedDeps' : Γ'.Sat Proofs.Reduce.deps := by
    have hAr' : Γ'.Sat Spec.Arena.specs := sat_rename_of_fixed (by sat_proj hPre) (by decide)
    have hTailOrig := hRedDepsOrig.right
    have hTail' : Γ'.Sat (Proofs.Reduce.deps.drop
        (Spec.Arena.specs.length + Spec.Compact.specs.length)) := by
      intro e he
      have he0 := he
      change e ∈
        [ ⟨"kissat_mark_reason_clauses", [i64, .bool], [], Spec.Collect.markReasonsSpec, true⟩
        , ⟨"kissat_set_watermark", [i64, i64, i64], [], Spec.Tiers.wmSetSpec, true⟩
        , ⟨"kissat_dec_clause_count", [i64, i32], [], Proofs.Reduce.decClauseCountSpec, true⟩
        , ⟨"kissat_isqrt", [i64], [i64], Proofs.Reduce.pure1Spec, true⟩
        , ⟨"kissat_backtrack", [i64, i64], [], Proofs.Reduce.backtrackSpec, true⟩
        , ⟨"kissat_search_propagate", [i64], [i64], Proofs.Reduce.searchPropagateSpec, true⟩
        , ⟨"kissat_compute_and_set_tier_limits", [i64], [], Proofs.Reduce.tierLimitsSpec, true⟩
        , ⟨"f64u_log10_u64", [i64], [i64], Proofs.Reduce.pure1Spec, true⟩
        , ⟨"f64u_sub", [i64, i64], [i64], Proofs.Reduce.pure2Spec, true⟩
        , ⟨"f64u_div", [i64, i64], [i64], Proofs.Reduce.pure2Spec, true⟩
        , ⟨"f64u_to_u64", [i64], [i64], Proofs.Reduce.pure1Spec, true⟩
        , ⟨"f64u_mul", [i64, i64], [i64], Proofs.Reduce.pure2Spec, true⟩
        , ⟨"f64u_from_u64", [i64], [i64], Proofs.Reduce.pure1Spec, true⟩
        , ⟨"kissat_sparse_collect_reduce", [i64, .bool], [i64],
            Proofs.Reduce.sparseCollectReduceSpec, true⟩
        , ⟨"kissat_sparse_collect", [i64], [i64], Proofs.Reduce.sparseCollectSpec, true⟩
        , ⟨"kissat_classify", [i64], [], Proofs.Reduce.classifySpec, true⟩ ] at he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl
      all_goals first
        | exact eff_of_has p9 (by unfold Proofs.Reduce.classifySpec; xfree)
        | exact hTailOrig _ he0
    exact (hAr'.append hComp').append hTail'
  have hRedOrig : Γ.Sat Spec.Reduce.specs := by sat_proj hPost
  have hRedOwn' : Γ'.Sat Spec.Reduce.specs := by
    intro e he
    have he0 := he
    simp only [Spec.Reduce.specs, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl
    · exact hRedOrig _ he0
    · exact hRedOrig _ he0
    · exact hRedOrig _ he0
    · exact eff_of_has p16 Spec.Reduce.reduceSpec_xfree
    · exact hRedOrig _ he0
  have hRedCert := Proofs.Reduce.cert Γ' hRedDeps' hRedOwn'
  have wp16 := wp_renameFuncCalls
    (impl_of_tableImpl_at (f := Src.Reduce.kissat_reduce)
      Spec.Reduce.reduceSpec_xfree 3 hRedCert rfl rfl)
  -- 4. Learn (`Proofs.Learn.cert Γ'`)
  have hLearnDeps' : Γ'.Sat Proofs.Learn.deps :=
    hRedOwn'.append (sat_rename_of_fixed (learnExtDeps_sat_orig hPre) (by decide))
  have hLearnOrig : Γ.Sat Spec.Learn.specs := by sat_proj hPost
  have hLearnOwn' : Γ'.Sat Spec.Learn.specs := by
    intro e he
    have he0 := he
    simp only [Spec.Learn.specs, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact hLearnOrig _ he0
    · exact hLearnOrig _ he0
    · exact eff_of_has p6 (by unfold Spec.Learn.eagerSubsumeSpec; xfree)
    · exact eff_of_has p17 (by unfold Spec.Learn.learnClauseSpec; xfree)
  have hLearnCert := Proofs.Learn.cert Γ' hLearnDeps' hLearnOwn'
  have wp17 := wp_renameFuncCalls
    (impl_of_tableImpl_at (f := Src.Learn.kissat_learn_clause)
      (by unfold Spec.Learn.learnClauseSpec; xfree) 3 hLearnCert rfl rfl)
  -- 5. Analyze (`Proofs.Analyze.cert Γ'`)
  have hAnaDepsOrig := analyzeDeps_sat_orig hLeaf
  have hMin' : Γ'.Sat Spec.Minimize.specs := sat_rename_of_fixed (by sat_proj hPost) (by decide)
  have hAnaExtOrig := hAnaDepsOrig.right
  have hAnaExt' : Γ'.Sat
      (Proofs.Analyze.deps.drop (Spec.Learn.specs.length + Spec.Minimize.specs.length)) := by
    intro e he
    have he0 := he
    change e ∈
      [ ⟨"kissat_reset_analyzed", [i64], [], Proofs.Analyze.resetAnalyzedSpec, true⟩
      , ⟨"kissat_bump_analyzed", [i64, .bool], [], Proofs.Analyze.bumpAnalyzedSpec, true⟩
      , ⟨"kissat_backtrack_without_updating_phases", [i64, i64], [],
          Spec.Backtrack.backtrackWithoutUpdatingPhasesSpec, true⟩
      , ⟨"kissat_assign_at_level", [i64, i32, i32, i32], [],
          Proofs.Analyze.assignAtLevel0Spec, true⟩
      , ⟨"kissat_tick_reluctant", [i64], [], Proofs.Analyze.hdrScratchVoidSpec [], true⟩
      , ⟨"kissat_update_smooth", [i64, i64], [], Proofs.Analyze.hdrScratchVoidSpec [i64], true⟩
      , ⟨"kissat_delaying", [i64, i64], [.bool], Proofs.Analyze.m6DelayW2aSpec [i64] [.bool], true⟩
      , ⟨"kissat_decision_rate_allow", [i64], [.bool],
          Proofs.Analyze.m6DelayW2aSpec [] [.bool], true⟩
      , ⟨"kissat_bump_delay", [i64, i64], [], Proofs.Analyze.m6DelayW2aSpec [i64] [], true⟩
      , ⟨"kissat_reduce_delay", [i64, i64], [], Proofs.Analyze.m6DelayW2aSpec [i64] [], true⟩
      , ⟨"kissat_deduce_first_uip_clause", [i64], [i64], Proofs.Analyze.deduce1uipSpec, true⟩
      , ⟨"kissat_update_tier_limits", [i64], [], Proofs.Analyze.updateTierLimitsSpec, true⟩
      , ⟨"kissat_decision_rate_update", [i64], [], Proofs.Analyze.drUpdateSpec, true⟩ ] at he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hAnaExtOrig _ he0
    · exact hAnaExtOrig _ he0
    · exact hAnaExtOrig _ he0
    · exact hAnaExtOrig _ he0
    · exact hAnaExtOrig _ he0
    · exact hAnaExtOrig _ he0
    · exact eff_of_has (p4.of_le analyze_delaying_le)
        (by unfold Proofs.Analyze.m6DelayW2aSpec; xfree)
    · exact hAnaExtOrig _ he0
    · exact hAnaExtOrig _ he0
    · exact hAnaExtOrig _ he0
    · exact eff_of_has (p15.of_le analyze_deduce1uip_le)
        (by unfold Proofs.Analyze.deduce1uipSpec; xfree)
    · exact hAnaExtOrig _ he0
    · exact hAnaExtOrig _ he0
  have hAnaDeps' : Γ'.Sat Proofs.Analyze.deps := (hLearnOwn'.append hMin').append hAnaExt'
  have hAnaOrig : Γ.Sat Spec.Analyze.specs := by sat_proj hPost
  have hAnaOwn' : Γ'.Sat Spec.Analyze.specs := by
    intro e he
    have he0 := he
    simp only [Spec.Analyze.specs, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl
    · exact eff_of_has p19 (by unfold Spec.Analyze.anaFailedLitSpec; xfree)
    · exact hAnaOrig _ he0
    · exact eff_of_has p18 (by unfold Spec.Analyze.analyzeReasonsSpec; xfree)
    · exact eff_of_has p20 (by unfold Spec.Analyze.analyzeCoreSpec; xfree)
    · exact eff_of_has p21 Spec.Analyze.analyzeSpec_xfree
  have hAnaCert := Proofs.Analyze.cert Γ' hAnaDeps' hAnaOwn'
  have wp19 := wp_renameFuncCalls
    (impl_of_tableImpl_at (f := Src.Analyze.kissat_analyze_failed_literal)
      (by unfold Spec.Analyze.anaFailedLitSpec; xfree) 0 hAnaCert rfl rfl)
  have wp18 := wp_renameFuncCalls
    (impl_of_tableImpl_at (f := Src.Analyze.kissat_analyze_reason_side_literals)
      (by unfold Spec.Analyze.analyzeReasonsSpec; xfree) 2 hAnaCert rfl rfl)
  have wp20 := wp_renameFuncCalls
    (impl_of_tableImpl_at (f := Src.Analyze.kissat_analyze_core)
      (by unfold Spec.Analyze.analyzeCoreSpec; xfree) 3 hAnaCert rfl rfl)
  have wp21 := wp_renameFuncCalls
    (impl_of_tableImpl_at (f := Src.Analyze.kissat_analyze)
      Spec.Analyze.analyzeSpec_xfree 4 hAnaCert rfl rfl)
  -- 6. Search (`Proofs.Search.dualCert Γ'`)
  have hLucky' : Γ'.Sat Spec.Lucky.specs := sat_rename_of_fixed (by sat_proj hPost) (by decide)
  have hExtend' : Γ'.Sat Spec.Extend.specs := sat_rename_of_fixed (by sat_proj hPost) (by decide)
  have hDimacs' : Γ'.Sat Spec.Dimacs.specs := sat_rename_of_fixed hDimacsOrig (by decide)
  have hSTailOrig := hSDepsOrig.right
  have hSTail' : Γ'.Sat
      [ ⟨"kissat_analyze", [i64], [i64], Spec.Analyze.analyzeSpec, true⟩
      , ⟨"kissat_reduce", [i64, .bool], [i64], Spec.Reduce.reduceSpec, true⟩
      , ⟨"kissat_flush_trail", [i64], [i64], Spec.PropSearch.flushTrailSpec, true⟩
      , ⟨"kissat_has_elim_candidates", [i64], [.bool], Spec.Eliminate.hasElimCandidatesSpec, true⟩
      , ⟨"kissat_search_propagate", [i64], [i64], Proofs.Search.searchPropagateSpec, true⟩
      , ⟨"kissat_sparse_collect", [i64], [i64], Proofs.Search.sparseCollectSpec, true⟩
      , ⟨"kissat_scale_delta_probe", [i64, i64], [i64], Proofs.Search.scaleDeltaProbeSpec, true⟩
      , ⟨"kissat_probe", [i64, .bool], [i64], Proofs.Search.probeSpec, true⟩
      , ⟨"kissat_backtrack", [i64, i64], [], Proofs.Search.backtrackSpec, true⟩
      , ⟨"kissat_eliminate", [i64, .bool], [i64], Proofs.Search.eliminateSpec, true⟩
      , ⟨"kissat_classify", [i64], [], Proofs.Search.m6ScalarUpdateSpec [], true⟩
      , ⟨"kissat_set_watermark", [i64, i64, i64], [],
          Proofs.Search.m6ScalarUpdateSpec [i64, i64], true⟩
      , ⟨"kissat_switch_search_mode", [i64], [],
          Proofs.Search.searchM6ScalarSpecWith [] Proofs.Search.empHdrFrame, true⟩
      , ⟨"kissat_restarting", [i64], [i64], Proofs.Search.restartingSpec, true⟩
      , ⟨"kissat_restart", [i64], [], Proofs.Search.restartSpec, true⟩
      , ⟨"kissat_reorder", [i64, i64], [i64], Proofs.Search.reorderSpec, true⟩
      , ⟨"kissat_rephase", [i64], [], Proofs.Search.rephaseSpec, true⟩
      , ⟨"kissat_decide", [i64], [i64], Proofs.Search.decideSpec, true⟩
      , ⟨"kissat_init_workspace", [i64, i64, i64, i64, i64], [i64],
          Proofs.Search.initWorkspaceSpec, true⟩
      , ⟨"kissat_parse_dimacs_body", [i64, i64], [i64],
          Proofs.Search.parseDimacsBodySpec, true⟩ ] := by
    intro e he
    have he0 := he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact eff_of_has p21 Spec.Analyze.analyzeSpec_xfree
    · exact eff_of_has p16 Spec.Reduce.reduceSpec_xfree
    · exact hSTailOrig _ he0
    · exact hSTailOrig _ he0
    · exact hSTailOrig _ he0
    · exact hSTailOrig _ he0
    · exact hSTailOrig _ he0
    · exact hSTailOrig _ he0
    · exact hSTailOrig _ he0
    · exact hSTailOrig _ he0
    · exact eff_of_has (p9.of_le plain_classify_search_le)
        (by unfold Proofs.Search.m6ScalarUpdateSpec; xfree)
    · exact hSTailOrig _ he0
    · exact eff_of_has p10 (by unfold Proofs.Search.searchM6ScalarSpecWith; xfree)
    · exact hSTailOrig _ he0
    · exact eff_of_has p11 (by unfold Proofs.Search.restartSpec; xfree)
    · exact eff_of_has p12 (by unfold Proofs.Search.reorderSpec; xfree)
    · exact eff_of_has p13 (by unfold Proofs.Search.rephaseSpec; xfree)
    · exact hSTailOrig _ he0
    · exact eff_of_has (p3.of_le search_initWorkspace_le)
        (by unfold Proofs.Search.initWorkspaceSpec; xfree)
    · exact hSTailOrig _ he0
  have hSDeps' : Γ'.Sat Proofs.Search.deps :=
    (((hLucky'.append hComp').append hExtend').append hDimacs').append hSTail'
  have hSOwn' : Γ'.Sat Spec.Search.dualSpecs := by
    intro e he
    simp only [Spec.Search.dualSpecs, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl
    · exact eff_of_has p22 Spec.Search.preprocessSpec_xfree
    · exact eff_of_has p14 Spec.Search.simplifySpec_xfree
    · exact eff_of_has p23 Spec.Search.searchSpec_xfree
    · exact eff_of_has p24
        (by unfold Solver.solveBytesSeededDualSpec Spec.Lib.FnContract.toSpec; xfree)
    · exact eff_of_has hSolveOrig
        (by unfold Solver.solveBytesDualSpec Spec.Lib.FnContract.toSpec; xfree)
  have hSCert := Proofs.Search.dualCert Γ' hSDeps' hSOwn'
  have wp23 := wp_renameFuncCalls
    (impl_of_tableImpl_at (f := Src.Search.kissat_search)
      Spec.Search.searchSpec_xfree 2 hSCert rfl rfl)
  have wp24 := wp_renameFuncCalls
    (impl_of_tableImpl_at (f := Src.Search.kissat_solve_bytes_seeded)
      (by unfold Solver.solveBytesSeededDualSpec Spec.Lib.FnContract.toSpec; xfree)
      3 hSCert rfl rfl)
  -- `kissat_solve_bytes` calls `kissat_solve_bytes_seeded`, which `plainRen` maps to `p24`
  have wp25 := wp_renameFuncCalls
    (impl_of_tableImpl_at (f := Src.Search.kissat_solve_bytes)
      (by unfold Solver.solveBytesDualSpec Spec.Lib.FnContract.toSpec; xfree)
      4 hSCert rfl rfl)
  -- Assemble all 27 rows of `plainSpecs`!
  exact
    ⟨ SpecEntry.Impl.of (plain_calc_extend_cap_sound Γ)
    , SpecEntry.Impl.of wp1
    , SpecEntry.Impl.of wp2
    , SpecEntry.Impl.of wp3
    , SpecEntry.Impl.of (plain_delaying_sound Γ)
    , SpecEntry.Impl.of (plain_no_compact_sound Γ)
    , SpecEntry.Impl.of (plain_no_eager_subsume_sound Γ)
    , SpecEntry.Impl.of (plain_no_bin_otfs_sound Γ)
    , SpecEntry.Impl.of (plain_no_large_otfs_sound Γ)
    , SpecEntry.Impl.of (plain_classify_reduce_sound Γ hClsOrig hGetWm4 hSetWm4)
    , SpecEntry.Impl.of (plain_switch_mode_sound Γ hSwOrig)
    , SpecEntry.Impl.of (plain_restart_sound Γ hBackOrig)
    , SpecEntry.Impl.of (plain_reorder_sound Γ)
    , SpecEntry.Impl.of (plain_rephase_sound Γ)
    , SpecEntry.Impl.of (plain_simplify_sound Γ hBackOrig)
    , SpecEntry.Impl.of wp15
    , SpecEntry.Impl.of wp16
    , SpecEntry.Impl.of wp17
    , SpecEntry.Impl.of wp18
    , SpecEntry.Impl.of wp19
    , SpecEntry.Impl.of wp20
    , SpecEntry.Impl.of wp21
    , SpecEntry.Impl.of (plain_preprocess_sound Γ hSetCfg hCfgFlag hPropOrig)
    , SpecEntry.Impl.of wp23
    , SpecEntry.Impl.of wp24
    , SpecEntry.Impl.of wp25
    , SpecEntry.Impl.of (kissat_solve_bytes_cfg_wp Γ hSolveOrig p25)
    , trivial ⟩

/-! ## 3. Closed `ModuleOk`, `KissatDualPkg`, & End-to-End Entry Theorems -/

public theorem fullCfgTableImpl (Γ : Env) (hSat : Γ.Sat fullCfgSpecs) :
    TableImpl Γ kissatCfgModule.fns fullCfgSpecs := by
  have hFull : Γ.Sat Full.fullSpecs := hSat.left.left
  have hCfg : Γ.Sat Spec.Config.specs := hSat.left.right
  have hPlain : Γ.Sat plainSpecs := hSat.right
  rw [kissatCfgModule_fns]
  unfold kissatCfgFns fullCfgSpecs
  have hT1 : TableImpl Γ (Full.kissatFns ++ Src.Config.fns)
      (Full.fullSpecs ++ Spec.Config.specs) :=
    TableImpl.append_sigs (Full.fullTableImpl Γ hFull) Full.fullSpecs_sigs
      (Proofs.Config.cert Γ (configDeps_sat hFull) hCfg)
  exact TableImpl.append_sigs hT1
    (by simp only [List.map_append, Full.fullSpecs_sigs, kissatModule_fns,
          Proofs.Config.specs_sigs])
    (plainTableImpl Γ hFull hCfg hPlain)

/-- Closed `ModuleOk fullCfgEnv kissatCfgModule` (`462 / 462` functions, `<= std3`). -/
public theorem fullCfg_moduleOk : ModuleOk fullCfgEnv kissatCfgModule :=
  ModuleOk.ofCanonicalTrie kissatCfgModule_checkAcyclicTrie kissatCfgModule_allWf
    fullCfgSpecs_names fullCfgTableImpl

public theorem kissatCfgModule_checkAcyclic : kissatCfgModule.checkAcyclic = true :=
  moduleCheckAcyclic_of_moduleOk fullCfg_moduleOk

private theorem fullCfgEnv_sat : fullCfgEnv.Sat fullCfgSpecs :=
  Env.Sat.ofTable fullCfgSpecs_nodup (fun _ h => h)

/-- `fullCfgEnv` satisfies `Solver.solveBytesDualSpec` at `"kissat_solve_bytes"`. -/
public theorem fullCfgEnv_solve_bytes_dual_of {a : Tup Val [i64, i64, i64, i64, i64]}
    {m : Mem 64} {Q : Post [i64]} {X : XPost} (h : Solver.solveBytesDualSpec a m Q X) :
    fullCfgEnv "kissat_solve_bytes" [i64, i64, i64, i64, i64] [i64] a m Q X :=
  Spec.Search.has_kissat_solve_bytes_dual fullCfgEnv_sat.left.left.right a m Q X h

/-- `fullCfgEnv` satisfies `Solver.solveBytesDualSpec` at `"kissat_solve_bytes_plain"`. -/
public theorem fullCfgEnv_solve_bytes_plain_dual_of {a : Tup Val [i64, i64, i64, i64, i64]}
    {m : Mem 64} {Q : Post [i64]} {X : XPost} (h : Solver.solveBytesDualSpec a m Q X) :
    fullCfgEnv "kissat_solve_bytes_plain" [i64, i64, i64, i64, i64] [i64] a m Q X :=
  SpecTable.has_at fullCfgEnv_sat.right 25 rfl
    (by unfold Solver.solveBytesDualSpec Spec.Lib.FnContract.toSpec; xfree) a m Q X h

/-- `fullCfgEnv` satisfies `Solver.solveBytesSpec` at `"kissat_solve_bytes_plain"`. -/
public theorem fullCfgEnv_solve_bytes_plain_of {a : Tup Val [i64, i64, i64, i64, i64]}
    {m : Mem 64} {Q : Post [i64]} {X : XPost} (h : Solver.solveBytesSpec a m Q X) :
    fullCfgEnv "kissat_solve_bytes_plain" [i64, i64, i64, i64, i64] [i64] a m Q X :=
  fullCfgEnv_solve_bytes_plain_dual_of (Spec.solveBytesSpec_le_dual a m Q X h)

/-- `fullCfgEnv` satisfies `solveBytesCfgDualSpec` at `"kissat_solve_bytes_cfg"`. -/
public theorem fullCfgEnv_solve_bytes_cfg_of {a : Tup Val [i64, i64, i64, i64, i64, i64]}
    {m : Mem 64} {Q : Post [i64]} {X : XPost} (h : solveBytesCfgDualSpec a m Q X) :
    fullCfgEnv "kissat_solve_bytes_cfg" [i64, i64, i64, i64, i64, i64] [i64] a m Q X :=
  SpecTable.has_at fullCfgEnv_sat.right 26 rfl solveBytesCfgDualSpec_xfree a m Q X h

/-- `fullCfgEnv` satisfies `setConfigurationSpec` at `"kissat_set_configuration"`. -/
public theorem fullCfgEnv_set_configuration_of {a : Tup Val [i64, i64]}
    {m : Mem 64} {Q : Post [.bool]} {X : XPost} (h : setConfigurationSpec a m Q X) :
    fullCfgEnv "kissat_set_configuration" [i64, i64] [.bool] a m Q X :=
  SpecTable.has_at fullCfgEnv_sat.left.right 16 rfl (by xfree) a m Q X h

public theorem plainSolveBytesFn_mem : kissat_solve_bytes_plain ∈ kissatCfgModule.fns := by
  have hP : kissat_solve_bytes_plain ∈ Src.PlainMode.fns :=
    List.mem_of_getElem? (rfl : Src.PlainMode.fns[25]? = some kissat_solve_bytes_plain)
  rw [kissatCfgModule_fns]
  exact List.mem_append_right _ hP

public theorem cfgSolveBytesFn_mem : kissat_solve_bytes_cfg ∈ kissatCfgModule.fns := by
  have hP : kissat_solve_bytes_cfg ∈ Src.PlainMode.fns :=
    List.mem_of_getElem? (rfl : Src.PlainMode.fns[26]? = some kissat_solve_bytes_cfg)
  rw [kissatCfgModule_fns]
  exact List.mem_append_right _ hP

/-- Canonical dual SAT+UNSAT solver package for `"kissat_solve_bytes_plain"` (`462` functions). -/
@[expose] public def kissatPlainDualPkg : KissatDualPkg where
  mod := kissatCfgModule
  inlPolicy := Src.InlPolicy.kissatInlPolicy
  entryFn := "kissat_solve_bytes_plain"
  entryFn_fn := kissat_solve_bytes_plain
  entryFn_sig := ⟨rfl, rfl, rfl⟩
  entry_mem := plainSolveBytesFn_mem
  env := fullCfgEnv
  moduleOk := fullCfg_moduleOk
  noExit := fullCfgEnv_noExit
  solve_intro := fun hcfit hwfit hm hreq => by
    refine fullCfgEnv_solve_bytes_plain_of ?_
    unfold Solver.solveBytesSpec
    refine Spec.Lib.FnContract.intro (_, _) _ ⟨rfl, rfl, hcfit, hwfit⟩ hm ?_
    rintro ⟨r, ⟨⟩⟩ ⟨⟩ m' ⟨hdom, h20, htr⟩ hm'
    exact hreq r m' hdom h20
      (fun mv nc i0 h1 h2 h3 h4 h5 h6 h7 => htr ⟨mv, nc, i0, h1, h2, h3, h4, h5, h6, h7⟩) hm'
  solve_dual_intro := fun hcfit hwfit hm hreq => by
    refine fullCfgEnv_solve_bytes_plain_dual_of ?_
    unfold Solver.solveBytesDualSpec
    refine Spec.Lib.FnContract.intro (_, _) _ ⟨rfl, rfl, hcfit, hwfit⟩ hm ?_
    rintro ⟨r, ⟨⟩⟩ ⟨⟩ m' ⟨⟨hdom, h20, htr⟩, h10⟩ hm'
    exact hreq r m' hdom h20 h10
      (fun mv nc i0 h1 h2 h3 h4 h5 h6 h7 => htr ⟨mv, nc, i0, h1, h2, h3, h4, h5, h6, h7⟩) hm'

/-- Canonical UNSAT solver package projected from `kissatPlainDualPkg`. -/
@[expose] public def kissatPlainUnsatPkg : KissatUnsatPkg :=
  kissatPlainDualPkg.toKissatUnsatPkg

/-- Arch-free WP dual SAT+UNSAT + 13-option `PlainOptions13Ok` soundness for
`kissat_solve_bytes_cfg` specialized to `cfgIdPlain` (`1#64`). -/
public theorem fullCfg_solve_bytes_cfg_plain_sound
    {cnf_ptr work_ptr fuel : BitVec 64} {cnfBytes : List UInt8}
    {wlen : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hcfit : cnf_ptr.toNat + cnfBytes.length < 2 ^ 64)
    (hwfit : work_ptr.toNat + wlen < 2 ^ 64)
    (hm : (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆ R) m) :
    Func.wp fullCfgEnv kissat_solve_bytes_cfg_body
      (cnf_ptr, BitVec.ofNat 64 cnfBytes.length, work_ptr, BitVec.ofNat 64 wlen, fuel,
        cfgIdPlain, ()) m
      (fun rs m' =>
        match rs with
        | (r, ()) =>
          (∃ w, cfgOfId? cfgIdPlain = some w ∧ PlainOptions13Ok w) ∧
          (r = 0#64 ∨ r = 10#64 ∨ r = 20#64) ∧
          (r = 20#64 → ∃ cnf, parseDimacs cnfBytes = some cnf ∧ cnf.Unsat) ∧
          (r = 10#64 → ∃ cnf α, parseDimacs cnfBytes = some cnf ∧ cnf.Sat α) ∧
          (Solver.UnitUnsatForced cnfBytes cnf_ptr work_ptr fuel wlen → r = 20#64) ∧
          (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆ R) m')
      (fun _ _ _ _ => False) := by
  refine kissat_solve_bytes_cfg_wp fullCfgEnv
    (fun xs m0 Q0 X0 hs => fullCfgEnv_solve_bytes_dual_of hs)
    (fun xs m0 Q0 X0 hs => fullCfgEnv_solve_bytes_plain_dual_of hs)
    _ m _ _ ?_
  unfold solveBytesCfgDualSpec Spec.Lib.FnContract.toSpec
  refine ⟨(cnfBytes, wlen), R, ⟨rfl, rfl, hcfit, hwfit⟩, hm, ?_⟩
  rintro ⟨r, ⟨⟩⟩ ⟨⟩ m' ⟨_, hpl, _⟩ hm'
  obtain ⟨w, hw, h13, ⟨⟨hdom, h20, hunit⟩, h10⟩⟩ := hpl rfl
  exact ⟨⟨w, hw, h13⟩, hdom, h20, h10, hunit, hm'⟩

end LeanQbe.T.Examples.Kissat.Proofs.PlainMode
