/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Src.Config
public import LeanQbe.T.Examples.Kissat.Src.PlainMode
public import LeanQbe.T.Examples.Kissat.Build.Inl.Full
public import LeanQbe.T.Examples.Kissat.Build.Inl.PlainMode
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Full
public import LeanQbe.T.Examples.Kissat.Build.Arm64.PlainMode.DeduceUip
public import LeanQbe.T.Examples.Kissat.Build.Arm64.PlainMode.Reduce
public import LeanQbe.T.Examples.Kissat.Build.Arm64.PlainMode.LearnClause
public import LeanQbe.T.Examples.Kissat.Build.Arm64.PlainMode.AnalyzeReasons
public import LeanQbe.T.Examples.Kissat.Build.Arm64.PlainMode.AnalyzeFailed
public import LeanQbe.T.Examples.Kissat.Build.Arm64.PlainMode.Search
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.PlainMode
import LeanQbe.T.MainCertFlat
import LeanQbe.T.MainCertSegElab
import LeanQbe.T.FlatLemmas
meta import Lean
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.PlainMode

/-!
# Zero-Recomp Modular Linked Certificate for Kissat `--plain` & `Config` on AAPCS64 Arm64
(`Kissat.Build.Arm64.PlainMode`)

Compiles materialized `Build.Inl.PlainMode.inl.fns` (`44` functions, with `6` heavy functions in
parallel `PlainMode/*` `fn_cert!` leaves) and links them directly onto
`Build.Arm64.Full.allSegChunks` to certify
`kissatCfgModule.inlinePlan Build.Inl.Full.fullPlan` (`462` functions).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Arm64.PlainMode

open LeanQbe.T LeanQbe.T.Arm64
open LeanQbe.T.Examples.Kissat
open scoped LeanQbe.T

/-- Combined `44`-function source tail (`17` `Config.fns` + `27` `PlainMode.fns`). -/
@[expose] def tailSrcFns : List Fn :=
  Src.Config.fns ++ Src.PlainMode.fns

/-- Plan-inlined whole `462`-function module certified by `fullCfgCert`. -/
@[expose] def inlCfgMod : Module :=
  Src.PlainMode.kissatCfgModule.inlinePlan Build.Inl.Full.fullPlan

seg_cert! cert armTarget armLayout armLegalTarget armLabelClean
  LeanQbe.T.Examples.Kissat.Build.Inl.PlainMode.inl.fns
  (hints := LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.PlainMode.hints)
  (ext := LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.PlainMode.ext)
  (chunkSize := 1) (maxDirs := 900) (maxBound := 2048) (pruneExt := true)
  (exclude := [
    "kissat_plain_deduce_uip", "kissat_plain_reduce", "kissat_plain_learn_clause",
    "kissat_plain_analyze_reasons", "kissat_plain_analyze_failed", "kissat_plain_search"
  ])

/-- `9`-segment `PlainMode` tail (`44` functions in exact order). -/
@[expose] noncomputable def plainSegChunks :
    List (SegChunks armTarget armLegalTarget [] 0 2048) :=
  [ cert.part0
  , DeduceUip.cert
  , Reduce.cert
  , LearnClause.cert
  , AnalyzeReasons.cert
  , AnalyzeFailed.cert
  , cert.part1
  , Search.cert
  , cert.part2 ]

private theorem inlineFnsPlan_no_plan (plan : InlPlan) :
    ∀ (cands xs : List Fn),
      (∀ f ∈ xs, planFor plan f.name = []) →
      inlineFnsPlan plan cands xs = xs.map fun fn => (fn.inline []).renorm
  | _, [], _ => rfl
  | cands, x :: xs, hno => by
      have hx : planFor plan x.name = [] := hno x List.mem_cons_self
      have hsel : selectPlanCands plan cands x.name = [] := by
        unfold selectPlanCands; rw [hx]; rfl
      dsimp only [inlineFnsPlan]
      rw [hsel, inlineFnsPlan_no_plan plan _ xs (fun f hf => hno f (List.mem_cons_of_mem x hf))]
      rfl

private theorem tailSrcFns_no_plan :
    ∀ f ∈ tailSrcFns, planFor Build.Inl.Full.fullPlan f.name = [] := by
  have hchk : (tailSrcFns.all fun f => (planFor Build.Inl.Full.fullPlan f.name).isEmpty) = true :=
    by t_kernel_rfl
  intro f hf
  simpa using List.all_eq_true.mp hchk f hf

private theorem tail_inl_eq (cands : List Fn) :
    inlineFnsPlan Build.Inl.Full.fullPlan cands tailSrcFns = Build.Inl.PlainMode.inl.fns := by
  rw [inlineFnsPlan_no_plan _ _ _ tailSrcFns_no_plan, Build.Inl.PlainMode.inl.inl_eq]
  exact (inlineFnsPlan_no_plan [] [] tailSrcFns (fun _ _ => rfl)).symm

private theorem plainSegs_fns_eq :
    Build.Inl.PlainMode.inl.fns = SegChunks.allFns plainSegChunks := by
  t_kernel_rfl

/-- Concatenated `SegChunks` extending `Full.allSegChunks` with `plainSegChunks` (`290` segs). -/
@[expose] noncomputable def allCfgSegChunks :
    List (SegChunks armTarget armLegalTarget [] 0 2048) :=
  Build.Arm64.Full.allSegChunks ++ plainSegChunks

theorem allCfgSegs_fns_eq :
    inlCfgMod.fns = SegChunks.allFns allCfgSegChunks := by
  have hsplit : Src.PlainMode.kissatCfgModule.fns = Src.Full.kissatModule.fns ++ tailSrcFns := by
    simp only [Src.PlainMode.kissatCfgModule, Src.PlainMode.kissatCfgFns,
      Src.Full.kissatModule, tailSrcFns, List.append_assoc]
  have hinl : inlCfgMod.fns = Build.Arm64.Full.inlMod.fns ++ Build.Inl.PlainMode.inl.fns := by
    dsimp only [inlCfgMod, Build.Arm64.Full.inlMod, Module.inlinePlan]
    rw [hsplit, LeanQbe.T.inlineFnsPlan_append, tail_inl_eq]
  rw [hinl, Build.Arm64.Full.allSegs_fns_eq, plainSegs_fns_eq]
  unfold allCfgSegChunks
  exact (SegChunks.allFns_append _ _).symm

theorem allCfgSegs_link :
    checkLinkList armLayout [] (SegChunks.allChunks allCfgSegChunks) = true := by
  t_kernel_rfl

/-- Closed `462`-function AAPCS64 Arm64 `LinkedCert` for
`kissatCfgModule.inlinePlan Build.Inl.Full.fullPlan`. -/
@[expose] noncomputable def fullCfgCert :
    LinkedCert armTarget armLayout armLegalTarget armLabelClean
      inlCfgMod [] [] 0 2048 :=
  LinkedCert.ofSegs allCfgSegChunks allCfgSegs_fns_eq allCfgSegs_link

end LeanQbe.T.Examples.Kissat.Build.Arm64.PlainMode
