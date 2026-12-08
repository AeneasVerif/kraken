/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.InlineSitePlan
import LeanQbe.T.InlineSitePlanSeg
import LeanQbe.T.InlineSitePlanLemmas
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.InlineSitePlan
meta import LeanQbe.T.InlineSitePlanSeg

/-!
# Tests for Phase 1 Per-Call-Site Inlining (`SiteInlPlan` + `InlineTargetProfile`)

M6 private-import leaf test verifying:
1. Same-caller multi-site selective inlining (`d = 0` pre-loop outlined, `d = 1` loop inlined;
   plus manual `[some, none]` / `[some, some]` / mismatched-symbol safety).
2. Target profile differentiation across `.x64`, `.arm64`, and `.fastinterp` (GPR pressure cliff,
   AArch64 I-cache code-size weight, and FastInterp high call-overhead inlining).
3. Cold-path detection (auto-detected noreturn `.hlt`/`.exit` callees and cold `.jnz` arms),
   constant-argument specialization bonus, single-caller zero-growth bonus, and score-prioritized
   per-site caller budget.
4. `O(#segs)` segmented kernel cert replay via `SiteInlSeg.module_inlineSitePlan_fns_of_segs`
   and legacy `InlPlan` / `InlSeg` adapter equivalence (`SiteInlSeg.ofInlSeg`).
5. Standard-axiom soundness (`#assert_std3`, `<= std3`, zero `sorry` / `unsafe`).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.SiteInlPlanTest

open LeanQbe.T

section

private def dummyFn : Fn := ⟨"", [], [], fun _ _ _ => .hlt⟩

private def callCount (sym : Sym) (fn : Fn) : Nat :=
  lookupCallSite
    (exprCallSites [] (fn.body (fun _ => Unit) (fun _ => Unit) (Tup.units fn.as))) sym

private def addChain : (n : Nat) → {V : Ty → Type} → {L : List Ty → Type} →
    Arg V i64 → Expr V L [i64]
  | 0, _, _, a => .ret (a, ())
  | n + 1, _, _, a =>
      .let_ (op2 (.add i64) a (.imm 1)) fun (y, ()) =>
      addChain n (.var y)

private def mkLoopLeaf (nm : Sym) (n : Nat) : Fn :=
  ⟨nm, [i64], [i64], fun _ _ (x, ()) =>
    .group (sig := [[i64]])
      (fun (lp, ()) => .cons (fun (i, ()) =>
        .let_ (op2 (.add i64) (.var i) (.imm 1)) fun (i', ()) =>
        .jnz (.imm false) (.jump lp (.var i', ())) (addChain n (.var i'))) .nil)
      (fun (lp, ()) => .jump lp (.var x, ()))⟩

/-! ## 1. Same-caller multi-site selective inlining (`d = 0` vs `d = 1`) -/

-- `effSize = 15`, `numLoops = 0`, `peakLive = 2`.
private def workStep : Fn :=
  ⟨"work_step", [i64], [i64], fun _ _ (x, ()) => addChain 14 (.var x)⟩

-- Models `kissat_deduce_first_uip_clause -> kissat_analyze_reason`:
-- site #0 outside loop (`d = 0`) and site #1 inside loop (`d = 1`) to the SAME callee.
private def dualSiteCaller : Fn :=
  ⟨"dual_site_caller", [i64], [i64], fun _ _ (x, ()) =>
    .call "work_step" (as := [i64]) (bs := [i64]) (.var x, ()) fun (seed, ()) =>
    .group (sig := [[i64]])
      (fun (lp, ()) => .cons (fun (i, ()) =>
        .call "work_step" (as := [i64]) (bs := [i64]) (.var i, ()) fun (r, ()) =>
        .jnz (.imm false) (.jump lp (.var r, ())) (.ret (.var r, ()))) .nil)
      (fun (lp, ()) => .jump lp (.var seed, ()))⟩

private def dualSiteMod : Module where
  fns := [workStep, dualSiteCaller]

-- Exact DFS preorder alignment between `siteSummary` and `fnCallSyms`.
#guard (dualSiteCaller.siteSummary).sites.map InlSiteInfo.callee == fnCallSyms dualSiteCaller
#guard (dualSiteCaller.siteSummary).sites.map InlSiteInfo.loopDepth == [0, 1]
#guard workStep.siteSummary.effSize == 15

-- Heuristic automatically inlines ONLY site #1 (hot loop) and keeps site #0 (pre-loop) out-of-line!
#guard siteInlPlanFor .x64 dualSiteMod ==
    [("dual_site_caller", [none, some "work_step"])]
#guard callCount "work_step" dualSiteCaller == 2
#guard callCount "work_step" ((dualSiteMod.optInlineSiteFor .x64).fns.getD 1 dummyFn) == 1

-- Manual site-plan overrides prove arbitrary per-site selectivity and mismatch safety.
#guard callCount "work_step"
    ((dualSiteMod.inlineSitePlan [("dual_site_caller", [some "work_step", none])]).fns.getD 1
      dummyFn) == 1
#guard callCount "work_step"
    ((dualSiteMod.inlineSitePlan
      [("dual_site_caller", [some "work_step", some "work_step"])]).fns.getD 1 dummyFn) == 0
#guard callCount "work_step"
    ((dualSiteMod.inlineSitePlan [("dual_site_caller", [some "wrong_fn", none])]).fns.getD 1
      dummyFn) == 2

/-! ## 2. Target profile differentiation (`.x64` vs `.arm64` vs `.fastinterp`) -/

-- 2a. GPR register-pressure cliff: `callee.peakLive = 6`, `effSize = 12`, `liveAcross = 10`
-- (`combinedLive = 16`): x64 (`availGprs = 14`) declines, arm64 & fastinterp inline!
private def gprCallee : Fn :=
  ⟨"gpr_callee", [i64, i64, i64, i64, i64, i64], [i64],
    fun _ _ (a0, a1, a2, a3, a4, a5, ()) =>
      .let_ (op2 (.add i64) (.var a0) (.var a1)) fun (s0, ()) =>
      .let_ (op2 (.add i64) (.var s0) (.var a2)) fun (s1, ()) =>
      .let_ (op2 (.add i64) (.var s1) (.var a3)) fun (s2, ()) =>
      .let_ (op2 (.add i64) (.var s2) (.var a4)) fun (s3, ()) =>
      .let_ (op2 (.add i64) (.var s3) (.var a5)) fun (s4, ()) =>
      addChain 6 (.var s4)⟩

private def mkHighLiveLoopCaller (nm : Sym) : Fn :=
  ⟨nm, [i64, i64, i64, i64, i64, i64, i64, i64, i64, i64], [i64],
    fun _ _ (v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, ()) =>
      .group (sig := [[i64]])
        (fun (lp, ()) => .cons (fun (i, ()) =>
          .call "gpr_callee" (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64])
            (.var i, .var v0, .var v1, .var v2, .var v3, .var v4, ()) fun (r, ()) =>
          .let_ (op2 (.add i64) (.var r) (.var v0)) fun (s0, ()) =>
          .let_ (op2 (.add i64) (.var s0) (.var v1)) fun (s1, ()) =>
          .let_ (op2 (.add i64) (.var s1) (.var v2)) fun (s2, ()) =>
          .let_ (op2 (.add i64) (.var s2) (.var v3)) fun (s3, ()) =>
          .let_ (op2 (.add i64) (.var s3) (.var v4)) fun (s4, ()) =>
          .let_ (op2 (.add i64) (.var s4) (.var v5)) fun (s5, ()) =>
          .let_ (op2 (.add i64) (.var s5) (.var v6)) fun (s6, ()) =>
          .let_ (op2 (.add i64) (.var s6) (.var v7)) fun (s7, ()) =>
          .let_ (op2 (.add i64) (.var s7) (.var v8)) fun (s8, ()) =>
          .let_ (op2 (.add i64) (.var s8) (.var v9)) fun (s9, ()) =>
          .jnz (.imm false) (.jump lp (.var s9, ())) (.ret (.var s9, ()))) .nil)
        (fun (lp, ()) => .jump lp (.var v0, ()))⟩

private def gprDiffMod : Module where
  fns := [gprCallee, mkHighLiveLoopCaller "gpr_caller_a", mkHighLiveLoopCaller "gpr_caller_b"]

#guard gprCallee.siteSummary.effSize == 12 && gprCallee.siteSummary.peakLive == 6
#guard callCount "gpr_callee" ((gprDiffMod.optInlineSiteFor .x64).fns.getD 1 dummyFn) == 1
#guard callCount "gpr_callee" ((gprDiffMod.optInlineSiteFor .arm64).fns.getD 1 dummyFn) == 0
#guard callCount "gpr_callee" ((gprDiffMod.optInlineSiteFor .fastinterp).fns.getD 1 dummyFn) == 0

-- 2b. Arm64 I-cache size weight (`1.2x`, `callOverhead = 5`) vs x64 (`1.0x`, `callOverhead = 6`):
-- `effSize = 16`, low live pressure, `d = 1`, `totalSites = 2`: x64 inlines, arm64 declines!
private def icacheCallee : Fn :=
  ⟨"icache_callee", [i64], [i64], fun _ _ (x, ()) => addChain 15 (.var x)⟩

private def mkLowLiveLoopCaller (nm callee : Sym) : Fn :=
  ⟨nm, [i64], [i64], fun _ _ (x, ()) =>
    .group (sig := [[i64]])
      (fun (lp, ()) => .cons (fun (i, ()) =>
        .call callee (as := [i64]) (bs := [i64]) (.var i, ()) fun (r, ()) =>
        .jnz (.imm false) (.jump lp (.var r, ())) (.ret (.var r, ()))) .nil)
      (fun (lp, ()) => .jump lp (.var x, ()))⟩

private def icacheDiffMod : Module where
  fns := [icacheCallee, mkLowLiveLoopCaller "ic_caller_a" "icache_callee",
          mkLowLiveLoopCaller "ic_caller_b" "icache_callee"]

#guard icacheCallee.siteSummary.effSize == 16
#guard callCount "icache_callee" ((icacheDiffMod.optInlineSiteFor .x64).fns.getD 1 dummyFn) == 0
#guard callCount "icache_callee" ((icacheDiffMod.optInlineSiteFor .arm64).fns.getD 1 dummyFn) == 1
#guard callCount "icache_callee"
    ((icacheDiffMod.optInlineSiteFor .fastinterp).fns.getD 1 dummyFn) == 0

-- 2c. FastInterp high call-overhead (`28`) vs native x64/arm64 on non-loop multi-site helper
-- (`effSize = 35`, `d = 0`, `totalSites = 2`): native profiles outline, FastInterp inlines!
private def fiHelper : Fn :=
  ⟨"fi_helper", [i64], [i64], fun _ _ (x, ()) => addChain 34 (.var x)⟩

private def mkFlatCaller (nm callee : Sym) : Fn :=
  ⟨nm, [i64], [i64], fun _ _ (x, ()) =>
    .call callee (as := [i64]) (bs := [i64]) (.var x, ()) fun (r, ()) =>
    .ret (.var r, ())⟩

private def fiDiffMod : Module where
  fns := [fiHelper, mkFlatCaller "fi_caller_a" "fi_helper", mkFlatCaller "fi_caller_b" "fi_helper"]

#guard fiHelper.siteSummary.effSize == 35
#guard callCount "fi_helper" ((fiDiffMod.optInlineSiteFor .x64).fns.getD 1 dummyFn) == 1
#guard callCount "fi_helper" ((fiDiffMod.optInlineSiteFor .arm64).fns.getD 1 dummyFn) == 1
#guard callCount "fi_helper" ((fiDiffMod.optInlineSiteFor .fastinterp).fns.getD 1 dummyFn) == 0

/-! ## 3. Cold-path detection, const-arg bonus, single-caller bonus, & per-site budget -/

-- 3a. Cold-path detection: `panic_trap` unconditionally hits `.hlt` (auto-detected cold!).
-- `tiny_helper` (`effSize = 4`) is called once on the cold branch before `panic_trap` and once
-- on the hot branch; only the hot site is inlined!
private def tinyHelper : Fn :=
  ⟨"tiny_helper", [i64], [i64], fun _ _ (x, ()) => addChain 3 (.var x)⟩

private def panicTrap : Fn :=
  ⟨"panic_trap", [i64], [i64], fun _ _ _ => .hlt⟩

private def coldBranchCaller : Fn :=
  ⟨"cold_branch_caller", [i64, .bool], [i64], fun _ _ (x, err, ()) =>
    .jnz (.var err)
      (.call "tiny_helper" (as := [i64]) (bs := [i64]) (.var x, ()) fun (v, ()) =>
       .call "panic_trap" (as := [i64]) (bs := [i64]) (.var v, ()) fun (r, ()) =>
       .ret (.var r, ()))
      (.call "tiny_helper" (as := [i64]) (bs := [i64]) (.var x, ()) fun (r, ()) =>
       .ret (.var r, ()))⟩

private def coldMod : Module where
  fns := [tinyHelper, panicTrap, coldBranchCaller]

#guard panicTrap.siteSummary.isCold == true
#guard siteInlPlanFor .x64 coldMod ==
    [("cold_branch_caller", [none, none, some "tiny_helper"])]
#guard callCount "tiny_helper" ((coldMod.optInlineSiteFor .x64).fns.getD 2 dummyFn) == 1
#guard callCount "panic_trap" ((coldMod.optInlineSiteFor .x64).fns.getD 2 dummyFn) == 1

-- 3b. Constant-argument specialization bonus: two `d = 0` calls to the same `effSize = 10` callee;
-- site #0 passes vars (`constArgs = 0` -> none), site #1 passes imms (`constArgs = 2` -> some).
private def tagHelper : Fn :=
  ⟨"tag_helper", [i64, i64], [i64], fun _ _ (a, b, ()) =>
    .let_ (op2 (.add i64) (.var a) (.var b)) fun (s, ()) =>
    addChain 8 (.var s)⟩

private def constArgCaller : Fn :=
  ⟨"const_arg_caller", [i64, i64], [i64], fun _ _ (x, y, ()) =>
    .call "tag_helper" (as := [i64, i64]) (bs := [i64]) (.var x, .var y, ()) fun (r0, ()) =>
    .call "tag_helper" (as := [i64, i64]) (bs := [i64]) (.imm 2, .imm 4, ()) fun (r1, ()) =>
    .let_ (op2 (.add i64) (.var r0) (.var r1)) fun (out, ()) =>
    .ret (.var out, ())⟩

private def constArgMod : Module where
  fns := [tagHelper, constArgCaller]

#guard (constArgCaller.siteSummary).sites.map InlSiteInfo.constArgs == [0, 2]
#guard siteInlPlanFor .x64 constArgMod ==
    [("const_arg_caller", [none, some "tag_helper"])]

-- 3c. Single-caller zero-growth bonus: identical 55-node loop callee is inlined when
-- `totalSites = 1`, outlined when `totalSites = 2`.
private def singleLoopCallee : Fn := mkLoopLeaf "single_lp_cal" 50
private def multiLoopCallee : Fn := mkLoopLeaf "multi_lp_cal" 50

private def singleCallerMod : Module where
  fns := [singleLoopCallee, mkLowLiveLoopCaller "only_caller" "single_lp_cal"]

private def multiCallerMod : Module where
  fns := [multiLoopCallee,
          mkLowLiveLoopCaller "caller_1" "multi_lp_cal",
          mkLowLiveLoopCaller "caller_2" "multi_lp_cal"]

#guard callCount "single_lp_cal" ((singleCallerMod.optInlineSiteFor .x64).fns.getD 1 dummyFn) == 0
#guard callCount "multi_lp_cal" ((multiCallerMod.optInlineSiteFor .x64).fns.getD 1 dummyFn) == 1
#guard callCount "multi_lp_cal" ((multiCallerMod.optInlineSiteFor .x64).fns.getD 2 dummyFn) == 1

-- 3d. Score-prioritized per-site caller budget: caller has two eligible calls to `tiny_helper`
-- (site #0 at `d = 0`, site #1 at `d = 1`); with a tight `maxCallerEffSize` allowing only ONE,
-- the hotter `d = 1` site #1 wins the budget!
private def budgetCaller : Fn :=
  ⟨"budget_caller", [i64], [i64], fun _ _ (x, ()) =>
    .call "tiny_helper" (as := [i64]) (bs := [i64]) (.var x, ()) fun (seed, ()) =>
    .group (sig := [[i64]])
      (fun (lp, ()) => .cons (fun (i, ()) =>
        .call "tiny_helper" (as := [i64]) (bs := [i64]) (.var i, ()) fun (r, ()) =>
        .jnz (.imm false) (.jump lp (.var r, ())) (.ret (.var r, ()))) .nil)
      (fun (lp, ()) => .jump lp (.var seed, ()))⟩

private def budgetMod : Module where
  fns := [tinyHelper, budgetCaller]

private def tightBudgetProfile : InlineTargetProfile :=
  { InlineTargetProfile.x64 with maxCallerEffSize := budgetCaller.siteSummary.effSize + 4 }

#guard siteInlPlanFor tightBudgetProfile budgetMod ==
    [("budget_caller", [none, some "tiny_helper"])]

/-! ## 4. `SiteInlSeg` `O(#segs)` kernel cert replay & `InlPlan` adapter equivalence -/

private def segH1 : Fn :=
  ⟨"seg_h1", [i64], [i64], fun _ _ (x, ()) =>
    .let_ (op2 (.add i64) (.var x) (.imm 7)) fun (y, ()) =>
    .ret (.var y, ())⟩

private def segH2 : Fn :=
  ⟨"seg_h2", [i64], [i64], fun _ _ (x, ()) =>
    .let_ (op2 (.add i64) (.var x) (.imm 11)) fun (y, ()) =>
    .ret (.var y, ())⟩

-- Calls `seg_h1` twice and `seg_h2` once; selective plan inlines ONLY 2nd `seg_h1` and `seg_h2`.
private def segTop : Fn :=
  ⟨"seg_top", [i64], [i64], fun _ _ (x, ()) =>
    .call "seg_h1" (as := [i64]) (bs := [i64]) (.var x, ()) fun (a, ()) =>
    .call "seg_h1" (as := [i64]) (bs := [i64]) (.var a, ()) fun (b, ()) =>
    .call "seg_h2" (as := [i64]) (bs := [i64]) (.var b, ()) fun (c, ()) =>
    .ret (.var c, ())⟩

private def segFullPlan : SiteInlPlan :=
  [("seg_top", [none, some "seg_h1", some "seg_h2"])]

private def reifyFn (fn : Fn) : TFlatFn :=
  ⟨fn.name, fn.as, fn.rs, reifyFunc fn.body⟩

private def seg1Flat : List TFlatFn :=
  [reifyFn segH1, reifyFn segH2]

private def seg1 : SiteInlSeg where
  srcFns := [segH1, segH2]
  plan := []
  depsExports := []
  flatFns := seg1Flat
  fns := seg1Flat.map TFlatFn.toFn
  fns_flat_eq := rfl
  inl_eq := by
    refine inlineFnsSitePlan_cons_eq [] [] segH1 _ [segH2] _ rfl ?_
    refine inlineFnsSitePlan_cons_eq [] _ segH2 _ [] _ rfl rfl

private def seg2Plan : SiteInlPlan :=
  [("seg_top", [none, some "seg_h1", some "seg_h2"])]

private def seg2Exports : List Fn := seg1.fns

private def seg2TopFlat : TFlatFn :=
  reifyFn
    (segTop.inlineSite (selectSitePlanCands seg2Plan seg2Exports "seg_top")
      (sitePlanFor seg2Plan "seg_top"))

private def seg2 : SiteInlSeg where
  srcFns := [segTop]
  plan := seg2Plan
  depsExports := seg2Exports
  flatFns := [seg2TopFlat]
  fns := [seg2TopFlat.toFn]
  fns_flat_eq := rfl
  inl_eq := inlineFnsSitePlan_cons_eq seg2Plan seg2Exports segTop seg2TopFlat.toFn [] [] rfl rfl

private def segMod : Module where
  fns := [segH1, segH2, segTop]

-- `O(#segs)` whole-module assembly theorem over `SiteInlSeg`:
theorem sitePlan_seg_replay :
    (segMod.inlineSitePlan segFullPlan).fns = SiteInlSeg.allFns [seg1, seg2] := by
  refine SiteInlSeg.module_inlineSitePlan_fns_of_segs segMod segFullPlan [seg1, seg2] rfl rfl ?_
  refine ⟨rfl, InlSeg.forall_mem_nil, rfl, ?_⟩
  refine ⟨rfl, ?_, rfl, trivial⟩
  intro e he
  exact List.mem_append_right [] he

-- Verify selective inlining in `seg2`: `seg_h1` kept at site #0 (count=1), `seg_h2` gone (0).
#guard callCount "seg_h1" (seg2TopFlat.toFn) == 1
#guard callCount "seg_h2" (seg2TopFlat.toFn) == 0

-- Verify `sitePlanExportsFor` picks exactly `["seg_h1", "seg_h2"]`.
#guard sitePlanExportsFor segFullPlan ["seg_h1", "seg_h2"] == ["seg_h1", "seg_h2"]

-- Verify legacy `InlPlan` adapter exact parity on `segMod`.
private def legacyPlan : InlPlan := [("seg_top", ["seg_h1"])]

#guard (segMod.inlineSitePlan (inlPlanToSitePlan legacyPlan segMod)).fns.map
    (fun f => (f.name, tflatSize (reifyFunc f.body))) ==
  (segMod.inlinePlan legacyPlan).fns.map
    (fun f => (f.name, tflatSize (reifyFunc f.body)))

-- Verify `SiteInlSeg.ofInlSeg` lifts an existing `InlSeg` cleanly.
private def legacySeg1 : InlSeg where
  srcFns := [segH1, segH2]
  plan := []
  depsExports := []
  flatFns := seg1Flat
  fns := seg1Flat.map TFlatFn.toFn
  fns_flat_eq := rfl
  inl_eq := by
    refine inlineFnsPlan_cons_eq [] [] segH1 _ [segH2] _ rfl ?_
    refine inlineFnsPlan_cons_eq [] _ segH2 _ [] _ rfl rfl

private theorem segH1_wf : segH1.Wf := Func.wf_of_reify rfl
private theorem segH2_wf : segH2.Wf := Func.wf_of_reify rfl

private def liftedSeg1 : SiteInlSeg :=
  SiteInlSeg.ofInlSeg legacySeg1
    (by decide)
    (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | hf
      · exact segH1_wf
      · rcases List.mem_cons.mp hf with rfl | hf
        · exact segH2_wf
        · cases hf)

theorem liftedSeg1_names : liftedSeg1.fns.map Fn.name = ["seg_h1", "seg_h2"] := rfl

/-! ## 5. Soundness & `#assert_std3` (`<= std3`, 0 `sorry`, 0 `unsafe`) -/

theorem sitePlan_module_ok {Γ : Env} {M : Module} (plan : SiteInlPlan) (hM : ModuleOk Γ M) :
    ModuleOk Γ (M.inlineSitePlan plan) :=
  Module.inlineSitePlan_ok plan hM

theorem sitePlan_opt_ok {Γ : Env} {M : Module} (profile : InlineTargetProfile)
    (hM : ModuleOk Γ M) :
    ModuleOk Γ (M.optInlineSiteFor profile) :=
  Module.inlineSitePlan_ok (siteInlPlanFor profile M) hM

theorem sitePlan_module_wf {M : Module} (plan : SiteInlPlan)
    (hchk : M.checkAcyclic = true) (hwf : ∀ f ∈ M.fns, f.Wf) :
    ∀ f ∈ (M.inlineSitePlan plan).fns, f.Wf :=
  Module.inlineSitePlan_wf plan hchk hwf

theorem sitePlan_module_acyc {M : Module} (plan : SiteInlPlan)
    (hchk : M.checkAcyclic = true) (hwf : ∀ f ∈ M.fns, f.Wf) :
    (M.inlineSitePlan plan).checkAcyclic = true :=
  Module.inlineSitePlan_checkAcyclic plan hchk hwf

theorem sitePlan_module_supp {M : Module} (lt : LegalTarget) (plan : SiteInlPlan)
    (hwf : ∀ f ∈ M.fns, f.Wf) (hsupp : ∀ f ∈ M.fns, f.body.supportsSource lt = true) :
    ∀ f ∈ (M.inlineSitePlan plan).fns, f.body.supportsSource lt = true :=
  Module.inlineSitePlan_supportsSource lt plan hwf hsupp

theorem sitePlan_inlPlan_compat (M : Module) (plan : InlPlan)
    (hnd : (M.fns.map Fn.name).Nodup) (hwf : ∀ fn ∈ M.fns, fn.Wf) :
    M.inlineSitePlan (inlPlanToSitePlan plan M) = M.inlinePlan plan :=
  Module.inlineSitePlan_inlPlanToSitePlan M plan hnd hwf

theorem sitePlan_compile_sound (T : Target) [PostPairOk T] (host : T.mach.Host)
    (lt : LegalTarget) (M : Module) (Γ : Env) (extCallees : List (SigEntry × Nat))
    (exits : List Sym) (nX : Nat) (plan : SiteInlPlan) (hints : List T.toIsa.Hints)
    (code : List T.Directive) (bounds : List (Sym × Nat)) (k₀ : Nat)
    (hcm : compileModuleInlineSitePlan T.toIsa lt T.frame.raBytes extCallees exits nX M hints
        plan = .ok (code, bounds))
    (hc : code.IsInfixAt (T.mach.prog host) k₀) (hu : T.LabelsUnique host) :
    InlModHyps lt M (M.inlineSitePlan plan) Γ
      (InlExtHyps T host lt M Γ extCallees exits nX
        (∀ p ∈ bounds, ∃ f ∈ M.fns, p.1 = f.name ∧
          InlOutSpec T host lt M Γ p.1 f p.2 nX)) :=
  compile_sound_inlineSitePlan T host lt M Γ extCallees exits nX plan hints code bounds k₀ hcm hc hu

#assert_std3 sitePlan_module_ok
#assert_std3 sitePlan_opt_ok
#assert_std3 sitePlan_module_wf
#assert_std3 sitePlan_module_acyc
#assert_std3 sitePlan_module_supp
#assert_std3 sitePlan_inlPlan_compat
#assert_std3 sitePlan_seg_replay
#assert_std3 liftedSeg1_names
#assert_std3 sitePlan_compile_sound

end

end LeanQbeTest.T.SiteInlPlanTest
