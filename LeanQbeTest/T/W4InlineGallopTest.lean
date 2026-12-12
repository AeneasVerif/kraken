/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Inline
import LeanQbe.T.InlineLemmas
import LeanQbe.T.InlinePlan
import LeanQbe.T.InlinePlanLemmas
import LeanQbe.T.MainInline
import LeanQbe.T.Examples.Arisca.Src.Module
import LeanQbe.T.Examples.Cec.Src.Module
import LeanQbe.T.Examples.Kissat.Src.PropSearch
import LeanQbe.T.Examples.Kissat.Proofs.PropSearch
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Inline
meta import LeanQbe.T.InlinePlan
meta import LeanQbe.T.Examples.Arisca.Src.Module
meta import LeanQbe.T.Examples.Cec.Src.Module
meta import LeanQbe.T.Examples.Kissat.Src.PropSearch

/-!
# Wave-4 `InlineCostModel` Loop-Hot Inlining & `PropSearch` Prefetch-Sink Tests

Covers:
1. `InlineCostModel.allowEdge` unit boundaries for:
   - Single-caller (`sites = 1, k = 1, d >= 1`) loop-hot leaf callees (`ar_gallop` and
     `ar_munion` profiles), while rejecting higher-pressure callees (`cpk = 16` / `cec_sim_chunk`)
     and cold (`d = 0`) sites.
   - Two-site (`sites <= 2, k = 1, d >= 1`) low-pressure (`cpk <= 10`, combined live <= `gprCap`)
     multi-loop leaf callees (`kissat_congruence_u64_sort` / 2-site gallop profile), while
     enforcing `sites <= 2`, `cpk <= 10`, `gprCap`, and `fsz + csz <= 900`.
2. Real `Arisca` (`ariscaModule.inlinePolicy InlinePolicy.generic`): `ar_merge_products` inlines
   `ar_gallop` (`0` calls) and `ar_apply` inlines `ar_munion` (`0` calls to `ar_munion` or
   `ar_gallop`), while real `Cec` (`cecCoreModule`) keeps `cec_sim_chunk` out of line.
3. Real `Kissat.Src.PropSearch`: across all `3` watch-propagation loops
   (`kissat_search_propagate`, `kissat_propagate_ignore_hot`,
   `kissat_propagate_beyond_conflicts`), all `5` prefetches use `OpCode.prefetch .t0` (`0` `.t1`),
   `0` execute on `> 0` blocking-literal hit fast paths, and `3` stay inside `> 0` else-arms.
4. Standard-axiom soundness (`<= std3`) for `Module.optInlineGeneric` and
   `Kissat.Proofs.PropSearch.cert`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.W4InlineGallopTest

open LeanQbe.T

section

private def dummyFn : Fn := ⟨"", [], [], fun _ _ _ => .hlt⟩

private def hasCall (sym : Sym) (fn : Fn) : Bool :=
  lookupCallSite
    (exprCallSites [] (fn.body (fun _ => Unit) (fun _ => Unit) (Tup.units fn.as))) sym > 0

private def findFn (fns : List Fn) (nm : Sym) : Fn :=
  (fns.find? (fun f => f.name == nm)).getD dummyFn

/-! ## 1. `InlineCostModel.allowEdge` Boundary Checks -/

private def cm : InlineCostModel := {}

private def mkCaller (nm : Sym) (fsz flp : Nat) : FnCostSummary :=
  ⟨nm, fsz, flp, 1, 10, []⟩

private def mkCallee (nm : Sym) (csz clp cpk : Nat) : FnCostSummary :=
  ⟨nm, csz, clp, 0, cpk, []⟩

private def mkEdge (nm : Sym) (k d live : Nat) : InlCallEdge :=
  ⟨nm, k, d, live, false⟩

-- Single-caller loop-hot `ar_gallop` profile (`sites = 1, k = 1, d = 1, clp = 3, csz = 115,
-- cpk = 15, edgeLive = 21, fsz = 218`) is allowed.
#guard cm.allowEdge 1 (mkCaller "ar_merge_products" 218 2)
    (mkEdge "ar_gallop" 1 1 21) (mkCallee "ar_gallop" 115 3 15) == true

-- Single-caller loop-hot `ar_munion` profile (`sites = 1, k = 1, d = 2, clp = 2, csz = 82,
-- cpk = 13, edgeLive = 16, fsz = 357`) is allowed.
#guard cm.allowEdge 1 (mkCaller "ar_apply" 357 7)
    (mkEdge "ar_munion" 1 2 16) (mkCallee "ar_munion" 82 2 13) == true

-- Regression guard: `cec_sim_chunk` profile (`cpk = 16 > 15`) remains rejected to avoid
-- spilling `cec_check_equiv_sim`.
#guard cm.allowEdge 1 (mkCaller "cec_check_equiv_sim" 93 1)
    (mkEdge "cec_sim_chunk" 1 1 10) (mkCallee "cec_sim_chunk" 114 2 16) == false

-- Regression guard: cold single-caller (`d = 0`) remains rejected.
#guard cm.allowEdge 1 (mkCaller "cold_caller" 218 0)
    (mkEdge "ar_gallop" 1 0 21) (mkCallee "ar_gallop" 115 3 15) == false

-- Two-site loop-hot low-pressure multi-loop helper (`sites = 2, k = 1, d = 1, clp = 3..4,
-- csz <= 140, cpk <= 10, comb <= 19, fsz + csz <= 900`) is allowed.
#guard cm.allowEdge 2 (mkCaller "two_site_caller" 153 4)
    (mkEdge "u64_sort" 1 1 9) (mkCallee "u64_sort" 122 3 10) == true
#guard cm.allowEdge 2 (mkCaller "two_site_gallop_caller" 760 2)
    (mkEdge "gallop2" 1 1 9) (mkCallee "gallop2" 140 4 10) == true

-- Two-site guards: `cpk > 10`, `comb > gprCap`, `sites > 2`, and `fsz + csz > 900` are rejected.
#guard cm.allowEdge 2 (mkCaller "two_site_caller" 153 4)
    (mkEdge "hi_cpk" 1 1 8) (mkCallee "hi_cpk" 122 3 11) == false
#guard cm.allowEdge 2 (mkCaller "two_site_caller" 153 4)
    (mkEdge "hi_comb" 1 1 10) (mkCallee "hi_comb" 122 3 10) == false
#guard cm.allowEdge 3 (mkCaller "three_site_caller" 153 4)
    (mkEdge "u64_sort" 1 1 9) (mkCallee "u64_sort" 122 3 10) == false
#guard cm.allowEdge 2 (mkCaller "big_caller" 761 2)
    (mkEdge "gallop2" 1 1 9) (mkCallee "gallop2" 140 4 10) == false

/-! ## 2. Real `Arisca` & `Cec` Generic Inlining Verification -/

private def ariscaInl : Module :=
  LeanQbe.T.Examples.Arisca.Src.Module.ariscaModule.inlinePolicy InlinePolicy.generic

private def cecInl : Module :=
  LeanQbe.T.Examples.Cec.Src.Module.cecCoreModule.inlinePolicy InlinePolicy.generic

#guard hasCall "ar_gallop" (findFn ariscaInl.fns "ar_merge_products") == false
#guard hasCall "ar_gallop" (findFn ariscaInl.fns "ar_apply") == false
#guard hasCall "ar_munion" (findFn ariscaInl.fns "ar_apply") == false
#guard hasCall "cec_sim_chunk" (findFn cecInl.fns "cec_check_equiv_sim") == true

/-! ## 3. `PropSearch` `OpCode.prefetch .t0` Sunk Below `vals[w0] > 0` Branch -/

private def isPrefetchT0 : {sig rs : List Ty} → OpCode sig rs → Bool
  | _, _, .prefetch .t0 => true
  | _, _, _ => false

private def isPrefetchT1 : {sig rs : List Ty} → OpCode sig rs → Bool
  | _, _, .prefetch .t1 => true
  | _, _, _ => false

private def isSgtCmp : {sig rs : List Ty} → OpCode sig rs → Bool
  | _, _, .cmp .sgt _ _ _ => true
  | _, _, _ => false

private def argVarIdx : {t : Ty} → Arg K t → Option Nat
  | _, .var i => some i
  | _, .imm _ => none

-- Walk `TFlat` counting `(totalT0, inSgtTrueT0, inSgtFalseT0, totalT1)` relative to `.sgt`
-- (`vals[...] > 0`) branches: all `5` prefetches use `.t0` (`0` `.t1`), `0` execute on any
-- `> 0` blocking-literal hit fast path, and `3` (`blk^1`, lookahead `ar[next_cref]`,
-- `other^1`) sit strictly inside `> 0` else-arms.
mutual
private def countPrefetchT0 {rs : List Ty} (nv : Nat) (sgtLvls : List Nat)
    (inSgtT inSgtF : Bool) : TFlat rs → Nat × Nat × Nat × Nat
  | .let_ (ts := ts) op k =>
      let sgtLvls' := if isSgtCmp op.code then nv :: sgtLvls else sgtLvls
      let (t0, st, sf, t1) :=
        if isPrefetchT0 op.code then
          (1, if inSgtT then 1 else 0, if inSgtF then 1 else 0, 0)
        else if isPrefetchT1 op.code then (0, 0, 0, 1)
        else (0, 0, 0, 0)
      let (a, b, c, e) := countPrefetchT0 (nv + ts.length) sgtLvls' inSgtT inSgtF k
      (t0 + a, st + b, sf + c, t1 + e)
  | .load _ _ k => countPrefetchT0 (nv + 1) sgtLvls inSgtT inSgtF k
  | .store _ _ k => countPrefetchT0 nv sgtLvls inSgtT inSgtF k
  | .call _ (bs := bs) _ k _ => countPrefetchT0 (nv + bs.length) sgtLvls inSgtT inSgtF k
  | .jnz c t e =>
      let isSgtCond := match argVarIdx c with
        | some i => i < nv && sgtLvls.contains (nv - 1 - i)
        | none => false
      let (tInT, tInF) := if isSgtCond then (true, false) else (inSgtT, inSgtF)
      let (eInT, eInF) := if isSgtCond then (false, true) else (inSgtT, inSgtF)
      let (a1, b1, c1, e1) := countPrefetchT0 nv sgtLvls tInT tInF t
      let (a2, b2, c2, e2) := countPrefetchT0 nv sgtLvls eInT eInF e
      (a1 + a2, b1 + b2, c1 + c2, e1 + e2)
  | .jump _ _ | .ret _ | .exit _ _ | .hlt => (0, 0, 0, 0)
  | .group bodies k =>
      let (a1, b1, c1, e1) := countPrefetchT0Blocks nv sgtLvls inSgtT inSgtF bodies
      let (a2, b2, c2, e2) := countPrefetchT0 nv sgtLvls inSgtT inSgtF k
      (a1 + a2, b1 + b2, c1 + c2, e1 + e2)
  | .roAddr _ k | .fnAddr _ k => countPrefetchT0 (nv + 1) sgtLvls inSgtT inSgtF k
  | .callTable _ bs _ _ k | .callInd _ bs _ k =>
      countPrefetchT0 (nv + bs.length) sgtLvls inSgtT inSgtF k
  | .stackalloc _ _ ts body k =>
      let (a1, b1, c1, e1) := countPrefetchT0 (nv + 1) sgtLvls inSgtT inSgtF body
      let (a2, b2, c2, e2) := countPrefetchT0 (nv + ts.length) sgtLvls inSgtT inSgtF k
      (a1 + a2, b1 + b2, c1 + c2, e1 + e2)

private def countPrefetchT0Blocks {rs : List Ty} (nv : Nat) (sgtLvls : List Nat)
    (inSgtT inSgtF : Bool) : {sig : List (List Ty)} → TBlocks rs sig → Nat × Nat × Nat × Nat
  | [], .nil => (0, 0, 0, 0)
  | ts :: _, .cons b bs =>
      let (a1, b1, c1, e1) := countPrefetchT0 (nv + ts.length) sgtLvls inSgtT inSgtF b
      let (a2, b2, c2, e2) := countPrefetchT0Blocks nv sgtLvls inSgtT inSgtF bs
      (a1 + a2, b1 + b2, c1 + c2, e1 + e2)
end

private def propFnPrefetchOk (nm : Sym) : Bool :=
  let fn := findFn LeanQbe.T.Examples.Kissat.Src.PropSearch.fns nm
  let (totalT0, inSgtTrue, inSgtFalse, totalT1) :=
    countPrefetchT0 fn.as.length [] false false (reifyFunc fn.body)
  totalT0 == 5 && inSgtTrue == 0 && inSgtFalse == 3 && totalT1 == 0

#guard propFnPrefetchOk "kissat_search_propagate" == true
#guard propFnPrefetchOk "kissat_propagate_ignore_hot" == true
#guard propFnPrefetchOk "kissat_propagate_beyond_conflicts" == true

/-! ## 4. Soundness & Axiom Discipline (`<= std3`) -/

theorem w4_generic_opt_ok {Γ : Env} {M : Module} (hM : ModuleOk Γ M) :
    ModuleOk Γ M.optInlineGeneric :=
  Module.optInlinePolicy_ok InlinePolicy.generic hM

theorem w4_propsearch_cert :
    SegCert LeanQbe.T.Examples.Kissat.Proofs.PropSearch.deps
      LeanQbe.T.Examples.Kissat.Src.PropSearch.fns
      LeanQbe.T.Examples.Kissat.Spec.PropSearch.specs :=
  LeanQbe.T.Examples.Kissat.Proofs.PropSearch.cert

#assert_std3 w4_generic_opt_ok
#assert_std3 w4_propsearch_cert

end

end LeanQbeTest.T.W4InlineGallopTest
