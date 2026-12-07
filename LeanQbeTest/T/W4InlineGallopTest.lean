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
   `kissat_propagate_beyond_conflicts`), `OpCode.prefetch .t1` is sunk strictly inside the
   non-blocking-literal else-branch (never executed on the blocking-literal hit fast path).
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

/-! ## 3. `PropSearch` `OpCode.prefetch .t1` Sunk Below `vals[w0] > 0` Branch -/

-- Walk PHOAS `Expr` checking that every `OpCode.prefetch .t1` sits inside a `jnz` false-arm
-- of an `sgt` (`vals[w0] > 0`) comparison rather than directly before that branch.
private def isPrefetchT1 : {sig rs : List Ty} → OpCode sig rs → Bool
  | _, _, .prefetch .t1 => true
  | _, _, _ => false

mutual
private def countPrefetchT1 {rs : List Ty} :
    Bool → Expr (fun _ => Unit) (fun _ => Unit) rs → Nat × Nat
  | inElse, .let_ op k =>
      let (ok1, bad1) :=
        if isPrefetchT1 op.code then (if inElse then (1, 0) else (0, 1)) else (0, 0)
      let (ok2, bad2) := countPrefetchT1 inElse (k (Tup.units _))
      (ok1 + ok2, bad1 + bad2)
  | inElse, .load _ _ k => countPrefetchT1 inElse (k ())
  | inElse, .store _ _ k => countPrefetchT1 inElse k
  | inElse, .call _ (bs := bs) _ k => countPrefetchT1 inElse (k (Tup.units bs))
  | _, .jnz _ t e =>
      -- True arm is the blocking-literal hit fast path (must have `0` `prefetch .t1`);
      -- false arm is the clause-inspection slow path (`inElse := true`).
      let (okT, badT) := countPrefetchT1 false t
      let (okE, badE) := countPrefetchT1 true e
      (okT + okE, badT + badE)
  | _, .jump _ _ | _, .ret _ | _, .exit _ _ | _, .hlt => (0, 0)
  | inElse, .group (sig := sig) bodies k =>
      let (okB, badB) := countPrefetchT1Blocks inElse (bodies (Tup.units sig))
      let (okK, badK) := countPrefetchT1 inElse (k (Tup.units sig))
      (okB + okK, badB + badK)

private def countPrefetchT1Blocks {rs : List Ty} :
    {sig : List (List Ty)} → Bool → Blocks (fun _ => Unit) (fun _ => Unit) rs sig → Nat × Nat
  | _, _, .nil => (0, 0)
  | _, inElse, .cons b bs =>
      let (ok1, bad1) := countPrefetchT1 inElse (b (Tup.units _))
      let (ok2, bad2) := countPrefetchT1Blocks inElse bs
      (ok1 + ok2, bad1 + bad2)
end

private def propFnPrefetchOk (nm : Sym) : Bool :=
  let fn := findFn LeanQbe.T.Examples.Kissat.Src.PropSearch.fns nm
  let (inElse, notInElse) :=
    countPrefetchT1 false (fn.body (fun _ => Unit) (fun _ => Unit) (Tup.units fn.as))
  inElse == 1 && notInElse == 0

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
