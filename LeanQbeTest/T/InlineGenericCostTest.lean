module

import LeanQbe.T.Inline
import LeanQbe.T.InlineLemmas
import LeanQbe.T.InlinePlan
import LeanQbe.T.InlinePlanLemmas
import LeanQbe.T.MainInline
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Inline
meta import LeanQbe.T.InlinePlan

/-!
# Tests for `W6-E` Generic Multi-C0 Inline Cost Model (`InlinePolicy.generic`)

Covers:
1. `Fn.effSize` & PHOAS copy/cast coalescing: transitive helper chains (`rd32 -> next_word`)
   stay below `tinyLeafMax` despite raw `Fn.size > 40`.
2. Scoped backedge-reachability loop depth: sequential loops get `maxDepth = 1` (not nested),
   and early-return error paths inside loops get `maxDepth = 0`.
3. Single-caller (`k == sites`) loop-leaf elevation vs cold `d = 0` exclusion.
4. Caller live-GPR register-pressure guard (`edge.maxLive + callee.peakLive`): blocks loop-heavy
   callees at high-pressure call sites while allowing them in low-pressure callers.
5. Non-leaf call-clobber guard (`callee.numCalls > 0`): prevents medium non-leaves from
   stretching live ranges across remaining internal `.call`s inside loops.
6. Exact `optInlineGeneric` vs `inlinePlan (genericInlPlan M)` parity and standard-axiom
   soundness (`Module.inlinePolicy_ok`, `Module.optInlinePolicy_*`, `Module.inlinePlan_ok`).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.InlineGenericCostTest

open LeanQbe.T

section

private def dummyFn : Fn := ⟨"", [], [], fun _ _ _ => .hlt⟩

private def hasCall (sym : Sym) (fn : Fn) : Bool :=
  lookupCallSite
    (exprCallSites [] (fn.body (fun _ => Unit) (fun _ => Unit) (Tup.units fn.as))) sym > 0

private def addChain : (n : Nat) → {V : Ty → Type} → {L : List Ty → Type} →
    Arg V i64 → Expr V L [i64]
  | 0, _, _, a => .ret (a, ())
  | n + 1, _, _, a =>
      .let_ (op2 (.add i64) a (.imm 1)) fun (y, ()) =>
      addChain n (.var y)

private def copyChain : (n : Nat) → {V : Ty → Type} → {L : List Ty → Type} →
    Arg V i64 → Expr V L [i64]
  | 0, _, _, a => .ret (a, ())
  | n + 1, _, _, a =>
      .let_ (op1 (.copy i64) a) fun (y, ()) =>
      copyChain n (.var y)

private def mkLoopLeaf (nm : Sym) (n : Nat) : Fn :=
  ⟨nm, [i64], [i64], fun _ _ (x, ()) =>
    .group (sig := [[i64]])
      (fun (lp, ()) => .cons (fun (i, ()) =>
        .let_ (op2 (.add i64) (.var i) (.imm 1)) fun (i', ()) =>
        .jnz (.imm false) (.jump lp (.var i', ())) (addChain n (.var i'))) .nil)
      (fun (lp, ()) => .jump lp (.var x, ()))⟩

private def mkTwoLoopLeaf (nm : Sym) (n : Nat) : Fn :=
  ⟨nm, [i64], [i64], fun _ _ (x, ()) =>
    .group (sig := [[i64]])
      (fun (lp1, ()) => .cons (fun (i, ()) =>
        .let_ (op2 (.add i64) (.var i) (.imm 1)) fun (i', ()) =>
        .jnz (.imm false) (.jump lp1 (.var i', ()))
          (.group (sig := [[i64]])
            (fun (lp2, ()) => .cons (fun (j, ()) =>
              .let_ (op2 (.add i64) (.var j) (.imm 2)) fun (j', ()) =>
              .jnz (.imm false) (.jump lp2 (.var j', ())) (addChain n (.var j'))) .nil)
            (fun (lp2, ()) => .jump lp2 (.var i', ())))) .nil)
      (fun (lp1, ()) => .jump lp1 (.var x, ()))⟩

/-! ## 1. Transitive `effSize` coalescing (`raw > 40`, `eff <= 40`) -/

private def leafRd : Fn :=
  ⟨"leaf_rd", [i64], [i64], fun _ _ (x, ()) =>
    .let_ (op2 (.add i64) (.var x) (.imm 4)) fun (y, ()) =>
    copyChain 22 (.var y)⟩

private def midNext : Fn :=
  ⟨"mid_next", [i64], [i64], fun _ _ (x, ()) =>
    .call "leaf_rd" (as := [i64]) (bs := [i64]) (.var x, ()) fun (v, ()) =>
    .let_ (op2 (.add i64) (.var v) (.imm 1)) fun (v2, ()) =>
    copyChain 18 (.var v2)⟩

private def topReader : Fn :=
  ⟨"top_reader", [i64], [i64], fun _ _ (x, ()) =>
    .call "mid_next" (as := [i64]) (bs := [i64]) (.var x, ()) fun (r, ()) =>
    .ret (.var r, ())⟩

private def cascadeMod : Module where
  fns := [leafRd, midNext, topReader]

-- Under `const 40`, `mid_next` after inlining `leaf_rd` has raw `Fn.size > 40`, so `top_reader`
-- misses `mid_next`; under `InlinePolicy.generic`, `effSize` ignores `.copy` chains and join
-- wrappers so `top_reader` inlines the full chain down to 0 calls.
#guard hasCall "mid_next" ((cascadeMod.inline 40).fns.getD 2 dummyFn) == true
#guard hasCall "mid_next"
    ((cascadeMod.inlinePolicy InlinePolicy.generic).fns.getD 2 dummyFn) == false
#guard hasCall "leaf_rd"
    ((cascadeMod.inlinePolicy InlinePolicy.generic).fns.getD 2 dummyFn) == false

/-! ## 2. Scoped backedge reachability: sequential loops & early-return paths -/

private def loopStepCallee : Fn := mkLoopLeaf "step_lp" 30

private def seqLoopsAndExitCaller : Fn :=
  ⟨"seq_caller", [i64], [i64], fun _ _ (x, ()) =>
    .group (sig := [[i64]])
      (fun (lp1, ()) => .cons (fun (i, ()) =>
        .jnz (.imm false)
          -- True backedge path of lp1
          (.let_ (op2 (.add i64) (.var i) (.imm 1)) fun (i1, ()) => .jump lp1 (.var i1, ()))
          -- Exit path of lp1: early return call (`d = 0`) vs second sequential loop (`d = 1`)
          (.jnz (.imm false)
            (.call "step_lp" (as := [i64]) (bs := [i64]) (.var i, ()) fun (e, ()) =>
              .ret (.var e, ()))
            (.group (sig := [[i64]])
              (fun (lp2, ()) => .cons (fun (j, ()) =>
                .call "step_lp" (as := [i64]) (bs := [i64]) (.var j, ()) fun (r, ()) =>
                .jnz (.imm false) (.jump lp2 (.var r, ())) (.ret (.var r, ()))) .nil)
              (fun (lp2, ()) => .jump lp2 (.var i, ()))))) .nil)
      (fun (lp1, ()) => .jump lp1 (.var x, ()))⟩

private def earlyExitOnlyCaller : Fn :=
  ⟨"early_exit_only", [i64], [i64], fun _ _ (x, ()) =>
    .group (sig := [[i64]])
      (fun (lp, ()) => .cons (fun (i, ()) =>
        .jnz (.imm false)
          -- Early-return branch inside loop AST cannot reach `.jump lp` -> true depth is `0`!
          (.call "step_lp" (as := [i64]) (bs := [i64]) (.var i, ()) fun (e, ()) =>
            .ret (.var e, ()))
          (.let_ (op2 (.add i64) (.var i) (.imm 1)) fun (i1, ()) =>
            .jnz (.imm false) (.jump lp (.var i1, ())) (.ret (.var i1, ())))) .nil)
      (fun (lp, ()) => .jump lp (.var x, ()))⟩

#guard match seqLoopsAndExitCaller.costSummary.edges with
  | [e] => e.callee == "step_lp" && e.maxDepth == 1
  | _ => false

#guard match earlyExitOnlyCaller.costSummary.edges with
  | [e] => e.callee == "step_lp" && e.maxDepth == 0
  | _ => false

private def earlyExitMod : Module where
  fns := [loopStepCallee, earlyExitOnlyCaller, seqLoopsAndExitCaller]

-- `step_lp` (`clp = 1`, `effSize = 35`) is rejected at `d = 0` in `early_exit_only`,
-- while inlined at `d = 1` in `seq_caller`!
#guard hasCall "step_lp"
    ((earlyExitMod.inlinePolicy InlinePolicy.generic).fns.getD 1 dummyFn) == true
#guard hasCall "step_lp"
    ((earlyExitMod.inlinePolicy InlinePolicy.generic).fns.getD 2 dummyFn) == false

/-! ## 3. Single-caller (`k == sites == 2`) sift leaf vs cold caller -/

private def siftLeaf : Fn := mkLoopLeaf "sift_leaf" 60

private def sortSoleCaller : Fn :=
  ⟨"sort_sole", [i64], [i64], fun _ _ (x, ()) =>
    .group (sig := [[i64]])
      (fun (lp, ()) => .cons (fun (i, ()) =>
        .call "sift_leaf" (as := [i64]) (bs := [i64]) (.var i, ()) fun (a, ()) =>
        .call "sift_leaf" (as := [i64]) (bs := [i64]) (.var a, ()) fun (b, ()) =>
        .jnz (.imm false) (.jump lp (.var b, ())) (.ret (.var b, ()))) .nil)
      (fun (lp, ()) => .jump lp (.var x, ()))⟩

private def siftMod : Module where
  fns := [siftLeaf, sortSoleCaller]

#guard siftLeaf.effSize > 55 && siftLeaf.numLoops == 1
#guard hasCall "sift_leaf"
    ((siftMod.inlinePolicy InlinePolicy.generic).fns.getD 1 dummyFn) == false

/-! ## 4. Caller GPR register-pressure guard (`edge.maxLive + callee.peakLive`) -/

private def twoLpCallee : Fn := mkTwoLoopLeaf "two_lp_callee" 48

private def lowLiveCaller : Fn :=
  ⟨"low_live_caller", [i64], [i64], fun _ _ (x, ()) =>
    .group (sig := [[i64]])
      (fun (lp, ()) => .cons (fun (i, ()) =>
        .call "two_lp_callee" (as := [i64]) (bs := [i64]) (.var i, ()) fun (r, ()) =>
        .jnz (.imm false) (.jump lp (.var r, ())) (.ret (.var r, ()))) .nil)
      (fun (lp, ()) => .jump lp (.var x, ()))⟩

-- Bind 20 distinct live variables across the `.call` inside a loop so `edge.maxLive >= 20`.
private def bindLiveVars : (n : Nat) → {V : Ty → Type} → {L : List Ty → Type} →
    Arg V i64 → (List (V i64) → Expr V L [i64]) → Expr V L [i64]
  | 0, _, _, _, k => k []
  | n + 1, _, _, seed, k =>
      .let_ (op2 (.add i64) seed (.imm (BitVec.ofNat 64 (n + 1)))) fun (v, ()) =>
      bindLiveVars n (.var v) fun vs => k (v :: vs)

private def sumLiveVars : {V : Ty → Type} → {L : List Ty → Type} →
    Arg V i64 → List (V i64) → Expr V L [i64]
  | _, _, acc, [] => .ret (acc, ())
  | _, _, acc, v :: vs =>
      .let_ (op2 (.xor i64) acc (.var v)) fun (acc', ()) =>
      sumLiveVars (.var acc') vs

private def highLiveCaller : Fn :=
  ⟨"high_live_caller", [i64], [i64], fun _ _ (x, ()) =>
    bindLiveVars 23 (.var x) fun vs =>
    .group (sig := [[i64]])
      (fun (lp, ()) => .cons (fun (i, ()) =>
        .call "two_lp_callee" (as := [i64]) (bs := [i64]) (.var i, ()) fun (r, ()) =>
        .jnz (.imm false) (.jump lp (.var r, ())) (sumLiveVars (.var r) vs)) .nil)
      (fun (lp, ()) => .jump lp (.var x, ()))⟩

private def pressureMod : Module where
  fns := [twoLpCallee, lowLiveCaller, highLiveCaller]

-- `two_lp_callee` inlines into `low_live_caller` (`live = 1`), while `high_live_caller`
-- (`live >= 20`) rejects it to prevent loop stack spills!
#guard hasCall "two_lp_callee"
    ((pressureMod.inlinePolicy InlinePolicy.generic).fns.getD 1 dummyFn) == false
#guard hasCall "two_lp_callee"
    ((pressureMod.inlinePolicy InlinePolicy.generic).fns.getD 2 dummyFn) == true

/-! ## 5. Non-leaf call-clobber guard (`callee.numCalls > 0`) -/

private def extHeavy : Extern := ⟨"ext_heavy", [i64], [i64]⟩

private def midNonLeaf : Fn :=
  ⟨"mid_nonleaf", [i64], [i64], fun _ _ (x, ()) =>
    .call "ext_heavy" (as := [i64]) (bs := [i64]) (.var x, ()) fun (r, ()) =>
    addChain 40 (.var r)⟩

private def loopNonLeafCaller : Fn :=
  ⟨"loop_nonleaf_caller", [i64], [i64], fun _ _ (x, ()) =>
    .group (sig := [[i64]])
      (fun (lp, ()) => .cons (fun (i, ()) =>
        .call "mid_nonleaf" (as := [i64]) (bs := [i64]) (.var i, ()) fun (r, ()) =>
        .jnz (.imm false) (.jump lp (.var r, ())) (.ret (.var r, ()))) .nil)
      (fun (lp, ()) => .jump lp (.var x, ()))⟩

private def nonLeafMod : Module where
  fns := [midNonLeaf, loopNonLeafCaller]
  externs := [extHeavy]

#guard hasCall "mid_nonleaf"
    ((nonLeafMod.inlinePolicy InlinePolicy.generic).fns.getD 1 dummyFn) == true

/-! ## 5b. Multi-site `tinyFillLoop` (`k ≤ maxCallerLoopDup`) & cold `tinyLeaf` switch caps -/

private def tinyFillCallee : Fn := mkLoopLeaf "tiny_fill" 8

private def callChain (callee : Sym) : (n : Nat) → {V : Ty → Type} → {L : List Ty → Type} →
    Arg V i64 → Expr V L [i64]
  | 0, _, _, a => .ret (a, ())
  | n + 1, _, _, a =>
      .call callee (as := [i64]) (bs := [i64]) (a, ()) fun (r, ()) =>
      callChain callee n (.var r)

private def fewFillCaller : Fn :=
  ⟨"few_fill_caller", [i64], [i64], fun _ _ (x, ()) => callChain "tiny_fill" 2 (.var x)⟩

private def manyFillCaller : Fn :=
  ⟨"many_fill_caller", [i64], [i64], fun _ _ (x, ()) => callChain "tiny_fill" 6 (.var x)⟩

private def tinyFillCapMod : Module where
  fns := [tinyFillCallee, fewFillCaller, manyFillCaller]

#guard tinyFillCallee.effSize ≤ 20 && tinyFillCallee.numLoops == 1
#guard hasCall "tiny_fill"
    ((tinyFillCapMod.inlinePolicy InlinePolicy.generic).fns.getD 1 dummyFn) == false
#guard hasCall "tiny_fill"
    ((tinyFillCapMod.inlinePolicy InlinePolicy.generic).fns.getD 2 dummyFn) == true

private def medTinyLeaf : Fn :=
  ⟨"med_tiny_leaf", [i64, i64, i64, i64, i64, i64], [i64],
    fun _ _ (a0, a1, a2, a3, a4, a5, ()) =>
      .let_ (op2 (.add i64) (.var a0) (.var a1)) fun (s0, ()) =>
      .let_ (op2 (.add i64) (.var s0) (.var a2)) fun (s1, ()) =>
      .let_ (op2 (.add i64) (.var s1) (.var a3)) fun (s2, ()) =>
      .let_ (op2 (.add i64) (.var s2) (.var a4)) fun (s3, ()) =>
      .let_ (op2 (.add i64) (.var s3) (.var a5)) fun (s4, ()) =>
      addChain 26 (.var s4)⟩

private def callChain6 (callee : Sym) : (n : Nat) → {V : Ty → Type} → {L : List Ty → Type} →
    Arg V i64 → Expr V L [i64]
  | 0, _, _, a => .ret (a, ())
  | n + 1, _, _, a =>
      .call callee (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64])
        (a, a, a, a, a, a, ()) fun (r, ()) =>
      callChain6 callee n (.var r)

private def coldSwitchCaller : Fn :=
  ⟨"cold_switch_caller", [i64], [i64], fun _ _ (x, ()) => callChain6 "med_tiny_leaf" 13 (.var x)⟩

private def hotLoopLeafCaller : Fn :=
  ⟨"hot_loop_leaf_caller", [i64], [i64], fun _ _ (x, ()) =>
    .group (sig := [[i64]])
      (fun (lp, ()) => .cons (fun (i, ()) =>
        .call "med_tiny_leaf" (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64])
          (.var i, .var i, .var i, .var i, .var i, .var i, ()) fun (r, ()) =>
        .jnz (.imm false) (.jump lp (.var r, ())) (.ret (.var r, ()))) .nil)
      (fun (lp, ()) => .jump lp (.var x, ()))⟩

private def coldLeafCapMod : Module where
  fns := [medTinyLeaf, coldSwitchCaller, hotLoopLeafCaller]

#guard medTinyLeaf.effSize ≥ 30 && medTinyLeaf.effSize ≤ 40 && medTinyLeaf.estPeakLive == 6
#guard hasCall "med_tiny_leaf"
    ((coldLeafCapMod.inlinePolicy InlinePolicy.generic).fns.getD 1 dummyFn) == true
#guard hasCall "med_tiny_leaf"
    ((coldLeafCapMod.inlinePolicy InlinePolicy.generic).fns.getD 2 dummyFn) == false

/-! ## 6. `optInlineGeneric` == `inlinePlan (genericInlPlan M)` & Soundness (`<= std3`) -/

private def reifyModNamesAndSizes (M : Module) : List (Sym × Nat) :=
  M.fns.map fun f => (f.name, tflatSize (reifyFunc f.body))

#guard reifyModNamesAndSizes cascadeMod.optInlineGeneric ==
    reifyModNamesAndSizes (cascadeMod.inlinePlan (genericInlPlan cascadeMod))
#guard reifyModNamesAndSizes pressureMod.optInlineGeneric ==
    reifyModNamesAndSizes (pressureMod.inlinePlan (genericInlPlan pressureMod))

theorem generic_inlines_ok {Γ : Env} {M : Module} (hM : ModuleOk Γ M) :
    ModuleOk Γ (M.inlinePolicy InlinePolicy.generic) :=
  Module.inlinePolicy_ok InlinePolicy.generic hM

theorem generic_opt_ok {Γ : Env} {M : Module} (hM : ModuleOk Γ M) :
    ModuleOk Γ M.optInlineGeneric :=
  Module.optInlinePolicy_ok InlinePolicy.generic hM

theorem generic_opt_wf {M : Module} (hchk : M.checkAcyclic = true)
    (hwf : ∀ f ∈ M.fns, f.Wf) :
    ∀ f ∈ M.optInlineGeneric.fns, f.Wf :=
  Module.optInlinePolicy_wf InlinePolicy.generic hchk hwf

theorem generic_opt_acyc {M : Module} (hchk : M.checkAcyclic = true)
    (hwf : ∀ f ∈ M.fns, f.Wf) :
    M.optInlineGeneric.checkAcyclic = true :=
  Module.optInlinePolicy_checkAcyclic InlinePolicy.generic hchk hwf

theorem generic_opt_supp {M : Module} (target : LegalTarget) (hwf : ∀ f ∈ M.fns, f.Wf)
    (hsupp : ∀ f ∈ M.fns, f.body.supportsSource target = true) :
    ∀ f ∈ M.optInlineGeneric.fns, f.body.supportsSource target = true :=
  Module.optInlinePolicy_supportsSource target InlinePolicy.generic hwf hsupp

theorem generic_plan_ok {Γ : Env} {M : Module} (hM : ModuleOk Γ M) :
    ModuleOk Γ (M.inlinePlan (genericInlPlan M)) :=
  Module.inlinePlan_ok (genericInlPlan M) hM

#assert_std3 generic_inlines_ok
#assert_std3 generic_opt_ok
#assert_std3 generic_opt_wf
#assert_std3 generic_opt_acyc
#assert_std3 generic_opt_supp
#assert_std3 generic_plan_ok

end

end LeanQbeTest.T.InlineGenericCostTest
