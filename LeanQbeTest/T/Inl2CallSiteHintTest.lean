/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.InlineSitePlan
import LeanQbe.T.InlineSitePlanSeg
import LeanQbe.T.InlineSitePlanLemmas
import LeanQbe.T.Main
import LeanQbe.T.MainHints
import LeanQbe.T.FlatLemmas
import LeanQbe.T.FlatInterp
import LeanQbe.T.Opt
import LeanQbe.T.TailDup
import LeanQbe.T.CondThreadOpt
import LeanQbe.T.Amd64.TargLemmas
import LeanQbe.T.FastInterp.Instr
import LeanQbe.T.FastInterp.Descr
import LeanQbe.T.FastInterp.RB64
import LeanQbe.T.Native.InterpCodec
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.InlineSitePlan
meta import LeanQbe.T.InlineSitePlanSeg
meta import LeanQbe.T.Main
meta import LeanQbe.T.MainHints
meta import LeanQbe.T.FlatInterp
meta import LeanQbe.T.Opt
meta import LeanQbe.T.TailDup
meta import LeanQbe.T.CondThreadOpt
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.FastInterp.Instr
meta import LeanQbe.T.FastInterp.Descr
meta import LeanQbe.T.FastInterp.RB64
meta import LeanQbe.T.Native.InterpCodec

/-!
# Tests for Phase 2 Hybrid Per-Call-Site `InlineHint` & `FnInlineAttr` (`INL-2`)

M6 private-import leaf test verifying:
1. Defaulted `{hint : InlineHint := .auto}` source compatibility on positional `Expr.call` and
   `TFlat.call`, `toTFlat` / `denote` / `Fn.renorm` / `Native.InterpCodec` round-trips, and hint
   preservation across mid-end `OptFlat` / `TailDup` / `CondThread` passes.
2. Full 3-level precedence lattice (call-site `InlineHint` > callee `FnInlineAttr` > target-aware
   `InlineTargetProfile` heuristic) across `.x64`, `.arm64`, and `.fastinterp`:
   - `.noinline` overriding `FnInlineAttr.alwaysInline` / `.inline` and `.fastinterp` heuristic;
   - `.inline` overriding `FnInlineAttr.noinline` / `.cold` / `keepOutOfLine`, `.x64` GPR-pressure
     rejection, and `.arm64` I-cache code-size rejection;
   - `.alwaysInline` vs `.inline` caller-budget boundary (`maxCallerEffSize`) and external-callee
     fail-safe out-of-line handling;
   - `.auto` deferring to `FnInlineAttr` (`.alwaysInline`, `.inline`, `.noinline`, and `.cold`
     with automatic cold-branch propagation to sibling `.auto` calls) and then to `.x64` / `.arm64`
     / `.fastinterp` heuristics;
   - same-caller multi-site mixed hints and transitive `A --[.inline]--> B --[.noinline]--> C`
     hint preservation (the `kissat_bump_variable -> f64u_add -> f64u_add_slow` pattern), plus
     `Module.inlinePolicy` (`InlinePolicy.fnAttrs` + `inlineExpr` `.noinline` guard).
3. Cross-backend compilation and execution parity across x64 (`Amd64.x64Isa` / `x64Target`),
   arm64 (`Arm64.armIsa` / `armTarget`), and FastInterp (`FastInterp.compile` + `AVM.run`), plus
   `#assert_std3` standard-axiom soundness (`<= std3`, 0 `sorry`, 0 `unsafe`).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Inl2CallSiteHintTest

open Std.ExtHashMap
open LeanQbe.T

section

private def dummyFn : Fn := ⟨"", [], [], fun _ _ _ => .hlt⟩

private def callCount (sym : Sym) (fn : Fn) : Nat :=
  lookupCallSite
    (exprCallSites [] (fn.body (fun _ => Unit) (fun _ => Unit) (Tup.units fn.as))) sym

mutual
private def tflatCallHints {rs : List Ty} : TFlat rs → List (Sym × InlineHint)
  | .let_ _ k | .roAddr _ k | .fnAddr _ k | .load _ _ k | .store _ _ k
  | .callTable _ _ _ _ k | .callInd _ _ _ k => tflatCallHints k
  | .call f _ (hint := h) _ k => (f, h) :: tflatCallHints k
  | .stackalloc _ _ _ b k => tflatCallHints b ++ tflatCallHints k
  | .jnz _ t e => tflatCallHints t ++ tflatCallHints e
  | .jump _ _ | .ret _ | .exit _ _ | .hlt => []
  | .group bs k => tblocksCallHints bs ++ tflatCallHints k

private def tblocksCallHints {rs : List Ty} :
    {sig : List (List Ty)} → TBlocks rs sig → List (Sym × InlineHint)
  | _, .nil => []
  | _, .cons b bs => tflatCallHints b ++ tblocksCallHints bs
end

private def addChain : (n : Nat) → {V : Ty → Type} → {L : List Ty → Type} →
    Arg V i64 → Expr V L [i64]
  | 0, _, _, a => .ret (a, ())
  | n + 1, _, _, a =>
      .let_ (op2 (.add i64) a (.imm 1)) fun (y, ()) =>
      addChain n (.var y)

/-! ## 1. Default `{hint := .auto}`, Codec Round-Trip, & Mid-End Pass Hint Preservation -/

private def hintRoundTripFn : Fn :=
  ⟨"hint_rt", [i64, .bool], [i64], fun _ _ (x, c, ()) =>
    .call "cal_default" (as := [i64]) (bs := [i64]) (.var x, ()) fun (v0, ()) =>
    .jnz (.var c)
      (.call "cal_inl" (as := [i64]) (bs := [i64]) (hint := .inline)
        (.var v0, ()) fun (v1, ()) =>
       .ret (.var v1, ()))
      (.call "cal_noinl" (as := [i64]) (bs := [i64]) (hint := .noinline)
        (.var v0, ()) fun (v2, ()) =>
       .call "cal_always" (as := [i64]) (bs := [i64]) (hint := .alwaysInline)
         (.var v2, ()) fun (v3, ()) =>
       .ret (.var v3, ()))⟩

private def expectedFourHints : List (Sym × InlineHint) :=
  [("cal_default", .auto), ("cal_inl", .inline),
   ("cal_noinl", .noinline), ("cal_always", .alwaysInline)]

-- Positional `.call` defaults to `.auto`, and `toTFlat` / `denote` / `renorm` preserve all 4 hints.
#guard fnCallSiteHints hintRoundTripFn == expectedFourHints
#guard tflatCallHints (reifyFunc hintRoundTripFn.body) == expectedFourHints
#guard fnCallSiteHints hintRoundTripFn.renorm == expectedFourHints

-- Positional `TFlat.call` also defaults to `.auto`.
private def flatPositionalCall : TFlat [i64] :=
  TFlat.call "pos_cal" (as := [i64]) [i64] (.var 0, ()) (.ret (.var 0, ()))

private def flatExplicitHintCall : TFlat [i64] :=
  TFlat.call "exp_cal" (as := [i64]) [i64] (hint := .noinline) (.var 0, ()) (.ret (.var 0, ()))

#guard tflatCallHints flatPositionalCall == [("pos_cal", .auto)]
#guard tflatCallHints flatExplicitHintCall == [("exp_cal", .noinline)]

-- `Native.InterpCodec` binary serialization round-trips all 4 `InlineHint` values exactly.
private def codecRoundTripOk (fn : Fn) : Bool :=
  let tfn : Native.FlatFn := ⟨fn.name, fn.as, fn.rs, reifyFunc fn.body⟩
  let ba := (Native.flatFnBytes tfn).toByteArray
  match Native.decodeFlatFn ba 0 with
  | some (tfn', _) => tflatCallHints tfn'.body == tflatCallHints tfn.body
  | none => false

#guard codecRoundTripOk hintRoundTripFn

-- Mid-end optimization passes (`earlyOpt`, `tailDupOnce`, `condThreadPassOnce`) preserve hints!
#guard fnCallSiteHints hintRoundTripFn.earlyOpt == expectedFourHints
#guard fnCallSiteHints ( ⟨"td", hintRoundTripFn.as, hintRoundTripFn.rs,
    (Func.tailDupOnce hintRoundTripFn.body).1⟩ : Fn) == expectedFourHints
#guard fnCallSiteHints ( ⟨"ct", hintRoundTripFn.as, hintRoundTripFn.rs,
    (Func.condThreadPassOnce false hintRoundTripFn.body).1⟩ : Fn) == expectedFourHints

/-! ## 2. 3-Level Precedence Lattice (`InlineHint` > `FnInlineAttr` > Target Heuristic) -/

-- 2a. `.noinline` call-site overrides `FnInlineAttr.alwaysInline` / `.inline` AND `.fastinterp`!
private def tinyCallee : Fn :=
  ⟨"tiny_cal", [i64], [i64], fun _ _ (x, ()) =>
    .let_ (op2 (.add i64) (.var x) (.imm 5)) fun (y, ()) =>
    .ret (.var y, ())⟩

-- `fi_helper` (`effSize = 35`): `.fastinterp` heuristic normally inlines `.auto` sites, while
-- native `.x64`/`.arm64` outline `.auto` sites at `d = 0`, `totalSites = 2`.
private def medHelper : Fn :=
  ⟨"med_helper", [i64], [i64], fun _ _ (x, ()) => addChain 34 (.var x)⟩

private def noinlineOverrideCaller : Fn :=
  ⟨"noinl_override_caller", [i64], [i64], fun _ _ (x, ()) =>
    .call "tiny_cal" (as := [i64]) (bs := [i64]) (hint := .noinline) (.var x, ()) fun (a, ()) =>
    .call "tiny_cal" (as := [i64]) (bs := [i64]) (.var a, ()) fun (b, ()) =>
    .call "med_helper" (as := [i64]) (bs := [i64]) (hint := .noinline) (.var b, ()) fun (c, ()) =>
    .call "med_helper" (as := [i64]) (bs := [i64]) (.var c, ()) fun (d, ()) =>
    .ret (.var d, ())⟩

private def noinlineOverrideMod : Module where
  fns := [tinyCallee, medHelper, noinlineOverrideCaller]

private def alwaysAttr : FnInlineAttrs := [("tiny_cal", .alwaysInline)]

-- Even with `("tiny_cal", .alwaysInline)`, site 0 (`.noinline`) stays out-of-line while site 1
-- (`.auto`) is inlined across all 3 profiles; on `.fastinterp`, site 2 (`med_helper` `.noinline`)
-- stays out-of-line while site 3 (`med_helper` `.auto`) is inlined by `.fastinterp` heuristic!
#guard siteInlPlanFor .x64 noinlineOverrideMod alwaysAttr ==
    [("noinl_override_caller", [none, some "tiny_cal", none, none])]
#guard siteInlPlanFor .arm64 noinlineOverrideMod alwaysAttr ==
    [("noinl_override_caller", [none, some "tiny_cal", none, none])]
#guard siteInlPlanFor .fastinterp noinlineOverrideMod alwaysAttr ==
    [("noinl_override_caller", [none, some "tiny_cal", none, some "med_helper"])]

-- With `("med_helper", .inline)` callee attr, `.auto` site 3 now inlines on `.x64` & `.arm64` too,
-- while `.noinline` site 2 STILL refuses to inline!
#guard siteInlPlanFor .x64 noinlineOverrideMod [("tiny_cal", .inline), ("med_helper", .inline)] ==
    [("noinl_override_caller", [none, some "tiny_cal", none, some "med_helper"])]
#guard siteInlPlanFor .arm64 noinlineOverrideMod [("tiny_cal", .inline), ("med_helper", .inline)] ==
    [("noinl_override_caller", [none, some "tiny_cal", none, some "med_helper"])]

-- 2b. `.inline` call-site overrides `FnInlineAttr.noinline` / `.cold`, `.x64` GPR cliff, and
-- `.arm64` I-cache code-size rejection!
private def gprCallee : Fn :=
  ⟨"gpr_callee", [i64, i64, i64, i64, i64, i64], [i64],
    fun _ _ (a0, a1, a2, a3, a4, a5, ()) =>
      .let_ (op2 (.add i64) (.var a0) (.var a1)) fun (s0, ()) =>
      .let_ (op2 (.add i64) (.var s0) (.var a2)) fun (s1, ()) =>
      .let_ (op2 (.add i64) (.var s1) (.var a3)) fun (s2, ()) =>
      .let_ (op2 (.add i64) (.var s2) (.var a4)) fun (s3, ()) =>
      .let_ (op2 (.add i64) (.var s3) (.var a5)) fun (s4, ()) =>
      addChain 6 (.var s4)⟩

private def mkHighLiveLoopCaller (nm : Sym) (h : InlineHint) : Fn :=
  ⟨nm, [i64, i64, i64, i64, i64, i64, i64, i64, i64, i64], [i64],
    fun _ _ (v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, ()) =>
      .group (sig := [[i64]])
        (fun (lp, ()) => .cons (fun (i, ()) =>
          .call "gpr_callee" (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64]) (hint := h)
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

-- Caller A uses `.auto`, Caller B uses `.inline`:
-- On `.x64`, Caller A declines (`combinedLive = 16 > 14`), while Caller B's `.inline` overrides!
-- On `.arm64` & `.fastinterp`, BOTH Caller A (`.auto`) and Caller B (`.inline`) inline!
private def gprOverrideMod : Module where
  fns := [gprCallee,
          mkHighLiveLoopCaller "gpr_auto_caller" .auto,
          mkHighLiveLoopCaller "gpr_inl_caller" .inline]

#guard callCount "gpr_callee" ((gprOverrideMod.optInlineSiteFor .x64).fns.getD 1 dummyFn) == 1
#guard callCount "gpr_callee" ((gprOverrideMod.optInlineSiteFor .x64).fns.getD 2 dummyFn) == 0
#guard callCount "gpr_callee" ((gprOverrideMod.optInlineSiteFor .arm64).fns.getD 1 dummyFn) == 0
#guard callCount "gpr_callee" ((gprOverrideMod.optInlineSiteFor .arm64).fns.getD 2 dummyFn) == 0
#guard callCount "gpr_callee"
    ((gprOverrideMod.optInlineSiteFor .fastinterp).fns.getD 1 dummyFn) == 0
#guard callCount "gpr_callee"
    ((gprOverrideMod.optInlineSiteFor .fastinterp).fns.getD 2 dummyFn) == 0

-- Even if `gpr_callee` is marked `FnInlineAttr.noinline`, Caller B's `.inline` STILL overrides it,
-- while Caller A's `.auto` now declines on `.arm64` and `.fastinterp` as well!
#guard callCount "gpr_callee"
    ((gprOverrideMod.optInlineSiteFor .arm64 [("gpr_callee", .noinline)]).fns.getD 1 dummyFn) == 1
#guard callCount "gpr_callee"
    ((gprOverrideMod.optInlineSiteFor .arm64 [("gpr_callee", .noinline)]).fns.getD 2 dummyFn) == 0
#guard callCount "gpr_callee"
    ((gprOverrideMod.optInlineSiteFor .fastinterp
      [("gpr_callee", .noinline)]).fns.getD 1 dummyFn) == 1
#guard callCount "gpr_callee"
    ((gprOverrideMod.optInlineSiteFor .fastinterp
      [("gpr_callee", .noinline)]).fns.getD 2 dummyFn) == 0

-- Arm64 I-cache size threshold (`effSize = 16`, `d = 1`, `totalSites = 2`):
-- `.auto` inlines on `.x64` & `.fastinterp` and declines on `.arm64`, while `.inline` forces
-- `.arm64` to inline too!
private def icacheCallee : Fn :=
  ⟨"icache_cal", [i64], [i64], fun _ _ (x, ()) => addChain 15 (.var x)⟩

private def mkLoopCallerWithHint (nm callee : Sym) (h : InlineHint) : Fn :=
  ⟨nm, [i64], [i64], fun _ _ (x, ()) =>
    .group (sig := [[i64]])
      (fun (lp, ()) => .cons (fun (i, ()) =>
        .call callee (as := [i64]) (bs := [i64]) (hint := h) (.var i, ()) fun (r, ()) =>
        .jnz (.imm false) (.jump lp (.var r, ())) (.ret (.var r, ()))) .nil)
      (fun (lp, ()) => .jump lp (.var x, ()))⟩

private def icacheOverrideMod : Module where
  fns := [icacheCallee,
          mkLoopCallerWithHint "ic_auto_caller" "icache_cal" .auto,
          mkLoopCallerWithHint "ic_inl_caller" "icache_cal" .inline]

#guard callCount "icache_cal" ((icacheOverrideMod.optInlineSiteFor .x64).fns.getD 1 dummyFn) == 0
#guard callCount "icache_cal" ((icacheOverrideMod.optInlineSiteFor .arm64).fns.getD 1 dummyFn) == 1
#guard callCount "icache_cal" ((icacheOverrideMod.optInlineSiteFor .arm64).fns.getD 2 dummyFn) == 0
#guard callCount "icache_cal"
    ((icacheOverrideMod.optInlineSiteFor .fastinterp).fns.getD 1 dummyFn) == 0

-- 2c. `.alwaysInline` vs `.inline` under tight `maxCallerEffSize` + external callee fail-safe:
private def capCaller : Fn :=
  ⟨"cap_caller", [i64], [i64], fun _ _ (x, ()) =>
    .call "med_helper" (as := [i64]) (bs := [i64]) (hint := .inline) (.var x, ()) fun (a, ()) =>
    .call "med_helper" (as := [i64]) (bs := [i64]) (hint := .alwaysInline)
      (.var a, ()) fun (b, ()) =>
    .call "ext_missing" (as := [i64]) (bs := [i64]) (hint := .alwaysInline)
      (.var b, ()) fun (c, ()) =>
    .ret (.var c, ())⟩

private def capMod : Module where
  fns := [medHelper, capCaller]
  externs := [⟨"ext_missing", [i64], [i64]⟩]

private def tinyCallerCapProfile : InlineTargetProfile :=
  { InlineTargetProfile.x64 with maxCallerEffSize := 10 }

-- `maxCallerEffSize = 10` is smaller than `med_helper.effSize = 35`:
-- site 0 (`.inline`) respects the cap (`none`), site 1 (`.alwaysInline`) bypasses the cap
-- (`some "med_helper"`), and site 2 (external `.alwaysInline`) safely stays `none`!
#guard siteInlPlanFor tinyCallerCapProfile capMod ==
    [("cap_caller", [none, some "med_helper", none])]

-- 2d. `FnInlineAttr.cold` automatic cold-branch propagation + transitive hint preservation
-- (`kissat_bump_variable --[.inline]--> f64u_add --[.noinline]--> f64u_add_slow`):
private def slowOverflow : Fn :=
  ⟨"f64u_add_slow", [i64, i64], [i64], fun _ _ (a, b, ()) =>
    .let_ (op2 (.add i64) (.var a) (.var b)) fun (s, ()) =>
    .let_ (op2 (.add i64) (.var s) (.imm 100)) fun (r, ()) =>
    .ret (.var r, ())⟩

private def fastWrapper : Fn :=
  ⟨"f64u_add_fast", [i64, i64], [i64], fun _ _ (a, b, ()) =>
    .let_ (op2 (.cmp .ugt i64) (.var a) (.imm 1000)) fun (ovf, ()) =>
    .jnz (.var ovf)
      (.call "f64u_add_slow" (as := [i64, i64]) (bs := [i64]) (hint := .noinline)
        (.var a, .var b, ()) fun (r, ()) =>
       .ret (.var r, ()))
      (.let_ (op2 (.add i64) (.var a) (.var b)) fun (s0, ()) =>
       addChain 18 (.var s0))⟩

private def rescaleCold : Fn :=
  ⟨"rescale_scores", [i64], [i64], fun _ _ (x, ()) =>
    .let_ (op2 (.lshr i64) (.var x) (.imm 1)) fun (y, ()) =>
    .ret (.var y, ())⟩

-- Calls `f64u_add_fast` with `.inline` on hot path, then on overflow calls `tiny_cal` (`.auto`)
-- followed by `rescale_scores` (`FnInlineAttr.cold`!). Because `rescale_scores` is marked `.cold`,
-- the true-arm of `.jnz` is auto-classified as `inColdBranch = true`, keeping BOTH `tiny_cal` and
-- `rescale_scores` out-of-line on the cold overflow path while `tiny_cal` on the hot false-arm
-- IS inlined!
private def bumpCaller : Fn :=
  ⟨"bump_variable", [i64, i64], [i64], fun _ _ (sc, inc, ()) =>
    .call "f64u_add_fast" (as := [i64, i64]) (bs := [i64]) (hint := .inline)
      (.var sc, .var inc, ()) fun (nsc, ()) =>
    .let_ (op2 (.cmp .ugt i64) (.var nsc) (.imm 500)) fun (big, ()) =>
    .jnz (.var big)
      (.call "tiny_cal" (as := [i64]) (bs := [i64]) (.var nsc, ()) fun (pre, ()) =>
       .call "rescale_scores" (as := [i64]) (bs := [i64]) (.var pre, ()) fun (rs, ()) =>
       .ret (.var rs, ()))
      (.call "tiny_cal" (as := [i64]) (bs := [i64]) (.var nsc, ()) fun (ok, ()) =>
       .ret (.var ok, ()))⟩

private def bumpMod : Module where
  fns := [tinyCallee, slowOverflow, fastWrapper, rescaleCold, bumpCaller]

private def bumpAttrs : FnInlineAttrs :=
  [("f64u_add_fast", .noinline), ("rescale_scores", .cold)]

-- Check across `.x64`, `.arm64`, and `.fastinterp`:
-- 1) `f64u_add_fast` keeps `f64u_add_slow` out-of-line (`.noinline`).
-- 2) `bump_variable` overrides `("f64u_add_fast", .noinline)` via call-site `.inline` at site 0,
--    skips `tiny_cal` (site 1) and `rescale_scores` (site 2) on the `.cold`-dominated branch,
--    and inlines `tiny_cal` (site 3) on the hot branch!
-- 3) Splicing `f64u_add_fast` into `bump_variable` preserves `(hint := .noinline)` on the
--    transitive `f64u_add_slow` call inside post-inline `bump_variable`!
#guard siteInlPlanFor .x64 bumpMod bumpAttrs ==
    [("bump_variable", [some "f64u_add_fast", none, none, some "tiny_cal"])]
#guard siteInlPlanFor .arm64 bumpMod bumpAttrs ==
    [("bump_variable", [some "f64u_add_fast", none, none, some "tiny_cal"])]
-- On `.fastinterp`, high call-overhead bonus (`180`) inlines tiny 2-op `tiny_cal` even on the
-- overflow arm, while `FnInlineAttr.cold` still blocks `rescale_scores` (`none`) and `.inline`
-- still overrides `("f64u_add_fast", .noinline)`!
#guard siteInlPlanFor .fastinterp bumpMod bumpAttrs ==
    [("bump_variable", [some "f64u_add_fast", some "tiny_cal", none, some "tiny_cal"])]

private def postBumpX64 : Fn :=
  (bumpMod.optInlineSiteFor .x64 bumpAttrs).fns.getD 4 dummyFn

#guard callCount "f64u_add_fast" postBumpX64 == 0
#guard callCount "f64u_add_slow" postBumpX64 == 1
#guard callCount "rescale_scores" postBumpX64 == 1
#guard callCount "tiny_cal" postBumpX64 == 1
#guard (fnCallSiteHints postBumpX64).contains ("f64u_add_slow", .noinline)

-- 2e. Also verify `Module.inlinePolicy` (`InlinePolicy.fnAttrs` + `inlineExpr` `.noinline` guard):
private def policyTestMod : Module :=
  bumpMod.inlinePolicy { budget := fun _ => 10, fnAttrs := bumpAttrs }

private def postBumpPolicy : Fn := policyTestMod.fns.getD 4 dummyFn

#guard callCount "f64u_add_fast" postBumpPolicy == 0
#guard callCount "f64u_add_slow" postBumpPolicy == 1
#guard callCount "rescale_scores" postBumpPolicy == 1

/-! ## 3. Cross-Backend Compilation & Execution Parity (x64, arm64, FastInterp) -/

private def compilesX64Ok (M : Module) (plan : SiteInlPlan) : Bool :=
  let fns := (M.inlineSitePlan plan).fns
  let hints := fns.map (Fn.computeHints Amd64.x64Isa Amd64.x64LegalTarget)
  match compileModule Amd64.x64Isa Amd64.x64LegalTarget 8 [] [] 0 fns hints with
  | .ok (code, bounds) => !code.isEmpty && bounds.length == M.fns.length
  | .error _ => false

private def fiParityOk (M : Module) (entry : Sym) (a b : UInt64) : Bool :=
  let args : Tup Val [i64, i64] := (BitVec.ofNat 64 a.toNat, BitVec.ofNat 64 b.toNat, ())
  match FastInterp.compile M with
  | .error _ => false
  | .ok P =>
      P.wf &&
      match interpModule M 400 entry [i64, i64] [i64] args ∅,
            FastInterp.AVM.run P 400
              (FastInterp.AVM.init P entry (FastInterp.encTup args) ∅) with
      | .ok (rSpec, ()) _, .done [rVm] _ => rVm == rSpec.toNat.toUInt64
      | _, _ => false

private def fiEvalU64 (M : Module) (entry : Sym) (a b : UInt64) : Option UInt64 :=
  let args : Tup Val [i64, i64] := (BitVec.ofNat 64 a.toNat, BitVec.ofNat 64 b.toNat, ())
  match FastInterp.compile M with
  | .error _ => none
  | .ok P =>
      match FastInterp.AVM.run P 400
          (FastInterp.AVM.init P entry (FastInterp.encTup args) ∅) with
      | .done [rVm] _ => some rVm
      | _ => none

private def planX64 : SiteInlPlan := siteInlPlanFor .x64 bumpMod bumpAttrs
private def planArm64 : SiteInlPlan := siteInlPlanFor .arm64 bumpMod bumpAttrs
private def planFi : SiteInlPlan := siteInlPlanFor .fastinterp bumpMod bumpAttrs

-- Native backend compiles hint-guided plans (x64 & arm64 site plans) cleanly.
#guard compilesX64Ok bumpMod planX64
#guard compilesX64Ok bumpMod planArm64
#guard compilesX64Ok noinlineOverrideMod (siteInlPlanFor .x64 noinlineOverrideMod alwaysAttr)
#guard compilesX64Ok noinlineOverrideMod (siteInlPlanFor .arm64 noinlineOverrideMod alwaysAttr)

-- FastInterp compiles and executes identically across source, x64-inlined, arm64-inlined, and
-- FastInterp-inlined modules on all 3 control-flow paths (hot fast path, rescale path, slow ovf).
#guard fiParityOk bumpMod "bump_variable" 10 20
#guard fiParityOk (bumpMod.optInlineSiteFor .x64 bumpAttrs) "bump_variable" 10 20
#guard fiParityOk (bumpMod.optInlineSiteFor .arm64 bumpAttrs) "bump_variable" 10 20
#guard fiParityOk (bumpMod.optInlineSiteFor .fastinterp bumpAttrs) "bump_variable" 10 20

#guard fiEvalU64 bumpMod "bump_variable" 10 20 == some 53
#guard fiEvalU64 (bumpMod.optInlineSiteFor .x64 bumpAttrs) "bump_variable" 10 20 == some 53
#guard fiEvalU64 (bumpMod.optInlineSiteFor .arm64 bumpAttrs) "bump_variable" 10 20 == some 53
#guard fiEvalU64 (bumpMod.optInlineSiteFor .fastinterp bumpAttrs) "bump_variable" 10 20 == some 53

#guard fiEvalU64 bumpMod "bump_variable" 600 10 == some 316
#guard fiEvalU64 (bumpMod.optInlineSiteFor .x64 bumpAttrs) "bump_variable" 600 10 == some 316
#guard fiEvalU64 (bumpMod.optInlineSiteFor .fastinterp bumpAttrs) "bump_variable" 600 10 ==
    some 316

#guard fiEvalU64 bumpMod "bump_variable" 1500 10 == some 807
#guard fiEvalU64 (bumpMod.optInlineSiteFor .arm64 bumpAttrs) "bump_variable" 1500 10 == some 807
#guard fiEvalU64 (bumpMod.optInlineSiteFor .fastinterp bumpAttrs) "bump_variable" 1500 10 ==
    some 807

/-! ## 4. Soundness Theorems & `#assert_std3` (`<= std3`, 0 `sorry`, 0 `unsafe`) -/

theorem inl2_optInlineSiteFor_ok {Γ : Env} {M : Module} (profile : InlineTargetProfile)
    (fnAttrs : FnInlineAttrs) (keepOutOfLine coldCallees : List Sym) (hM : ModuleOk Γ M) :
    ModuleOk Γ (M.optInlineSiteFor profile fnAttrs keepOutOfLine coldCallees) :=
  Module.optInlineSiteFor_ok profile fnAttrs keepOutOfLine coldCallees hM

theorem inl2_inlinePolicy_fnAttrs_ok {Γ : Env} {M : Module} (policy : InlinePolicy)
    (hM : ModuleOk Γ M) :
    ModuleOk Γ (M.inlinePolicy policy) :=
  Module.inlinePolicy_ok policy hM

theorem inl2_inlPlan_compat_with_hints (M : Module) (plan : InlPlan)
    (hnd : (M.fns.map Fn.name).Nodup) (hwf : ∀ fn ∈ M.fns, fn.Wf) :
    M.inlineSitePlan (inlPlanToSitePlan plan M) = M.inlinePlan plan :=
  Module.inlineSitePlan_inlPlanToSitePlan M plan hnd hwf

theorem inl2_bumpMod_acyclic_preserved (profile : InlineTargetProfile) :
    (bumpMod.optInlineSiteFor profile bumpAttrs).checkAcyclic = true := by
  refine Module.inlineSitePlan_checkAcyclic (siteInlPlanFor profile bumpMod bumpAttrs) rfl ?_
  intro f hf
  rcases List.mem_cons.mp hf with rfl | hf
  · exact Func.wf_of_reify rfl
  · rcases List.mem_cons.mp hf with rfl | hf
    · exact Func.wf_of_reify rfl
    · rcases List.mem_cons.mp hf with rfl | hf
      · exact Func.wf_of_reify rfl
      · rcases List.mem_cons.mp hf with rfl | hf
        · exact Func.wf_of_reify rfl
        · rcases List.mem_cons.mp hf with rfl | hf
          · exact Func.wf_of_reify rfl
          · cases hf

theorem inl2_x64_compile_sound (host : Amd64.x64Target.mach.Host) (M : Module) (Γ : Env)
    (extCallees : List (SigEntry × Nat)) (exits : List Sym) (nX : Nat)
    (fnAttrs : FnInlineAttrs) (hints : List Amd64.x64Target.toIsa.Hints)
    (code : List Amd64.x64Target.Directive) (bounds : List (Sym × Nat)) (k₀ : Nat)
    (hcm : compileModuleInlineSitePlan Amd64.x64Target.toIsa Amd64.x64LegalTarget
        Amd64.x64Target.frame.raBytes extCallees exits nX M hints
        (siteInlPlanFor .x64 M fnAttrs) = .ok (code, bounds))
    (hc : code.IsInfixAt (Amd64.x64Target.mach.prog host) k₀)
    (hu : Amd64.x64Target.LabelsUnique host) :
    InlModHyps Amd64.x64LegalTarget M (M.optInlineSiteFor .x64 fnAttrs) Γ
      (InlExtHyps Amd64.x64Target host Amd64.x64LegalTarget M Γ extCallees exits nX
        (∀ p ∈ bounds, ∃ f ∈ M.fns, p.1 = f.name ∧
          InlOutSpec Amd64.x64Target host Amd64.x64LegalTarget M Γ p.1 f p.2 nX)) :=
  compile_sound_inlineSitePlan Amd64.x64Target host Amd64.x64LegalTarget M Γ extCallees exits nX
    (siteInlPlanFor .x64 M fnAttrs) hints code bounds k₀ hcm hc hu

theorem inl2_target_compile_sound (T : Target) [PostPairOk T] (host : T.mach.Host)
    (lt : LegalTarget) (profile : InlineTargetProfile) (M : Module) (Γ : Env)
    (extCallees : List (SigEntry × Nat)) (exits : List Sym) (nX : Nat)
    (fnAttrs : FnInlineAttrs) (hints : List T.toIsa.Hints)
    (code : List T.Directive) (bounds : List (Sym × Nat)) (k₀ : Nat)
    (hcm : compileModuleInlineSitePlan T.toIsa lt T.frame.raBytes extCallees exits nX M hints
        (siteInlPlanFor profile M fnAttrs) = .ok (code, bounds))
    (hc : code.IsInfixAt (T.mach.prog host) k₀)
    (hu : T.LabelsUnique host) :
    InlModHyps lt M (M.optInlineSiteFor profile fnAttrs) Γ
      (InlExtHyps T host lt M Γ extCallees exits nX
        (∀ p ∈ bounds, ∃ f ∈ M.fns, p.1 = f.name ∧
          InlOutSpec T host lt M Γ p.1 f p.2 nX)) :=
  compile_sound_inlineSitePlan T host lt M Γ extCallees exits nX
    (siteInlPlanFor profile M fnAttrs) hints code bounds k₀ hcm hc hu

#assert_std3 inl2_optInlineSiteFor_ok
#assert_std3 inl2_inlinePolicy_fnAttrs_ok
#assert_std3 inl2_inlPlan_compat_with_hints
#assert_std3 inl2_bumpMod_acyclic_preserved
#assert_std3 inl2_x64_compile_sound
#assert_std3 inl2_target_compile_sound

end

end LeanQbeTest.T.Inl2CallSiteHintTest
