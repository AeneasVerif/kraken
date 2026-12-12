/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.InlinePlan

/-!
# Per-Call-Site Inlining Plans, Target Profiles, and Hybrid Override Lattice (`InlineSitePlan`)

Implements the hybrid per-call-site inlining engine and planner (`INL-1` + `INL-2`):

* `SiteInlPlan := List (Sym × List (Option Sym))`: untrusted per-caller DFS-preorder decision trace
  mapping each original `.call` site in a caller to `some calleeName` (inline) or `none` (leave
  out-of-line).
* `SiteTree` / `splitSiteExpr` / `inlineExprSiteTree` / `Func.inlineSite` / `Fn.inlineSite`:
  100%-PHOAS per-call-site inlining engine reusing `spliceRet` and `lookupCallee` while preserving
  surviving call-site `{hint : InlineHint}` annotations and passing `.callTable` through intact.
* `inlineFnsSitePlan` / `inlineFnsSitePlanCands` / `Module.inlineSitePlan`: callee-first
  site-plan inlining with per-function `Fn.renorm`.
* `inlPlanToSitePlan`: adapter converting legacy per-`(caller, callee)` `InlPlan` to `SiteInlPlan`
  (respecting `.noinline` call-site hints identically to `inlineExpr`).
* `InlineTargetProfile` (`.x64`, `.arm64`, `.fastinterp`): 8-parameter target cost profile.
* `InlSiteInfo` / `FnSiteSummary` / `Fn.siteSummary`: `O(N)` per-site `InlineHint`, loop-depth,
  live-across GPR pressure, cold-branch detection, and constant-argument analysis in DFS preorder.
* `SiteInlineAction` / `resolveSiteAction` / `siteInlPlanFor` / `Module.optInlineSiteFor`:
  3-level precedence lattice (call-site `InlineHint` > callee `FnInlineAttr` > target-aware
  `InlineTargetProfile` heuristic) with automatic `.cold`-callee branch propagation and
  score-prioritized per-caller effective-size budgeting.
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T

/-! ## 1. `SiteInlPlan` representation and lookups -/

/-- Untrusted per-caller DFS-preorder call-site inline plan.
Each entry `(caller, ds)` assigns `ds[i]` to the `i`-th original `.call` node of `caller`
in DFS preorder: `some calleeName` inlines that callee at site `i`; `none` leaves it out-of-line. -/
abbrev SiteInlPlan := List (Sym × List (Option Sym))

/-- Look up the ordered per-site decision list for `caller` (`[]` if absent). -/
def sitePlanFor : SiteInlPlan → Sym → List (Option Sym)
  | [], _ => []
  | (k, ds) :: rest, caller => if k == caller then ds else sitePlanFor rest caller

/-- Extract all requested callee names (`some nm`) from a site decision list. -/
def siteDecisionTargets (ds : List (Option Sym)) : List Sym :=
  ds.filterMap id

/-- Resolve `plan`'s requested callee names for `caller` against accumulated `cands`. -/
def selectSitePlanCands (plan : SiteInlPlan) (cands : List Fn) (caller : Sym) : List Fn :=
  (siteDecisionTargets (sitePlanFor plan caller)).filterMap (lookupFnByName cands)

/-- All callee symbols targeted by `plan` for callers in `fns`. -/
def sitePlanTargetsFor (plan : SiteInlPlan) (fns : List Fn) : List Sym :=
  fns.flatMap fun fn => siteDecisionTargets (sitePlanFor plan fn.name)

/-- Callee symbols defined in `segNames` that are targeted by callers outside `segNames`. -/
def sitePlanExportsFor (plan : SiteInlPlan) (segNames : List Sym) : List Sym :=
  let extTargets := plan.flatMap fun (caller, ds) =>
    if segNames.contains caller then [] else siteDecisionTargets ds
  segNames.filter fun nm => extTargets.contains nm

/-! ## 2. DFS-preorder `SiteTree` splitting and PHOAS per-site inlining -/

/-- Structural mirror of an expression's call/branch/group spine carrying one `Option Sym` decision
per original `.call` site in DFS preorder. -/
inductive SiteTree where
  | empty
  | call (dec : Option Sym) (k : SiteTree)
  | jnz (t e : SiteTree)
  | stackalloc (body k : SiteTree)
  | group (bs : List SiteTree) (k : SiteTree)
  deriving Repr, Inhabited

mutual
/-- Collect callee symbols of all `.call` sites in `Expr` in exact DFS preorder. -/
def exprCallSyms {rs : List Ty} : Expr (fun _ => Unit) (fun _ => Unit) rs → List Sym
  | .let_ _ k => exprCallSyms (k (Tup.units _))
  | .roAddr _ k => exprCallSyms (k ())
  | .fnAddr _ k => exprCallSyms (k ())
  | .load _ _ k => exprCallSyms (k ())
  | .store _ _ k => exprCallSyms k
  | .call f (bs := bs) _ k _ => f :: exprCallSyms (k (Tup.units bs))
  | .callTable _ (bs := bs) _ _ k => exprCallSyms (k (Tup.units bs))
  | .callInd _ (bs := bs) _ k => exprCallSyms (k (Tup.units bs))
  | .stackalloc _ _ (ts := ts) body k =>
      exprCallSyms (body () ()) ++ exprCallSyms (k (Tup.units ts))
  | .jnz _ t e => exprCallSyms t ++ exprCallSyms e
  | .jump _ _ | .ret _ | .exit _ _ | .hlt => []
  | .group (sig := sig) bodies k =>
      blocksCallSyms (bodies (Tup.units sig)) ++ exprCallSyms (k (Tup.units sig))

/-- Block-list companion of `exprCallSyms`. -/
def blocksCallSyms {rs : List Ty} :
    {sig : List (List Ty)} → Blocks (fun _ => Unit) (fun _ => Unit) rs sig → List Sym
  | _, .nil => []
  | _, .cons b bs => exprCallSyms (b (Tup.units _)) ++ blocksCallSyms bs
end

/-- Ordered list of callee symbols at every `.call` site in `fn` in DFS preorder. -/
def fnCallSyms (fn : Fn) : List Sym :=
  exprCallSyms (fn.body (fun _ => Unit) (fun _ => Unit) (Tup.units fn.as))

mutual
/-- Split a flat DFS-preorder decision stream `ds` into a `SiteTree` matching the shape of `Expr`,
returning the tree and any unconsumed trailing decisions. -/
def splitSiteExpr {rs : List Ty} (ds : List (Option Sym)) :
    Expr (fun _ => Unit) (fun _ => Unit) rs → SiteTree × List (Option Sym)
  | .let_ _ k => splitSiteExpr ds (k (Tup.units _))
  | .roAddr _ k => splitSiteExpr ds (k ())
  | .fnAddr _ k => splitSiteExpr ds (k ())
  | .load _ _ k => splitSiteExpr ds (k ())
  | .store _ _ k => splitSiteExpr ds k
  | .call _ (bs := bs) _ k _ =>
      match ds with
      | [] => (.call none .empty, [])
      | d :: rest =>
          let (tk, ds') := splitSiteExpr rest (k (Tup.units bs))
          (.call d tk, ds')
  | .callTable _ (bs := bs) _ _ k => splitSiteExpr ds (k (Tup.units bs))
  | .callInd _ (bs := bs) _ k => splitSiteExpr ds (k (Tup.units bs))
  | .stackalloc _ _ (ts := ts) body k =>
      let (tb, ds1) := splitSiteExpr ds (body () ())
      let (tk, ds2) := splitSiteExpr ds1 (k (Tup.units ts))
      (.stackalloc tb tk, ds2)
  | .jnz _ t e =>
      let (tt, ds1) := splitSiteExpr ds t
      let (te, ds2) := splitSiteExpr ds1 e
      (.jnz tt te, ds2)
  | .jump _ _ | .ret _ | .exit _ _ | .hlt => (.empty, ds)
  | .group (sig := sig) bodies k =>
      let (tbs, ds1) := splitSiteBlocks ds (bodies (Tup.units sig))
      let (tk, ds2) := splitSiteExpr ds1 (k (Tup.units sig))
      (.group tbs tk, ds2)

/-- Block-list companion of `splitSiteExpr`. -/
def splitSiteBlocks {rs : List Ty} (ds : List (Option Sym)) :
    {sig : List (List Ty)} → Blocks (fun _ => Unit) (fun _ => Unit) rs sig →
    List SiteTree × List (Option Sym)
  | _, .nil => ([], ds)
  | _, .cons b bs =>
      let (tb, ds1) := splitSiteExpr ds (b (Tup.units _))
      let (tbs, ds2) := splitSiteBlocks ds1 bs
      (tb :: tbs, ds2)
end

mutual
/-- Inline selected `.call` sites in `Expr V L rs` guided by `SiteTree`.
Only splices at a `.call f` when the tree node carries `some nm` with `nm == f` and
`lookupCallee cands f as bs = some callee`; any mismatch safely leaves the call out-of-line
with its original `{hint}` preserved. -/
def inlineExprSiteTree (cands : List Fn) {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (t : SiteTree) : Expr V L rs → Expr V L rs
  | .let_ op k => .let_ op fun xs => inlineExprSiteTree cands t (k xs)
  | .roAddr sym k => .roAddr sym fun v => inlineExprSiteTree cands t (k v)
  | .fnAddr sym k => .fnAddr sym fun v => inlineExprSiteTree cands t (k v)
  | .load ty a k => .load ty a fun v => inlineExprSiteTree cands t (k v)
  | .store v a k => .store v a (inlineExprSiteTree cands t k)
  | .call f (as := as) (bs := bs) (hint := h) args k =>
      let (dec, tk) := match t with
        | .call d tk => (d, tk)
        | _ => (none, .empty)
      match dec with
      | some nm =>
          if nm == f then
            match lookupCallee cands f as bs with
            | some callee =>
                .group (sig := [bs])
                  (fun _ => .cons (fun xs => inlineExprSiteTree cands tk (k xs)) .nil)
                  (fun Js => spliceRet Js.1 (callee (Arg V) L args))
            | none => .call f (hint := h) args fun xs => inlineExprSiteTree cands tk (k xs)
          else
            .call f (hint := h) args fun xs => inlineExprSiteTree cands tk (k xs)
      | none =>
          .call f (hint := h) args fun xs => inlineExprSiteTree cands tk (k xs)
  | .callTable tbl idx args k =>
      .callTable tbl idx args fun xs => inlineExprSiteTree cands t (k xs)
  | .callInd fn args k =>
      .callInd fn args fun xs => inlineExprSiteTree cands t (k xs)
  | .stackalloc size align body k =>
      match t with
      | .stackalloc tb tk =>
          .stackalloc size align
            (fun p d => inlineExprSiteTree cands tb (body p d))
            (fun xs => inlineExprSiteTree cands tk (k xs))
      | _ =>
          .stackalloc size align
            (fun p d => inlineExprSiteTree cands .empty (body p d))
            (fun xs => inlineExprSiteTree cands .empty (k xs))
  | .jnz c te ee =>
      let (tt, tf) := match t with
        | .jnz a b => (a, b)
        | _ => (.empty, .empty)
      .jnz c (inlineExprSiteTree cands tt te) (inlineExprSiteTree cands tf ee)
  | .jump j args => .jump j args
  | .ret vs => .ret vs
  | .exit f args => .exit f args
  | .hlt => .hlt
  | .group bodies k =>
      let (tbs, tk) := match t with
        | .group bs tk => (bs, tk)
        | _ => ([], .empty)
      .group (fun Js => inlineBlocksSiteTree cands tbs (bodies Js))
             (fun Js => inlineExprSiteTree cands tk (k Js))

/-- Block-list companion of `inlineExprSiteTree`. -/
def inlineBlocksSiteTree (cands : List Fn) {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (ts : List SiteTree) :
    {sig : List (List Ty)} → Blocks V L rs sig → Blocks V L rs sig
  | _, .nil => .nil
  | _, .cons b bs =>
      let (tb, trest) := match ts with
        | x :: xs => (x, xs)
        | [] => (.empty, [])
      .cons (fun xs => inlineExprSiteTree cands tb (b xs))
            (inlineBlocksSiteTree cands trest bs)
end

/-- Inline selected call sites inside a closed function `Func` according to DFS-preorder `ds`. -/
def Func.inlineSite (cands : List Fn) (ds : List (Option Sym)) {as rs : List Ty}
    (f : Func as rs) : Func as rs :=
  if !ds.any Option.isSome then f
  else
    let tree := (splitSiteExpr ds (f (fun _ => Unit) (fun _ => Unit) (Tup.units as))).1
    fun V L xs => inlineExprSiteTree cands tree (f V L xs)

/-- Inline selected call sites inside a named function `Fn`, keeping `name`, `as`, and `rs`. -/
def Fn.inlineSite (cands : List Fn) (ds : List (Option Sym)) (fn : Fn) : Fn :=
  ⟨fn.name, fn.as, fn.rs, Func.inlineSite cands ds fn.body⟩

/-- Callee-first per-site plan-driven inliner with per-function `Fn.renorm`, keeping every pushed
candidate materialized as a flat `denoteFunc`-backed `Fn`. -/
def inlineFnsSitePlan (plan : SiteInlPlan) : List Fn → List Fn → List Fn
  | _, [] => []
  | cands, fn :: rest =>
      let ds := sitePlanFor plan fn.name
      let cs := selectSitePlanCands plan cands fn.name
      let fn' := (fn.inlineSite cs ds).renorm
      fn' :: inlineFnsSitePlan plan (fn' :: cands) rest

/-- Candidate list accumulated by `inlineFnsSitePlan` after processing a function list. -/
def inlineFnsSitePlanCands (plan : SiteInlPlan) : List Fn → List Fn → List Fn
  | cands, [] => cands
  | cands, fn :: rest =>
      let ds := sitePlanFor plan fn.name
      let cs := selectSitePlanCands plan cands fn.name
      let fn' := (fn.inlineSite cs ds).renorm
      inlineFnsSitePlanCands plan (fn' :: cands) rest

/-- Run per-site plan-driven acyclic inlining + renormalization on `M`, preserving function order,
signatures, `externs`, `exits`, `sigs`, and `namesNodup`. -/
def Module.inlineSitePlan (M : Module) (plan : SiteInlPlan) : Module :=
  { M with fns := inlineFnsSitePlan plan [] M.fns }

/-! ## 3. Legacy `InlPlan` to `SiteInlPlan` adapter -/

/-- Expand a legacy callee-name list `callees` into per-site DFS-preorder decisions for `fn`,
skipping any site explicitly marked `.noinline` (matching `inlineExpr`). -/
def fnInlPlanDecisions (callees : List Sym) (fn : Fn) : List (Option Sym) :=
  (fnCallSiteHints fn).map fun (f, h) =>
    if h != .noinline && callees.contains f then some f else none

/-- Convert a legacy `InlPlan` into an equivalent `SiteInlPlan` over a function list `fns`. -/
def inlPlanToSitePlanFns (plan : InlPlan) (fns : List Fn) : SiteInlPlan :=
  fns.filterMap fun fn =>
    let cs := planFor plan fn.name
    if cs.isEmpty then none
    else
      let ds := fnInlPlanDecisions cs fn
      if ds.any Option.isSome then some (fn.name, ds) else none

/-- Convert a legacy `InlPlan` into an equivalent `SiteInlPlan` for module `M`. -/
def inlPlanToSitePlan (plan : InlPlan) (M : Module) : SiteInlPlan :=
  inlPlanToSitePlanFns plan M.fns

/-! ## 4. Target-aware `InlineTargetProfile` (`x64` / `arm64` / `fastinterp`) -/

/-- Target-specific cost parameters for per-call-site inlining (`8` orthogonal parameters). -/
structure InlineTargetProfile where
  /-- Allocatable GPR budget before spilling (`14` x64, `26` arm64, `1000` fastinterp). -/
  availGprs : Nat := 14
  /-- Relative call/return overhead in effective-IR units (`6` x64, `5` arm64, `28` fastinterp). -/
  callOverhead : Nat := 6
  /-- Code-size weight in tenths (`10` = 1.0x x64, `12` = 1.2x arm64, `4` = 0.4x fastinterp). -/
  codeSizeWeight : Nat := 10
  /-- Per-caller effective-IR size cap (`1200` x64, `1000` arm64, `2400` fastinterp). -/
  maxCallerEffSize : Nat := 1200
  /-- Spill penalty per register exceeding `availGprs` (`14` x64, `10` arm64, `0` fastinterp). -/
  spillPenaltyPerReg : Nat := 14
  /-- Max candidate effective-IR size eligible for heuristic inlining (`240` native, `480` FI). -/
  maxCandEffSize : Nat := 240
  /-- Penalty per callee loop when inlining at a non-loop (`loopDepth = 0`) site. -/
  coldLoopPenalty : Nat := 20
  /-- Extra per-site duplication penalty weight in tenths for multi-site callees. -/
  multiSiteDupWeight : Nat := 4
  deriving DecidableEq, Repr, Inhabited

/-- x86-64 target profile: 14-GPR spill cliff, moderate call overhead, 1.0x code-size weight. -/
def InlineTargetProfile.x64 : InlineTargetProfile :=
  { availGprs := 14
    callOverhead := 6
    codeSizeWeight := 10
    maxCallerEffSize := 1200
    spillPenaltyPerReg := 14
    maxCandEffSize := 240
    coldLoopPenalty := 20
    multiSiteDupWeight := 4 }

/-- AArch64 target profile: 26 allocatable GPRs, slightly lower `bl` cost and stricter 4B I-cache
code-size weight (`1.2x`). -/
def InlineTargetProfile.arm64 : InlineTargetProfile :=
  { availGprs := 26
    callOverhead := 5
    codeSizeWeight := 12
    maxCallerEffSize := 1000
    spillPenaltyPerReg := 10
    maxCandEffSize := 240
    coldLoopPenalty := 20
    multiSiteDupWeight := 4 }

/-- FastInterp VM target profile: flat virtual register bank (`0` spill penalty), high `CallBank`
call overhead (`28`), compact bytecode (`0.4x` size weight), and elevated caller/candidate caps. -/
def InlineTargetProfile.fastinterp : InlineTargetProfile :=
  { availGprs := 1000
    callOverhead := 28
    codeSizeWeight := 4
    maxCallerEffSize := 2400
    spillPenaltyPerReg := 0
    maxCandEffSize := 480
    coldLoopPenalty := 8
    multiSiteDupWeight := 1 }

/-! ## 5. `O(N)` per-call-site static analysis (`InlSiteInfo` / `FnSiteSummary`) -/

/-- Count constant `.imm` arguments in a `Tup (Arg (fun _ => Nat)) ts`. -/
def inlCountImmArgs : {ts : List Ty} → Tup (Arg (fun _ => Nat)) ts → Nat
  | [], () => 0
  | _ :: _, (.imm _, as) => 1 + inlCountImmArgs as
  | _ :: _, (.var _, as) => inlCountImmArgs as

mutual
/-- Compact first-order control/dataflow skeleton for per-site analysis, tracking call-site
`InlineHint`s, constant argument counts, indirect `callTable` steps, and cold `.exit`/`.hlt`
terminators. -/
inductive InlSiteCNode where
  | step (cost : Nat) (nv : Nat) (uses : List Nat) (k : InlSiteCNode)
  | call (f : Sym) (hint : InlineHint) (nv : Nat) (uses : List Nat) (constArgs : Nat)
      (k : InlSiteCNode)
  | callTbl (nv : Nat) (uses : List Nat) (k : InlSiteCNode)
  | jnz (uses : List Nat) (t e : InlSiteCNode)
  | jmp (j : Nat) (uses : List Nat)
  | ret (uses : List Nat)
  | coldTerm (uses : List Nat)
  | stack (nv : Nat) (body k : InlSiteCNode)
  | grp (nv nl : Nat) (blocks : InlSiteCBlocks) (k : InlSiteCNode)

/-- Block-list companion of `InlSiteCNode`. -/
inductive InlSiteCBlocks where
  | nil
  | cons (lbl : Nat) (b : InlSiteCNode) (bs : InlSiteCBlocks)
end

/-- Number of blocks in an `InlSiteCBlocks` list. -/
def inlSiteCBlocksLen : InlSiteCBlocks → Nat
  | .nil => 0
  | .cons _ _ bs => 1 + inlSiteCBlocksLen bs

mutual
/-- Reify a PHOAS `Expr` once in `O(N)` into `InlSiteCNode`, coalescing zero-cost `.copy`/`.zext`/
`.trunc` variable bindings and counting constant `.imm` call arguments. -/
def toInlSiteCNode {rs : List Ty} (nv nl : Nat) :
    Expr (fun _ => Nat) (fun _ => Nat) rs → InlSiteCNode
  | .let_ ⟨.copy _, (.var src, ())⟩ k => toInlSiteCNode nv nl (k (src, ()))
  | .let_ ⟨.zext _ _, (.var src, ())⟩ k => toInlSiteCNode nv nl (k (src, ()))
  | .let_ ⟨.trunc _ _, (.var src, ())⟩ k => toInlSiteCNode nv nl (k (src, ()))
  | .let_ (ts := ts) op k =>
      let c := if isZeroCostInlOp op.code then 0 else 1
      .step c nv (inlOpVars op) (toInlSiteCNode (nv + ts.length) nl (k (Tup.levels ts nv)))
  | .roAddr _ k =>
      .step 1 nv [] (toInlSiteCNode (nv + 1) nl (k nv))
  | .fnAddr _ k =>
      .step 1 nv [] (toInlSiteCNode (nv + 1) nl (k nv))
  | .load _ a k =>
      .step 1 nv (inlArgVars a) (toInlSiteCNode (nv + 1) nl (k nv))
  | .store v a k =>
      .step 1 nv (inlNatUnion (inlArgVars v) (inlArgVars a)) (toInlSiteCNode nv nl k)
  | .call f (bs := bs) (hint := h) args k =>
      .call f h nv (inlTupVars args) (inlCountImmArgs args)
        (toInlSiteCNode (nv + bs.length) nl (k (Tup.levels bs nv)))
  | .callTable _ (bs := bs) idx args k =>
      .callTbl nv (inlNatUnion (inlArgVars idx) (inlTupVars args))
        (toInlSiteCNode (nv + bs.length) nl (k (Tup.levels bs nv)))
  | .callInd fn (bs := bs) args k =>
      .callTbl nv (inlNatUnion (inlArgVars fn) (inlTupVars args))
        (toInlSiteCNode (nv + bs.length) nl (k (Tup.levels bs nv)))
  | .stackalloc _ _ (ts := ts) body k =>
      .stack nv (toInlSiteCNode (nv + 1) 1 (body nv 0))
        (toInlSiteCNode (nv + ts.length) nl (k (Tup.levels ts nv)))
  | .jnz c t e =>
      .jnz (inlArgVars c) (toInlSiteCNode nv nl t) (toInlSiteCNode nv nl e)
  | .jump j args => .jmp j (inlTupVars args)
  | .ret vs => .ret (inlTupVars vs)
  | .exit _ vs => .coldTerm (inlTupVars vs)
  | .hlt => .coldTerm []
  | .group (sig := sig) bodies k =>
      let ls := Tup.levels sig nl
      let nl' := nl + sig.length
      .grp nv nl (toInlSiteCBlocks nv nl nl' (bodies ls)) (toInlSiteCNode nv nl' (k ls))

/-- Block-list companion of `toInlSiteCNode`. -/
def toInlSiteCBlocks {rs : List Ty} (nv curLbl nl' : Nat) :
    {sig : List (List Ty)} → Blocks (fun _ => Nat) (fun _ => Nat) rs sig → InlSiteCBlocks
  | _, .nil => .nil
  | ts :: _, .cons b bs =>
      .cons curLbl (toInlSiteCNode (nv + ts.length) nl' (b (Tup.levels ts nv)))
        (toInlSiteCBlocks nv (curLbl + 1) nl' bs)
end

/-- True iff every control-flow path through `cn` terminates in `.exit`/`.hlt` or invokes a
symbol in `coldCallees`. -/
def isColdSiteArm (coldCallees : List Sym) : InlSiteCNode → Bool
  | .step _ _ _ k => isColdSiteArm coldCallees k
  | .call f _ _ _ _ k => coldCallees.contains f || isColdSiteArm coldCallees k
  | .callTbl _ _ k => isColdSiteArm coldCallees k
  | .jnz _ t e => isColdSiteArm coldCallees t && isColdSiteArm coldCallees e
  | .coldTerm _ => true
  | .ret _ | .jmp _ _ => false
  | .stack _ _ k => isColdSiteArm coldCallees k
  | .grp _ _ _ k => isColdSiteArm coldCallees k

mutual
/-- Single `O(N)` bottom-up sweep updating scoped label reachability and header liveness. -/
def sweepInlSiteCNode (lblReach lblLive : List (Nat × List Nat)) :
    InlSiteCNode → List Nat × List Nat × List (Nat × List Nat) × List (Nat × List Nat)
  | .step _ nv uses k =>
      let (rk, lk, lr, ll) := sweepInlSiteCNode lblReach lblLive k
      (rk, inlNatUnion (lk.filter (· < nv)) uses, lr, ll)
  | .call _ _ nv uses _ k =>
      let (rk, lk, lr, ll) := sweepInlSiteCNode lblReach lblLive k
      (rk, inlNatUnion (lk.filter (· < nv)) uses, lr, ll)
  | .callTbl nv uses k =>
      let (rk, lk, lr, ll) := sweepInlSiteCNode lblReach lblLive k
      (rk, inlNatUnion (lk.filter (· < nv)) uses, lr, ll)
  | .jnz uses t e =>
      let (rt, lt, lr1, ll1) := sweepInlSiteCNode lblReach lblLive t
      let (re, le, lr2, ll2) := sweepInlSiteCNode lr1 ll1 e
      (inlNatUnion rt re, inlNatUnion uses (inlNatUnion lt le), lr2, ll2)
  | .jmp j uses =>
      let rj := inlNatAdd j (inlLookupNatMap [] lblReach j)
      let lj := inlNatUnion uses (inlLookupNatMap [] lblLive j)
      (rj, lj, lblReach, lblLive)
  | .ret uses | .coldTerm uses => ([], uses, lblReach, lblLive)
  | .stack nv body k =>
      let (_, lb, _, _) := sweepInlSiteCNode [] [] body
      let (rk, lk, lr1, ll1) := sweepInlSiteCNode lblReach lblLive k
      (rk, inlNatUnion (lb.filter (· < nv)) (lk.filter (· < nv)), lr1, ll1)
  | .grp nv nl blocks k =>
      let nl' := nl + inlSiteCBlocksLen blocks
      let (rk, lk, lr0, ll0) := sweepInlSiteCNode lblReach lblLive k
      let (rBs, lBs, lr1, ll1) := sweepInlSiteCBlocks nv nl' lr0 ll0 blocks
      ((inlNatUnion rk rBs).filter (· < nl), inlNatUnion lk lBs, lr1, ll1)

/-- Block-list companion of `sweepInlSiteCNode`. -/
def sweepInlSiteCBlocks (nv nl' : Nat) (lr ll : List (Nat × List Nat)) :
    InlSiteCBlocks → List Nat × List Nat × List (Nat × List Nat) × List (Nat × List Nat)
  | .nil => ([], [], lr, ll)
  | .cons lbl b bs =>
      let (rb, lb, lr1, ll1) := sweepInlSiteCNode lr ll b
      let rbScoped := rb.filter (· < nl')
      let lbOuter := lb.filter (· < nv)
      let lr2 := inlSetNatMap lr1 lbl rbScoped
      let ll2 := inlSetNatMap ll1 lbl lbOuter
      let (rRest, lRest, lr3, ll3) := sweepInlSiteCBlocks nv nl' lr2 ll2 bs
      (inlNatUnion rbScoped rRest, inlNatUnion lbOuter lRest, lr3, ll3)
end

/-- Per-call-site static analysis record emitted in exact DFS preorder of original `.call`s. -/
structure InlSiteInfo where
  callee : Sym
  hint : InlineHint := .auto
  loopDepth : Nat
  liveAcross : Nat
  inColdBranch : Bool
  constArgs : Nat
  deriving DecidableEq, Repr

mutual
/-- Collect effective size, peak live GPR count, call count, and exact DFS-preorder per-site
`InlSiteInfo` records in `O(N)`. -/
def collectInlSiteCNode (coldCallees : List Sym) (loopLbls : List Nat)
    (lblReach lblLive : List (Nat × List Nat)) (enclLoops : List Nat) (inCold : Bool) :
    InlSiteCNode → List Nat × List Nat × Nat × Nat × Nat × List InlSiteInfo
  | .step cost nv uses k =>
      let (rk, lk, szK, pkK, nCalls, sitesK) :=
        collectInlSiteCNode coldCallees loopLbls lblReach lblLive enclLoops inCold k
      let lkPre := lk.filter (· < nv)
      let lv0 := inlNatUnion lkPre uses
      (rk, lv0, cost + szK, Nat.max pkK (Nat.max lv0.length lk.length), nCalls, sitesK)
  | .call f h nv uses constArgs k =>
      let (rk, lk, szK, pkK, nCalls, sitesK) :=
        collectInlSiteCNode coldCallees loopLbls lblReach lblLive enclLoops inCold k
      let lkPre := lk.filter (· < nv)
      let lv0 := inlNatUnion lkPre uses
      let activeLoops := enclLoops.filter (fun lp => rk.contains lp)
      let site : InlSiteInfo :=
        ⟨f, h, activeLoops.length, lkPre.length, inCold || coldCallees.contains f, constArgs⟩
      (rk, lv0, 2 + szK, Nat.max pkK (Nat.max lv0.length lk.length), nCalls + 1, site :: sitesK)
  | .callTbl nv uses k =>
      let (rk, lk, szK, pkK, nCalls, sitesK) :=
        collectInlSiteCNode coldCallees loopLbls lblReach lblLive enclLoops inCold k
      let lkPre := lk.filter (· < nv)
      let lv0 := inlNatUnion lkPre uses
      (rk, lv0, 2 + szK, Nat.max pkK (Nat.max lv0.length lk.length), nCalls + 1, sitesK)
  | .jnz uses t e =>
      let coldT := inCold || isColdSiteArm coldCallees t
      let coldE := inCold || isColdSiteArm coldCallees e
      let (rt, lt, szT, pkT, ncT, sitesT) :=
        collectInlSiteCNode coldCallees loopLbls lblReach lblLive enclLoops coldT t
      let (re, le, szE, pkE, ncE, sitesE) :=
        collectInlSiteCNode coldCallees loopLbls lblReach lblLive enclLoops coldE e
      let lv0 := inlNatUnion uses (inlNatUnion lt le)
      (inlNatUnion rt re, lv0, 1 + szT + szE,
       Nat.max (Nat.max pkT pkE) lv0.length, ncT + ncE, sitesT ++ sitesE)
  | .jmp j uses =>
      let rj := inlNatAdd j (inlLookupNatMap [] lblReach j)
      let lj := inlNatUnion uses (inlLookupNatMap [] lblLive j)
      let jmpCost := if loopLbls.contains j then 1 else 0
      (rj, lj, jmpCost, lj.length, 0, [])
  | .ret uses | .coldTerm uses => ([], uses, 1, uses.length, 0, [])
  | .stack nv body k =>
      let (_, _, lr1, ll1) := sweepInlSiteCNode [] [] body
      let (_, _, lr2, ll2) := sweepInlSiteCNode lr1 ll1 body
      let bodyLoops :=
        lr2.foldl (fun acc (lbl, r) => if r.contains lbl then lbl :: acc else acc) []
      let (_, lb, szB, pkB, ncB, sitesB) :=
        collectInlSiteCNode coldCallees bodyLoops lr2 ll2 [] inCold body
      let (rk, lk, szK, pkK, ncK, sitesK) :=
        collectInlSiteCNode coldCallees loopLbls lblReach lblLive enclLoops inCold k
      let lv0 := inlNatUnion (lb.filter (· < nv)) (lk.filter (· < nv))
      (rk, lv0, 1 + szB + szK, Nat.max (Nat.max pkB pkK) lv0.length,
       ncB + ncK, sitesB ++ sitesK)
  | .grp nv nl blocks k =>
      let (rk, lk, szK, pkK, ncK, sitesK) :=
        collectInlSiteCNode coldCallees loopLbls lblReach lblLive enclLoops inCold k
      let (rBs, lBs, szBs, pkBs, ncBs, sitesBs) :=
        collectInlSiteCBlocks coldCallees nv loopLbls lblReach lblLive enclLoops inCold blocks
      let lv0 := inlNatUnion lk lBs
      ((inlNatUnion rk rBs).filter (· < nl), lv0, szK + szBs,
       Nat.max (Nat.max pkK pkBs) lv0.length, ncK + ncBs, sitesBs ++ sitesK)

/-- Block-list companion of `collectInlSiteCNode`. -/
def collectInlSiteCBlocks (coldCallees : List Sym) (nv : Nat) (loopLbls : List Nat)
    (lblReach lblLive : List (Nat × List Nat)) (enclLoops : List Nat) (inCold : Bool) :
    InlSiteCBlocks → List Nat × List Nat × Nat × Nat × Nat × List InlSiteInfo
  | .nil => ([], [], 0, 0, 0, [])
  | .cons lbl b bs =>
      let isLp := loopLbls.contains lbl
      let encl' := if isLp then lbl :: enclLoops else enclLoops
      let (rb, lb, szB, pkB, ncB, sitesB) :=
        collectInlSiteCNode coldCallees loopLbls lblReach lblLive encl' inCold b
      let lbOuter := lb.filter (· < nv)
      let (rRest, lRest, szRest, pkRest, ncRest, sitesRest) :=
        collectInlSiteCBlocks coldCallees nv loopLbls lblReach lblLive enclLoops inCold bs
      (inlNatUnion rb rRest, inlNatUnion lbOuter lRest,
       (if isLp then 1 else 0) + szB + szRest, Nat.max pkB pkRest, ncB + ncRest,
       sitesB ++ sitesRest)
end

/-- Structural per-site summary of a function `Fn`. -/
structure FnSiteSummary where
  name : Sym
  effSize : Nat
  numLoops : Nat
  numCalls : Nat
  peakLive : Nat
  isCold : Bool
  sites : List InlSiteInfo
  deriving DecidableEq, Repr

/-- Compute `FnSiteSummary` in `O(N)` (reify once + 3 linear dataflow sweeps + 1 DFS-preorder
per-site collection). -/
def Fn.siteSummary (fn : Fn) (coldCallees : List Sym := []) : FnSiteSummary :=
  let cn := toInlSiteCNode fn.as.length 0
    (fn.body (fun _ => Nat) (fun _ => Nat) (Tup.levels fn.as 0))
  let (_, _, lr1, ll1) := sweepInlSiteCNode [] [] cn
  let (_, _, lr2, ll2) := sweepInlSiteCNode lr1 ll1 cn
  let (_, _, lr3, ll3) := sweepInlSiteCNode lr2 ll2 cn
  let loopLbls := lr3.foldl (fun acc (lbl, r) => if r.contains lbl then lbl :: acc else acc) []
  let isCold := coldCallees.contains fn.name || isColdSiteArm coldCallees cn
  let (_, _, effSz, pk, nCalls, sites) :=
    collectInlSiteCNode coldCallees loopLbls lr3 ll3 [] false cn
  ⟨fn.name, effSz, loopLbls.length, nCalls, Nat.max pk fn.as.length, isCold, sites⟩

/-! ## 6. Hybrid 3-level precedence lattice and target-aware `siteInlPlanFor` planner -/

/-- Estimated inlining benefit for one call site under `profile`:
loop-depth hotness multiplier (`0.1x` cold, `1x` `d=0`, `4x` `d=1`, `8x` `d≥2`) times
`(callOverhead + 4 * constArgs)`, plus a zero-code-growth single-site bonus when
`totalSites == 1` on a non-cold path. -/
def InlineTargetProfile.siteBenefit (profile : InlineTargetProfile) (totalSites : Nat)
    (site : InlSiteInfo) (callee : FnSiteSummary) : Nat :=
  let hotMult10 :=
    if site.inColdBranch then 1
    else if site.loopDepth ≥ 2 then 80
    else if site.loopDepth == 1 then 40
    else 10
  let constBonus := 4 * site.constArgs
  let callBenefit := (hotMult10 * (profile.callOverhead + constBonus)) / 10
  let singleSiteBonus := if totalSites == 1 && !site.inColdBranch then callee.effSize else 0
  callBenefit + singleSiteBonus

/-- Estimated inlining cost for one call site under `profile`:
target-weighted code size, multi-site duplication penalty, smooth GPR spill penalty over
`availGprs`, and non-loop callee-loop duplication penalty. -/
def InlineTargetProfile.siteCost (profile : InlineTargetProfile) (totalSites : Nat)
    (site : InlSiteInfo) (callee : FnSiteSummary) : Nat :=
  let baseDup := (profile.codeSizeWeight * callee.effSize) / 10
  let multiDup :=
    if totalSites == 1 then 0 else (profile.multiSiteDupWeight * callee.effSize) / 10
  let excessGprs := (site.liveAcross + callee.peakLive) - profile.availGprs
  let spillCost := excessGprs * profile.spillPenaltyPerReg
  let loopPenalty :=
    if callee.numLoops > 0 && site.loopDepth == 0 then
      profile.coldLoopPenalty * callee.numLoops
    else 0
  baseDup + multiDup + spillCost + loopPenalty

/-- True iff heuristic inlining of `callee` at `site` has non-negative net benefit under
`profile`. -/
def InlineTargetProfile.allowSite (profile : InlineTargetProfile) (totalSites : Nat)
    (site : InlSiteInfo) (callee : FnSiteSummary) : Bool :=
  !callee.isCold &&
  callee.effSize ≤ profile.maxCandEffSize &&
  profile.siteBenefit totalSites site callee ≥ profile.siteCost totalSites site callee

/-- Resolved per-call-site action after applying the 3-level hybrid precedence lattice:
call-site `InlineHint` > callee `FnInlineAttr` > `InlineTargetProfile` heuristic. -/
inductive SiteInlineAction where
  | skip
  | forceAlways
  | inlineWithinCap (priorityScore : Nat)
  deriving DecidableEq, Repr

/-- Extract all callee symbols explicitly marked `FnInlineAttr.cold` in `fnAttrs`. -/
def coldSymsOfAttrs (fnAttrs : FnInlineAttrs) : List Sym :=
  fnAttrs.filterMap fun (nm, attr) => if attr == .cold then some nm else none

/-- Resolve the 3-level precedence lattice (`site.hint` > `FnInlineAttr` > `profile.allowSite`)
for an available acyclic internal `callee` at call site `site`:
1. Call-site `.noinline` -> `.skip` (overrides callee `.inline` / `.alwaysInline`).
2. Call-site `.alwaysInline` -> `.forceAlways` (overrides callee `.noinline` / `.cold`,
   `keepOutOfLine`, and caller/candidate size caps).
3. Call-site `.inline` -> `.inlineWithinCap` with highest priority (overrides callee
   `.noinline` / `.cold`, `keepOutOfLine`, `maxCandEffSize`, and `allowSite` cost check, while
   respecting `profile.maxCallerEffSize`).
4. Call-site `.auto` -> defers to `lookupFnInlineAttr fnAttrs callee.name` (and `keepOutOfLine`):
   - `keepOutOfLine` or `.noinline` or `.cold` -> `.skip`
   - `.alwaysInline` -> `.forceAlways`
   - `.inline` -> `.inlineWithinCap` on non-cold paths within `maxCandEffSize`
   - `.auto` -> `profile.allowSite` heuristic when `!coldCallees.contains callee.name`. -/
def resolveSiteAction (profile : InlineTargetProfile) (totalSites : Nat)
    (fnAttrs : FnInlineAttrs) (keepOutOfLine coldCallees : List Sym)
    (site : InlSiteInfo) (callee : FnSiteSummary) : SiteInlineAction :=
  let ben := profile.siteBenefit totalSites site callee
  match site.hint with
  | .noinline => .skip
  | .alwaysInline => .forceAlways
  | .inline => .inlineWithinCap (1000000 + ben)
  | .auto =>
      if keepOutOfLine.contains callee.name then .skip
      else
        match lookupFnInlineAttr fnAttrs callee.name with
        | .noinline | .cold => .skip
        | .alwaysInline => .forceAlways
        | .inline =>
            if !site.inColdBranch && !callee.isCold && !coldCallees.contains callee.name &&
                callee.effSize ≤ profile.maxCandEffSize then
              .inlineWithinCap (500000 + ben)
            else .skip
        | .auto =>
            if !coldCallees.contains callee.name &&
                profile.allowSite totalSites site callee then
              .inlineWithinCap (ben - profile.siteCost totalSites site callee)
            else .skip

/-- Candidate site entry ranked by `(netScore DESC, calleeEffSize ASC, siteIdx ASC)`. -/
structure RankedSite where
  idx : Nat
  callee : Sym
  effSize : Nat
  netScore : Nat
  deriving DecidableEq, Repr

/-- Insert a `RankedSite` in descending `(netScore, -effSize, -idx)` priority order. -/
def insertRankedSite (p : RankedSite) : List RankedSite → List RankedSite
  | [] => [p]
  | q :: qs =>
      let better :=
        p.netScore > q.netScore ||
        (p.netScore == q.netScore &&
          (p.effSize < q.effSize || (p.effSize == q.effSize && p.idx ≤ q.idx)))
      if better then p :: q :: qs else q :: insertRankedSite p qs

/-- Sort candidate sites by descending priority so higher-precedence and hotter sites claim caller
budget first. -/
def sortRankedSites : List RankedSite → List RankedSite
  | [] => []
  | p :: ps => insertRankedSite p (sortRankedSites ps)

/-- Pair each `InlSiteInfo` with its `0`-based DFS-preorder index. -/
def enumSitesAux (idx : Nat) : List InlSiteInfo → List (Nat × InlSiteInfo)
  | [] => []
  | s :: rest => (idx, s) :: enumSitesAux (idx + 1) rest

/-- Select per-site DFS-preorder inline decisions for `caller` under `profile`, honoring
`.forceAlways` unconditionally and prioritizing `.inlineWithinCap` sites within
`profile.maxCallerEffSize`. -/
def selectSitesForCaller (profile : InlineTargetProfile) (siteCounts : List (Sym × Nat))
    (fnAttrs : FnInlineAttrs) (keepOutOfLine coldCallees : List Sym)
    (cands : List (Fn × FnSiteSummary)) (caller : FnSiteSummary) : List (Option Sym) :=
  let indexed := enumSitesAux 0 caller.sites
  let (initSz, forcedIdxs, ranked) := indexed.foldr
    (fun (idx, site) (curSz, fAcc, rAcc) =>
      match cands.find? (fun p => p.1.name == site.callee) with
      | none => (curSz, fAcc, rAcc)
      | some (_, cal) =>
          let totalSites := lookupCallSite siteCounts cal.name
          match resolveSiteAction profile totalSites fnAttrs keepOutOfLine coldCallees
              site cal with
          | .skip => (curSz, fAcc, rAcc)
          | .forceAlways => (curSz + cal.effSize, idx :: fAcc, rAcc)
          | .inlineWithinCap score =>
              (curSz, fAcc, ⟨idx, site.callee, cal.effSize, score⟩ :: rAcc))
    (caller.effSize, [], [])
  let sorted := sortRankedSites ranked
  let (_, accepted) := sorted.foldl (fun (curSz, acc) r =>
    let nextSz := curSz + r.effSize
    if nextSz ≤ profile.maxCallerEffSize then (nextSz, r.idx :: acc)
    else (curSz, acc)
  ) (initSz, forcedIdxs)
  indexed.map fun (idx, site) =>
    if accepted.contains idx then some site.callee else none

/-- Callee-first fold computing a per-call-site `SiteInlPlan` under `profile` and `fnAttrs`,
retaining every processed internal function in `cands` (so call-site `.inline`/`.alwaysInline`
overrides can target any preceding callee) and updating post-inline summaries. -/
def siteInlPlanForAux (profile : InlineTargetProfile) (siteCounts : List (Sym × Nat))
    (fnAttrs : FnInlineAttrs) (keepOutOfLine : List Sym) :
    List Sym → List (Fn × FnSiteSummary) → List Fn → SiteInlPlan
  | _, _, [] => []
  | coldCallees, cands, fn :: rest =>
      let callerSummary := fn.siteSummary coldCallees
      let ds :=
        selectSitesForCaller profile siteCounts fnAttrs keepOutOfLine coldCallees
          cands callerSummary
      let hasAny := ds.any Option.isSome
      let fn' :=
        if hasAny then
          let candsFns :=
            (siteDecisionTargets ds).filterMap (lookupFnByName (cands.map Prod.fst))
          (fn.inlineSite candsFns ds).renorm
        else fn
      let postSummary := if hasAny then fn'.siteSummary coldCallees else callerSummary
      let attrIsCold := lookupFnInlineAttr fnAttrs fn'.name == .cold
      let coldCallees' :=
        if (postSummary.isCold || attrIsCold) && !coldCallees.contains fn'.name then
          fn'.name :: coldCallees
        else coldCallees
      let cands' := (fn', postSummary) :: cands
      let restPlan :=
        siteInlPlanForAux profile siteCounts fnAttrs keepOutOfLine coldCallees' cands' rest
      if hasAny then (fn.name, ds) :: restPlan else restPlan

/-- Compute a target-aware per-call-site `SiteInlPlan` for module `M` under `profile`
(`.x64`, `.arm64`, or `.fastinterp`), resolving call-site `InlineHint` > callee `FnInlineAttr` >
target heuristic, with optional `keepOutOfLine` and `coldCallees` tables. -/
def siteInlPlanFor (profile : InlineTargetProfile) (M : Module)
    (fnAttrs : FnInlineAttrs := []) (keepOutOfLine : List Sym := [])
    (coldCallees : List Sym := []) : SiteInlPlan :=
  let siteCounts := fnsCallSites M.fns
  let initCold :=
    (coldSymsOfAttrs fnAttrs).foldr
      (fun nm acc => if acc.contains nm then acc else nm :: acc) coldCallees
  siteInlPlanForAux profile siteCounts fnAttrs keepOutOfLine initCold [] M.fns

/-- Run verified target-aware hybrid per-call-site inlining + renormalization on `M`. -/
def Module.optInlineSiteFor (M : Module) (profile : InlineTargetProfile)
    (fnAttrs : FnInlineAttrs := []) (keepOutOfLine : List Sym := [])
    (coldCallees : List Sym := []) : Module :=
  M.inlineSitePlan (siteInlPlanFor profile M fnAttrs keepOutOfLine coldCallees)

end LeanQbe.T
