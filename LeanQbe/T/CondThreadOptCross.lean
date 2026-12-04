module

public import LeanQbe.T.CondThreadOptBase

/-!
# Cross-Block Dominating-Guard CSE & Guard-Head Threading (`LeanQbe.T.CondThreadOptCross`)
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T

attribute [local instance] Val.inhabited

/-! ## Part 1b: Cross-Block Dominating-Guard CSE & Guard-Head Threading (`Func.pathCondOpt`) -/

namespace CondThreadOpt

open OptFlatPlanKit

/-- Check whether `TFlat` contains any `.group` node. -/
def tflatHasGroup {rs : List Ty} : TFlat rs → Bool
  | .let_ _ k | .load _ _ k | .store _ _ k | .call _ _ _ k => tflatHasGroup k
  | .jnz _ t e => tflatHasGroup t || tflatHasGroup e
  | .group _ _ => true
  | _ => false

/-- Kernel-reducible syntactic equality on `BoolFact`. -/
def boolFactEq : BoolFact → BoolFact → Bool
  | .varEq i1 b1, .varEq i2 b2 => i1 == i2 && b1 == b2
  | .cmpBits o1 w1 l1 r1, .cmpBits o2 w2 l2 r2 =>
    if h : w1 = w2 then o1 == o2 && symBitsBeq (h ▸ l1) l2 && symBitsBeq (h ▸ r1) r2
    else false
  | .cmpBool o1 l1 r1, .cmpBool o2 l2 r2 =>
    o1 == o2 && fKeyBeq l1 l2 && fKeyBeq r1 r2
  | _, _ => false

/-- True iff symbolic `FKey` only references lexical variables `< bound`. -/
def fKeyScoped (bound : Nat) : {t : Ty} → FKey t → Bool
  | _, .imm _ => true
  | _, .var i => i < bound

/-- True iff `SymBits` only references lexical variables `< bound`. -/
def symBitsScoped (bound : Nat) : {w : Nat} → SymBits w → Bool
  | _, .fkey k => fKeyScoped bound k
  | _, .ext _ _ _ _ src => fKeyScoped bound src

/-- True iff `BoolFact` only references lexical variables `< bound`. -/
def boolFactScoped (bound : Nat) : BoolFact → Bool
  | .varEq i _ => i < bound
  | .cmpBits _ _ l r => symBitsScoped bound l && symBitsScoped bound r
  | .cmpBool _ l r => fKeyScoped bound l && fKeyScoped bound r

/-- Intersection of two `BoolFact` lists via `boolFactEq`. -/
def intersectFacts (a b : List BoolFact) : List BoolFact :=
  a.filter fun f => b.any (boolFactEq f)

/-- True iff every fact in `sub` appears in `sup` (by `boolFactEq`). -/
def factsSubset (sub sup : List BoolFact) : Bool :=
  sub.all fun f => sup.any (boolFactEq f)

/-- Unwrap an `Op (CTOptV V) ts` into `Op V ts` when all arguments are real. -/
def toRealOp? {V : Ty → Type} {ts : List Ty} (op : Op (CTOptV V) ts) : Option (Op V ts) :=
  (toRealArgs? op.args).map fun rargs => ⟨op.code, rargs⟩

/-- Lift real values `Tup V ts` to `Tup (CTOptV V) ts`. -/
def toOptTup {V : Ty → Type} : {ts : List Ty} → Tup V ts → Tup (CTOptV V) ts
  | [], () => ()
  | _ :: _, (x, xs) => (some x, toOptTup xs)

/-- Build unknown `none` placeholders of type `Tup (CTOptV V) ts`. -/
def noneOptTup {V : Ty → Type} : (ts : List Ty) → Tup (CTOptV V) ts
  | [] => ()
  | _ :: ts => (none, noneOptTup ts)

/-- Convert `Arg (PVal V)` tuple to `PVal V` tuple via `toPVal`. -/
def toPVals {V : Ty → Type} : {ts : List Ty} → Tup (Arg (PVal V)) ts → Tup (PVal V) ts
  | [], () => ()
  | _ :: _, (a, as) => (toPVal a, toPVals as)

/-- Fresh `PVal (CTOptV V)` wrapper for bound variables `xs : Tup V ts`. -/
def freshOptPVals {V : Ty → Type} (ts : List Ty) (xs : Tup V ts) (next : Nat) :
    Tup (PVal (CTOptV V)) ts :=
  freshPVals ts (toOptTup xs) next

/-- Unwrap output `Arg (CTOptV V)` tuple via `pOut` into `Tup (Arg V) ts`. -/
def tupPOutReal? {V : Ty → Type} :
    {ts : List Ty} → Tup (Arg (PVal (CTOptV V))) ts → Option (Tup (Arg V) ts)
  | [], () => some ()
  | _ :: _, (a, as) => do
    let ra ← toRealArg? (pOut a)
    let ras ← tupPOutReal? as
    pure (ra, ras)

/-! ### Oracle heuristics and `CrossPlan` construction (`TFlat`) -/

/-- Set entry `i` in `List (Option α)` without `Array` overhead. -/
def listSetOpt {α : Type} : Nat → Option α → List (Option α) → List (Option α)
  | _, _, [] => []
  | 0, v, _ :: xs => v :: xs
  | i + 1, v, x :: xs => x :: listSetOpt i v xs

/-- Read entry `i` from a list with default `d`. -/
def listGetD {α : Type} (d : α) : Nat → List α → α
  | _, [] => d
  | 0, x :: _ => x
  | i + 1, _ :: xs => listGetD d i xs

/-- Elementwise intersection of per-block optional path-fact lists. -/
def mergeFactLists : List (Option (List BoolFact)) → List (Option (List BoolFact)) →
    List (Option (List BoolFact))
  | [], [] => []
  | a :: as, b :: bs =>
    let m := match a, b with
      | none, y => y
      | some x, none => some x
      | some x, some y => some (intersectFacts x y)
    m :: mergeFactLists as bs
  | as, [] => as
  | [], bs => bs

/-- Count AST nodes if `tf` is a pure `.let_*` chain ending in `.jump` or `.ret`. -/
def pureArmCost? {rs : List Ty} (budget : Nat) : TFlat rs → Option Nat
  | .let_ _ k =>
    match budget with
    | 0 => none
    | b + 1 => (pureArmCost? b k).map (· + 1)
  | .jump _ _ | .ret _ => if budget > 0 then some 1 else none
  | _ => none

/-- Check whether `bs` consists purely of tiny `≤ 4`-node forwarder blocks. -/
def isTinyForwarderB {rs : List Ty} : {sig : List (List Ty)} → TBlocks rs sig → Option Nat
  | _, .nil => some 0
  | _, .cons b bs => do
    let c1 ← pureArmCost? 4 b
    let c2 ← isTinyForwarderB bs
    pure (c1 + c2)

/-- Heuristic check: block head has `≤ budget` `.let_`/tiny `.group` nodes before `.jnz` with
at least one pure `≤ 2`-node arm. -/
def checkThreadableHead {rs : List Ty} (facts : List BoolFact) (inD : Nat)
    (inE : Trie ((t : Ty) × PVal K t)) (outD : Nat) (budget : Nat) : TFlat rs → Bool
  | .let_ (ts := ts) op k =>
    match budget with
    | 0 => false
    | b + 1 =>
      let opW : Op (PVal K) ts := ⟨op.code, resolveEnvArgs inD inE op.args (fun _ => .imm default)⟩
      match pcStep opW facts outD with
      | .elim res =>
        checkThreadableHead facts (inD + ts.length) (insertTupEnv inD inE res) outD b k
      | .emit _ wrap =>
        checkThreadableHead facts (inD + ts.length)
          (insertTupEnv inD inE (wrap (Tup.levels ts outD))) (outD + ts.length) b k
  | .group bs k =>
    match isTinyForwarderB bs with
    | some gc => gc ≤ 4 && budget > gc && checkThreadableHead facts inD inE outD (budget - gc) k
    | none => false
  | .jnz _ t e => (pureArmCost? 2 t).isSome || (pureArmCost? 2 e).isSome
  | _ => false

/-- Oracle check: does jump-site `facts` resolve target block head `.jnz` to a `≤ 2`-node arm? -/
def checkOracleInlineArm {rs : List Ty} (facts : List BoolFact)
    (inD : Nat) (inE : Trie ((t : Ty) × PVal K t)) (outD : Nat) (fuel : Nat) :
    TFlat rs → Bool
  | .let_ (ts := ts) op k =>
    match fuel with
    | 0 => false
    | f + 1 =>
      let opW : Op (PVal K) ts := ⟨op.code, resolveEnvArgs inD inE op.args (fun _ => .imm default)⟩
      match pcStep opW facts outD with
      | .elim res =>
        checkOracleInlineArm facts (inD + ts.length) (insertTupEnv inD inE res) outD f k
      | .emit _ wrap =>
        checkOracleInlineArm facts (inD + ts.length)
          (insertTupEnv inD inE (wrap (Tup.levels ts outD))) (outD + ts.length) f k
  | .group _ k =>
    match fuel with | 0 => false | f + 1 => checkOracleInlineArm facts inD inE outD f k
  | .jnz c t e =>
    let cw := resolveEnvArg inD inE c (fun _ => .imm default)
    match resolveBool? facts cw with
    | some true => (pureArmCost? 2 t).isSome
    | some false => (pureArmCost? 2 e).isSome
    | none => false
  | _ => false

mutual
/-- Collect incoming path facts at all reachable `.jump` sites targeting blocks
`[baseLvl, baseLvl + nBlks)`. -/
def collectGroupJumps {rs : List Ty} (baseLvl nBlks nl : Nat) (facts : List BoolFact)
    (tf : TFlat rs) (inD : Nat) (inE : Trie ((t : Ty) × PVal K t)) (outD : Nat)
    (acc : List (Option (List BoolFact))) : List (Option (List BoolFact)) :=
  match tf with
  | .let_ (ts := ts) op k =>
    let opW : Op (PVal K) ts := ⟨op.code, resolveEnvArgs inD inE op.args (fun _ => .imm default)⟩
    match pcStep opW facts outD with
    | .elim res =>
      collectGroupJumps baseLvl nBlks nl facts k (inD + ts.length)
        (insertTupEnv inD inE res) outD acc
    | .emit _ wrap =>
      collectGroupJumps baseLvl nBlks nl facts k (inD + ts.length)
        (insertTupEnv inD inE (wrap (Tup.levels ts outD))) (outD + ts.length) acc
  | .load t _ k =>
    collectGroupJumps baseLvl nBlks nl facts k (inD + 1)
      (inE.insert inD ⟨t, PVal.fresh t outD outD⟩) (outD + 1) acc
  | .store _ _ k => collectGroupJumps baseLvl nBlks nl facts k inD inE outD acc
  | .call _ bs _ k =>
    collectGroupJumps baseLvl nBlks nl facts k (inD + bs.length)
      (insertTupEnv inD inE (freshPVals bs (Tup.levels bs outD) outD)) (outD + bs.length) acc
  | .jnz c t e =>
    let cw := resolveEnvArg inD inE c (fun _ => .imm default)
    match resolveBool? facts cw with
    | some true => collectGroupJumps baseLvl nBlks nl facts t inD inE outD acc
    | some false => collectGroupJumps baseLvl nBlks nl facts e inD inE outD acc
    | none =>
      let info := pInfo cw
      let acc1 := collectGroupJumps baseLvl nBlks nl (pushFacts info.tf facts) t inD inE outD acc
      collectGroupJumps baseLvl nBlks nl (pushFacts info.ff facts) e inD inE outD acc1
  | .jump j _ =>
    if j < nl then
      let lvl := nl - 1 - j
      if lvl ≥ baseLvl && lvl < baseLvl + nBlks then
        let idx := lvl - baseLvl
        let scopedFs := facts.filter (boolFactScoped outD)
        let prev := listGetD none idx acc
        let next := match prev with
          | none => some scopedFs
          | some pf => some (intersectFacts pf scopedFs)
        listSetOpt idx next acc
      else acc
    else acc
  | .ret _ | .exit _ _ | .hlt => acc
  | .group (sig := sig) bs k =>
    let nl' := nl + sig.length
    let acc1 := collectGroupJumpsB baseLvl nBlks nl' facts bs inD inE outD acc
    collectGroupJumps baseLvl nBlks nl' facts k inD inE outD acc1

/-- Block-list companion of `collectGroupJumps`. -/
def collectGroupJumpsB {rs : List Ty} (baseLvl nBlks nl : Nat) (facts : List BoolFact) :
    {sig : List (List Ty)} → TBlocks rs sig → Nat → Trie ((t : Ty) × PVal K t) → Nat →
    List (Option (List BoolFact)) → List (Option (List BoolFact))
  | _, .nil, _, _, _, acc => acc
  | _, .cons (ts := ts) b bs, inD, inE, outD, acc =>
    let acc1 := collectGroupJumps baseLvl nBlks nl facts b (inD + ts.length)
      (insertTupEnv inD inE (freshPVals ts (Tup.levels ts outD) outD)) (outD + ts.length) acc
    collectGroupJumpsB baseLvl nBlks nl facts bs inD inE outD acc1
end

mutual
/-- Structural plan guiding cross-block dominating path facts and guard-head jump threading. -/
inductive CrossPlan : Type
  | leaf
  | node1 (k : CrossPlan)
  | node2 (t e : CrossPlan)
  | jump (tryInl : Bool)
  | group (blkFacts : List (List BoolFact)) (blkInl : List Bool)
      (bs : CrossPlanB) (k : CrossPlan)
  deriving Inhabited

/-- Block-list companion of `CrossPlan`. -/
inductive CrossPlanB : Type
  | nil
  | cons (b : CrossPlan) (bs : CrossPlanB)
  deriving Inhabited
end

/-- Oracle block context recorded during `buildCrossPlan`. -/
structure OracleBlk (rs : List Ty) where
  ts : List Ty
  body : TFlat rs
  inD : Nat
  inE : Trie ((t : Ty) × PVal K t)
  canInl : Bool

mutual
/-- Build initial `CrossPlan` on `TFlat rs` via bounded all-pred fact fixpoint & head checks. -/
def buildCrossPlan {rs : List Ty} (nl : Nat) (facts : List BoolFact)
    (tf : TFlat rs) (inD : Nat) (inE : Trie ((t : Ty) × PVal K t)) (outD : Nat)
    (env : List (Option (OracleBlk rs))) : CrossPlan :=
  match tf with
  | .let_ (ts := ts) op k =>
    let opW : Op (PVal K) ts := ⟨op.code, resolveEnvArgs inD inE op.args (fun _ => .imm default)⟩
    match pcStep opW facts outD with
    | .elim res =>
      .node1 (buildCrossPlan nl facts k (inD + ts.length) (insertTupEnv inD inE res) outD env)
    | .emit _ wrap =>
      .node1 (buildCrossPlan nl facts k (inD + ts.length)
        (insertTupEnv inD inE (wrap (Tup.levels ts outD))) (outD + ts.length) env)
  | .load t _ k =>
    .node1 (buildCrossPlan nl facts k (inD + 1)
      (inE.insert inD ⟨t, PVal.fresh t outD outD⟩) (outD + 1) env)
  | .store _ _ k => .node1 (buildCrossPlan nl facts k inD inE outD env)
  | .call _ bs _ k =>
    .node1 (buildCrossPlan nl facts k (inD + bs.length)
      (insertTupEnv inD inE (freshPVals bs (Tup.levels bs outD) outD)) (outD + bs.length) env)
  | .jnz c t e =>
    let cw := resolveEnvArg inD inE c (fun _ => .imm default)
    let info := pInfo cw
    let (ft, fe) := match resolveBool? facts cw with
      | some true | some false => (facts, facts)
      | none => (pushFacts info.tf facts, pushFacts info.ff facts)
    .node2 (buildCrossPlan nl ft t inD inE outD env) (buildCrossPlan nl fe e inD inE outD env)
  | .jump (ts := ts) j args =>
    let rargs := resolveBoolArgs facts (resolveEnvArgs inD inE args (fun _ => .imm default))
    let tryInl :=
      if j < nl then
        match listGetD none j env with
        | some ctx =>
          if h : ctx.ts = ts then
            if ctx.canInl then
              let pvs : Tup (PVal K) ctx.ts := toPVals (h ▸ rargs)
              let inE_blk := insertTupEnv ctx.inD ctx.inE pvs
              let blkFacts := facts.filter (boolFactScoped outD)
              checkOracleInlineArm blkFacts (ctx.inD + ctx.ts.length) inE_blk outD 15 ctx.body
            else false
          else false
        | none => false
      else false
    .jump tryInl
  | .ret _ | .exit _ _ | .hlt => .leaf
  | .group (sig := sig) bs k =>
    let n := sig.length
    let nl' := nl + n
    let outerScoped := facts.filter (boolFactScoped outD)
    let rec fixBlkFacts (round : Nat) (cur : List (Option (List BoolFact))) :
        List (Option (List BoolFact)) :=
      match round with
      | 0 => cur
      | r + 1 =>
        let accK := collectGroupJumps nl n nl' outerScoped k inD inE outD (List.replicate n none)
        let rec scanBs (rem : List (Option (List BoolFact))) :
            {s : List (List Ty)} → TBlocks rs s →
            List (Option (List BoolFact)) → List (Option (List BoolFact))
          | _, .nil, a => a
          | ts :: _, .cons b bs', a =>
            match rem with
            | [] => a
            | none :: rem' => scanBs rem' bs' a
            | some fs :: rem' =>
              let inD' := inD + ts.length
              let inE' := insertTupEnv inD inE (freshPVals ts (Tup.levels ts outD) outD)
              let a' := collectGroupJumps nl n nl' fs b inD' inE' (outD + ts.length) a
              scanBs rem' bs' a'
        fixBlkFacts r (mergeFactLists cur (scanBs cur bs accK))
    let blkFactsArr := fixBlkFacts (min (n + 2) 8) (List.replicate n none)
    let blkFacts : List (List BoolFact) :=
      blkFactsArr.map fun o => ((o.getD outerScoped).filter (boolFactScoped outD)).take 24
    let rec mkCtxs (bfs : List (List BoolFact)) : {s : List (List Ty)} → TBlocks rs s →
        List (Option (OracleBlk rs)) × List Bool
      | _, .nil => ([], [])
      | ts :: _, .cons b bs' =>
        let fs := bfs.headD []
        let inD' := inD + ts.length
        let inE' := insertTupEnv inD inE (freshPVals ts (Tup.levels ts outD) outD)
        let canInl := checkThreadableHead fs inD' inE' (outD + ts.length) 6 b
        let (ctxs, inls) := mkCtxs bfs.tail bs'
        (some ⟨ts, b, inD, inE, canInl⟩ :: ctxs, canInl :: inls)
    let (newCtxs, blkInl) := mkCtxs blkFacts bs
    let env' := newCtxs.reverse ++ env
    .group blkFacts blkInl (buildCrossPlanB nl' blkFacts bs inD inE outD env')
      (buildCrossPlan nl' facts k inD inE outD env')

/-- Block-list companion of `buildCrossPlan`. -/
def buildCrossPlanB {rs : List Ty} (nl : Nat) (bfs : List (List BoolFact)) :
    {sig : List (List Ty)} → TBlocks rs sig → Nat → Trie ((t : Ty) × PVal K t) → Nat →
    List (Option (OracleBlk rs)) → CrossPlanB
  | _, .nil, _, _, _, _ => .nil
  | ts :: _, .cons b bs, inD, inE, outD, env =>
    let fs := bfs.headD []
    let inD' := inD + ts.length
    let inE' := insertTupEnv inD inE (freshPVals ts (Tup.levels ts outD) outD)
    .cons (buildCrossPlan nl fs b inD' inE' (outD + ts.length) env)
      (buildCrossPlanB nl bfs.tail bs inD inE outD env)
end

/-! ### Verified PHOAS validator & rewriter (`validateCrossPlan`, `rewriteCrossPlan`) -/

/-- Validated jump target carrying its optional output label, lexical depth bound, and entry
dominating path facts. -/
structure CrossTarget (L : List Ty → Type) (ts : List Ty) where
  out : Option (L ts)
  baseD : Nat
  reqFacts : List BoolFact

/-- Full label representation for `rewriteCrossPlan`: jump target + optional guard-head inliner. -/
structure CrossLabel (V : Ty → Type) (L : List Ty → Type) (rs : List Ty) (ts : List Ty) where
  target : CrossTarget L ts
  inline? : List BoolFact → Nat → Tup (PVal (CTOptV V)) ts → Option (Expr V L rs)

/-- Build dummy `none` labels for inner `.group` validation inside `validateCrossInlineHead`. -/
def plainCrossLabelsNone {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} (next : Nat) :
    (sig : List (List Ty)) → Tup (CrossLabel V L rs) sig
  | [] => ()
  | _ :: sig => (⟨⟨none, next, []⟩, fun _ _ _ => none⟩, plainCrossLabelsNone next sig)

/-- Wrap inner `.group` labels `Js : Tup L sig` with empty `reqFacts` for
`rewriteCrossInlineHead`. -/
def plainCrossLabelsSome {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} (next : Nat) :
    {sig : List (List Ty)} → Tup L sig → Tup (CrossLabel V L rs) sig
  | [], () => ()
  | _ :: _, (l, ls) => (⟨⟨some l, next, []⟩, fun _ _ _ => none⟩, plainCrossLabelsSome next ls)

/-- Validate a `.group`-free inlined arm / tiny forwarder body, verifying every jump satisfies
`baseD ≤ next` and `factsSubset reqFacts facts`. -/
def validateCrossTail {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} :
    Nat → List BoolFact → Expr (PVal (CTOptV V)) (CrossLabel V L rs) rs → Bool
  | next, facts, .let_ (ts := ts) op k =>
    match pcStep op facts next with
    | .elim res => validateCrossTail next facts (k res)
    | .emit _ wrap => validateCrossTail (next + ts.length) facts (k (wrap (noneOptTup ts)))
  | next, facts, .load t _ k => validateCrossTail (next + 1) facts (k (PVal.fresh t none next))
  | next, facts, .store _ _ k => validateCrossTail next facts k
  | next, facts, .call _ (bs := bs) _ k =>
    validateCrossTail (next + bs.length) facts (k (freshPVals bs (noneOptTup bs) next))
  | next, facts, .jnz c t e =>
    match resolveBool? facts c with
    | some true => validateCrossTail next facts t
    | some false => validateCrossTail next facts e
    | none =>
      let info := pInfo c
      validateCrossTail next (pushFacts info.tf facts) t &&
      validateCrossTail next (pushFacts info.ff facts) e
  | next, facts, .jump j _ => j.target.baseD ≤ next && factsSubset j.target.reqFacts facts
  | _, _, .ret _ | _, _, .exit _ _ | _, _, .hlt => true
  | _, _, .group _ _ => false

/-- Emit a validated `.group`-free inlined arm / tiny forwarder body. -/
def rewriteCrossTail {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} :
    Nat → List BoolFact → Expr (PVal (CTOptV V)) (CrossLabel V L rs) rs → Expr V L rs
  | next, facts, .let_ (ts := ts) op k =>
    match pcStep op facts next with
    | .elim res => rewriteCrossTail next facts (k res)
    | .emit op' wrap =>
      match toRealOp? op' with
      | some rop' =>
        .let_ rop' fun xs => rewriteCrossTail (next + ts.length) facts (k (wrap (toOptTup xs)))
      | none => .hlt
  | next, facts, .load t a k =>
    match toRealArg? (pOut a) with
    | some ra =>
      .load t ra fun v => rewriteCrossTail (next + 1) facts (k (PVal.fresh t (some v) next))
    | none => .hlt
  | next, facts, .store v a k =>
    match toRealArg? (pOut v), toRealArg? (pOut a) with
    | some rv, some ra => .store rv ra (rewriteCrossTail next facts k)
    | _, _ => .hlt
  | next, facts, .call f (bs := bs) args k =>
    match toRealArgs? (tupPOut args) with
    | some rargs =>
      .call f rargs fun xs =>
        rewriteCrossTail (next + bs.length) facts (k (freshOptPVals bs xs next))
    | none => .hlt
  | next, facts, .jnz c t e =>
    match resolveBool? facts c with
    | some true => rewriteCrossTail next facts t
    | some false => rewriteCrossTail next facts e
    | none =>
      match toRealArg? (pOut c) with
      | some rc =>
        let info := pInfo c
        .jnz rc (rewriteCrossTail next (pushFacts info.tf facts) t)
          (rewriteCrossTail next (pushFacts info.ff facts) e)
      | none => .hlt
  | _, facts, .jump j args =>
    match j.target.out, tupPOutReal? (resolveBoolArgs facts args) with
    | some jl, some rargs => .jump jl rargs
    | _, _ => .hlt
  | _, facts, .ret vs =>
    match tupPOutReal? (resolveBoolArgs facts vs) with
    | some rvs => .ret rvs
    | none => .hlt
  | _, facts, .exit f args =>
    match tupPOutReal? (resolveBoolArgs facts args) with
    | some rargs => .exit f rargs
    | none => .hlt
  | _, _, .hlt => .hlt
  | _, _, .group _ _ => .hlt

/-- Block-list companion of `validateCrossTail`. -/
def validateCrossTailB {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (next : Nat) (facts : List BoolFact) :
    {sig : List (List Ty)} → Blocks (PVal (CTOptV V)) (CrossLabel V L rs) rs sig → Bool
  | _, .nil => true
  | _, .cons (ts := ts) b bs =>
    validateCrossTail (next + ts.length) facts (b (freshPVals ts (noneOptTup ts) next)) &&
    validateCrossTailB next facts bs

/-- Block-list companion of `rewriteCrossTail`. -/
def rewriteCrossTailB {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (next : Nat) (facts : List BoolFact) :
    {sig : List (List Ty)} → Blocks (PVal (CTOptV V)) (CrossLabel V L rs) rs sig → Blocks V L rs sig
  | _, .nil => .nil
  | _, .cons (ts := ts) b bs =>
    .cons (fun xs => rewriteCrossTail (next + ts.length) facts (b (freshOptPVals ts xs next)))
      (rewriteCrossTailB next facts bs)

/-- Validate a bounded guard-head inline snippet ending at a resolved `.jnz`. -/
def validateCrossInlineHead {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} :
    Nat → Nat → List BoolFact → Expr (PVal (CTOptV V)) (CrossLabel V L rs) rs → Bool
  | 0, _, _, _ => false
  | fuel + 1, next, facts, .let_ (ts := ts) op k =>
    match pcStep op facts next with
    | .elim res => validateCrossInlineHead fuel next facts (k res)
    | .emit _ wrap =>
      validateCrossInlineHead fuel (next + ts.length) facts (k (wrap (noneOptTup ts)))
  | fuel + 1, next, facts, .group (sig := innerSig) bs k =>
    let lsIn := plainCrossLabelsNone next innerSig
    validateCrossTailB next facts (bs lsIn) && validateCrossInlineHead fuel next facts (k lsIn)
  | _ + 1, next, facts, .jnz c t e =>
    match resolveBool? facts c with
    | some true => validateCrossTail next facts t
    | some false => validateCrossTail next facts e
    | none => false
  | _, _, _, _ => false

/-- Emit a validated guard-head inline snippet ending at a resolved `.jnz`. -/
def rewriteCrossInlineHead {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} :
    Nat → Nat → List BoolFact → Expr (PVal (CTOptV V)) (CrossLabel V L rs) rs → Expr V L rs
  | 0, _, _, _ => .hlt
  | fuel + 1, next, facts, .let_ (ts := ts) op k =>
    match pcStep op facts next with
    | .elim res => rewriteCrossInlineHead fuel next facts (k res)
    | .emit op' wrap =>
      match toRealOp? op' with
      | some rop' =>
        .let_ rop' fun xs =>
          rewriteCrossInlineHead fuel (next + ts.length) facts (k (wrap (toOptTup xs)))
      | none => .hlt
  | fuel + 1, next, facts, .group bs k =>
    .group
      (fun Js_in => rewriteCrossTailB next facts (bs (plainCrossLabelsSome next Js_in)))
      (fun Js_in => rewriteCrossInlineHead fuel next facts (k (plainCrossLabelsSome next Js_in)))
  | _ + 1, next, facts, .jnz c t e =>
    match resolveBool? facts c with
    | some true => rewriteCrossTail next facts t
    | some false => rewriteCrossTail next facts e
    | none => .hlt
  | _, _, _, _ => .hlt

/-- Attach a validated guard-head inline closure onto label `l` when `inlFlag = true`. -/
def tryMakeCrossInline {V : Ty → Type} {L : List Ty → Type} {rs ts : List Ty}
    (inlFlag : Bool)
    (b : Tup (PVal (CTOptV V)) ts → Expr (PVal (CTOptV V)) (CrossLabel V L rs) rs)
    (l : CrossLabel V L rs ts) : CrossLabel V L rs ts :=
  if !inlFlag then l
  else
    ⟨l.target, fun facts0 next0 args0 =>
      let facts := facts0.filter (boolFactScoped next0)
      if validateCrossInlineHead 16 next0 facts (b args0) then
        some (rewriteCrossInlineHead 16 next0 facts (b args0))
      else none⟩

/-- Build `CrossLabel` tuple with `inline? := none` and per-block `reqFacts` from `bfs`. -/
def buildCrossTargets {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (next : Nat) : (bfs : List (List BoolFact)) → {sig : List (List Ty)} →
    Tup L sig → Tup (CrossLabel V L rs) sig
  | _, [], () => ()
  | bfs, _ :: _, (l, ls) =>
    (⟨⟨some l, next, bfs.headD []⟩, fun _ _ _ => none⟩, buildCrossTargets next bfs.tail ls)

/-- Build dummy `CrossLabel V L rs` targets with `out := none` for `validateCrossPlan`. -/
def buildCrossValidTargets {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} (next : Nat) :
    (bfs : List (List BoolFact)) → (sig : List (List Ty)) → Tup (CrossLabel V L rs) sig
  | _, [] => ()
  | bfs, _ :: sig =>
    (⟨⟨none, next, bfs.headD []⟩, fun _ _ _ => none⟩,
     buildCrossValidTargets next bfs.tail sig)

/-- Attach guard-head inline closures onto `lsNoInl` according to `blkInl`. -/
def attachCrossInlines {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} :
    (blkInl : List Bool) → {sig : List (List Ty)} →
    Blocks (PVal (CTOptV V)) (CrossLabel V L rs) rs sig →
    Tup (CrossLabel V L rs) sig → Tup (CrossLabel V L rs) sig
  | _, [], .nil, () => ()
  | [], _ :: _, .cons _ bs, (l, ls) => (l, attachCrossInlines [] bs ls)
  | inl :: inls, _ :: _, .cons b bs, (l, ls) =>
    (tryMakeCrossInline inl b l, attachCrossInlines inls bs ls)

/-- Fallback `.hlt` blocks for mismatched plan branches rejected by `validateCrossPlan`. -/
def mkCrossHltBlocks {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} :
    (sig : List (List Ty)) → Blocks V L rs sig
  | [] => .nil
  | _ :: sig => .cons (fun _ => .hlt) (mkCrossHltBlocks sig)

mutual
/-- Validate `CrossPlan` linearly against PHOAS `Expr`, checking block fact scoping and every
reachable jump's `baseD ≤ next` and `factsSubset reqFacts facts`. -/
def validateCrossPlan {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (next : Nat) (facts : List BoolFact) :
    CrossPlan → Expr (PVal (CTOptV V)) (CrossLabel V L rs) rs → Bool
  | .node1 pk, .let_ (ts := ts) op k =>
    match pcStep op facts next with
    | .elim res => validateCrossPlan next facts pk (k res)
    | .emit _ wrap => validateCrossPlan (next + ts.length) facts pk (k (wrap (noneOptTup ts)))
  | .node1 pk, .load t _ k => validateCrossPlan (next + 1) facts pk (k (PVal.fresh t none next))
  | .node1 pk, .store _ _ k => validateCrossPlan next facts pk k
  | .node1 pk, .call _ (bs := bs) _ k =>
    validateCrossPlan (next + bs.length) facts pk (k (freshPVals bs (noneOptTup bs) next))
  | .node2 pt pe, .jnz c t e =>
    match resolveBool? facts c with
    | some true => validateCrossPlan next facts pt t
    | some false => validateCrossPlan next facts pe e
    | none =>
      let info := pInfo c
      validateCrossPlan next (pushFacts info.tf facts) pt t &&
      validateCrossPlan next (pushFacts info.ff facts) pe e
  | .jump tryInl, .jump j args =>
    let rargs := resolveBoolArgs facts args
    if tryInl then
      match j.inline? facts next (toPVals rargs) with
      | some _ => true
      | none => j.target.baseD ≤ next && factsSubset j.target.reqFacts facts
    else
      j.target.baseD ≤ next && factsSubset j.target.reqFacts facts
  | .leaf, .ret _ | .leaf, .exit _ _ | .leaf, .hlt => true
  | .group blkFacts blkInl pbs pk, .group (sig := sig) bodies k =>
    (blkFacts.length == sig.length) &&
    (blkInl.length == sig.length) &&
    (blkFacts.all fun fs => fs.all (boolFactScoped next)) &&
    (let lsNoInl := buildCrossValidTargets next blkFacts sig
     let lsBody := attachCrossInlines blkInl (bodies lsNoInl) lsNoInl
     validateCrossPlanB next blkFacts pbs (bodies lsBody) &&
     validateCrossPlan next facts pk (k lsBody))
  | _, _ => false

/-- Block-list companion of `validateCrossPlan`. -/
def validateCrossPlanB {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (next : Nat) (bfs : List (List BoolFact)) :
    CrossPlanB → {sig : List (List Ty)} →
    Blocks (PVal (CTOptV V)) (CrossLabel V L rs) rs sig → Bool
  | .nil, [], .nil => true
  | .cons pb pbs, ts :: _, .cons b bs =>
    let fs := bfs.headD []
    validateCrossPlan (next + ts.length) fs pb (b (freshPVals ts (noneOptTup ts) next)) &&
    validateCrossPlanB next bfs.tail pbs bs
  | _, _, _ => false
end

mutual
/-- Verified single-pass PHOAS rewriter for cross-block facts and guard-head threading. -/
def rewriteCrossPlan {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (next : Nat) (facts : List BoolFact) :
    CrossPlan → Expr (PVal (CTOptV V)) (CrossLabel V L rs) rs → Expr V L rs
  | .node1 pk, .let_ (ts := ts) op k =>
    match pcStep op facts next with
    | .elim res => rewriteCrossPlan next facts pk (k res)
    | .emit op' wrap =>
      match toRealOp? op' with
      | some rop' =>
        .let_ rop' fun xs => rewriteCrossPlan (next + ts.length) facts pk (k (wrap (toOptTup xs)))
      | none => .hlt
  | .node1 pk, .load t a k =>
    match toRealArg? (pOut a) with
    | some ra =>
      .load t ra fun v => rewriteCrossPlan (next + 1) facts pk (k (PVal.fresh t (some v) next))
    | none => .hlt
  | .node1 pk, .store v a k =>
    match toRealArg? (pOut v), toRealArg? (pOut a) with
    | some rv, some ra => .store rv ra (rewriteCrossPlan next facts pk k)
    | _, _ => .hlt
  | .node1 pk, .call f (bs := bs) args k =>
    match toRealArgs? (tupPOut args) with
    | some rargs =>
      .call f rargs fun xs =>
        rewriteCrossPlan (next + bs.length) facts pk (k (freshOptPVals bs xs next))
    | none => .hlt
  | .node2 pt pe, .jnz c t e =>
    match resolveBool? facts c with
    | some true => rewriteCrossPlan next facts pt t
    | some false => rewriteCrossPlan next facts pe e
    | none =>
      match toRealArg? (pOut c) with
      | some rc =>
        let info := pInfo c
        .jnz rc (rewriteCrossPlan next (pushFacts info.tf facts) pt t)
          (rewriteCrossPlan next (pushFacts info.ff facts) pe e)
      | none => .hlt
  | .jump tryInl, .jump j args =>
    let rargs := resolveBoolArgs facts args
    let fallback :=
      match j.target.out, tupPOutReal? rargs with
      | some jl, some ra => .jump jl ra
      | _, _ => .hlt
    if tryInl then
      match j.inline? facts next (toPVals rargs) with
      | some e => e
      | none => fallback
    else fallback
  | .leaf, .ret vs =>
    match tupPOutReal? (resolveBoolArgs facts vs) with | some rvs => .ret rvs | none => .hlt
  | .leaf, .exit f args =>
    match tupPOutReal? (resolveBoolArgs facts args) with
    | some rargs => .exit f rargs
    | none => .hlt
  | .leaf, .hlt => .hlt
  | .group blkFacts blkInl pbs pk, .group (sig := sig) bodies k =>
    .group (sig := sig)
      (fun Js =>
        let lsNoInl := buildCrossTargets next blkFacts Js
        let lsBody := attachCrossInlines blkInl (bodies lsNoInl) lsNoInl
        rewriteCrossPlanB next blkFacts pbs (bodies lsBody))
      (fun Js =>
        let lsNoInl := buildCrossTargets next blkFacts Js
        let lsBody := attachCrossInlines blkInl (bodies lsNoInl) lsNoInl
        rewriteCrossPlan next facts pk (k lsBody))
  | _, _ => .hlt

/-- Block-list companion of `rewriteCrossPlan`. -/
def rewriteCrossPlanB {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (next : Nat) (bfs : List (List BoolFact)) :
    CrossPlanB → {sig : List (List Ty)} →
    Blocks (PVal (CTOptV V)) (CrossLabel V L rs) rs sig → Blocks V L rs sig
  | .nil, [], .nil => .nil
  | .cons pb pbs, ts :: _, .cons b bs =>
    let fs := bfs.headD []
    .cons (fun xs => rewriteCrossPlan (next + ts.length) fs pb (b (freshOptPVals ts xs next)))
      (rewriteCrossPlanB next bfs.tail pbs bs)
  | _, sig, _ => mkCrossHltBlocks sig
end

/-! ### `TFlat` validation & plan refinement shared by `Func.pathCondOpt` and `OptFlatPathCond` -/

/-- `TFlat` jump target metadata mirroring `CrossTarget`. -/
structure CrossTargetFlat (ts : List Ty) where
  outLvl : Nat
  baseD : Nat
  reqFacts : List BoolFact

/-- `TFlat` block-head closure metadata for `CrossLabelFlat`. -/
structure CrossBlkInfoFlat (V : Ty → Type) (rs : List Ty) where
  inD : Nat
  inE : Trie ((t : Ty) × PVal (CTOptV V) t)
  inLD : Nat
  inLE : Trie ((ts : List Ty) × CrossTargetFlat ts)
  body : TFlat rs

/-- `TFlat` label representation mirroring `CrossLabel`. -/
structure CrossLabelFlat (V : Ty → Type) (rs : List Ty) (ts : List Ty) where
  target : CrossTargetFlat ts
  body? : Option (CrossBlkInfoFlat V rs)

/-- Plain inner-`.group` targets for `TFlat` inline validation/rewriting. -/
def plainTargetsFlat (next outLD : Nat) : (sig : List (List Ty)) → Tup CrossTargetFlat sig
  | [] => ()
  | _ :: sig => (⟨outLD, next, []⟩, plainTargetsFlat next (outLD + 1) sig)

/-- Build `CrossLabelFlat` targets matching `buildCrossTargets` / `buildCrossValidTargets`. -/
def buildCrossTargetsFlat {V : Ty → Type} {rs : List Ty} (next : Nat) :
    (bfs : List (List BoolFact)) → (sig : List (List Ty)) → (outLD : Nat) →
    Tup (CrossLabelFlat V rs) sig
  | _, [], _ => ()
  | bfs, _ :: sig, outLD =>
    (⟨⟨outLD, next, bfs.headD []⟩, none⟩,
     buildCrossTargetsFlat next bfs.tail sig (outLD + 1))

/-- Project `CrossLabelFlat` tuple to `CrossTargetFlat` tuple. -/
def stripCrossTargets {V : Ty → Type} {rs : List Ty} :
    {sig : List (List Ty)} → Tup (CrossLabelFlat V rs) sig → Tup CrossTargetFlat sig
  | [], () => ()
  | _ :: _, (l, ls) => (l.target, stripCrossTargets ls)

/-- Attach `TFlat` inline block closures matching `attachCrossInlines`. -/
def attachCrossInlinesFlat {V : Ty → Type} {rs : List Ty}
    (inD : Nat) (inE : Trie ((t : Ty) × PVal (CTOptV V) t))
    (inLD : Nat) (inLE : Trie ((ts : List Ty) × CrossTargetFlat ts)) :
    (blkInl : List Bool) → {sig : List (List Ty)} → TBlocks rs sig →
    Tup (CrossLabelFlat V rs) sig → Tup (CrossLabelFlat V rs) sig
  | _, [], .nil, () => ()
  | [], _ :: _, .cons _ bs, (l, ls) => (l, attachCrossInlinesFlat inD inE inLD inLE [] bs ls)
  | inl :: inls, _ :: _, .cons b bs, (l, ls) =>
    let l' := if inl then { l with body? := some ⟨inD, inE, inLD, inLE, b⟩ } else l
    (l', attachCrossInlinesFlat inD inE inLD inLE inls bs ls)

/-- `TFlat` counterpart of `validateCrossTail`. -/
def validateCrossTailFlat {V : Ty → Type} {rs : List Ty}
    (inD : Nat) (inE : Trie ((t : Ty) × PVal (CTOptV V) t))
    (inLD : Nat) (inLE : Trie ((ts : List Ty) × CrossTargetFlat ts))
    (outD : Nat) (facts : List BoolFact) : TFlat rs → Bool
  | .let_ (ts := ts) op k =>
    let opW : Op (PVal (CTOptV V)) ts :=
      ⟨op.code, resolveEnvArgs inD inE op.args (fun _ => .imm default)⟩
    match pcStep opW facts outD with
    | .elim res =>
      validateCrossTailFlat (inD + ts.length) (insertTupEnv inD inE res) inLD inLE outD facts k
    | .emit _ wrap =>
      validateCrossTailFlat (inD + ts.length) (insertTupEnv inD inE (wrap (noneOptTup ts)))
        inLD inLE (outD + ts.length) facts k
  | .load t _ k =>
    validateCrossTailFlat (inD + 1) (inE.insert inD ⟨t, PVal.fresh t none outD⟩)
      inLD inLE (outD + 1) facts k
  | .store _ _ k => validateCrossTailFlat inD inE inLD inLE outD facts k
  | .call _ bs _ k =>
    validateCrossTailFlat (inD + bs.length)
      (insertTupEnv inD inE (freshPVals bs (noneOptTup bs) outD))
      inLD inLE (outD + bs.length) facts k
  | .jnz c t e =>
    let cw := resolveEnvArg inD inE c (fun _ => .imm default)
    match resolveBool? facts cw with
    | some true => validateCrossTailFlat inD inE inLD inLE outD facts t
    | some false => validateCrossTailFlat inD inE inLD inLE outD facts e
    | none =>
      let info := pInfo cw
      validateCrossTailFlat inD inE inLD inLE outD (pushFacts info.tf facts) t &&
      validateCrossTailFlat inD inE inLD inLE outD (pushFacts info.ff facts) e
  | .jump (ts := ts) j _ =>
    match resolveLabel inLD inLE ts j with
    | some tgt => tgt.baseD ≤ outD && factsSubset tgt.reqFacts facts
    | none => false
  | .ret _ | .exit _ _ | .hlt => true
  | .group _ _ => false

/-- Block-list companion of `validateCrossTailFlat`. -/
def validateCrossTailFlatB {V : Ty → Type} {rs : List Ty}
    (inD : Nat) (inE : Trie ((t : Ty) × PVal (CTOptV V) t))
    (inLD : Nat) (inLE : Trie ((ts : List Ty) × CrossTargetFlat ts))
    (outD : Nat) (facts : List BoolFact) : {sig : List (List Ty)} → TBlocks rs sig → Bool
  | _, .nil => true
  | ts :: _, .cons b bs =>
    validateCrossTailFlat (inD + ts.length)
      (insertTupEnv inD inE (freshPVals ts (noneOptTup ts) outD))
      inLD inLE (outD + ts.length) facts b &&
    validateCrossTailFlatB inD inE inLD inLE outD facts bs

/-- `TFlat` counterpart of `validateCrossInlineHead`. -/
def validateCrossInlineHeadFlat {V : Ty → Type} {rs : List Ty} : Nat →
    Nat → Trie ((t : Ty) × PVal (CTOptV V) t) →
    Nat → Trie ((ts : List Ty) × CrossTargetFlat ts) →
    Nat → List BoolFact → TFlat rs → Bool
  | 0, _, _, _, _, _, _, _ => false
  | fuel + 1, inD, inE, inLD, inLE, outD, facts, .let_ (ts := ts) op k =>
    let opW : Op (PVal (CTOptV V)) ts :=
      ⟨op.code, resolveEnvArgs inD inE op.args (fun _ => .imm default)⟩
    match pcStep opW facts outD with
    | .elim res =>
      validateCrossInlineHeadFlat fuel (inD + ts.length) (insertTupEnv inD inE res)
        inLD inLE outD facts k
    | .emit _ wrap =>
      validateCrossInlineHeadFlat fuel (inD + ts.length)
        (insertTupEnv inD inE (wrap (noneOptTup ts)))
        inLD inLE (outD + ts.length) facts k
  | fuel + 1, inD, inE, inLD, inLE, outD, facts, .group (sig := innerSig) bs k =>
    let lsIn := plainTargetsFlat outD 0 innerSig
    let inLD' := inLD + innerSig.length
    let inLE' := insertTupEnv inLD inLE lsIn
    validateCrossTailFlatB inD inE inLD' inLE' outD facts bs &&
    validateCrossInlineHeadFlat fuel inD inE inLD' inLE' outD facts k
  | _ + 1, inD, inE, inLD, inLE, outD, facts, .jnz c t e =>
    let cw := resolveEnvArg inD inE c (fun _ => .imm default)
    match resolveBool? facts cw with
    | some true => validateCrossTailFlat inD inE inLD inLE outD facts t
    | some false => validateCrossTailFlat inD inE inLD inLE outD facts e
    | none => false
  | _, _, _, _, _, _, _, _ => false

/-- Check whether guard-head inline closure validates at jump site in `TFlat`. -/
def inlineHeadOkFlat {V : Ty → Type} {rs ts : List Ty} (jl : CrossLabelFlat V rs ts)
    (facts0 : List BoolFact) (outD : Nat) (args0 : Tup (PVal (CTOptV V)) ts) : Bool :=
  match jl.body? with
  | none => false
  | some info =>
    let facts := facts0.filter (boolFactScoped outD)
    let inD' := info.inD + ts.length
    let inE' := insertTupEnv info.inD info.inE args0
    validateCrossInlineHeadFlat 16 inD' inE' info.inLD info.inLE outD facts info.body

mutual
/-- Native `TFlat` validator matching `validateCrossPlan` bit-for-bit. -/
def validateCrossPlanFlat {rs : List Ty} (inD : Nat) (inE : Trie ((t : Ty) × PVal (CTOptV UnitV) t))
    (inLD : Nat) (inLE : Trie ((ts : List Ty) × CrossLabelFlat UnitV rs ts))
    (inLE_tgt : Trie ((ts : List Ty) × CrossTargetFlat ts))
    (outD : Nat) (facts : List BoolFact) : CrossPlan → TFlat rs → Bool
  | .node1 pk, .let_ (ts := ts) op k =>
    let opW : Op (PVal (CTOptV UnitV)) ts :=
      ⟨op.code, resolveEnvArgs inD inE op.args (fun _ => .imm default)⟩
    match pcStep opW facts outD with
    | .elim res =>
      validateCrossPlanFlat (inD + ts.length) (insertTupEnv inD inE res)
        inLD inLE inLE_tgt outD facts pk k
    | .emit _ wrap =>
      validateCrossPlanFlat (inD + ts.length) (insertTupEnv inD inE (wrap (noneOptTup ts)))
        inLD inLE inLE_tgt (outD + ts.length) facts pk k
  | .node1 pk, .load t _ k =>
    validateCrossPlanFlat (inD + 1) (inE.insert inD ⟨t, PVal.fresh t none outD⟩)
      inLD inLE inLE_tgt (outD + 1) facts pk k
  | .node1 pk, .store _ _ k => validateCrossPlanFlat inD inE inLD inLE inLE_tgt outD facts pk k
  | .node1 pk, .call _ bs _ k =>
    validateCrossPlanFlat (inD + bs.length)
      (insertTupEnv inD inE (freshPVals bs (noneOptTup bs) outD))
      inLD inLE inLE_tgt (outD + bs.length) facts pk k
  | .node2 pt pe, .jnz c t e =>
    let cw := resolveEnvArg inD inE c (fun _ => .imm default)
    match resolveBool? facts cw with
    | some true => validateCrossPlanFlat inD inE inLD inLE inLE_tgt outD facts pt t
    | some false => validateCrossPlanFlat inD inE inLD inLE inLE_tgt outD facts pe e
    | none =>
      let info := pInfo cw
      validateCrossPlanFlat inD inE inLD inLE inLE_tgt outD (pushFacts info.tf facts) pt t &&
      validateCrossPlanFlat inD inE inLD inLE inLE_tgt outD (pushFacts info.ff facts) pe e
  | .jump tryInl, .jump (ts := ts) j args =>
    let rargs := resolveBoolArgs facts (resolveEnvArgs inD inE args (fun _ => .imm default))
    match resolveLabel inLD inLE ts j with
    | none => false
    | some jl =>
      if tryInl && inlineHeadOkFlat jl facts outD (toPVals rargs) then true
      else jl.target.baseD ≤ outD && factsSubset jl.target.reqFacts facts
  | .leaf, .ret _ | .leaf, .exit _ _ | .leaf, .hlt => true
  | .group blkFacts blkInl pbs pk, .group (sig := sig) bs k =>
    (blkFacts.length == sig.length) &&
    (blkInl.length == sig.length) &&
    (blkFacts.all fun fs => fs.all (boolFactScoped outD)) &&
    (let lsNoInl := buildCrossTargetsFlat (V := UnitV) (rs := rs) outD blkFacts sig 0
     let inLD' := inLD + sig.length
     let inLENoInl_tgt := insertTupEnv inLD inLE_tgt (stripCrossTargets lsNoInl)
     let lsBody := attachCrossInlinesFlat inD inE inLD' inLENoInl_tgt blkInl bs lsNoInl
     let inLEBody := insertTupEnv inLD inLE lsBody
     validateCrossPlanFlatB inD inE inLD' inLEBody inLENoInl_tgt outD blkFacts pbs bs &&
     validateCrossPlanFlat inD inE inLD' inLEBody inLENoInl_tgt outD facts pk k)
  | _, _ => false

/-- Block-list companion of `validateCrossPlanFlat`. -/
def validateCrossPlanFlatB {rs : List Ty} (inD : Nat)
    (inE : Trie ((t : Ty) × PVal (CTOptV UnitV) t))
    (inLD : Nat) (inLE : Trie ((ts : List Ty) × CrossLabelFlat UnitV rs ts))
    (inLE_tgt : Trie ((ts : List Ty) × CrossTargetFlat ts))
    (outD : Nat) (bfs : List (List BoolFact)) :
    CrossPlanB → {sig : List (List Ty)} → TBlocks rs sig → Bool
  | .nil, [], .nil => true
  | .cons pb pbs, ts :: _, .cons b bs =>
    let fs := bfs.headD []
    validateCrossPlanFlat (inD + ts.length)
      (insertTupEnv inD inE (freshPVals ts (noneOptTup ts) outD))
      inLD inLE inLE_tgt (outD + ts.length) fs pb b &&
    validateCrossPlanFlatB inD inE inLD inLE inLE_tgt outD bfs.tail pbs bs
  | _, _, _ => false
end

/-- Refinement target tracking label level `lvl` for `collectBadJumps`. -/
structure RefineTarget (ts : List Ty) where
  lvl : Nat
  baseD : Nat
  reqFacts : List BoolFact

/-- Build `RefineTarget` tuple indexed by label level starting at `lvl`. -/
def refineTargets (lvl next : Nat) (bfs : List (List BoolFact)) :
    (sig : List (List Ty)) → Tup RefineTarget sig
  | [] => ()
  | _ :: sig => (⟨lvl, next, bfs.headD []⟩, refineTargets (lvl + 1) next bfs.tail sig)

mutual
/-- Collect failing `reqFacts` subsets per label level `lvl` so `refineCrossPlan` can prune
excess truncated facts while keeping all valid dominating facts. -/
def collectBadJumps {rs : List Ty} (inD : Nat) (inE : Trie ((t : Ty) × PVal (CTOptV UnitV) t))
    (inLD : Nat) (inLE : Trie ((ts : List Ty) × CrossLabelFlat UnitV rs ts))
    (inLE_tgt : Trie ((ts : List Ty) × CrossTargetFlat ts))
    (inLE_ref : Trie ((ts : List Ty) × RefineTarget ts))
    (outD : Nat) (facts : List BoolFact) :
    CrossPlan → TFlat rs → Trie (List BoolFact) → Trie (List BoolFact)
  | .node1 pk, .let_ (ts := ts) op k, acc =>
    let opW : Op (PVal (CTOptV UnitV)) ts :=
      ⟨op.code, resolveEnvArgs inD inE op.args (fun _ => .imm default)⟩
    match pcStep opW facts outD with
    | .elim res =>
      collectBadJumps (inD + ts.length) (insertTupEnv inD inE res)
        inLD inLE inLE_tgt inLE_ref outD facts pk k acc
    | .emit _ wrap =>
      collectBadJumps (inD + ts.length) (insertTupEnv inD inE (wrap (noneOptTup ts)))
        inLD inLE inLE_tgt inLE_ref (outD + ts.length) facts pk k acc
  | .node1 pk, .load t _ k, acc =>
    collectBadJumps (inD + 1) (inE.insert inD ⟨t, PVal.fresh t none outD⟩)
      inLD inLE inLE_tgt inLE_ref (outD + 1) facts pk k acc
  | .node1 pk, .store _ _ k, acc =>
    collectBadJumps inD inE inLD inLE inLE_tgt inLE_ref outD facts pk k acc
  | .node1 pk, .call _ bs _ k, acc =>
    collectBadJumps (inD + bs.length) (insertTupEnv inD inE (freshPVals bs (noneOptTup bs) outD))
      inLD inLE inLE_tgt inLE_ref (outD + bs.length) facts pk k acc
  | .node2 pt pe, .jnz c t e, acc =>
    let cw := resolveEnvArg inD inE c (fun _ => .imm default)
    match resolveBool? facts cw with
    | some true => collectBadJumps inD inE inLD inLE inLE_tgt inLE_ref outD facts pt t acc
    | some false => collectBadJumps inD inE inLD inLE inLE_tgt inLE_ref outD facts pe e acc
    | none =>
      let info := pInfo cw
      let acc1 := collectBadJumps inD inE inLD inLE inLE_tgt inLE_ref
        outD (pushFacts info.tf facts) pt t acc
      collectBadJumps inD inE inLD inLE inLE_tgt inLE_ref outD (pushFacts info.ff facts) pe e acc1
  | .jump tryInl, .jump (ts := ts) j args, acc =>
    let rargs := resolveBoolArgs facts (resolveEnvArgs inD inE args (fun _ => .imm default))
    match resolveLabel inLD inLE ts j, resolveLabel inLD inLE_ref ts j with
    | some jl, some rl =>
      if tryInl && inlineHeadOkFlat jl facts outD (toPVals rargs) then acc
      else if jl.target.baseD ≤ outD && factsSubset jl.target.reqFacts facts then acc
      else
        let prev := (acc.find? rl.lvl).getD jl.target.reqFacts
        acc.insert rl.lvl (prev.filter fun f => facts.any (boolFactEq f))
    | _, _ => acc
  | .leaf, .ret _, acc | .leaf, .exit _ _, acc | .leaf, .hlt, acc => acc
  | .group blkFacts blkInl pbs pk, .group (sig := sig) bs k, acc =>
    let lsNoInl := buildCrossTargetsFlat (V := UnitV) (rs := rs) outD blkFacts sig 0
    let inLD' := inLD + sig.length
    let inLENoInl_tgt := insertTupEnv inLD inLE_tgt (stripCrossTargets lsNoInl)
    let lsBody := attachCrossInlinesFlat inD inE inLD' inLENoInl_tgt blkInl bs lsNoInl
    let inLEBody := insertTupEnv inLD inLE lsBody
    let inLERef := insertTupEnv inLD inLE_ref (refineTargets inLD outD blkFacts sig)
    let acc1 := collectBadJumpsB inD inE inLD' inLEBody inLENoInl_tgt inLERef
      outD blkFacts pbs bs acc
    collectBadJumps inD inE inLD' inLEBody inLENoInl_tgt inLERef outD facts pk k acc1
  | _, _, acc => acc

/-- Block-list companion of `collectBadJumps`. -/
def collectBadJumpsB {rs : List Ty} (inD : Nat) (inE : Trie ((t : Ty) × PVal (CTOptV UnitV) t))
    (inLD : Nat) (inLE : Trie ((ts : List Ty) × CrossLabelFlat UnitV rs ts))
    (inLE_tgt : Trie ((ts : List Ty) × CrossTargetFlat ts))
    (inLE_ref : Trie ((ts : List Ty) × RefineTarget ts))
    (outD : Nat) (bfs : List (List BoolFact)) :
    CrossPlanB → {sig : List (List Ty)} → TBlocks rs sig → Trie (List BoolFact) →
    Trie (List BoolFact)
  | .nil, [], .nil, acc => acc
  | .cons pb pbs, ts :: _, .cons b bs, acc =>
    let fs := bfs.headD []
    let acc1 := collectBadJumps (inD + ts.length)
      (insertTupEnv inD inE (freshPVals ts (noneOptTup ts) outD))
      inLD inLE inLE_tgt inLE_ref (outD + ts.length) fs pb b acc
    collectBadJumpsB inD inE inLD inLE inLE_tgt inLE_ref outD bfs.tail pbs bs acc1
  | _, _, _, acc => acc
end

mutual
/-- Apply pruned `reqFacts` overrides across a `CrossPlan`. -/
def applyPrunes (nl : Nat) (prunes : Trie (List BoolFact)) : CrossPlan → CrossPlan
  | .node1 pk => .node1 (applyPrunes nl prunes pk)
  | .node2 pt pe => .node2 (applyPrunes nl prunes pt) (applyPrunes nl prunes pe)
  | .jump b => .jump b
  | .leaf => .leaf
  | .group blkFacts blkInl pbs pk =>
    let n := blkFacts.length
    let blkFacts' := (List.range n).zip blkFacts |>.map fun (i, fs) =>
      (prunes.find? (nl + i)).getD fs
    let nl' := nl + n
    .group blkFacts' blkInl (applyPrunesB nl' prunes pbs) (applyPrunes nl' prunes pk)

/-- Block-list companion of `applyPrunes`. -/
def applyPrunesB (nl : Nat) (prunes : Trie (List BoolFact)) : CrossPlanB → CrossPlanB
  | .nil => .nil
  | .cons b bs => .cons (applyPrunes nl prunes b) (applyPrunesB nl prunes bs)
end

/-- Iteratively prune any facts evicted by `.take 24`/`48` until `validateCrossPlanFlat` passes. -/
def refineCrossPlan {rs : List Ty} (as : List Ty) (tf : TFlat rs) : Nat → CrossPlan → CrossPlan
  | 0, p => p
  | r + 1, p =>
    let inE := initEnv (fun {t} _ next => PVal.fresh t (some ()) next) as
    if validateCrossPlanFlat as.length inE 0 .empty .empty as.length [] p tf then p
    else
      let bad := collectBadJumps as.length inE 0 .empty .empty .empty as.length [] p tf .empty
      refineCrossPlan as tf r (applyPrunes 0 bad p)

/-- Shared oracle entrypoint: build and refine a `CrossPlan` for `tf`. -/
def planCrossOpt (as : List Ty) {rs : List Ty} (tf : TFlat rs) : CrossPlan :=
  let p0 := buildCrossPlan 0 [] tf as.length
    (initEnv (fun {t} x next => PVal.fresh t x next) as) as.length []
  refineCrossPlan as tf 12 p0

/-! ### RLE `List Nat` serialization for precomputed `CrossPlan` oracles -/

/-- Encode `CmpOp` into `0..9`. -/
def encodeCmpOp : CmpOp → Nat
  | .eq => 0 | .ne => 1 | .ult => 2 | .ule => 3 | .ugt => 4
  | .uge => 5 | .slt => 6 | .sle => 7 | .sgt => 8 | .sge => 9

/-- Decode `CmpOp` from `0..9`. -/
def decodeCmpOp : Nat → Option CmpOp
  | 0 => some .eq | 1 => some .ne | 2 => some .ult | 3 => some .ule | 4 => some .ugt
  | 5 => some .uge | 6 => some .slt | 7 => some .sle | 8 => some .sgt | 9 => some .sge
  | _ => none

/-- Encode `FKey (.bits w)` as `[0, idx]` or `[1, immNat]`. -/
def encodeFKeyBits (w : Nat) : FKey (.bits w) → List Nat
  | .var idx => [0, idx]
  | .imm v => [1, v.toNat]

/-- Decode `FKey (.bits w)`. -/
def decodeFKeyBits (w : Nat) : List Nat → Option (FKey (.bits w) × List Nat)
  | 0 :: idx :: rest => some (.var idx, rest)
  | 1 :: v :: rest => some (.imm (BitVec.ofNat w v), rest)
  | _ => none

/-- Encode `FKey .bool` as `[0, idx]` or `[1, 0/1]`. -/
def encodeFKeyBool : FKey .bool → List Nat
  | .var idx => [0, idx]
  | .imm b => [1, if b then 1 else 0]

/-- Decode `FKey .bool`. -/
def decodeFKeyBool : List Nat → Option (FKey .bool × List Nat)
  | 0 :: idx :: rest => some (.var idx, rest)
  | 1 :: b :: rest => some (.imm (b != 0), rest)
  | _ => none

/-- Encode `SymBits w`. -/
def encodeSymBits {w : Nat} : SymBits w → List Nat
  | .fkey k => 0 :: encodeFKeyBits w k
  | .ext kind m _ _ src =>
    1 :: (match kind with | .zext => 0 | .sext => 1) :: m :: encodeFKeyBits m src

/-- Decode `SymBits w`. -/
def decodeSymBits (w : Nat) : List Nat → Option (SymBits w × List Nat)
  | 0 :: rest => do
    let (k, r1) ← decodeFKeyBits w rest
    some (.fkey k, r1)
  | 1 :: k :: m :: rest => do
    let kind ← match k with | 0 => some .zext | 1 => some .sext | _ => none
    if h : m ≤ w then
      let (src, r1) ← decodeFKeyBits m rest
      some (.ext kind m w h src, r1)
    else none
  | _ => none

/-- Encode `BoolFact`. -/
def encodeBoolFact : BoolFact → List Nat
  | .varEq idx b => [0, idx, if b then 1 else 0]
  | .cmpBool o l r => 1 :: encodeCmpOp o :: encodeFKeyBool l ++ encodeFKeyBool r
  | .cmpBits o w l r => 2 :: encodeCmpOp o :: w :: encodeSymBits l ++ encodeSymBits r

/-- Decode `BoolFact`. -/
def decodeBoolFact : List Nat → Option (BoolFact × List Nat)
  | 0 :: idx :: b :: rest => some (.varEq idx (b != 0), rest)
  | 1 :: o :: rest => do
    let op ← decodeCmpOp o
    let (l, r1) ← decodeFKeyBool rest
    let (r, r2) ← decodeFKeyBool r1
    some (.cmpBool op l r, r2)
  | 2 :: o :: w :: rest => do
    let op ← decodeCmpOp o
    let (l, r1) ← decodeSymBits w rest
    let (r, r2) ← decodeSymBits w r1
    some (.cmpBits op w l r, r2)
  | _ => none

/-- Decode `n` elements from a `List Nat` using `elem`. -/
def decNatList {α : Type} (elem : List Nat → Option (α × List Nat)) :
    Nat → List Nat → Option (List α × List Nat)
  | 0, xs => some ([], xs)
  | n + 1, xs => do
    let (x, r1) ← elem xs
    let (rest, r2) ← decNatList elem n r1
    some (x :: rest, r2)

/-- Encode `List BoolFact` prefixed by length. -/
def encodeBoolFacts (fs : List BoolFact) : List Nat :=
  fs.length :: fs.flatMap encodeBoolFact

/-- Decode length-prefixed `List BoolFact`. -/
def decodeBoolFacts : List Nat → Option (List BoolFact × List Nat)
  | n :: rest => decNatList decodeBoolFact n rest
  | [] => none

/-- Encode `List (List BoolFact)` prefixed by length. -/
def encodeBlkFacts (fss : List (List BoolFact)) : List Nat :=
  fss.length :: fss.flatMap encodeBoolFacts

/-- Decode length-prefixed `List (List BoolFact)`. -/
def decodeBlkFacts : List Nat → Option (List (List BoolFact) × List Nat)
  | n :: rest => decNatList decodeBoolFacts n rest
  | [] => none

/-- Encode `List Bool` prefixed by length. -/
def encodeBools (bs : List Bool) : List Nat :=
  bs.length :: bs.map fun b => if b then 1 else 0

/-- Decode length-prefixed `List Bool`. -/
def decodeBools : List Nat → Option (List Bool × List Nat)
  | n :: rest => decNatList (fun | b :: r => some (b != 0, r) | [] => none) n rest
  | [] => none

/-- Count consecutive `.node1` wrappers. -/
def peelNode1 (acc : Nat) : CrossPlan → Nat × CrossPlan
  | .node1 k => peelNode1 (acc + 1) k
  | p => (acc, p)

/-- Wrap `n` `.node1` constructors around `p`. -/
def wrapNode1 : Nat → CrossPlan → CrossPlan
  | 0, p => p
  | n + 1, p => wrapNode1 n (.node1 p)

private theorem sizeOf_peelNode1_le (acc : Nat) :
    (q : CrossPlan) → sizeOf (peelNode1 acc q).2 ≤ sizeOf q
  | .node1 k =>
    have := sizeOf_peelNode1_le (acc + 1) k
    by dsimp [peelNode1]; exact Nat.le_trans this (by simp_wf)
  | .leaf => by dsimp [peelNode1]; exact Nat.le_refl _
  | .jump _ => by dsimp [peelNode1]; exact Nat.le_refl _
  | .node2 _ _ => by dsimp [peelNode1]; exact Nat.le_refl _
  | .group _ _ _ _ => by dsimp [peelNode1]; exact Nat.le_refl _

mutual
/-- RLE-encode `CrossPlan` into a compact `List Nat`. -/
def encodeCrossPlan : CrossPlan → List Nat
  | .leaf => [0]
  | .jump false => [1]
  | .jump true => [2]
  | .node2 t e => 3 :: encodeCrossPlan t ++ encodeCrossPlan e
  | .group bfs inls bs k =>
    4 :: encodeBlkFacts bfs ++ encodeBools inls ++ encodeCrossPlanB bs ++ encodeCrossPlan k
  | .node1 k =>
    match h : peelNode1 1 k with
    | (c, rest) => (c + 4) :: encodeCrossPlan rest
termination_by p => sizeOf p
decreasing_by
  all_goals simp_wf
  all_goals
    first
    | omega
    | (have hle := sizeOf_peelNode1_le 1 k; rw [h] at hle; dsimp only at hle; omega)

/-- RLE-encode `CrossPlanB` into a compact `List Nat`. -/
def encodeCrossPlanB : CrossPlanB → List Nat
  | .nil => [0]
  | .cons b bs => 1 :: encodeCrossPlan b ++ encodeCrossPlanB bs
termination_by bs => sizeOf bs
end

mutual
/-- Decode RLE-encoded `CrossPlan` with fuel `fuel`. -/
def decodeCrossPlan : Nat → List Nat → Option (CrossPlan × List Nat)
  | 0, _ => none
  | _, [] => none
  | fuel + 1, t :: rest =>
    match t with
    | 0 => some (.leaf, rest)
    | 1 => some (.jump false, rest)
    | 2 => some (.jump true, rest)
    | 3 => do
      let (pt, r1) ← decodeCrossPlan fuel rest
      let (pe, r2) ← decodeCrossPlan fuel r1
      some (.node2 pt pe, r2)
    | 4 => do
      let (bfs, r1) ← decodeBlkFacts rest
      let (inls, r2) ← decodeBools r1
      let (pbs, r3) ← decodeCrossPlanB fuel r2
      let (pk, r4) ← decodeCrossPlan fuel r3
      some (.group bfs inls pbs pk, r4)
    | n + 5 => do
      let (pk, r1) ← decodeCrossPlan fuel rest
      some (wrapNode1 (n + 1) pk, r1)

/-- Decode RLE-encoded `CrossPlanB` with fuel `fuel`. -/
def decodeCrossPlanB : Nat → List Nat → Option (CrossPlanB × List Nat)
  | 0, _ => none
  | _, [] => none
  | fuel + 1, t :: rest =>
    match t with
    | 0 => some (.nil, rest)
    | 1 => do
      let (b, r1) ← decodeCrossPlan fuel rest
      let (bs, r2) ← decodeCrossPlanB fuel r1
      some (.cons b bs, r2)
    | _ => none
end

/-- Encode `List Nat` into 7-bit little-endian varint bytes (`< 256`). -/
def packVarint7 : List Nat → List Nat
  | [] => []
  | x :: xs =>
    let rec pushVar (fuel v : Nat) (acc : List Nat) : List Nat :=
      match fuel with
      | 0 => acc
      | f + 1 =>
        if v < 128 then v :: acc
        else (128 + v % 128) :: pushVar f (v / 128) acc
    pushVar 16 x (packVarint7 xs)

/-- Pack `< 256` bytes 7-at-a-time into 56-bit `Nat` words (`< 2^56`). -/
def packWords7 : List Nat → List Nat
  | [] => []
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: rest =>
    let w := b0 + 256 * (b1 + 256 * (b2 + 256 * (b3 + 256 * (b4 + 256 * (b5 + 256 * b6)))))
    w :: packWords7 rest
  | b0 :: rest =>
    [(b0 :: rest).foldr (fun b acc => acc * 256 + b) 0]

/-- Compress RLE `List Nat` as `[nBytes] ++ packWords7 (packVarint7 xs)`. -/
def packCrossBytes (xs : List Nat) : List Nat :=
  let bytes := packVarint7 xs
  bytes.length :: packWords7 bytes

/-- Unpack `rem` bytes from 7-byte little-endian `Nat` words. -/
def unpackWords7 : Nat → List Nat → List Nat
  | 0, _ => []
  | _, [] => []
  | rem, w :: ws =>
    if rem ≤ 7 then
      let rec takeBytes : Nat → Nat → List Nat
        | 0, _ => []
        | k + 1, x => (x % 256) :: takeBytes k (x / 256)
      takeBytes rem w
    else
      let b0 := w % 256; let w1 := w / 256
      let b1 := w1 % 256; let w2 := w1 / 256
      let b2 := w2 % 256; let w3 := w2 / 256
      let b3 := w3 % 256; let w4 := w3 / 256
      let b4 := w4 % 256; let w5 := w4 / 256
      let b5 := w5 % 256; let w6 := w5 / 256
      let b6 := w6 % 256
      b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: unpackWords7 (rem - 7) ws

/-- Decode 7-bit little-endian varint bytes back into `List Nat`. -/
def unpackVarint7Aux (fuel shift acc : Nat) : List Nat → List Nat
  | [] => []
  | b :: bs =>
    match fuel with
    | 0 => acc :: unpackVarint7Aux 16 1 0 bs
    | f + 1 =>
      if b < 128 then (acc + b * shift) :: unpackVarint7Aux 16 1 0 bs
      else unpackVarint7Aux f (shift * 128) (acc + (b - 128) * shift) bs

/-- Unpack `[nBytes] ++ words` produced by `packCrossBytes`. -/
def unpackCrossData : List Nat → List Nat
  | [] => []
  | nBytes :: ws => unpackVarint7Aux 16 1 0 (unpackWords7 nBytes ws)

/-- Encode `(p1, p2)` and optional `(p3, p4)` into unpacked `Hints.crossData`. -/
def encodeCrossPlans (p1 p2 : CrossPlan) (p34? : Option (CrossPlan × CrossPlan) := none) :
    List Nat :=
  match p34? with
  | none => 2 :: (encodeCrossPlan p1 ++ encodeCrossPlan p2)
  | some (p3, p4) =>
    4 :: (encodeCrossPlan p1 ++ encodeCrossPlan p2 ++ encodeCrossPlan p3 ++ encodeCrossPlan p4)

/-- Decode raw unpacked `[2 | 4, ...]` stream into `(p1, p2, p34?)`. -/
def decodeCrossPlansRaw :
    List Nat → Option (CrossPlan × CrossPlan × Option (CrossPlan × CrossPlan))
  | 2 :: rest =>
    let fuel := rest.length
    do
      let (p1, r1) ← decodeCrossPlan fuel rest
      let (p2, r2) ← decodeCrossPlan fuel r1
      if r2.isEmpty then some (p1, p2, none) else none
  | 4 :: rest =>
    let fuel := rest.length
    do
      let (p1, r1) ← decodeCrossPlan fuel rest
      let (p2, r2) ← decodeCrossPlan fuel r1
      let (p3, r3) ← decodeCrossPlan fuel r2
      let (p4, r4) ← decodeCrossPlan fuel r3
      if r4.isEmpty then some (p1, p2, some (p3, p4)) else none
  | _ => none

/-- Decode `Hints.crossData` (raw `2`/`4` or packed `6` tag) into `(p1, p2, p34?)`. -/
def decodeCrossPlans : List Nat → Option (CrossPlan × CrossPlan × Option (CrossPlan × CrossPlan))
  | [] => none
  | 6 :: rest => decodeCrossPlansRaw (unpackCrossData rest)
  | xs => decodeCrossPlansRaw xs

end CondThreadOpt

open CondThreadOpt in
/-- Apply a precomputed `CrossPlan` to a closed `Func` if it passes linear `validateCrossPlan`. -/
def Func.crossWithPlan {as rs : List Ty} (plan : CrossPlan) (f : Func as rs) : Func as rs :=
  if validateCrossPlan as.length [] plan
      (f (PVal (CTOptV UnitV)) (CrossLabel UnitV (fun _ => Unit) rs)
        (freshOptPVals as (Tup.units as) 0)) then
    fun V L xs =>
      rewriteCrossPlan as.length [] plan
        (f (PVal (CTOptV V)) (CrossLabel V L rs) (freshOptPVals as xs 0))
  else
    f

open CondThreadOpt in
/-- Single `O(N)` pass of cross-block path-fact propagation and guard-head jump threading. -/
def Func.crossOptOnce {as rs : List Ty} (f : Func as rs) : Func as rs :=
  let tf := reifyFunc f
  Func.crossWithPlan (planCrossOpt as tf) (denoteFunc tf)

open CondThreadOpt in
/-- Dominating path-fact and known-condition elimination on a closed function `Func`, with
two-sweep cross-block path-fact propagation and guard-head jump threading when `.group`s exist. -/
def Func.pathCondOpt {as rs : List Ty} (f : Func as rs) : Func as rs :=
  let tf := reifyFunc f
  if tflatHasGroup tf then
    Func.crossOptOnce (Func.crossOptOnce (denoteFunc tf))
  else
    Func.pathCondOptCore f

attribute [irreducible] Func.pathCondOpt

open CondThreadOpt in
/-- `Func.pathCondOpt` parameterized by optional precomputed `CrossPlan` pair `(p1, p2)`.
When `plans? = none`, reduces definitionally to `Func.pathCondOpt f`. -/
def Func.pathCondOptWith (plans? : Option (CrossPlan × CrossPlan))
    {as rs : List Ty} (f : Func as rs) : Func as rs :=
  match plans? with
  | none => Func.pathCondOpt f
  | some (p1, p2) =>
    let tf := reifyFunc f
    if tflatHasGroup tf then
      let f1 : Func as rs := Func.crossWithPlan p1 (denoteFunc (as := as) tf)
      Func.crossWithPlan p2 (denoteFunc (as := as) (reifyFunc f1))
    else
      Func.pathCondOptCore f

attribute [irreducible] Func.pathCondOptWith

end LeanQbe.T
