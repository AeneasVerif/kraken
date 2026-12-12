module

public import LeanQbe.T.Flat
public import LeanQbe.T.OptFlatPlanKit

/-!
# Bounded 1-Iteration Loop Peeling (`Func.peel`, `Peel.peelFlat`)

TFlat-canonical 1-iteration loop peeling pass for single-block join-point loops
`.group (sig := [ts]) bodies entry` (which includes `loop1`):

* Uses level-indexed `Trie` environments and output-level `PeelLFlat` payloads (`.outer`, `.subst`,
  and `.probe`) directly on `TFlat rs → TFlat rs` (`0` AST shifts, strictly structural recursion).
* Guards peeling with a code-growth budget (`size ≤ budget`, default `maxLoopSize := 40`) and
  single-entry / single-back-jump site checks (`entryJumps == 1`, `backJumps == 1`, no nested
  `.subst` duplication) so code growth stays strictly `≤ 1x` per loop and `≤ maxLoopSize` across
  nested loops (`remBudget := (budget - size) / 2`).
* `Peel.hasPeelSite` short-circuits untouched functions so `Func.peel` returns `f` directly without
  allocation when no loop is eligible.

Correctness (`LeanQbe/T/PeelLemmas.lean`): `Peel.peelFlat_wfCheck`, `Peel.peelFlat_callsOk`,
`Peel.peelFlat_spec`, `Func.peel_wf`, `Func.peel_spec`, `Fn.peel_wf`, `Fn.peel_spec`.
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T

namespace Peel

open OptFlatPlanKit

/-- Structural metrics collected by `peelMetricsFlat`: AST node count, jumps to `targetId`, and
jumps to `.subst` continuations. -/
structure Metrics where
  size : Nat
  targetJumps : Nat
  substJumps : Nat
  deriving DecidableEq, Repr

/-- Componentwise addition of `Metrics`. -/
def Metrics.add (a b : Metrics) : Metrics :=
  ⟨a.size + b.size, a.targetJumps + b.targetJumps, a.substJumps + b.substJumps⟩

/-- Peel decision predicate for a single-block group: checks code-growth budget (`size ≤ budget`),
single back-jump (`targetJumps == 1`), no outer `.subst` duplication (`substJumps == 0`), and
single entry jump (`entryJumps == 1`). -/
def canPeel (budget : Nat) (mb me : Metrics) : Bool :=
  Nat.ble mb.size budget && mb.targetJumps == 1 && mb.substJumps == 0 && me.targetJumps == 1

/-- Output-level-based `TFlat` label payload for structural loop peeling. -/
inductive PeelLFlat (rs : List Ty) : List Ty → Type
  | outer {ts : List Ty} (outLbl : Nat) : PeelLFlat rs ts
  | subst {ts : List Ty} (id : Nat) (k : Nat → Nat → Tup (Arg K) ts → TFlat rs) :
      PeelLFlat rs ts
  | probe {ts : List Ty} (id : Nat) : PeelLFlat rs ts

/-- Wrap output label levels `Tup KL sig` into `PeelLFlat.outer`. -/
def toOuterTupFlat {rs : List Ty} :
    {sig : List (List Ty)} → Tup KL sig → Tup (PeelLFlat rs) sig
  | [], () => ()
  | _ :: _, (j, js) => (.outer j, toOuterTupFlat js)

/-- Construct a tuple of fresh `.probe` labels starting at `nextId`. -/
def probeTupFlat {rs : List Ty} :
    (sig : List (List Ty)) → Nat → Tup (PeelLFlat rs) sig
  | [], _ => ()
  | _ :: sig, id => (.probe id, probeTupFlat sig (id + 1))

mutual
/-- Compute AST node size and jump counts to `targetId` and `.subst` labels directly on `TFlat`. -/
def peelMetricsFlat {rs : List Ty} (targetId nextId : Nat)
    (inLD : Nat) (inLE : Trie ((ts : List Ty) × PeelLFlat rs ts)) : TFlat rs → Metrics
  | .let_ _ k | .roAddr _ k | .fnAddr _ k | .load _ _ k | .store _ _ k | .call _ _ _ k _
  | .callTable _ _ _ _ k | .callInd _ _ _ k =>
    let m := peelMetricsFlat targetId nextId inLD inLE k
    ⟨1 + m.size, m.targetJumps, m.substJumps⟩
  | .stackalloc _ _ ts body k =>
    let mb := peelMetricsFlat targetId (nextId + 1) 1 (Trie.empty.insert 0 ⟨ts, .probe nextId⟩) body
    let mk := peelMetricsFlat targetId nextId inLD inLE k
    ⟨1 + mb.size + mk.size, mk.targetJumps, mk.substJumps⟩
  | .jnz _ t e =>
    let mt := peelMetricsFlat targetId nextId inLD inLE t
    let me := peelMetricsFlat targetId nextId inLD inLE e
    ⟨1 + mt.size + me.size, mt.targetJumps + me.targetJumps, mt.substJumps + me.substJumps⟩
  | .jump (ts := ts) j _ =>
    match resolveLabel inLD inLE ts j with
    | some (.outer _) => ⟨1, 0, 0⟩
    | some (.subst _ _) => ⟨1, 0, 1⟩
    | some (.probe id) => ⟨1, if id == targetId then 1 else 0, 0⟩
    | none => ⟨1, 0, 0⟩
  | .ret _ | .exit _ _ | .hlt => ⟨1, 0, 0⟩
  | .group (sig := sig) bodies k =>
    let ps := probeTupFlat (rs := rs) sig nextId
    let nextId' := nextId + sig.length
    let inLD' := inLD + sig.length
    let inLE' := insertTupEnv inLD inLE ps
    let mb := peelMetricsBFlat targetId nextId' inLD' inLE' bodies
    let mk := peelMetricsFlat targetId nextId' inLD' inLE' k
    ⟨1 + mb.size + mk.size, mb.targetJumps + mk.targetJumps, mb.substJumps + mk.substJumps⟩

/-- Block-list companion of `peelMetricsFlat`. -/
def peelMetricsBFlat {rs : List Ty} (targetId nextId : Nat)
    (inLD : Nat) (inLE : Trie ((ts : List Ty) × PeelLFlat rs ts)) :
    {sig : List (List Ty)} → TBlocks rs sig → Metrics
  | _, .nil => ⟨0, 0, 0⟩
  | _, .cons b bs =>
    let m := peelMetricsFlat targetId nextId inLD inLE b
    m.add (peelMetricsBFlat targetId nextId inLD inLE bs)
end

/-- Compute `peelMetricsFlat` for the single block of a `[ts]` `TBlocks`. -/
def loopBlockMetricsFlat {rs ts : List Ty} (inLD : Nat)
    (inLE : Trie ((ts : List Ty) × PeelLFlat rs ts)) (bs : TBlocks rs [ts]) : Metrics :=
  match bs with
  | .cons b _ => peelMetricsFlat 0 1 inLD inLE b

mutual
/-- Pre-scan returning `true` iff at least one single-block loop in `TFlat rs` satisfies
`canPeel budget mb me`. -/
def hasPeelSite {rs : List Ty} (budget : Nat) :
    TFlat rs → Nat → Trie ((ts : List Ty) × PeelLFlat rs ts) → Bool
  | .let_ _ k, inLD, inLE | .roAddr _ k, inLD, inLE | .fnAddr _ k, inLD, inLE
  | .load _ _ k, inLD, inLE | .store _ _ k, inLD, inLE | .call _ _ _ k _, inLD, inLE
  | .callTable _ _ _ _ k, inLD, inLE | .callInd _ _ _ k, inLD, inLE =>
    hasPeelSite budget k inLD inLE
  | .stackalloc _ _ ts body k, inLD, inLE =>
    hasPeelSite budget body 1 (Trie.empty.insert 0 ⟨ts, .outer 0⟩) ||
    hasPeelSite budget k inLD inLE
  | .jnz _ t e, inLD, inLE =>
    hasPeelSite budget t inLD inLE || hasPeelSite budget e inLD inLE
  | .jump _ _, _, _ | .ret _, _, _ | .exit _ _, _, _ | .hlt, _, _ => false
  | .group (sig := [ts]) (.cons b .nil) k, inLD, inLE =>
    let inLD' := inLD + 1
    let inLEProbe := inLE.insert inLD ⟨ts, .probe 0⟩
    let mb := peelMetricsFlat 0 1 inLD' inLEProbe b
    let me := peelMetricsFlat 0 1 inLD' inLEProbe k
    canPeel budget mb me ||
      let inLE' := insertTupEnv inLD inLE (toOuterTupFlat (Tup.levels [ts] 0))
      hasPeelSite budget b inLD' inLE' || hasPeelSite budget k inLD' inLE'
  | .group (sig := sig) bodies k, inLD, inLE =>
    let inLD' := inLD + sig.length
    let inLE' := insertTupEnv inLD inLE (toOuterTupFlat (Tup.levels sig 0))
    hasPeelSiteB budget bodies inLD' inLE' || hasPeelSite budget k inLD' inLE'

/-- Block-list companion of `hasPeelSite`. -/
def hasPeelSiteB {rs : List Ty} (budget : Nat) :
    {sig : List (List Ty)} → TBlocks rs sig → Nat →
    Trie ((ts : List Ty) × PeelLFlat rs ts) → Bool
  | _, .nil, _, _ => false
  | _, .cons b bs, inLD, inLE =>
    hasPeelSite budget b inLD inLE || hasPeelSiteB budget bs inLD inLE
end

mutual
/-- Internal depth-indexed 1-iteration loop peeling worker on `TFlat`, structurally recursive on
`TFlat`. -/
def peelAuxFlat {rs : List Ty} (budget depth : Nat) :
    TFlat rs → Nat → Trie ((t : Ty) × Arg K t) →
    Nat → Trie ((ts : List Ty) × PeelLFlat rs ts) →
    Nat → Nat → TFlat rs
  | .let_ (ts := ts) op k, inVD, inVE, inLD, inLE, outVD, outLD =>
    let args' := flattenArgs (resolveEnvArgs inVD inVE op.args)
    .let_ ⟨op.code, idxArgs outVD args'⟩
      (peelAuxFlat budget depth k (inVD + ts.length)
        (insertFreshWith (fun _ _ od => .var od) inVD outVD ts inVE)
        inLD inLE (outVD + ts.length) outLD)
  | .roAddr sym k, inVD, inVE, inLD, inLE, outVD, outLD =>
    .roAddr sym
      (peelAuxFlat budget depth k (inVD + 1) (inVE.insert inVD ⟨i64, .var outVD⟩)
        inLD inLE (outVD + 1) outLD)
  | .fnAddr sym k, inVD, inVE, inLD, inLE, outVD, outLD =>
    .fnAddr sym
      (peelAuxFlat budget depth k (inVD + 1) (inVE.insert inVD ⟨i64, .var outVD⟩)
        inLD inLE (outVD + 1) outLD)
  | .load t a k, inVD, inVE, inLD, inLE, outVD, outLD =>
    let a' := flattenArg (resolveEnvArg inVD inVE a)
    .load t (idxArg outVD a')
      (peelAuxFlat budget depth k (inVD + 1) (inVE.insert inVD ⟨t, .var outVD⟩)
        inLD inLE (outVD + 1) outLD)
  | .store v a k, inVD, inVE, inLD, inLE, outVD, outLD =>
    let v' := flattenArg (resolveEnvArg inVD inVE v)
    let a' := flattenArg (resolveEnvArg inVD inVE a)
    .store (idxArg outVD v') (idxArg outVD a')
      (peelAuxFlat budget depth k inVD inVE inLD inLE outVD outLD)
  | .call f bs (hint := h) args k, inVD, inVE, inLD, inLE, outVD, outLD =>
    let args' := flattenArgs (resolveEnvArgs inVD inVE args)
    .call f bs (hint := h) (idxArgs outVD args')
      (peelAuxFlat budget depth k (inVD + bs.length)
        (insertFreshWith (fun _ _ od => .var od) inVD outVD bs inVE)
        inLD inLE (outVD + bs.length) outLD)
  | .callTable tbl bs idx args k, inVD, inVE, inLD, inLE, outVD, outLD =>
    let idx' := flattenArg (resolveEnvArg inVD inVE idx)
    let args' := flattenArgs (resolveEnvArgs inVD inVE args)
    .callTable tbl bs (idxArg outVD idx') (idxArgs outVD args')
      (peelAuxFlat budget depth k (inVD + bs.length)
        (insertFreshWith (fun _ _ od => .var od) inVD outVD bs inVE)
        inLD inLE (outVD + bs.length) outLD)
  | .callInd fn bs args k, inVD, inVE, inLD, inLE, outVD, outLD =>
    let fn' := flattenArg (resolveEnvArg inVD inVE fn)
    let args' := flattenArgs (resolveEnvArgs inVD inVE args)
    .callInd (idxArg outVD fn') bs (idxArgs outVD args')
      (peelAuxFlat budget depth k (inVD + bs.length)
        (insertFreshWith (fun _ _ od => .var od) inVD outVD bs inVE)
        inLD inLE (outVD + bs.length) outLD)
  | .stackalloc size align ts body k, inVD, inVE, inLD, inLE, outVD, outLD =>
    .stackalloc size align ts
      (peelAuxFlat budget depth body (inVD + 1) (inVE.insert inVD ⟨i64, .var outVD⟩)
        1 (Trie.empty.insert 0 ⟨ts, .outer 0⟩) (outVD + 1) 1)
      (peelAuxFlat budget depth k (inVD + ts.length)
        (insertFreshWith (fun _ _ od => .var od) inVD outVD ts inVE)
        inLD inLE (outVD + ts.length) outLD)
  | .jnz c t e, inVD, inVE, inLD, inLE, outVD, outLD =>
    let c' := flattenArg (resolveEnvArg inVD inVE c)
    .jnz (idxArg outVD c')
      (peelAuxFlat budget depth t inVD inVE inLD inLE outVD outLD)
      (peelAuxFlat budget depth e inVD inVE inLD inLE outVD outLD)
  | .jump (ts := ts) j args, inVD, inVE, inLD, inLE, outVD, outLD =>
    let args' := flattenArgs (resolveEnvArgs inVD inVE args)
    match resolveLabel inLD inLE ts j with
    | some (.outer outLbl) => .jump (idxLabel outLD outLbl) (idxArgs outVD args')
    | some (.subst _ k) => k outVD outLD args'
    | some (.probe _) => .hlt
    | none => .hlt
  | .ret vs, inVD, inVE, _, _, outVD, _ =>
    .ret (idxArgs outVD (flattenArgs (resolveEnvArgs inVD inVE vs)))
  | .exit f args, inVD, inVE, _, _, outVD, _ =>
    .exit f (idxArgs outVD (flattenArgs (resolveEnvArgs inVD inVE args)))
  | .hlt, _, _, _, _, _, _ => .hlt
  | .group (sig := sig) bodies entry, inVD, inVE, inLD, inLE, outVD, outLD =>
    match sig with
    | [ts] =>
      match bodies with
      | .cons b .nil =>
        let inLD' := inLD + 1
        let inLEProbe := inLE.insert inLD ⟨ts, .probe 0⟩
        let mb := peelMetricsFlat 0 1 inLD' inLEProbe b
        let me := peelMetricsFlat 0 1 inLD' inLEProbe entry
        if canPeel budget mb me then
          let remBudget := (budget - mb.size) / 2
          let remIter2 : Nat → Nat → Tup (Arg K) ts → TFlat rs := fun ovd2 old2 backArgs =>
            let remBodies := peelBAuxFlat remBudget (depth + 1) (TBlocks.cons (ts := ts) b .nil)
              inVD inVE inLD' (inLE.insert inLD ⟨ts, .outer old2⟩) ovd2 (old2 + 1)
            .group (sig := [ts]) remBodies (.jump 0 (idxArgs ovd2 backArgs))
          let iter1 : Nat → Nat → Tup (Arg K) ts → TFlat rs := fun ovd1 old1 args1 =>
            peelAuxFlat remBudget (depth + 1) b
              (inVD + ts.length) (insertTupEnv inVD inVE args1)
              inLD' (inLE.insert inLD ⟨ts, .subst (2 * depth) remIter2⟩) ovd1 old1
          peelAuxFlat budget (depth + 1) entry
            inVD inVE inLD' (inLE.insert inLD ⟨ts, .subst (2 * depth + 1) iter1⟩) outVD outLD
        else
          let inLE' := insertTupEnv inLD inLE (toOuterTupFlat (Tup.levels [ts] outLD))
          let outLD' := outLD + 1
          .group (sig := [ts])
            (peelBAuxFlat budget depth (TBlocks.cons (ts := ts) b .nil)
              inVD inVE inLD' inLE' outVD outLD')
            (peelAuxFlat budget depth entry inVD inVE inLD' inLE' outVD outLD')
    | _ =>
      let inLD' := inLD + sig.length
      let inLE' := insertTupEnv inLD inLE (toOuterTupFlat (Tup.levels sig outLD))
      let outLD' := outLD + sig.length
      .group
        (peelBAuxFlat budget depth bodies inVD inVE inLD' inLE' outVD outLD')
        (peelAuxFlat budget depth entry inVD inVE inLD' inLE' outVD outLD')

/-- Block-list companion of `peelAuxFlat`. -/
def peelBAuxFlat {rs : List Ty} (budget depth : Nat) :
    {sig : List (List Ty)} → TBlocks rs sig →
    Nat → Trie ((t : Ty) × Arg K t) →
    Nat → Trie ((ts : List Ty) × PeelLFlat rs ts) →
    Nat → Nat → TBlocks rs sig
  | _, .nil, _, _, _, _, _, _ => .nil
  | _, .cons (ts := ts) b bs, inVD, inVE, inLD, inLE, outVD, outLD =>
    .cons
      (peelAuxFlat budget depth b (inVD + ts.length)
        (insertFreshWith (fun _ _ od => .var od) inVD outVD ts inVE)
        inLD inLE (outVD + ts.length) outLD)
      (peelBAuxFlat budget depth bs inVD inVE inLD inLE outVD outLD)
end

/-- Direct `TFlat` 1-iteration loop peeling, returning `tf` untouched when `hasPeelSite` is
`false`. -/
def peelFlat (as : List Ty) {rs : List Ty} (tf : TFlat rs) (budget : Nat := 40) : TFlat rs :=
  if hasPeelSite budget tf 0 .empty then
    peelAuxFlat budget 0 tf as.length (initEnv (fun x _ => .var x) as) 0 .empty as.length 0
  else tf

/-- `TFlatFn` wrapper for `peelFlat`. -/
def peelFlatFn (f : TFlatFn) (budget : Nat := 40) : TFlatFn :=
  ⟨f.name, f.as, f.rs, peelFlat f.as f.body budget⟩

end Peel

/-- Peel 1 iteration of eligible single-block loops in a closed function `Func`, bounded by
`maxLoopSize` (default `40`). -/
def Func.peel {as rs : List Ty} (f : Func as rs) (maxLoopSize : Nat := 40) : Func as rs :=
  let tf := reifyFunc f
  if Peel.hasPeelSite maxLoopSize tf 0 .empty then
    denoteFunc (Peel.peelAuxFlat maxLoopSize 0 tf as.length
      (OptFlatPlanKit.initEnv (fun x _ => .var x) as) 0 .empty as.length 0)
  else f

/-- Peel 1 iteration of eligible single-block loops in a named function `Fn`, keeping `name`,
`as`, and `rs`. -/
def Fn.peel (fn : Fn) (maxLoopSize : Nat := 40) : Fn :=
  ⟨fn.name, fn.as, fn.rs, Func.peel fn.body maxLoopSize⟩

end LeanQbe.T
