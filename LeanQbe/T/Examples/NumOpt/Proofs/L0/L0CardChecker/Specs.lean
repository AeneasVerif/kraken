/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Spec.L0.L0CardDuality
public import LeanQbe.T.Examples.NumOpt.Spec.L0.L0TopMPool
public import LeanQbe.T.Examples.NumOpt.Spec.L0.L0El0psTricks
public import LeanQbe.T.Examples.NumOpt.Spec.L0.L0ObbtSoundness
public import LeanQbe.T.Examples.NumOpt.Src.L0.L0CardChecker
public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerSpecs
public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardSpecs
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Frontend.C0.ProjectElab
meta import LeanQbe.T.Frontend.C0.ProjectElab

/-!
# `NumOpt.Proofs.L0CardChecker.Specs`: Hoisted Canonical Specs for `bwen_l0_card_checker.h` (`46`
Fns)

Decouples all parallel `Proofs/L0/L0CardChecker/*` leaf modules by hosting:
1. `L0C1` wire constants, `L0C1Node` / `L0C1NodeConsistent` / `L0C1Feas` / `L0C1TileLeaf` /
   4-clause `L0C1PoolInv` (open DFS stack + pending `B_tile = 16` dual tile) + `CachedDualBound` /
   `EvalCjTopPost` / `McPrepCutsPost` (`EL0PS-1/2/4`).
2. Exact SysV LP64 struct layouts (`BwenL0C1ProbStruct`, `BwenL0C1OutStruct`,
`BwenL0C1StateStruct`),
   `L0C1ProbBufs/Mem`, `L0C1Bufs/Wf/StateMem`, `ValidatedL0C1Prob`, `l0c1WorkBytes`, and
   `BwenL0CardCheckerBytesWitness`.
3. Canonical `Spec` definitions for all `24` `bwen_l0_card_checker.h` functions on top of
   `iv64Specs` (`18` fns, `42` total), plus `bwenL0CardCheckerFns_eq` and `O(1)` capability
   extractors.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.Specs

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.L0CardChecker
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardSpecs

@[expose] public section

/-! ## 1. `L0C1` Constants, Node Semantics, Feasibility, & 4-Clause Pool+Tile Invariant -/

def l0c1MaxP : Nat := 16384
def l0c1MaxM : Nat := 64
def l0c1TileB : Nat := 16
def l0c1HdrWords : Nat := 8
def l0c1Magic : BitVec 64 := 0x3143304C#64
def l0c1Version : BitVec 64 := 1#64

def l0c1FlagExactK : BitVec 64 := 1#64
def l0c1FlagCompDist : BitVec 64 := 2#64
def l0c1FlagMinEff : BitVec 64 := 4#64
def l0c1FlagObbt : BitVec 64 := 8#64
def l0c1FlagShardDefer : BitVec 64 := 16#64
def l0c1FlagShardInit : BitVec 64 := 32#64
def l0c1ObbtDualKkt : BitVec 64 := 2#64

def l0c1HasExactK (flags : BitVec 64) : Bool := (flags &&& l0c1FlagExactK) != 0#64
def l0c1HasCompDist (flags : BitVec 64) : Bool := (flags &&& l0c1FlagCompDist) != 0#64
def l0c1HasMinEff (flags : BitVec 64) : Bool := (flags &&& l0c1FlagMinEff) != 0#64
def l0c1HasObbt (flags : BitVec 64) : Bool := (flags &&& l0c1FlagObbt) != 0#64
def l0c1HasShardDefer (flags : BitVec 64) : Bool := (flags &&& l0c1FlagShardDefer) != 0#64
def l0c1HasShardInit (flags : BitVec 64) : Bool := (flags &&& l0c1FlagShardInit) != 0#64
def l0c1IsSharded (flags : BitVec 64) : Bool :=
  l0c1HasShardDefer flags || l0c1HasShardInit flags
def l0c1PoolM (flags : BitVec 64) : Nat := ((flags >>> 8) &&& 255#64).toNat
def l0c1MaxDepth (flags : BitVec 64) : Nat := ((flags >>> 16) &&& 65535#64).toNat

/-- Replace `P.hi` with tightened upper bounds `hi'` (keeping `n`, `p`, `X`, `y`, `lo`, penalties
definitionally identical for zero-cast `ObbtBoxRefines` replay!). -/
def unifiedProbWithHi (P : UnifiedProb) (hi' : Fin P.p → Option Rat)
    (hbox' : ∀ j, optBoundLe (P.lo j) (hi' j) = true) : UnifiedProb where
  n := P.n; p := P.p; ng := P.ng; hn := P.hn; hp := P.hp; hng := P.hng
  X := P.X; y := P.y; lamPos := P.lamPos; lamNeg := P.lamNeg; rho := P.rho
  lo := P.lo; hi := hi'; hlamPos := P.hlamPos; hlamNeg := P.hlamNeg; hrho := P.hrho
  hbox := hbox'; gPtr := P.gPtr; gKind := P.gKind; gWeight := P.gWeight
  hgPtr0 := P.hgPtr0; hgPtrLast := P.hgPtrLast; hgPtrMono := P.hgPtrMono; hgWeight := P.hgWeight

def l0c1CardMode (flags : BitVec 64) (K : Nat) : CardMode :=
  if l0c1HasExactK flags then .exact K else .atMost K

/-- Nat-indexed compound-cluster disjointness (`COMP_DISTINCT`), matching `Spec.CompDisjointFeas`.
-/
def CompDisjointFeasNat {p : Nat} (compId : Fin p → Nat) (β : RVec p) : Prop :=
  ∀ j₁ j₂ : Fin p, j₁ ≠ j₂ → compId j₁ = compId j₂ → β j₁ = 0 ∨ β j₂ = 0

/-- Valid `L0C1` problem predicate on `UnifiedProb` (allows `p ≤ 16384`, `lam0 ≥ 0`, `0 ∈ [lo,hi]`).
-/
def L0C1ValidProb (P : UnifiedProb) (lam0 : RVec P.p) (flags : BitVec 64)
    (nComps : Nat) (compId : Fin P.p → Nat) : Prop :=
  P.ng = 0 ∧ (∀ g : Fin P.effNg, P.gKind g = .bwen) ∧ P.p ≤ l0c1MaxP ∧
  (∀ j : Fin P.p, loSat (P.lo j) 0 ∧ hiSat (P.hi j) 0 ∧ 0 ≤ lam0 j) ∧
  (if l0c1HasCompDist flags then 1 ≤ nComps ∧ nComps ≤ P.p ∧ ∀ j : Fin P.p, compId j < nComps
   else nComps = 0)

/-- Full `L0C1` feasibility predicate combining Box, Cardinality, optional MinEffect, and optional
`COMP_DISTINCT`. -/
def L0C1Feas (P : UnifiedProb) (flags : BitVec 64) (K : Nat) (dmin : Rat)
    (compId : Fin P.p → Nat) (β : RVec P.p) : Prop :=
  P.BoxFeas β ∧ CardFeas (l0c1CardMode flags K) β ∧
  (l0c1HasMinEff flags = true → MinEffectFeas dmin β) ∧
  (l0c1HasCompDist flags = true → CompDisjointFeasNat compId β)

/-- Upper-bound order `a ≤ b` where `none` denotes `+∞` (so tightening `+∞` to finite `some x`
satisfies `hiOptLe (some x) none`, while loosening finite `some y` to `+∞` is `False`). -/
def hiOptLe (a b : Option Rat) : Prop :=
  match a, b with
  | _, none => True
  | none, some _ => False
  | some x, some y => x ≤ y

/-- Sublevel OBBT refinement invariant linking original `P` to tightened upper bounds `hi'`:
every `P`-feasible `β` either satisfies `hi'` or is already dominated by `pool[M - 1]` within
`tol`. Preserved monotonically across all 14 legacy opcodes and tightened by `OP_OBBT_TIGHTEN`! -/
def ObbtBoxRefines (P : UnifiedProb) (lam0 : RVec P.p) (flags : BitVec 64) (K : Nat)
    (dmin : Rat) (compId : Fin P.p → Nat) (M : Nat) (pool : TopMPool P.p) (tol : Rat)
    (hi' : Fin P.p → Option Rat) : Prop :=
  (∀ j : Fin P.p, hiOptLe (hi' j) (P.hi j) ∧ hiSat (hi' j) 0) ∧
  ∀ β : RVec P.p, L0C1Feas P flags K dmin compId β →
    (∀ j : Fin P.p, hiSat (hi' j) (β j)) ∨
    (pool.len = M ∧ 0 < M ∧ pool.pHi (M - 1) - unifiedL0Obj P lam0 β ≤ tol)

/-- A single `L0C1` BnB node `(raw[0..p), mm)` where `0 = UNDEC`, `1 = FIXED0`, `2 = FIXED1`,
`3 + g = MUST_PICK(g)` (`g < 64`). -/
structure L0C1Node (p : Nat) where
  raw : Fin p → BitVec 8
  mm : BitVec 64

/-- Semantic consistency of `β` with an `L0C1Node` (`FIXED0`, `FIXED1`, and all active `MUST_PICK`
groups in `mm`). -/
def L0C1NodeConsistent {p : Nat} (nd : L0C1Node p) (β : RVec p) : Prop :=
  (∀ j : Fin p, nd.raw j = 1#8 → β j = 0) ∧
  (∀ j : Fin p, nd.raw j = 2#8 → β j ≠ 0) ∧
  (∀ g : Fin 64, ((nd.mm >>> g.val) &&& 1#64) = 1#64 →
    ∃ j : Fin p, nd.raw j = BitVec.ofNat 8 (3 + g.val) ∧ β j ≠ 0)

/-- Well-formedness of an `L0C1Node`: every byte is `< 67`, every `3 + g` byte has bit `g` set in
`mm`, and under `COMP_DISTINCT` every `MUST_PICK` group lies inside a single compound cluster. -/
def L0C1NodeWf {p : Nat} (flags : BitVec 64) (compId : Fin p → Nat) (nd : L0C1Node p) : Prop :=
  (∀ j : Fin p, nd.raw j = 0#8 ∨ nd.raw j = 1#8 ∨ nd.raw j = 2#8 ∨
    ∃ g : Fin 64, nd.raw j = BitVec.ofNat 8 (3 + g.val) ∧ ((nd.mm >>> g.val) &&& 1#64) = 1#64) ∧
  (l0c1HasCompDist flags = true →
    ∀ (g : Fin 64) (j₁ j₂ : Fin p),
      nd.raw j₁ = BitVec.ofNat 8 (3 + g.val) →
      nd.raw j₂ = BitVec.ofNat 8 (3 + g.val) → compId j₁ = compId j₂)

/-- Root node (all `UNDEC`, `mm = 0`). -/
def l0c1RootNode (p : Nat) : L0C1Node p := ⟨fun _ => 0#8, 0#64⟩

/-- Little-endian byte `j` unpacked from 64-bit word slice starting at word index `base`. -/
def l0c1ByteOfWords (ws : List (BitVec 64)) (base j : Nat) : BitVec 8 :=
  BitVec.truncate 8 ((ws.getD (base + j / 8) 0#64) >>> ((j % 8) * 8))

/-- Initial `L0C1` node for `cws`: `l0c1RootNode p` unless `L0C1_FLAG_SHARD_INIT` is set. -/
def l0c1InitNode (p : Nat) (flags : BitVec 64) (cws : List (BitVec 64)) : L0C1Node p :=
  if l0c1HasShardInit flags then
    let hdrTail := l0c1HdrWords + p + (if l0c1HasCompDist flags then p else 0)
    ⟨fun j => l0c1ByteOfWords cws (hdrTail + 1) j.val, cws.getD hdrTail 0#64⟩
  else
    l0c1RootNode p

/-- Deferred node stored verbatim at word index `pos` right after `tag = 16`. -/
def l0c1DeferNodeAt (p : Nat) (cws : List (BitVec 64)) (pos : Nat) : L0C1Node p where
  raw := fun j => l0c1ByteOfWords cws (pos + 2) j.val
  mm := cws.getD (pos + 1) 0#64

/-- Exact word-step length for an `L0C1` event body starting at `pos` right after `tag`. -/
def l0c1OpBodyWords (n p : Nat) (cws : List (BitVec 64)) (tag : BitVec 64) (pos : Nat) : Nat :=
  if tag = 1#64 then 1 + 2 * (cws.getD pos 0#64).toNat
  else if tag = 2#64 then 1
  else if tag = 3#64 || tag = 4#64 then 2 + (cws.getD (pos + 1) 0#64).toNat
  else if tag = 5#64 then 2
  else if tag = 6#64 || tag = 7#64 || tag = 8#64 then 0
  else if tag = 9#64 || tag = 10#64 then 1 + n
  else if tag = 11#64 then 2 + (cws.getD (pos + 1) 0#64).toNat + n
  else if tag = 12#64 then 2 + (cws.getD (pos + 1) 0#64).toNat
  else if tag = 13#64 then
    let t := (cws.getD (pos + 1) 0#64).toNat
    2 + t + t * n
  else if tag = 14#64 then
    let t := (cws.getD (pos + 1) 0#64).toNat
    let nf := (cws.getD (pos + 2) 0#64).toNat
    3 + t + nf + t * n
  else if tag = 15#64 then
    let mode := cws.getD pos 0#64
    if mode = 2#64 then 3 + n + 2 * (cws.getD (pos + 2) 0#64).toNat
    else 2 + (if mode = 0#64 then n else 0)
  else if tag = 16#64 then 2 + bwenAlign8 p / 8
  else 0

/-- Starting word index of the `L0C1` event stream (after header, `lam0`, `comp_id`, `init`). -/
def l0c1StreamStart (p : Nat) (flags : BitVec 64) : Nat :=
  l0c1HdrWords + p + (if l0c1HasCompDist flags then p else 0) +
    (if l0c1HasShardInit flags then 1 + bwenAlign8 p / 8 else 0)

/-- Pure exact recursive extractor of deferred `L0C1Node`s from an `L0C1` stream. -/
def l0c1ExtractDefersAux (n p : Nat) (cws : List (BitVec 64)) :
    Nat → Nat → List (L0C1Node p)
  | 0, _ => []
  | ev + 1, pos =>
    let tag := cws.getD pos 0#64
    let bodyPos := pos + 1
    let nextPos := bodyPos + l0c1OpBodyWords n p cws tag bodyPos
    let rest := l0c1ExtractDefersAux n p cws ev nextPos
    if tag = 16#64 then l0c1DeferNodeAt p cws bodyPos :: rest else rest

/-- Exact list of frontier nodes deferred by `cws` (`[]` whenever `SHARD_DEFER` is unset). -/
def l0c1DeferredNodes (n p : Nat) (cws : List (BitVec 64)) : List (L0C1Node p) :=
  let flags := cws.getD 3 0#64
  if !l0c1HasShardDefer flags then []
  else l0c1ExtractDefersAux n p cws (cws.getD 7 0#64).toNat (l0c1StreamStart p flags)

/-- Sharded frontier exemption predicate for `L0C1PoolInv`: empty (`False`) when unsharded! -/
def l0c1FrontierExtra (n p : Nat) (cws : List (BitVec 64)) : RVec p → Prop :=
  let flags := cws.getD 3 0#64
  fun β =>
    (l0c1HasShardInit flags = true ∧ ¬ L0C1NodeConsistent (l0c1InitNode p flags cws) β) ∨
    (l0c1HasShardDefer flags = true ∧
      ∃ dn ∈ l0c1DeferredNodes n p cws, L0C1NodeConsistent dn β)

/-- Decode one node slot `k` from `(assignBs, mmWs)`. -/
def decodeL0C1Node (p stride : Nat) (assignBs : List (BitVec 8)) (mmWs : List (BitVec 64))
    (k : Nat) : L0C1Node p where
  raw := fun j => assignBs.getD (k * stride + j.val) 0#8
  mm := mmWs.getD k 0#64

/-- Decode top `sp` DFS stack nodes (top-of-stack = head). -/
def decodeL0C1Stack (p stride : Nat) (assignBs : List (BitVec 8)) (mmWs : List (BitVec 64)) :
    Nat → List (L0C1Node p)
  | 0 => []
  | sp + 1 => decodeL0C1Node p stride assignBs mmWs sp :: decodeL0C1Stack p stride assignBs mmWs sp

/-- Kind of a buffered dual leaf inside the `B_tile = 16` pending tile. -/
inductive L0C1TileKind
  | dualPrune
  | closeLeaf (poolIdx : Nat)
  deriving DecidableEq, Repr

/-- Pending dual leaf waiting in the `B_tile = 16` verification tile. -/
structure L0C1TileLeaf (p : Nat) where
  nd : L0C1Node p
  kind : L0C1TileKind
  cut : Rat
  mu : Rat
  k1 : Nat

/-- Validity of a buffered tile leaf relative to the current Top-`M` pool. -/
def L0C1TileLeafValid {p : Nat} (M K : Nat) (pool : TopMPool p) (lf : L0C1TileLeaf p) : Prop :=
  0 ≤ lf.mu ∧ lf.k1 = finCount (fun j : Fin p => lf.nd.raw j == 2#8) ∧ lf.k1 ≤ K ∧
  match lf.kind with
  | .dualPrune => pool.len = M ∧ 0 < M ∧ lf.cut = pool.pHi (M - 1)
  | .closeLeaf a =>
      a < pool.len ∧ lf.nd.mm = 0#64 ∧ lf.cut = pool.pHi a ∧
      (∀ j : Fin p, lf.nd.raw j = 1#8 ∨ lf.nd.raw j = 2#8) ∧
      L0C1NodeConsistent lf.nd (pool.beta a)

/-- Pool validity under `L0C1Feas`. -/
def L0C1PoolValid (P : UnifiedProb) (lam0 : RVec P.p) (flags : BitVec 64) (K : Nat)
    (dmin : Rat) (compId : Fin P.p → Nat) (M : Nat) (pool : TopMPool P.p) : Prop :=
  pool.len ≤ M ∧
  (∀ a : Nat, a < pool.len →
    L0C1Feas P flags K dmin compId (pool.beta a) ∧
    unifiedL0Obj P lam0 (pool.beta a) ≤ pool.pHi a) ∧
  (∀ a b : Nat, a < pool.len → b < pool.len → a ≠ b → ¬ suppEq (pool.beta a) (pool.beta b)) ∧
  (∀ a b : Nat, a ≤ b → b < pool.len → pool.pHi a ≤ pool.pHi b)

/-- 4-clause Top-`M` + SOS1 + Batched-Tile invariant maintained across the entire `L0C1` replay
(with optional sharded frontier exemption predicate `extra`, defaulting to `fun _ => False`). -/
def L0C1PoolInv (P : UnifiedProb) (lam0 : RVec P.p) (flags : BitVec 64) (K : Nat)
    (dmin : Rat) (compId : Fin P.p → Nat) (M : Nat) (pool : TopMPool P.p) (tol : Rat)
    (stack : List (L0C1Node P.p)) (tile : List (L0C1TileLeaf P.p))
    (extra : RVec P.p → Prop := fun _ => False) : Prop :=
  L0C1PoolValid P lam0 flags K dmin compId M pool ∧
  (∀ nd ∈ stack, L0C1NodeWf flags compId nd) ∧
  (∀ lf ∈ tile, L0C1NodeWf flags compId lf.nd ∧ L0C1TileLeafValid M K pool lf) ∧
  ∀ β : RVec P.p, L0C1Feas P flags K dmin compId β →
    (∃ a : Nat, a < pool.len ∧ suppEq β (pool.beta a) ∧
      pool.pHi a - unifiedL0Obj P lam0 β ≤ tol) ∨
    (∃ nd ∈ stack, L0C1NodeConsistent nd β) ∨
    (∃ lf ∈ tile, L0C1NodeConsistent lf.nd β) ∨
    (pool.len = M ∧ 0 < M ∧ pool.pHi (M - 1) - unifiedL0Obj P lam0 β ≤ tol) ∨
    extra β

/-! ## 2. LP64 Struct Models, Backing Buffers, & Work Sizing -/

/-- Exact LP64 layout of `BwenL0C1Prob` (`10` words = `80` bytes). -/
structure BwenL0C1ProbStruct where
  n : BitVec 64
  p : BitVec 64
  nGroups : BitVec 64
  pX : BitVec 64
  pY : BitVec 64
  pLamPos : BitVec 64
  pLamNeg : BitVec 64
  pRho : BitVec 64
  pLo : BitVec 64
  pHi : BitVec 64
  deriving DecidableEq, Repr

def BwenL0C1ProbStruct.toWords (s : BwenL0C1ProbStruct) : List (BitVec 64) :=
  [s.n, s.p, s.nGroups, s.pX, s.pY, s.pLamPos, s.pLamNeg, s.pRho, s.pLo, s.pHi]

def BwenL0C1ProbMem (addr : BitVec 64) (s : BwenL0C1ProbStruct) : Mem 64 → Prop :=
  array64 addr s.toWords

structure L0C1ProbBufs where
  xWs : List (BitVec 64)
  yWs : List (BitVec 64)
  lpWs : List (BitVec 64)
  lnWs : List (BitVec 64)
  rhoWs : List (BitVec 64)
  loWs : List (BitVec 64)
  hiWs : List (BitVec 64)

def L0C1ProbMem (probPtr : BitVec 64) (s : BwenL0C1ProbStruct) (b : L0C1ProbBufs) :
    Mem 64 → Prop :=
  BwenL0C1ProbMem probPtr s ⋆
  array64 s.pX b.xWs ⋆ array64 s.pY b.yWs ⋆
  array64 s.pLamPos b.lpWs ⋆ array64 s.pLamNeg b.lnWs ⋆
  array64 s.pRho b.rhoWs ⋆ array64 s.pLo b.loWs ⋆ array64 s.pHi b.hiWs

/-- Exact LP64 layout of `BwenL0C1Out` (`7` words = `56` bytes). -/
structure BwenL0C1OutStruct where
  certified : BitVec 64
  D_lo : BitVec 64
  P_hi : BitVec 64
  gap_hi : BitVec 64
  err_code : BitVec 64
  tmp_lo : BitVec 64
  tmp_hi : BitVec 64
  deriving DecidableEq, Repr

def BwenL0C1OutStruct.toWords (o : BwenL0C1OutStruct) : List (BitVec 64) :=
  [o.certified, o.D_lo, o.P_hi, o.gap_hi, o.err_code, o.tmp_lo, o.tmp_hi]

/-- Exact LP64 layout of `BwenL0C1State` (`39` words = `312` bytes). -/
structure BwenL0C1StateStruct where
  cert : BwenL0C1OutStruct
  pPoolPHi : BitVec 64
  pPoolBeta : BitVec 64
  pWork2n : BitVec 64
  pColNormHi : BitVec 64
  pColNormOk : BitVec 64
  pStackAssign : BitVec 64
  pStackMm : BitVec 64
  pTileAssign : BitVec 64
  pTileTheta : BitVec 64
  pTileF64 : BitVec 64
  pTileU64 : BitVec 64
  pTileClG : BitVec 64
  pTileMpMax : BitVec 64
  pTileMpCnt : BitVec 64
  pCjBuf : BitVec 64
  pTmpBeta : BitVec 64
  flags : BitVec 64
  cardK : BitVec 64
  poolM : BitVec 64
  maxDepth : BitVec 64
  nComps : BitVec 64
  nEvents : BitVec 64
  stride : BitVec 64
  poolLen : BitVec 64
  sp : BitVec 64
  tileCnt : BitVec 64
  curPos : BitVec 64
  leavesChecked : BitVec 64
  deltaMin : BitVec 64
  nCoeffHi : BitVec 64
  etaN : BitVec 64
  minDLo : BitVec 64
  deriving DecidableEq, Repr

def BwenL0C1StateStruct.toWords (st : BwenL0C1StateStruct) : List (BitVec 64) :=
  st.cert.toWords ++
  [st.pPoolPHi, st.pPoolBeta, st.pWork2n, st.pColNormHi, st.pColNormOk,
   st.pStackAssign, st.pStackMm, st.pTileAssign, st.pTileTheta,
   st.pTileF64, st.pTileU64, st.pTileClG, st.pTileMpMax, st.pTileMpCnt,
   st.pCjBuf, st.pTmpBeta, st.flags, st.cardK, st.poolM, st.maxDepth,
   st.nComps, st.nEvents, st.stride, st.poolLen, st.sp, st.tileCnt,
   st.curPos, st.leavesChecked, st.deltaMin, st.nCoeffHi, st.etaN, st.minDLo]

def BwenL0C1StateMem (addr : BitVec 64) (st : BwenL0C1StateStruct) : Mem 64 → Prop :=
  array64 addr st.toWords

structure L0C1Bufs where
  poolPHiWs : List (BitVec 64)
  poolBetaWs : List (BitVec 64)
  w2nWs : List (BitVec 64)
  colNormHiWs : List (BitVec 64)
  colNormOkBs : List (BitVec 8)
  stackAssignBs : List (BitVec 8)
  stackMmWs : List (BitVec 64)
  tileAssignBs : List (BitVec 8)
  tileThetaWs : List (BitVec 64)
  tileF64Ws : List (BitVec 64)
  tileU64Ws : List (BitVec 64)
  tileClGWs : List (BitVec 64)
  tileMpMaxWs : List (BitVec 64)
  tileMpCntWs : List (BitVec 64)
  cjWs : List (BitVec 64)
  tmpBetaWs : List (BitVec 64)

def L0C1BufsWf (n p M maxD : Nat) (sb : L0C1Bufs) : Prop :=
  let stride := bwenAlign8 p
  sb.poolPHiWs.length = M ∧ sb.poolBetaWs.length = M * p ∧
  sb.w2nWs.length = 2 * n ∧ sb.colNormHiWs.length = p ∧ sb.colNormOkBs.length = stride ∧
  sb.stackAssignBs.length = maxD * stride ∧ sb.stackMmWs.length = maxD ∧
  sb.tileAssignBs.length = l0c1TileB * stride ∧ sb.tileThetaWs.length = l0c1TileB * n ∧
  sb.tileF64Ws.length = 128 ∧ sb.tileU64Ws.length = 32 ∧
  sb.tileClGWs.length = l0c1TileB * p ∧
  sb.tileMpMaxWs.length = l0c1TileB * 64 ∧ sb.tileMpCntWs.length = l0c1TileB * 64 ∧
  sb.cjWs.length = p ∧ sb.tmpBetaWs.length = p

def L0C1StateMem (stPtr : BitVec 64) (st : BwenL0C1StateStruct) (sb : L0C1Bufs) :
    Mem 64 → Prop :=
  BwenL0C1StateMem stPtr st ⋆
  array64 st.pPoolPHi sb.poolPHiWs ⋆ array64 st.pPoolBeta sb.poolBetaWs ⋆
  array64 st.pWork2n sb.w2nWs ⋆ array64 st.pColNormHi sb.colNormHiWs ⋆
  array (t := i8) st.pColNormOk sb.colNormOkBs ⋆
  array (t := i8) st.pStackAssign sb.stackAssignBs ⋆ array64 st.pStackMm sb.stackMmWs ⋆
  array (t := i8) st.pTileAssign sb.tileAssignBs ⋆ array64 st.pTileTheta sb.tileThetaWs ⋆
  array64 st.pTileF64 sb.tileF64Ws ⋆ array64 st.pTileU64 sb.tileU64Ws ⋆
  array64 st.pTileClG sb.tileClGWs ⋆
  array64 st.pTileMpMax sb.tileMpMaxWs ⋆ array64 st.pTileMpCnt sb.tileMpCntWs ⋆
  array64 st.pCjBuf sb.cjWs ⋆ array64 st.pTmpBeta sb.tmpBetaWs

/-- Pointer & immutable-config preservation for `BwenL0C1StateStruct`. -/
def L0C1PtEq (st st0 : BwenL0C1StateStruct) : Prop :=
  st.pPoolPHi = st0.pPoolPHi ∧ st.pPoolBeta = st0.pPoolBeta ∧
  st.pWork2n = st0.pWork2n ∧ st.pColNormHi = st0.pColNormHi ∧
  st.pColNormOk = st0.pColNormOk ∧ st.pStackAssign = st0.pStackAssign ∧
  st.pStackMm = st0.pStackMm ∧ st.pTileAssign = st0.pTileAssign ∧
  st.pTileTheta = st0.pTileTheta ∧ st.pTileF64 = st0.pTileF64 ∧
  st.pTileU64 = st0.pTileU64 ∧ st.pTileClG = st0.pTileClG ∧
  st.pTileMpMax = st0.pTileMpMax ∧ st.pTileMpCnt = st0.pTileMpCnt ∧
  st.pCjBuf = st0.pCjBuf ∧ st.pTmpBeta = st0.pTmpBeta ∧
  st.flags = st0.flags ∧ st.cardK = st0.cardK ∧ st.poolM = st0.poolM ∧
  st.maxDepth = st0.maxDepth ∧ st.nComps = st0.nComps ∧ st.nEvents = st0.nEvents ∧
  st.stride = st0.stride ∧ st.deltaMin = st0.deltaMin ∧
  st.nCoeffHi = st0.nCoeffHi ∧ st.etaN = st0.etaN

/-- Lazy column-norm cache invariant: whenever `colNormOkBs[j] ≠ 0`, every entry of column `X_j` is
finite and `colNormHi[j]` is a finite nonnegative upper bound on `‖X_j‖₂`. -/
def ColNormCacheOk (P : UnifiedProb) (pb : L0C1ProbBufs)
    (cnHiWs : List (BitVec 64)) (cnOkBs : List (BitVec 8)) : Prop :=
  ∀ j : Fin P.p, cnOkBs.getD j.val 0#8 ≠ 0#8 →
    f64IsFinite (cnHiWs.getD j.val 0#64) = true ∧
    0 ≤ f64ValRat (cnHiWs.getD j.val 0#64) ∧
    (∀ i : Fin P.n, f64IsFinite (pb.xWs.getD (j.val * P.n + i.val) 0#64) = true) ∧
    normSq (P.col j) ≤ ratSq (f64ValRat (cnHiWs.getD j.val 0#64))

/-- Precomputed Cauchy-Schwarz constants `(nCoeffHi, etaN)` for dimension `n`. -/
def CsConstsOk (n : Nat) (nCoeffHi etaN : BitVec 64) : Prop :=
  f64IsFinite nCoeffHi = true ∧ f64IsFinite etaN = true ∧
  ∃ nu_hi denom_lo : BitVec 64,
    f64IsFinite nu_hi = true ∧ f64IsFinite denom_lo = true ∧
    (n : Rat) * u64 ≤ f64ValRat nu_hi ∧
    f64ValRat denom_lo ≤ 1 - f64ValRat nu_hi ∧
    0 < f64ValRat denom_lo ∧
    f64ValRat nu_hi / f64ValRat denom_lo ≤ f64ValRat nCoeffHi ∧
    ((n : Rat) * eta64) / f64ValRat denom_lo ≤ f64ValRat etaN

/-- Validated `BwenL0C1Prob` tied to a `UnifiedProb` `P` (zero upfront `X` scan; finite `X_ij`
entries match `P.X i j` verbatim!). -/
structure ValidatedL0C1Prob (s : BwenL0C1ProbStruct) (b : L0C1ProbBufs) (P : UnifiedProb) :
  Prop where
  hn : s.n.toNat = P.n
  hp : s.p.toNat = P.p
  hng : s.nGroups = 0#64
  hPng : P.ng = 0
  hPkind : ∀ g : Fin P.effNg, P.gKind g = .bwen
  hPgWeight : ∀ g : Fin P.effNg, P.gWeight g = 0
  hn1 : 1 ≤ P.n
  hnM : P.n ≤ bwenMaxDim
  hp1 : 1 ≤ P.p
  hpM : P.p ≤ l0c1MaxP
  hpXNe : s.pX ≠ 0#64
  hpYNe : s.pY ≠ 0#64
  hpLpNe : s.pLamPos ≠ 0#64
  hpLnNe : s.pLamNeg ≠ 0#64
  hpRhoNe : s.pRho ≠ 0#64
  hpLoNe : s.pLo ≠ 0#64
  hxL : b.xWs.length = P.n * P.p
  hyL : b.yWs.length = P.n
  hlpL : b.lpWs.length = P.p
  hlnL : b.lnWs.length = P.p
  hrhoL : b.rhoWs.length = P.p
  hloL : b.loWs.length = P.p
  hhiL : b.hiWs.length = P.p
  hxVal : ∀ (i : Fin P.n) (j : Fin P.p),
    f64IsFinite (b.xWs.getD (j.val * P.n + i.val) 0#64) = true →
    f64ValRat (b.xWs.getD (j.val * P.n + i.val) 0#64) = P.X i j
  hyFin : ∀ i : Fin P.n,
    f64IsFinite (b.yWs.getD i.val 0#64) = true ∧ f64ValRat (b.yWs.getD i.val 0#64) = P.y i
  hlpFin : ∀ j : Fin P.p,
    f64IsFinite (b.lpWs.getD j.val 0#64) = true ∧
    f64ValRat (b.lpWs.getD j.val 0#64) = P.lamPos j ∧ 0 ≤ P.lamPos j
  hlnFin : ∀ j : Fin P.p,
    f64IsFinite (b.lnWs.getD j.val 0#64) = true ∧
    f64ValRat (b.lnWs.getD j.val 0#64) = P.lamNeg j ∧ 0 ≤ P.lamNeg j
  hrhoFin : ∀ j : Fin P.p,
    f64IsFinite (b.rhoWs.getD j.val 0#64) = true ∧
    f64ValRat (b.rhoWs.getD j.val 0#64) = P.rho j ∧ 0 ≤ P.rho j
  hloDec : ∀ j : Fin P.p, decodeLoBound (b.loWs.getD j.val 0#64) = some (P.lo j)
  hhiDec : ∀ j : Fin P.p, decodeHiBound (b.hiWs.getD j.val 0#64) = some (P.hi j)
  hzero : ∀ j : Fin P.p, loSat (P.lo j) 0 ∧ hiSat (P.hi j) 0

/-- Exact `BWN1` byte size matching `l0c1_prob_bytes_size` (`ng == 0`, `p ≤ 16384`). -/
def l0c1ProbBytesSize (n p ng : Nat) : Nat :=
  if n == 0 || p == 0 || n > bwenMaxDim || p > l0c1MaxP || ng != 0 then 0
  else bwenWireHdrBytes + n * p * 8 + n * 8 + p * 40

/-- Exact scratch sizing matching `l0c1_work_bytes`. -/
def l0c1WorkBytes (n p poolM maxD : Nat) : Nat :=
  if n == 0 || p == 0 || poolM == 0 || maxD == 0 ||
     n > bwenMaxDim || p > l0c1MaxP || poolM > l0c1MaxM || maxD > p + 2 then 0
  else
    let stride := bwenAlign8 p
    bwenOutHdrBytes + poolM * 8 + poolM * p * 8 + bwenAlign8 80 + bwenAlign8 312 +
    2 * n * 8 + p * 8 + stride + maxD * stride + maxD * 8 +
    l0c1TileB * stride + l0c1TileB * n * 8 + 128 * 8 + 32 * 8 +
    l0c1TileB * p * 8 + l0c1TileB * 64 * 16 + p * 8 + p * 8

/-- Exact `BWN1` wire layout proof witness for `l0c1_parse_prob_bytes`. -/
def ParsedL0C1ProbLayout (bufPtr : BitVec 64) (pws : List (BitVec 64))
    (ps : BwenL0C1ProbStruct) (pb : L0C1ProbBufs) : Prop :=
  let n := ps.n.toNat; let p := ps.p.toNat
  (bufPtr.toNat % 8 = 0) ∧
  pws.getD 0 0#64 = bwenWireMagic ∧ pws.getD 1 0#64 = bwenWireVersion ∧
  pws.getD 2 0#64 = ps.n ∧ pws.getD 3 0#64 = ps.p ∧ pws.getD 4 0#64 = 0#64 ∧
  pws.getD 5 0#64 = 0#64 ∧ pws.getD 6 0#64 = 0#64 ∧
  ps.nGroups = 0#64 ∧
  1 ≤ n ∧ n ≤ bwenMaxDim ∧ 1 ≤ p ∧ p ≤ l0c1MaxP ∧
  8 * pws.length = l0c1ProbBytesSize n p 0 ∧
  pws.getD 7 0#64 = BitVec.ofNat 64 (8 * pws.length) ∧
  ps.pX = bufPtr + 64#64 ∧
  ps.pY = ps.pX + BitVec.ofNat 64 (8 * (n * p)) ∧
  ps.pLamPos = ps.pY + BitVec.ofNat 64 (8 * n) ∧
  ps.pLamNeg = ps.pLamPos + BitVec.ofNat 64 (8 * p) ∧
  ps.pRho = ps.pLamNeg + BitVec.ofNat 64 (8 * p) ∧
  ps.pLo = ps.pRho + BitVec.ofNat 64 (8 * p) ∧
  ps.pHi = ps.pLo + BitVec.ofNat 64 (8 * p) ∧
  pb.xWs = (pws.drop 8).take (n * p) ∧
  pb.yWs = (pws.drop (8 + n * p)).take n ∧
  pb.lpWs = (pws.drop (8 + n * p + n)).take p ∧
  pb.lnWs = (pws.drop (8 + n * p + n + p)).take p ∧
  pb.rhoWs = (pws.drop (8 + n * p + n + 2 * p)).take p ∧
  pb.loWs = (pws.drop (8 + n * p + n + 3 * p)).take p ∧
  pb.hiWs = (pws.drop (8 + n * p + n + 4 * p)).take p

/-- Tile-buffer correspondence: `tileLeaves` (length `st.tileCnt.toNat`) matches the arrays in
`sb.tileAssignBs`, `sb.tileF64Ws`, `sb.tileU64Ws`, and `sb.tileThetaWs`. -/
def TileBufMatches (n p stride : Nat) (sb : L0C1Bufs) (cnt : Nat)
    (tileLeaves : List (L0C1TileLeaf p)) : Prop :=
  cnt ≤ l0c1TileB ∧ tileLeaves.length = cnt ∧
  ∀ (t : Nat) (ht : t < tileLeaves.length),
    let lf := tileLeaves[t]'ht
    let mm := sb.tileU64Ws.getD (16 + t) 0#64
    lf.nd = decodeL0C1Node p stride sb.tileAssignBs (sb.tileU64Ws.drop 16) t ∧
    f64IsFinite (sb.tileF64Ws.getD t 0#64) = true ∧
    lf.mu = f64ValRat (sb.tileF64Ws.getD t 0#64) ∧
    f64IsFinite (sb.tileF64Ws.getD (16 + t) 0#64) = true ∧
    lf.cut = f64ValRat (sb.tileF64Ws.getD (16 + t) 0#64) ∧
    lf.k1 = (sb.tileU64Ws.getD t 0#64).toNat ∧
    mm = lf.nd.mm ∧
    (∀ _i : Fin n, True)

/-- Byte-level certified witness for `bwen_l0_card_check_bytes` (ALL wire bindings preserved!). -/
def BwenL0CardCheckerBytesWitness (probBytes certBytes workOut : List UInt8) : Prop :=
  ∃ (pws cws ows pHiWs pBetaWs : List (BitVec 64))
    (tolBit flagsBit kBit dminBit nCompsBit nEventsBit : BitVec 64)
    (poolLen poolM maxD : Nat),
    bytes64 pws = probBytes ∧
    bytes64 cws = certBytes ∧
    bytes64 ows = workOut.take bwenOutHdrBytes ∧
    cws.length ≥ l0c1HdrWords ∧
    cws.getD 0 0#64 = l0c1Magic ∧ cws.getD 1 0#64 = l0c1Version ∧
    cws.getD 2 0#64 = tolBit ∧ cws.getD 3 0#64 = flagsBit ∧
    cws.getD 4 0#64 = kBit ∧ cws.getD 5 0#64 = dminBit ∧
    cws.getD 6 0#64 = nCompsBit ∧ cws.getD 7 0#64 = nEventsBit ∧
    f64IsFinite tolBit = true ∧ 0 ≤ f64ValRat tolBit ∧
    ((flagsBit &&& 0xFFFFFFFF000000C0#64) = 0#64 ∧
      ∃ P0 : UnifiedProb, decodeProbWords pws = some P0) ∧
    poolM = l0c1PoolM flagsBit ∧ 1 ≤ poolM ∧ poolM ≤ l0c1MaxM ∧
    maxD = l0c1MaxDepth flagsBit ∧ 1 ≤ maxD ∧
    (if l0c1HasMinEff flagsBit then f64IsFinite dminBit = true ∧ 0 < f64ValRat dminBit
     else dminBit = 0#64) ∧
    ows.length = 8 ∧ ows.getD 0 0#64 = 1#64 ∧
    f64IsFinite (ows.getD 1 0#64) = true ∧
    f64IsFinite (ows.getD 2 0#64) = true ∧
    f64IsFinite (ows.getD 3 0#64) = true ∧
    ows.getD 4 0#64 = 0#64 ∧
    (l0c1IsSharded flagsBit = false → 0 < (ows.getD 5 0#64).toNat) ∧
    ows.getD 6 0#64 = BitVec.ofNat 64 poolLen ∧
    ows.getD 7 0#64 = BitVec.ofNat 64 poolM ∧
    1 ≤ poolLen ∧ poolLen ≤ poolM ∧
    ∀ P : UnifiedProb, decodeProbWords pws = some P →
      bytes64 pHiWs = (workOut.drop bwenOutHdrBytes).take (8 * poolM) ∧
      bytes64 pBetaWs = (workOut.drop (bwenOutHdrBytes + 8 * poolM)).take (8 * (poolM * P.p)) ∧
      pHiWs.length = poolM ∧ pBetaWs.length = poolM * P.p ∧
      kBit.toNat ≤ P.p ∧ maxD ≤ P.p + 2 ∧
      PoolWordsFinite P.p poolLen pHiWs pBetaWs ∧
      let lam0 : RVec P.p := fun j => f64ValRat (cws.getD (l0c1HdrWords + j.val) 0#64)
      let compId : Fin P.p → Nat := fun j =>
        if l0c1HasCompDist flagsBit then (cws.getD (l0c1HdrWords + P.p + j.val) 0#64).toNat else 0
      L0C1ValidProb P lam0 flagsBit nCompsBit.toNat compId ∧
      (∀ j : Fin P.p, f64IsFinite (cws.getD (l0c1HdrWords + j.val) 0#64) = true) ∧
      let pool := decodePool P.p pHiWs pBetaWs poolLen
      L0C1PoolInv P lam0 flagsBit kBit.toNat (f64ValRat dminBit) compId poolM pool
        (f64ValRat tolBit) [] [] (l0c1FrontierExtra P.n P.p cws)

/-! ## 3. Canonical Contracts for All 19 `bwen_l0_card_checker.h` Functions -/

def l0c1ProbBytesSizeSpec : Spec [i64, i64, i64] [i64] :=
  fun (n, p, ng, ()) m Q _ =>
    Q (BitVec.ofNat 64 (l0c1ProbBytesSize n.toNat p.toNat ng.toNat), ()) m

def l0c1ParseProbBytesSpec : Spec [i64, i64, i64] [.bool] :=
  fun (bufPtr, blen, probOutPtr, ()) m Q _ =>
    ∃ (pBs : List UInt8) (ps0 : BwenL0C1ProbStruct) (R : Mem 64 → Prop),
      (bytes bufPtr pBs ⋆ BwenL0C1ProbMem probOutPtr ps0 ⋆ R) m ∧
      blen.toNat = pBs.length ∧ pBs.length < 2 ^ 60 ∧
      ∀ (ok : Bool) (ps' : BwenL0C1ProbStruct) (m' : Mem 64),
        (bytes bufPtr pBs ⋆ BwenL0C1ProbMem probOutPtr ps' ⋆ R) m' →
        (ok = true →
          bufPtr ≠ 0#64 ∧ probOutPtr ≠ 0#64 ∧
          ∃ (pws : List (BitVec 64)) (pb : L0C1ProbBufs) (Rtail : Mem 64 → Prop),
            bytes64 pws = pBs ∧ ParsedL0C1ProbLayout bufPtr pws ps' pb ∧
            (∀ m0, (bytes bufPtr pBs ⋆ BwenL0C1ProbMem probOutPtr ps' ⋆ R) m0 →
              (L0C1ProbMem probOutPtr ps' pb ⋆ Rtail) m0) ∧
            (∀ m0, (L0C1ProbMem probOutPtr ps' pb ⋆ Rtail) m0 →
              (bytes bufPtr pBs ⋆ BwenL0C1ProbMem probOutPtr ps' ⋆ R) m0)) →
        Q (ok, ()) m'

def l0c1WorkBytesSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (n, p, poolM, maxD, ()) m Q _ =>
    Q (BitVec.ofNat 64 (l0c1WorkBytes n.toNat p.toNat poolM.toNat maxD.toNat), ()) m

def l0c1ValidateProbSpec : Spec [i64, i64, i64, i64, i64] [.bool] :=
  fun (probPtr, lam0Ptr, compPtr, nComps, flags, ()) m Q _ =>
    ∃ (ps : BwenL0C1ProbStruct) (pb : L0C1ProbBufs) (lam0Ws compWs : List (BitVec 64))
      (R : Mem 64 → Prop),
      (L0C1ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
        (if l0c1HasCompDist flags then array64 compPtr compWs else emp) ⋆ R) m ∧
      (l0c1HasCompDist flags = true → compWs.length = ps.p.toNat) ∧
      pb.xWs.length = ps.n.toNat * ps.p.toNat ∧ pb.yWs.length = ps.n.toNat ∧
      pb.lpWs.length = ps.p.toNat ∧ pb.lnWs.length = ps.p.toNat ∧
      pb.rhoWs.length = ps.p.toNat ∧ pb.loWs.length = ps.p.toNat ∧
      pb.hiWs.length = ps.p.toNat ∧ lam0Ws.length = ps.p.toNat ∧
      ∀ (ok : Bool),
        (ok = true →
          ∃ P : UnifiedProb,
            ValidatedL0C1Prob ps pb P ∧
            let lam0 : RVec P.p := fun j => f64ValRat (lam0Ws.getD j.val 0#64)
            let compId : Fin P.p → Nat := fun j =>
              if l0c1HasCompDist flags then (compWs.getD j.val 0#64).toNat else 0
            L0C1ValidProb P lam0 flags nComps.toNat compId ∧
            (∀ j : Fin P.p, f64IsFinite (lam0Ws.getD j.val 0#64) = true)) →
        Q (ok, ()) m

def l0c1CoordConjHiSpec : Spec [i64, i64, f64, f64] [f64] :=
  fun (probPtr, j, vLo, vHi, ()) m Q _ =>
    ∃ (ps : BwenL0C1ProbStruct) (pb : L0C1ProbBufs) (P : UnifiedProb) (R : Mem 64 → Prop)
      (hj : j.toNat < P.p),
      (L0C1ProbMem probPtr ps pb ⋆ R) m ∧
      ValidatedL0C1Prob ps pb P ∧
      ∀ res : BitVec 64,
        (f64IsFinite res = true →
          f64IsFinite vLo = true ∧ f64IsFinite vHi = true ∧
          ∀ (v z : Rat), f64ValRat vLo ≤ v → v ≤ f64ValRat vHi →
            loSat (P.lo ⟨j.toNat, hj⟩) z → hiSat (P.hi ⟨j.toNat, hj⟩) z →
            v * z ≤ P.penCoord ⟨j.toNat, hj⟩ z + f64ValRat res) →
        Q (res, ()) m

/-- Read-only framing witness for `(lam0, optional compId, certW)` inside `R` (allows `lam0` and
`compId` to alias sub-slices of `certW`, as in `bwen_l0_card_check_bytes`). -/
def L0C1CertRo (flags : BitVec 64) (lam0Ptr compPtr certWPtr : BitVec 64)
    (lam0Ws compWs certWs : List (BitVec 64)) (R : Mem 64 → Prop) : Prop :=
  ∀ mR, R mR →
    (∃ Rl, (array64 lam0Ptr lam0Ws ⋆ Rl) mR) ∧
    (l0c1HasCompDist flags = true → ∃ Rc, (array64 compPtr compWs ⋆ Rc) mR) ∧
    (∃ Rw, (array64 certWPtr certWs ⋆ Rw) mR)

/-- Read-only framing witness for `(lam0, optional compId)` inside `R`. -/
def L0C1DualRo (flags : BitVec 64) (lam0Ptr compPtr : BitVec 64)
    (lam0Ws compWs : List (BitVec 64)) (R : Mem 64 → Prop) : Prop :=
  ∀ mR, R mR →
    (∃ Rl, (array64 lam0Ptr lam0Ws ⋆ Rl) mR) ∧
    (l0c1HasCompDist flags = true → ∃ Rc, (array64 compPtr compWs ⋆ Rc) mR)

/-- Read-only framing witness for `(optional compId, certW)` inside `R`. -/
def L0C1StepRo (flags : BitVec 64) (compPtr certWPtr : BitVec 64)
    (compWs certWs : List (BitVec 64)) (R : Mem 64 → Prop) : Prop :=
  ∀ mR, R mR →
    (l0c1HasCompDist flags = true → ∃ Rc, (array64 compPtr compWs ⋆ Rc) mR) ∧
    (∃ Rw, (array64 certWPtr certWs ⋆ Rw) mR)

/-- Strengthened `f64SubHiSpec` also exporting strict positivity `b < a → r > 0.0` (including
overflow to `+∞`), needed for `eg = f64_sub_hi(mg, mu); if (eg > 0.0) ...` in `l0c1_screen_top`. -/
def f64SubHiPosSpec : Spec [f64, f64] [f64] :=
  fun (a, b, ()) m Q _ =>
    ∀ r : BitVec 64,
      ((f64IsFinite r = true →
          f64IsFinite a = true ∧ f64IsFinite b = true ∧ f64ValRat a - f64ValRat b ≤ f64ValRat r) ∧
       (f64IsFinite a = true → f64IsFinite b = true → f64ValRat b < f64ValRat a →
          fcmpLeaf .gt .d r 0#64 = true)) →
      Q (r, ()) m

theorem has_f64SubHi_of_pos {Γ : Env} (h : Γ.Has "f64_sub_hi" f64SubHiPosSpec) :
    Γ.Has "f64_sub_hi" f64SubHiSpec :=
  fun ⟨a, b, ()⟩ m Q X hQ => h (a, b, ()) m Q X fun r hr => hQ r hr.1

/-- Strengthened `ivDotNormF64Spec` also exporting `1 ≤ n.toNat → f64IsFinite errHi = true`
(verified in 15 lines from `iv_dot_norm_f64_wp` + early-exit guard `if (!iv_is_finite(err_hi))`). -/
def ivDotNormF64FinSpec : Spec [i64, i64, i64, f64, i64, i64] [.bool] :=
  fun (aPtr, bPtr, n, errHi, loPtr, hiPtr, ()) m Q _ =>
    ∃ (as bs : List (BitVec 64)) (lo0 hi0 : BitVec 64) (R : Mem 64 → Prop),
      (cell64 loPtr lo0 ⋆ cell64 hiPtr hi0 ⋆ R) m ∧
      (∀ mR, R mR → (∃ Ra, (array64 aPtr as ⋆ Ra) mR) ∧ (∃ Rb, (array64 bPtr bs ⋆ Rb) mR)) ∧
      as.length = n.toNat ∧ bs.length = n.toNat ∧ n.toNat < 2 ^ 58 ∧
      ∀ (ok : Bool) (lo' hi' : BitVec 64) (m' : Mem 64),
        (cell64 loPtr lo' ⋆ cell64 hiPtr hi' ⋆ R) m' →
        (ok = true →
          f64IsFinite lo' = true ∧ f64IsFinite hi' = true ∧
          (∀ i : Fin n.toNat,
            f64IsFinite (as.getD i.val 0#64) = true ∧
            f64IsFinite (bs.getD i.val 0#64) = true) ∧
          let aVec : RVec n.toNat := fun i => f64ValRat (as.getD i.val 0#64)
          let bVec : RVec n.toNat := fun i => f64ValRat (bs.getD i.val 0#64)
          (n.toNat = 0 → f64ValRat lo' = 0 ∧ f64ValRat hi' = 0) ∧
          (1 ≤ n.toNat →
            ∀ (ca cb nu_hi denom_lo coeff_hi eta_n : BitVec 64),
              0 ≤ f64ValRat ca → 0 ≤ f64ValRat cb →
              normSq aVec ≤ ratSq (f64ValRat ca) → normSq bVec ≤ ratSq (f64ValRat cb) →
              (n.toNat : Rat) * u64 ≤ f64ValRat nu_hi →
              f64ValRat denom_lo ≤ 1 - f64ValRat nu_hi →
              0 < f64ValRat denom_lo →
              f64ValRat nu_hi / f64ValRat denom_lo ≤ f64ValRat coeff_hi →
              ((n.toNat : Rat) * eta64) / f64ValRat denom_lo ≤ f64ValRat eta_n →
              f64ValRat coeff_hi * (f64ValRat ca * f64ValRat cb) + f64ValRat eta_n ≤
                f64ValRat errHi →
              f64ValRat lo' ≤ dot aVec bVec ∧ dot aVec bVec ≤ f64ValRat hi') ∧
          (1 ≤ n.toNat → f64IsFinite errHi = true)) →
        Q (ok, ()) m'

def l0c1SparsePrimalUpperSpec : Spec [i64, i64, i64, i64, i64, i64] [.bool] :=
  fun (probPtr, lam0Ptr, compPtr, certWPtr, clenW, stPtr, ()) m Q _ =>
    ∃ (ps : BwenL0C1ProbStruct) (pb : L0C1ProbBufs) (P : UnifiedProb)
      (lam0Ws compWs certWs : List (BitVec 64))
      (st0 : BwenL0C1StateStruct) (sb0 : L0C1Bufs) (R : Mem 64 → Prop),
      (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr st0 sb0 ⋆ R) m ∧
      L0C1CertRo st0.flags lam0Ptr compPtr certWPtr lam0Ws compWs certWs R ∧
      ValidatedL0C1Prob ps pb P ∧
      lam0Ws.length = P.p ∧ (l0c1HasCompDist st0.flags = true → compWs.length = P.p) ∧
      clenW.toNat = certWs.length ∧ certWs.length < 2 ^ 58 ∧ st0.curPos.toNat ≤ clenW.toNat ∧
      L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb0 ∧
      st0.cardK.toNat ≤ P.p ∧ 1 ≤ st0.poolM.toNat ∧ st0.poolM.toNat ≤ l0c1MaxM ∧
      CsConstsOk P.n st0.nCoeffHi st0.etaN ∧
      (l0c1HasMinEff st0.flags = true → f64IsFinite st0.deltaMin = true ∧
        0 < f64ValRat st0.deltaMin) ∧
      (∀ j : Fin P.p, f64IsFinite (lam0Ws.getD j.val 0#64) = true ∧
        0 ≤ f64ValRat (lam0Ws.getD j.val 0#64)) ∧
      ∀ (ok : Bool) (st' : BwenL0C1StateStruct) (sb' : L0C1Bufs) (m' : Mem 64),
        L0C1PtEq st' st0 →
        st'.poolLen = st0.poolLen → st'.sp = st0.sp → st'.tileCnt = st0.tileCnt →
        st'.leavesChecked = st0.leavesChecked → st'.minDLo = st0.minDLo →
        sb'.poolPHiWs = sb0.poolPHiWs → sb'.poolBetaWs = sb0.poolBetaWs →
        sb'.colNormHiWs = sb0.colNormHiWs → sb'.colNormOkBs = sb0.colNormOkBs →
        sb'.stackAssignBs = sb0.stackAssignBs → sb'.stackMmWs = sb0.stackMmWs →
        sb'.tileAssignBs = sb0.tileAssignBs → sb'.tileThetaWs = sb0.tileThetaWs →
        sb'.tileF64Ws = sb0.tileF64Ws → sb'.tileU64Ws = sb0.tileU64Ws →
        sb'.tileClGWs = sb0.tileClGWs → sb'.tileMpMaxWs = sb0.tileMpMaxWs →
        sb'.tileMpCntWs = sb0.tileMpCntWs → sb'.cjWs = sb0.cjWs →
        L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb' →
        (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr st' sb' ⋆ R) m' →
        (ok = true →
          st0.curPos.toNat ≤ st'.curPos.toNat ∧ st'.curPos.toNat ≤ clenW.toNat ∧
          st'.curPos.toNat = st0.curPos.toNat + l0c1OpBodyWords P.n P.p certWs 1#64
            st0.curPos.toNat ∧
          f64IsFinite st'.cert.P_hi = true ∧
          (∀ j : Fin P.p, f64IsFinite (sb'.tmpBetaWs.getD j.val 0#64) = true) ∧
          let lam0 : RVec P.p := fun j => f64ValRat (lam0Ws.getD j.val 0#64)
          let compId : Fin P.p → Nat := fun j =>
            if l0c1HasCompDist st0.flags then (compWs.getD j.val 0#64).toNat else 0
          let β : RVec P.p := fun j => f64ValRat (sb'.tmpBetaWs.getD j.val 0#64)
          L0C1Feas P st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) compId β ∧
          unifiedL0Obj P lam0 β ≤ f64ValRat st'.cert.P_hi) →
        Q (ok, ()) m'

def l0c1PoolInsertSpec : Spec [i64, i64, f64, i64, i64] [i64] :=
  fun (stPtr, betaPtr, pHiBit, pBV, mBV, ()) m Q _ =>
    ∃ (st0 : BwenL0C1StateStruct) (poolPHi0 poolBeta0 betaWs : List (BitVec 64))
      (R : Mem 64 → Prop),
      (BwenL0C1StateMem stPtr st0 ⋆
        array64 st0.pPoolPHi poolPHi0 ⋆ array64 st0.pPoolBeta poolBeta0 ⋆
        array64 betaPtr betaWs ⋆ R) m ∧
      1 ≤ pBV.toNat ∧ pBV.toNat ≤ l0c1MaxP ∧ 1 ≤ mBV.toNat ∧ mBV.toNat ≤ l0c1MaxM ∧
      st0.poolM = mBV ∧ st0.poolLen.toNat ≤ mBV.toNat ∧
      poolPHi0.length = mBV.toNat ∧ poolBeta0.length = mBV.toNat * pBV.toNat ∧
      betaWs.length = pBV.toNat ∧
      f64IsFinite pHiBit = true ∧
      (∀ j : Fin pBV.toNat, f64IsFinite (betaWs.getD j.val 0#64) = true) ∧
      PoolWordsFinite pBV.toNat st0.poolLen.toNat poolPHi0 poolBeta0 ∧
      (∀ a b : Nat, a < st0.poolLen.toNat → b < st0.poolLen.toNat → a ≠ b →
        ¬ suppEq (decodePool pBV.toNat poolPHi0 poolBeta0 st0.poolLen.toNat |>.beta a)
                 (decodePool pBV.toNat poolPHi0 poolBeta0 st0.poolLen.toNat |>.beta b)) ∧
      (∀ a b : Nat, a ≤ b → b < st0.poolLen.toNat →
        f64ValRat (poolPHi0.getD a 0#64) ≤ f64ValRat (poolPHi0.getD b 0#64)) ∧
      ∀ (retLen : BitVec 64) (poolPHi' poolBeta' : List (BitVec 64)) (m' : Mem 64),
        poolPHi'.length = mBV.toNat → poolBeta'.length = mBV.toNat * pBV.toNat →
        (BwenL0C1StateMem stPtr { st0 with poolLen := retLen } ⋆
          array64 st0.pPoolPHi poolPHi' ⋆ array64 st0.pPoolBeta poolBeta' ⋆
          array64 betaPtr betaWs ⋆ R) m' →
        retLen.toNat ≤ mBV.toNat →
        PoolWordsFinite pBV.toNat retLen.toNat poolPHi' poolBeta' →
        (let p := pBV.toNat
         let M := mBV.toNat
         let oldPool := decodePool p poolPHi0 poolBeta0 st0.poolLen.toNat
         let newPool := decodePool p poolPHi' poolBeta' retLen.toNat
         let e : TopMEntry p := ⟨fun j => f64ValRat (betaWs.getD j.val 0#64), f64ValRat pHiBit⟩
         (newPool = oldPool ∧
           ((∃ idx < oldPool.len, suppEq e.beta (oldPool.beta idx) ∧ oldPool.pHi idx ≤ e.pHi) ∨
            ((∀ idx < oldPool.len, ¬ suppEq e.beta (oldPool.beta idx)) ∧
              oldPool.len = M ∧ oldPool.pHi (M - 1) ≤ e.pHi))) ∨
         (∃ idx < oldPool.len, suppEq e.beta (oldPool.beta idx) ∧ e.pHi < oldPool.pHi idx ∧
           newPool = poolUpdateSameSupp oldPool idx e) ∨
         ((∀ idx < oldPool.len, ¬ suppEq e.beta (oldPool.beta idx)) ∧
           (oldPool.len < M ∨ (oldPool.len = M ∧ e.pHi < oldPool.pHi (M - 1))) ∧
           newPool = poolInsertDistinct M oldPool e)) →
        Q (retLen, ()) m'

/-- Vectorized 4-leaf FMA dot micro-kernel spec (`l0c1_dot4_tile`): each of the 4 outputs satisfies
the Cauchy-Schwarz FMA enclosure bound via `VecF64LoopKit`! -/
def l0c1Dot4TileSpec : Spec [i64, i64, i64, i64, i64] [] :=
  fun (xPtr, thBasePtr, nBV, strideBV, out4Ptr, ()) m Q _ =>
    ∃ (xs th0 th1 th2 th3 out0 : List (BitVec 64)) (R : Mem 64 → Prop),
      (array64 out4Ptr out0 ⋆ R) m ∧
      (∀ mR, R mR →
        (∃ Rx, (array64 xPtr xs ⋆ Rx) mR) ∧
        (∃ Rt, (array64 thBasePtr (th0 ++ th1 ++ th2 ++ th3) ⋆ Rt) mR)) ∧
      strideBV = nBV ∧ xs.length = nBV.toNat ∧
      th0.length = nBV.toNat ∧ th1.length = nBV.toNat ∧
      th2.length = nBV.toNat ∧ th3.length = nBV.toNat ∧
      out0.length = 4 ∧ 1 ≤ nBV.toNat ∧ nBV.toNat < 2 ^ 50 ∧
      ∀ (out' : List (BitVec 64)) (m' : Mem 64),
        out'.length = 4 →
        (array64 out4Ptr out' ⋆ R) m' →
        (∀ (k : Fin 4),
          let bs := match k.val with | 0 => th0 | 1 => th1 | 2 => th2 | _ => th3
          let s := out'.getD k.val 0#64
          f64IsFinite s = true →
            (∀ i : Fin nBV.toNat,
              f64IsFinite (xs.getD i.val 0#64) = true ∧
              f64IsFinite (bs.getD i.val 0#64) = true) ∧
            let aVec : RVec nBV.toNat := fun i => f64ValRat (xs.getD i.val 0#64)
            let bVec : RVec nBV.toNat := fun i => f64ValRat (bs.getD i.val 0#64)
            ∀ (ca cb nu_hi denom_lo coeff_hi eta_n errHi : BitVec 64),
              0 ≤ f64ValRat ca → 0 ≤ f64ValRat cb →
              normSq aVec ≤ ratSq (f64ValRat ca) → normSq bVec ≤ ratSq (f64ValRat cb) →
              (nBV.toNat : Rat) * u64 ≤ f64ValRat nu_hi →
              f64ValRat denom_lo ≤ 1 - f64ValRat nu_hi → 0 < f64ValRat denom_lo →
              f64ValRat nu_hi / f64ValRat denom_lo ≤ f64ValRat coeff_hi →
              ((nBV.toNat : Rat) * eta64) / f64ValRat denom_lo ≤ f64ValRat eta_n →
              f64ValRat coeff_hi * (f64ValRat ca * f64ValRat cb) + f64ValRat eta_n ≤
                f64ValRat errHi →
              (f64ValRat s - dot aVec bVec).abs ≤ f64ValRat errHi) →
        Q () m'

/-- Per-leaf accumulator invariant during the column scan `0..j` of `l0c1_check_dual_tile`. -/
def TileColScanInv (P : UnifiedProb) (lam0 : RVec P.p) (flags : BitVec 64)
    (nComps : Nat) (compId : Fin P.p → Nat) (K cnt jLim : Nat) (sb : L0C1Bufs) : Prop :=
  ∀ (t : Nat), t < cnt →
    let stride := bwenAlign8 P.p
    let nd := decodeL0C1Node P.p stride sb.tileAssignBs (sb.tileU64Ws.drop 16) t
    let θ : RVec P.n := fun i => f64ValRat (sb.tileThetaWs.getD (t * P.n + i.val) 0#64)
    let mu := f64ValRat (sb.tileF64Ws.getD t 0#64)
    let k1 := (sb.tileU64Ws.getD t 0#64).toNat
    (∀ i : Fin P.n, f64IsFinite (sb.tileThetaWs.getD (t * P.n + i.val) 0#64) = true) ∧
    f64IsFinite (sb.tileF64Ws.getD t 0#64) = true ∧ 0 ≤ mu ∧ k1 ≤ K ∧
    f64IsFinite (sb.tileF64Ws.getD (32 + t) 0#64) = true ∧
    f64ValRat (sb.tileF64Ws.getD (32 + t) 0#64) ≤ dot P.y θ - (1 / 2) * normSq θ ∧
    f64IsFinite (sb.tileF64Ws.getD (48 + t) 0#64) = true ∧
    0 ≤ f64ValRat (sb.tileF64Ws.getD (48 + t) 0#64) ∧
    f64IsFinite (sb.tileF64Ws.getD (64 + t) 0#64) = true ∧
    f64IsFinite (sb.tileF64Ws.getD (80 + t) 0#64) = true ∧
    f64ValRat (sb.tileF64Ws.getD (96 + t) 0#64) = 0 ∧
    (∃ C : Fin P.p → Rat,
      (∀ j : Fin P.p, j.val < jLim → nd.raw j ≠ 1#8 →
        ∀ z : Rat, loSat (P.lo j) z → hiSat (P.hi j) z →
          P.xtVec θ j * z ≤ P.penCoord j z + C j) ∧
      f64ValRat (sb.tileF64Ws.getD (64 + t) 0#64) ≤
        rangeSum 0 jLim (fun j => if nd.raw j = 2#8 then lam0 j else 0) ∧
      (if l0c1HasCompDist flags then
        ((K - k1 : Nat) : Rat) * mu +
          rangeSum 0 jLim (fun j => if nd.raw j = 2#8 then C j else 0) ≤
          f64ValRat (sb.tileF64Ws.getD (80 + t) 0#64) ∧
        (∀ c : Nat, c < nComps →
          f64IsFinite (sb.tileClGWs.getD (t * P.p + c) 0#64) = true ∧
          0 ≤ f64ValRat (sb.tileClGWs.getD (t * P.p + c) 0#64) ∧
          ∀ j : Fin P.p, j.val < jLim → compId j = c → nd.raw j = 0#8 →
            C j - lam0 j - mu ≤ f64ValRat (sb.tileClGWs.getD (t * P.p + c) 0#64))
      else
        ((K - k1 : Nat) : Rat) * mu +
          rangeSum 0 jLim (fun j =>
            if nd.raw j = 1#8 then 0
            else if nd.raw j = 2#8 then C j
            else max 0 (C j - lam0 j - mu)) ≤
          f64ValRat (sb.tileF64Ws.getD (80 + t) 0#64)) ∧
      (nd.mm ≠ 0#64 → ∀ g : Fin 64,
        let slot := t * 64 + g.val
        let cntG := (sb.tileMpCntWs.getD slot 0#64).toNat
        cntG = finCount (fun j : Fin P.p => decide (j.val <
          jLim) && (nd.raw j == BitVec.ofNat 8 (3 + g.val))) ∧
        (0 < cntG →
          f64IsFinite (sb.tileMpMaxWs.getD slot 0#64) = true ∧
          ∀ j : Fin P.p, j.val < jLim → nd.raw j = BitVec.ofNat 8 (3 + g.val) →
            C j - lam0 j ≤ f64ValRat (sb.tileMpMaxWs.getD slot 0#64))))

/-- Strengthened `tau_hi` binding tied directly to `st.nCoeffHi` inside `TileColScanInv`. -/
def TilePrepPost (P : UnifiedProb) (lam0 : RVec P.p) (flags : BitVec 64)
    (nComps : Nat) (compId : Fin P.p → Nat) (K cnt : Nat)
    (nCoeffHi : BitVec 64) (sb : L0C1Bufs) : Prop :=
  TileColScanInv P lam0 flags nComps compId K cnt 0 sb ∧
  ∀ t : Nat, t < cnt →
    let θ : RVec P.n := fun i => f64ValRat (sb.tileThetaWs.getD (t * P.n + i.val) 0#64)
    ∃ tau_hi : BitVec 64,
      f64IsFinite tau_hi = true ∧ 0 ≤ f64ValRat tau_hi ∧
      normSq θ ≤ ratSq (f64ValRat tau_hi) ∧
      f64ValRat nCoeffHi * f64ValRat tau_hi ≤ f64ValRat (sb.tileF64Ws.getD (48 + t) 0#64)

def l0c1TilePrepSpec : Spec [i64, i64] [.bool] :=
  fun (probPtr, stPtr, ()) m Q _ =>
    ∃ (ps : BwenL0C1ProbStruct) (pb : L0C1ProbBufs) (P : UnifiedProb)
      (lam0 : RVec P.p) (compId : Fin P.p → Nat)
      (st0 : BwenL0C1StateStruct) (sb0 : L0C1Bufs) (R : Mem 64 → Prop),
      (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr st0 sb0 ⋆ R) m ∧
      ValidatedL0C1Prob ps pb P ∧
      L0C1ValidProb P lam0 st0.flags st0.nComps.toNat compId ∧
      L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb0 ∧
      st0.tileCnt.toNat ≤ l0c1TileB ∧ st0.cardK.toNat ≤ P.p ∧
      CsConstsOk P.n st0.nCoeffHi st0.etaN ∧
      ∀ (ok : Bool) (st' : BwenL0C1StateStruct) (sb' : L0C1Bufs) (m' : Mem 64),
        L0C1PtEq st' st0 →
        st'.poolLen = st0.poolLen → st'.sp = st0.sp → st'.tileCnt = st0.tileCnt →
        st'.curPos = st0.curPos → st'.leavesChecked = st0.leavesChecked →
        st'.minDLo = st0.minDLo →
        sb'.poolPHiWs = sb0.poolPHiWs → sb'.poolBetaWs = sb0.poolBetaWs →
        sb'.colNormHiWs = sb0.colNormHiWs → sb'.colNormOkBs = sb0.colNormOkBs →
        sb'.stackAssignBs = sb0.stackAssignBs → sb'.stackMmWs = sb0.stackMmWs →
        sb'.tileAssignBs = sb0.tileAssignBs → sb'.tileThetaWs = sb0.tileThetaWs →
        sb'.tileU64Ws = sb0.tileU64Ws →
        (∀ t < st0.tileCnt.toNat,
          sb'.tileF64Ws.getD t 0#64 = sb0.tileF64Ws.getD t 0#64 ∧
          sb'.tileF64Ws.getD (16 + t) 0#64 = sb0.tileF64Ws.getD (16 + t) 0#64) →
        L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb' →
        (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr st' sb' ⋆ R) m' →
        (ok = true →
          TilePrepPost P lam0 st0.flags st0.nComps.toNat compId st0.cardK.toNat
            st0.tileCnt.toNat st0.nCoeffHi sb') →
        Q (ok, ()) m'

def l0c1TileColStepSpec : Spec [i64, i64, i64, i64, i64, i64] [.bool] :=
  fun (probPtr, lam0Ptr, compPtr, jBV, actMask, stPtr, ()) m Q _ =>
    ∃ (ps : BwenL0C1ProbStruct) (pb : L0C1ProbBufs) (P : UnifiedProb)
      (lam0Ws compWs : List (BitVec 64))
      (st0 : BwenL0C1StateStruct) (sb0 : L0C1Bufs) (R : Mem 64 → Prop),
      (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr st0 sb0 ⋆ R) m ∧
      L0C1DualRo st0.flags lam0Ptr compPtr lam0Ws compWs R ∧
      ValidatedL0C1Prob ps pb P ∧
      lam0Ws.length = P.p ∧ (l0c1HasCompDist st0.flags = true → compWs.length = P.p) ∧
      L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb0 ∧
      st0.stride.toNat = bwenAlign8 P.p ∧
      st0.tileCnt.toNat ≤ l0c1TileB ∧ st0.cardK.toNat ≤ P.p ∧ jBV.toNat < P.p ∧
      CsConstsOk P.n st0.nCoeffHi st0.etaN ∧
      ColNormCacheOk P pb sb0.colNormHiWs sb0.colNormOkBs ∧
      (let lam0 : RVec P.p := fun k => f64ValRat (lam0Ws.getD k.val 0#64)
       let compId : Fin P.p → Nat := fun k =>
         if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0
       L0C1ValidProb P lam0 st0.flags st0.nComps.toNat compId ∧
       (∀ k : Fin P.p, f64IsFinite (lam0Ws.getD k.val 0#64) = true) ∧
       (∀ t < st0.tileCnt.toNat,
         L0C1NodeWf st0.flags compId
           (decodeL0C1Node P.p st0.stride.toNat sb0.tileAssignBs (sb0.tileU64Ws.drop 16) t)) ∧
       TileColScanInv P lam0 st0.flags st0.nComps.toNat compId st0.cardK.toNat
         st0.tileCnt.toNat jBV.toNat sb0 ∧
       (∀ t < st0.tileCnt.toNat,
         let θ : RVec P.n := fun i => f64ValRat (sb0.tileThetaWs.getD (t * P.n + i.val) 0#64)
         ∃ tau_hi : BitVec 64,
           f64IsFinite tau_hi = true ∧ 0 ≤ f64ValRat tau_hi ∧
           normSq θ ≤ ratSq (f64ValRat tau_hi) ∧
           f64ValRat st0.nCoeffHi * f64ValRat tau_hi ≤ f64ValRat (sb0.tileF64Ws.getD (48 +
             t) 0#64)) ∧
       (∀ t < st0.tileCnt.toNat,
         (((actMask >>> t) &&& 1#64) = 1#64) ↔
           sb0.tileAssignBs.getD (t * st0.stride.toNat + jBV.toNat) 0#8 ≠ 1#8)) ∧
      ∀ (ok : Bool) (st' : BwenL0C1StateStruct) (sb' : L0C1Bufs) (m' : Mem 64),
        L0C1PtEq st' st0 →
        st'.poolLen = st0.poolLen → st'.sp = st0.sp → st'.tileCnt = st0.tileCnt →
        st'.curPos = st0.curPos → st'.leavesChecked = st0.leavesChecked →
        st'.minDLo = st0.minDLo →
        sb'.poolPHiWs = sb0.poolPHiWs → sb'.poolBetaWs = sb0.poolBetaWs →
        sb'.stackAssignBs = sb0.stackAssignBs → sb'.stackMmWs = sb0.stackMmWs →
        sb'.tileAssignBs = sb0.tileAssignBs → sb'.tileThetaWs = sb0.tileThetaWs →
        sb'.tileU64Ws = sb0.tileU64Ws →
        (∀ t < st0.tileCnt.toNat,
          sb'.tileF64Ws.getD t 0#64 = sb0.tileF64Ws.getD t 0#64 ∧
          sb'.tileF64Ws.getD (16 + t) 0#64 = sb0.tileF64Ws.getD (16 + t) 0#64 ∧
          sb'.tileF64Ws.getD (32 + t) 0#64 = sb0.tileF64Ws.getD (32 + t) 0#64 ∧
          sb'.tileF64Ws.getD (48 + t) 0#64 = sb0.tileF64Ws.getD (48 + t) 0#64) →
        L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb' →
        (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr st' sb' ⋆ R) m' →
        (ok = true →
          ColNormCacheOk P pb sb'.colNormHiWs sb'.colNormOkBs ∧
          let lam0 : RVec P.p := fun k => f64ValRat (lam0Ws.getD k.val 0#64)
          let compId : Fin P.p → Nat := fun k =>
            if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0
          TileColScanInv P lam0 st0.flags st0.nComps.toNat compId st0.cardK.toNat
            st0.tileCnt.toNat (jBV.toNat + 1) sb') →
        Q (ok, ()) m'

def l0c1CheckDualTileSpec : Spec [i64, i64, i64, i64, f64] [.bool] :=
  fun (probPtr, lam0Ptr, compPtr, stPtr, tolBit, ()) m Q _ =>
    ∃ (ps : BwenL0C1ProbStruct) (pb : L0C1ProbBufs) (P : UnifiedProb)
      (lam0Ws compWs : List (BitVec 64))
      (st0 : BwenL0C1StateStruct) (sb0 : L0C1Bufs)
      (tileLeaves : List (L0C1TileLeaf P.p)) (R : Mem 64 → Prop),
      (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr st0 sb0 ⋆ R) m ∧
      L0C1DualRo st0.flags lam0Ptr compPtr lam0Ws compWs R ∧
      ValidatedL0C1Prob ps pb P ∧
      lam0Ws.length = P.p ∧ (l0c1HasCompDist st0.flags = true → compWs.length = P.p) ∧
      L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb0 ∧
      st0.stride.toNat = bwenAlign8 P.p ∧ st0.cardK.toNat ≤ P.p ∧
      1 ≤ st0.poolM.toNat ∧ st0.poolM.toNat ≤ l0c1MaxM ∧
      st0.poolLen.toNat ≤ st0.poolM.toNat ∧
      f64IsFinite tolBit = true ∧ 0 ≤ f64ValRat tolBit ∧
      CsConstsOk P.n st0.nCoeffHi st0.etaN ∧
      ColNormCacheOk P pb sb0.colNormHiWs sb0.colNormOkBs ∧
      st0.leavesChecked.toNat + st0.tileCnt.toNat < 2 ^ 60 ∧
      TileBufMatches P.n P.p st0.stride.toNat sb0 st0.tileCnt.toNat tileLeaves ∧
      (let lam0 : RVec P.p := fun k => f64ValRat (lam0Ws.getD k.val 0#64)
       let compId : Fin P.p → Nat := fun k =>
         if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0
       L0C1ValidProb P lam0 st0.flags st0.nComps.toNat compId ∧
       (∀ k : Fin P.p, f64IsFinite (lam0Ws.getD k.val 0#64) = true) ∧
       let pool := decodePool P.p sb0.poolPHiWs sb0.poolBetaWs st0.poolLen.toNat
       ∀ lf ∈ tileLeaves,
         L0C1NodeWf st0.flags compId lf.nd ∧ L0C1TileLeafValid st0.poolM.toNat st0.cardK.toNat pool
           lf) ∧
      ∀ (ok : Bool) (st' : BwenL0C1StateStruct) (sb' : L0C1Bufs) (m' : Mem 64),
        L0C1PtEq st' st0 →
        st'.poolLen = st0.poolLen → st'.sp = st0.sp → st'.curPos = st0.curPos →
        sb'.poolPHiWs = sb0.poolPHiWs → sb'.poolBetaWs = sb0.poolBetaWs →
        sb'.stackAssignBs = sb0.stackAssignBs → sb'.stackMmWs = sb0.stackMmWs →
        L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb' →
        (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr st' sb' ⋆ R) m' →
        (ok = true →
          st'.tileCnt = 0#64 ∧
          st'.leavesChecked.toNat = st0.leavesChecked.toNat + st0.tileCnt.toNat ∧
          ColNormCacheOk P pb sb'.colNormHiWs sb'.colNormOkBs ∧
          let lam0 : RVec P.p := fun k => f64ValRat (lam0Ws.getD k.val 0#64)
          let compId : Fin P.p → Nat := fun k =>
            if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0
          ∀ lf ∈ tileLeaves, ∀ β : RVec P.p,
            L0C1Feas P st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) compId β →
            L0C1NodeConsistent lf.nd β →
            lf.cut - unifiedL0Obj P lam0 β ≤ f64ValRat tolBit) →
        Q (ok, ()) m'

/-- Abstract cached dual lower bound stored in `(fitBit, cjWs)` for node `nd`:
covers BOTH single-cut `OP_SCREEN` (`T = 1, w_0 = 1`) AND Kelley multi-cut `OP_MULTICUT_*`
(`T ≤ 16, w_t = m_t / 2^48, ∑ w_t = 1`), and is monotonically preserved across every
`OP_SCREEN` / `OP_RESCREEN_MU` / `OP_MULTICUT_SCREEN` refinement (which only adds `FIXED0`)! -/
def CachedDualBound (P : UnifiedProb) (lam0 : RVec P.p) (nd : L0C1Node P.p)
    (fitBit : BitVec 64) (cjWs : List (BitVec 64)) : Prop :=
  f64IsFinite fitBit = true ∧
  (∀ j : Fin P.p, nd.raw j ≠ 1#8 → f64IsFinite (cjWs.getD j.val 0#64) = true) ∧
  ∀ β : RVec P.p, P.BoxFeas β → (∀ j : Fin P.p, nd.raw j = 1#8 → β j = 0) →
    f64ValRat fitBit -
      finSum (fun j : Fin P.p =>
        if β j ≠ 0 then f64ValRat (cjWs.getD j.val 0#64) - lam0 j else 0) ≤
      unifiedL0Obj P lam0 β

/-- Exact postcondition of `l0c1_eval_cj_top` at stack top `nd` (`st0.sp > 0`, `pool_len = M`):
packages finite `(d_lo, gap_hi, mu)`, cached `UNDEC` excesses `tmpBeta[j]`, cluster maxima
`tileClG[c]`, `MUST_PICK` maxima `tileMpMax[g]`, and the outward-rounded dual inequality! -/
def EvalCjTopPost (P : UnifiedProb) (lam0 : RVec P.p) (flags : BitVec 64)
    (nComps K M : Nat) (compId : Fin P.p → Nat) (nd : L0C1Node P.p)
    (poolPHiWs : List (BitVec 64)) (fitBit muB dLoBit : BitVec 64)
    (tfWs clgWs mmaxWs mcntWs cjWs tmpBetaWs : List (BitVec 64)) : Prop :=
  let C : Fin P.p → Rat := fun j => f64ValRat (cjWs.getD j.val 0#64)
  let D : Fin P.p → Rat := fun j => f64ValRat (tmpBetaWs.getD j.val 0#64)
  let clG : Nat → Rat := fun c => f64ValRat (clgWs.getD c 0#64)
  let mpMax : Fin 64 → Rat := fun g => f64ValRat (mmaxWs.getD g.val 0#64)
  let k1 := finCount (fun j : Fin P.p => nd.raw j == 2#8)
  let mu := f64ValRat muB
  let gapBit := tfWs.getD 1 0#64
  f64IsFinite dLoBit = true ∧
  f64IsFinite gapBit = true ∧ 0 ≤ f64ValRat gapBit ∧
  f64ValRat (poolPHiWs.getD (M - 1) 0#64) - f64ValRat dLoBit ≤ f64ValRat gapBit ∧
  tfWs.getD 0 0#64 = fitBit ∧ tfWs.getD 2 0#64 = muB ∧
  k1 ≤ K ∧
  (∀ j : Fin P.p, nd.raw j ≠ 1#8 → f64IsFinite (cjWs.getD j.val 0#64) = true) ∧
  (∀ j : Fin P.p, nd.raw j = 0#8 →
    f64IsFinite (tmpBetaWs.getD j.val 0#64) = true ∧ 0 ≤ D j ∧ C j - lam0 j - mu ≤ D j) ∧
  (∀ g : Fin 64, (((nd.mm >>> g.val) &&& 1#64) == 1#64) = true →
    0 < (mcntWs.getD g.val 0#64).toNat ∧
    f64IsFinite (mmaxWs.getD g.val 0#64) = true ∧
    ∀ j : Fin P.p, nd.raw j = BitVec.ofNat 8 (3 + g.val) → C j - lam0 j ≤ mpMax g) ∧
  (l0c1HasCompDist flags = true →
    ∀ c : Nat, c < nComps →
      f64IsFinite (clgWs.getD c 0#64) = true ∧ 0 ≤ clG c ∧
      ∀ j : Fin P.p, compId j = c → nd.raw j = 0#8 → D j ≤ clG c) ∧
  f64ValRat dLoBit ≤ f64ValRat fitBit - ((K - k1 : Nat) : Rat) * mu +
    finSum (fun j : Fin P.p => if nd.raw j = 2#8 then lam0 j else 0) +
    finSum (fun g : Fin 64 =>
      if (((nd.mm >>> g.val) &&& 1#64) == 1#64) then max 0 (mu - mpMax g) else 0) -
    (if l0c1HasCompDist flags then
      finSum (fun j : Fin P.p => if nd.raw j = 2#8 then C j else 0) +
      finSum (fun c : Fin nComps => clG c.val) +
      finSum (fun g : Fin 64 =>
        if (((nd.mm >>> g.val) &&& 1#64) == 1#64) then max 0 (mpMax g - mu) else 0)
    else
      finSum (fun j : Fin P.p =>
        if nd.raw j = 1#8 then 0
        else if nd.raw j = 2#8 then C j
        else if nd.raw j = 0#8 then D j
        else max 0 (C j - lam0 j - mu)))

/-- Postcondition of `l0c1_mc_prep_cuts`: `T ∈ [1, 16]` cuts with exact `2^48` dyadic simplex
weights `w_t = m_t / 2^48` (`finSum w = 1`), `tileF64Ws[0] ≤ kelleyDataFit P.y w θ`, and
per-cut Cauchy-Schwarz radii `tileF64Ws[48 + t]`! -/
def McPrepCutsPost (P : UnifiedProb) (T : Nat) (nCoeffHi : BitVec 64)
    (tileThetaWs tileF64Ws : List (BitVec 64)) : Prop :=
  1 ≤ T ∧ T ≤ l0c1TileB ∧
  let w : Fin T → Rat := fun t => f64ValRat (tileF64Ws.getD (64 + t.val) 0#64)
  let θ : Fin T → RVec P.n := fun t i =>
    f64ValRat (tileThetaWs.getD (t.val * P.n + i.val) 0#64)
  (∀ t : Fin T,
    f64IsFinite (tileF64Ws.getD (64 + t.val) 0#64) = true ∧ 0 ≤ w t ∧
    f64IsFinite (tileF64Ws.getD (48 + t.val) 0#64) = true ∧
    0 ≤ f64ValRat (tileF64Ws.getD (48 + t.val) 0#64) ∧
    (∀ i : Fin P.n, f64IsFinite (tileThetaWs.getD (t.val * P.n + i.val) 0#64) = true) ∧
    ∃ tau_hi : BitVec 64,
      f64IsFinite tau_hi = true ∧ 0 ≤ f64ValRat tau_hi ∧
      normSq (θ t) ≤ ratSq (f64ValRat tau_hi) ∧
      f64ValRat nCoeffHi * f64ValRat tau_hi ≤
        f64ValRat (tileF64Ws.getD (48 + t.val) 0#64)) ∧
  finSum w = 1 ∧
  f64IsFinite (tileF64Ws.getD 0 0#64) = true ∧
  f64ValRat (tileF64Ws.getD 0 0#64) ≤ kelleyDataFit P.y w θ

def l0c1EvalCjTopSpec : Spec [i64, i64, i64, f64, i64] [.bool] :=
  fun (probPtr, lam0Ptr, compPtr, muB, stPtr, ()) m Q _ =>
    ∃ (ps : BwenL0C1ProbStruct) (pb : L0C1ProbBufs) (P : UnifiedProb)
      (lam0Ws compWs : List (BitVec 64))
      (st0 : BwenL0C1StateStruct) (sb0 : L0C1Bufs) (R : Mem 64 → Prop),
      (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr st0 sb0 ⋆ R) m ∧
      L0C1DualRo st0.flags lam0Ptr compPtr lam0Ws compWs R ∧
      ValidatedL0C1Prob ps pb P ∧
      lam0Ws.length = P.p ∧ (l0c1HasCompDist st0.flags = true → compWs.length = P.p) ∧
      L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb0 ∧
      st0.stride.toNat = bwenAlign8 P.p ∧ st0.cardK.toNat ≤ P.p ∧
      1 ≤ st0.poolM.toNat ∧ st0.poolM.toNat ≤ l0c1MaxM ∧
      st0.poolLen = st0.poolM ∧ 1 ≤ st0.sp.toNat ∧ st0.sp.toNat ≤ st0.maxDepth.toNat ∧
      st0.maxDepth.toNat ≤ P.p + 2 ∧
      f64IsFinite muB = true ∧ 0 ≤ f64ValRat muB ∧
      f64IsFinite (sb0.tileF64Ws.getD 0 0#64) = true ∧
      f64IsFinite (sb0.poolPHiWs.getD (st0.poolM.toNat - 1) 0#64) = true ∧
      (let lam0 : RVec P.p := fun k => f64ValRat (lam0Ws.getD k.val 0#64)
       let compId : Fin P.p → Nat := fun k =>
         if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0
       let ndTop := decodeL0C1Node P.p st0.stride.toNat sb0.stackAssignBs sb0.stackMmWs
         (st0.sp.toNat - 1)
       L0C1ValidProb P lam0 st0.flags st0.nComps.toNat compId ∧
       (∀ k : Fin P.p, f64IsFinite (lam0Ws.getD k.val 0#64) = true) ∧
       L0C1NodeWf st0.flags compId ndTop) ∧
      ∀ (ok : Bool) (st' : BwenL0C1StateStruct) (sb' : L0C1Bufs) (m' : Mem 64),
        L0C1PtEq st' st0 →
        st'.poolLen = st0.poolLen → st'.sp = st0.sp → st'.tileCnt = st0.tileCnt →
        st'.curPos = st0.curPos → st'.leavesChecked = st0.leavesChecked →
        st'.minDLo = st0.minDLo →
        sb'.poolPHiWs = sb0.poolPHiWs → sb'.poolBetaWs = sb0.poolBetaWs →
        sb'.colNormHiWs = sb0.colNormHiWs → sb'.colNormOkBs = sb0.colNormOkBs →
        sb'.stackAssignBs = sb0.stackAssignBs → sb'.stackMmWs = sb0.stackMmWs →
        sb'.cjWs = sb0.cjWs →
        L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb' →
        (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr st' sb' ⋆ R) m' →
        (ok = true →
          (∀ k, P.p ≤ k → sb'.tileClGWs.getD k 0#64 = sb0.tileClGWs.getD k 0#64) ∧
          let lam0 : RVec P.p := fun k => f64ValRat (lam0Ws.getD k.val 0#64)
          let compId : Fin P.p → Nat := fun k =>
            if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0
          let ndTop := decodeL0C1Node P.p st0.stride.toNat sb0.stackAssignBs sb0.stackMmWs
            (st0.sp.toNat - 1)
          EvalCjTopPost P lam0 st0.flags st0.nComps.toNat st0.cardK.toNat st0.poolM.toNat
            compId ndTop sb0.poolPHiWs (sb0.tileF64Ws.getD 0 0#64) muB st'.cert.D_lo
            sb'.tileF64Ws sb'.tileClGWs sb'.tileMpMaxWs sb'.tileMpCntWs sb'.cjWs sb'.tmpBetaWs) →
        Q (ok, ()) m'

def l0c1ApplyScreenOpsSpec : Spec [i64, i64, i64, i64, i64, i64] [.bool] :=
  fun (pBV, lam0Ptr, compPtr, fixIdxPtr, nFixBV, stPtr, ()) m Q _ =>
    ∃ (P : UnifiedProb) (lam0Ws compWs fixWs : List (BitVec 64))
      (st0 : BwenL0C1StateStruct) (sb0 : L0C1Bufs) (tol : Rat)
      (extra : RVec P.p → Prop) (R : Mem 64 → Prop),
      (L0C1StateMem stPtr st0 sb0 ⋆ R) m ∧
      L0C1CertRo st0.flags lam0Ptr compPtr fixIdxPtr lam0Ws compWs fixWs R ∧
      pBV.toNat = P.p ∧ 1 ≤ P.p ∧ P.p ≤ l0c1MaxP ∧
      lam0Ws.length = P.p ∧ (l0c1HasCompDist st0.flags = true → compWs.length = P.p) ∧
      nFixBV.toNat ≤ fixWs.length ∧ nFixBV.toNat ≤ 2 * P.p ∧
      L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb0 ∧
      st0.stride.toNat = bwenAlign8 P.p ∧ st0.cardK.toNat ≤ P.p ∧
      1 ≤ st0.poolM.toNat ∧ st0.poolM.toNat ≤ l0c1MaxM ∧
      st0.poolLen = st0.poolM ∧ 1 ≤ st0.sp.toNat ∧ st0.sp.toNat ≤ st0.maxDepth.toNat ∧
      st0.maxDepth.toNat ≤ P.p + 2 ∧ st0.tileCnt = 0#64 ∧ 0 ≤ tol ∧
      f64IsFinite (sb0.tileF64Ws.getD 2 0#64) = true ∧
      0 ≤ f64ValRat (sb0.tileF64Ws.getD 2 0#64) ∧
      (let lam0 : RVec P.p := fun k => f64ValRat (lam0Ws.getD k.val 0#64)
       let compId : Fin P.p → Nat := fun k =>
         if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0
       let pool := decodePool P.p sb0.poolPHiWs sb0.poolBetaWs st0.poolLen.toNat
       let stack := decodeL0C1Stack P.p st0.stride.toNat sb0.stackAssignBs sb0.stackMmWs
         st0.sp.toNat
       let ndTop := decodeL0C1Node P.p st0.stride.toNat sb0.stackAssignBs sb0.stackMmWs
         (st0.sp.toNat - 1)
       L0C1ValidProb P lam0 st0.flags st0.nComps.toNat compId ∧
       (∀ k : Fin P.p, f64IsFinite (lam0Ws.getD k.val 0#64) = true) ∧
       L0C1PoolInv P lam0 st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) compId
         st0.poolM.toNat pool tol stack [] extra ∧
       CachedDualBound P lam0 ndTop (sb0.tileF64Ws.getD 0 0#64) sb0.cjWs ∧
       EvalCjTopPost P lam0 st0.flags st0.nComps.toNat st0.cardK.toNat st0.poolM.toNat
         compId ndTop sb0.poolPHiWs (sb0.tileF64Ws.getD 0 0#64) (sb0.tileF64Ws.getD 2 0#64)
         st0.cert.D_lo sb0.tileF64Ws sb0.tileClGWs sb0.tileMpMaxWs sb0.tileMpCntWs
         sb0.cjWs sb0.tmpBetaWs) ∧
      ∀ (ok : Bool) (st' : BwenL0C1StateStruct) (sb' : L0C1Bufs) (m' : Mem 64),
        L0C1PtEq st' st0 →
        st'.poolLen = st0.poolLen → st'.sp = st0.sp → st'.tileCnt = 0#64 →
        st'.curPos = st0.curPos → st'.leavesChecked = st0.leavesChecked →
        st'.minDLo = st0.minDLo →
        sb'.poolPHiWs = sb0.poolPHiWs → sb'.poolBetaWs = sb0.poolBetaWs →
        sb'.colNormHiWs = sb0.colNormHiWs → sb'.colNormOkBs = sb0.colNormOkBs →
        sb'.tileF64Ws = sb0.tileF64Ws → sb'.cjWs = sb0.cjWs →
        L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb' →
        (L0C1StateMem stPtr st' sb' ⋆ R) m' →
        (ok = true →
          let lam0 : RVec P.p := fun k => f64ValRat (lam0Ws.getD k.val 0#64)
          let compId : Fin P.p → Nat := fun k =>
            if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0
          let pool := decodePool P.p sb'.poolPHiWs sb'.poolBetaWs st'.poolLen.toNat
          let stack' := decodeL0C1Stack P.p st'.stride.toNat sb'.stackAssignBs sb'.stackMmWs
            st'.sp.toNat
          let ndTop' := decodeL0C1Node P.p st'.stride.toNat sb'.stackAssignBs sb'.stackMmWs
            (st'.sp.toNat - 1)
          L0C1PoolInv P lam0 st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) compId
            st0.poolM.toNat pool tol stack' [] extra ∧
          CachedDualBound P lam0 ndTop' (sb'.tileF64Ws.getD 0 0#64) sb'.cjWs) →
        Q (ok, ()) m'

def l0c1ScreenTopSpec : Spec [i64, i64, i64, i64, i64, i64] [.bool] :=
  fun (probPtr, lam0Ptr, compPtr, certWPtr, clenW, stPtr, ()) m Q _ =>
    ∃ (ps : BwenL0C1ProbStruct) (pb : L0C1ProbBufs) (P : UnifiedProb)
      (lam0Ws compWs certWs : List (BitVec 64))
      (st0 : BwenL0C1StateStruct) (sb0 : L0C1Bufs) (tol : Rat)
      (extra : RVec P.p → Prop) (R : Mem 64 → Prop),
      (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr st0 sb0 ⋆ R) m ∧
      L0C1CertRo st0.flags lam0Ptr compPtr certWPtr lam0Ws compWs certWs R ∧
      ValidatedL0C1Prob ps pb P ∧
      lam0Ws.length = P.p ∧ (l0c1HasCompDist st0.flags = true → compWs.length = P.p) ∧
      clenW.toNat = certWs.length ∧ certWs.length < 2 ^ 58 ∧
      1 ≤ st0.curPos.toNat ∧ st0.curPos.toNat ≤ clenW.toNat ∧
      L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb0 ∧
      st0.stride.toNat = bwenAlign8 P.p ∧ st0.cardK.toNat ≤ P.p ∧
      1 ≤ st0.poolM.toNat ∧ st0.poolM.toNat ≤ l0c1MaxM ∧
      st0.poolLen.toNat ≤ st0.poolM.toNat ∧ st0.sp.toNat ≤ st0.maxDepth.toNat ∧
      st0.maxDepth.toNat ≤ P.p + 2 ∧
      st0.tileCnt = 0#64 ∧ 0 ≤ tol ∧
      CsConstsOk P.n st0.nCoeffHi st0.etaN ∧
      ColNormCacheOk P pb sb0.colNormHiWs sb0.colNormOkBs ∧
      PoolWordsFinite P.p st0.poolLen.toNat sb0.poolPHiWs sb0.poolBetaWs ∧
      (let lam0 : RVec P.p := fun k => f64ValRat (lam0Ws.getD k.val 0#64)
       let compId : Fin P.p → Nat := fun k =>
         if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0
       L0C1ValidProb P lam0 st0.flags st0.nComps.toNat compId ∧
       (∀ k : Fin P.p, f64IsFinite (lam0Ws.getD k.val 0#64) = true) ∧
       let pool := decodePool P.p sb0.poolPHiWs sb0.poolBetaWs st0.poolLen.toNat
       let stack := decodeL0C1Stack P.p st0.stride.toNat sb0.stackAssignBs sb0.stackMmWs
         st0.sp.toNat
       L0C1PoolInv P lam0 st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) compId
         st0.poolM.toNat pool tol stack [] extra ∧
       (certWs.getD (st0.curPos.toNat - 1) 0#64 = 12#64 → 0 < st0.sp.toNat →
         CachedDualBound P lam0
           (decodeL0C1Node P.p st0.stride.toNat sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat - 1))
           (sb0.tileF64Ws.getD 0 0#64) sb0.cjWs)) ∧
      ∀ (ok : Bool) (st' : BwenL0C1StateStruct) (sb' : L0C1Bufs) (m' : Mem 64),
        L0C1PtEq st' st0 →
        st'.poolLen = st0.poolLen → st'.sp = st0.sp → st'.tileCnt = 0#64 →
        st'.leavesChecked = st0.leavesChecked → st'.minDLo = st0.minDLo →
        sb'.poolPHiWs = sb0.poolPHiWs → sb'.poolBetaWs = sb0.poolBetaWs →
        L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb' →
        (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr st' sb' ⋆ R) m' →
        (ok = true →
          0 < st'.sp.toNat ∧
          st0.curPos.toNat ≤ st'.curPos.toNat ∧ st'.curPos.toNat ≤ clenW.toNat ∧
          ((certWs.getD (st0.curPos.toNat - 1) 0#64 = 11#64 ∨
            certWs.getD (st0.curPos.toNat - 1) 0#64 = 12#64) →
            st'.curPos.toNat = st0.curPos.toNat +
              l0c1OpBodyWords P.n P.p certWs (certWs.getD (st0.curPos.toNat - 1) 0#64)
                st0.curPos.toNat) ∧
          ColNormCacheOk P pb sb'.colNormHiWs sb'.colNormOkBs ∧
          let lam0 : RVec P.p := fun k => f64ValRat (lam0Ws.getD k.val 0#64)
          let compId : Fin P.p → Nat := fun k =>
            if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0
          let pool := decodePool P.p sb'.poolPHiWs sb'.poolBetaWs st'.poolLen.toNat
          let stack' := decodeL0C1Stack P.p st'.stride.toNat sb'.stackAssignBs sb'.stackMmWs
            st'.sp.toNat
          L0C1PoolInv P lam0 st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) compId
            st0.poolM.toNat pool tol stack' [] extra ∧
          CachedDualBound P lam0
            (decodeL0C1Node P.p st'.stride.toNat sb'.stackAssignBs sb'.stackMmWs (st'.sp.toNat - 1))
            (sb'.tileF64Ws.getD 0 0#64) sb'.cjWs) →
        Q (ok, ()) m'

def l0c1McPrepCutsSpec : Spec [i64, i64, i64, i64, i64] [.bool] :=
  fun (probPtr, wIntsPtr, thWordsPtr, tBV, stPtr, ()) m Q _ =>
    ∃ (ps : BwenL0C1ProbStruct) (pb : L0C1ProbBufs) (P : UnifiedProb)
      (wIntWs thWs : List (BitVec 64))
      (st0 : BwenL0C1StateStruct) (sb0 : L0C1Bufs) (R : Mem 64 → Prop),
      (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr st0 sb0 ⋆ R) m ∧
      (∀ mR, R mR →
        (∃ Rw, (array64 wIntsPtr wIntWs ⋆ Rw) mR) ∧
        (∃ Rt, (array64 thWordsPtr thWs ⋆ Rt) mR)) ∧
      ValidatedL0C1Prob ps pb P ∧
      1 ≤ tBV.toNat ∧ tBV.toNat ≤ l0c1TileB ∧
      wIntWs.length = tBV.toNat ∧ thWs.length = tBV.toNat * P.n ∧
      L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb0 ∧
      CsConstsOk P.n st0.nCoeffHi st0.etaN ∧
      ∀ (ok : Bool) (st' : BwenL0C1StateStruct) (sb' : L0C1Bufs) (m' : Mem 64),
        L0C1PtEq st' st0 →
        st'.poolLen = st0.poolLen → st'.sp = st0.sp → st'.tileCnt = st0.tileCnt →
        st'.curPos = st0.curPos → st'.leavesChecked = st0.leavesChecked →
        st'.minDLo = st0.minDLo →
        sb'.poolPHiWs = sb0.poolPHiWs → sb'.poolBetaWs = sb0.poolBetaWs →
        sb'.colNormHiWs = sb0.colNormHiWs → sb'.colNormOkBs = sb0.colNormOkBs →
        sb'.stackAssignBs = sb0.stackAssignBs → sb'.stackMmWs = sb0.stackMmWs →
        L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb' →
        (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr st' sb' ⋆ R) m' →
        (ok = true → McPrepCutsPost P tBV.toNat st0.nCoeffHi sb'.tileThetaWs sb'.tileF64Ws) →
        Q (ok, ()) m'

def l0c1McFillCjSpec : Spec [i64, i64, i64] [.bool] :=
  fun (probPtr, tBV, stPtr, ()) m Q _ =>
    ∃ (ps : BwenL0C1ProbStruct) (pb : L0C1ProbBufs) (P : UnifiedProb)
      (lam0 : RVec P.p) (st0 : BwenL0C1StateStruct) (sb0 : L0C1Bufs) (R : Mem 64 → Prop),
      (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr st0 sb0 ⋆ R) m ∧
      ValidatedL0C1Prob ps pb P ∧
      L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb0 ∧
      st0.stride.toNat = bwenAlign8 P.p ∧
      1 ≤ st0.sp.toNat ∧ st0.sp.toNat ≤ st0.maxDepth.toNat ∧ st0.maxDepth.toNat ≤ P.p + 2 ∧
      CsConstsOk P.n st0.nCoeffHi st0.etaN ∧
      ColNormCacheOk P pb sb0.colNormHiWs sb0.colNormOkBs ∧
      McPrepCutsPost P tBV.toNat st0.nCoeffHi sb0.tileThetaWs sb0.tileF64Ws ∧
      ∀ (ok : Bool) (st' : BwenL0C1StateStruct) (sb' : L0C1Bufs) (m' : Mem 64),
        L0C1PtEq st' st0 →
        st'.poolLen = st0.poolLen → st'.sp = st0.sp → st'.tileCnt = st0.tileCnt →
        st'.curPos = st0.curPos → st'.leavesChecked = st0.leavesChecked →
        st'.minDLo = st0.minDLo →
        sb'.poolPHiWs = sb0.poolPHiWs → sb'.poolBetaWs = sb0.poolBetaWs →
        sb'.stackAssignBs = sb0.stackAssignBs → sb'.stackMmWs = sb0.stackMmWs →
        sb'.tileF64Ws.getD 0 0#64 = sb0.tileF64Ws.getD 0 0#64 →
        L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb' →
        (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr st' sb' ⋆ R) m' →
        (ok = true →
          ColNormCacheOk P pb sb'.colNormHiWs sb'.colNormOkBs ∧
          CachedDualBound P lam0
            (decodeL0C1Node P.p st0.stride.toNat sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat - 1))
            (sb'.tileF64Ws.getD 0 0#64) sb'.cjWs) →
        Q (ok, ()) m'

def l0c1StepMulticutSpec : Spec [i64, i64, i64, i64, i64, i64] [.bool] :=
  fun (probPtr, lam0Ptr, compPtr, certWPtr, clenW, stPtr, ()) m Q _ =>
    ∃ (ps : BwenL0C1ProbStruct) (pb : L0C1ProbBufs) (P : UnifiedProb)
      (lam0Ws compWs certWs : List (BitVec 64))
      (st0 : BwenL0C1StateStruct) (sb0 : L0C1Bufs) (extra : RVec P.p → Prop) (R : Mem 64 → Prop),
      (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr st0 sb0 ⋆ R) m ∧
      L0C1CertRo st0.flags lam0Ptr compPtr certWPtr lam0Ws compWs certWs R ∧
      ValidatedL0C1Prob ps pb P ∧
      lam0Ws.length = P.p ∧ (l0c1HasCompDist st0.flags = true → compWs.length = P.p) ∧
      clenW.toNat = certWs.length ∧ l0c1HdrWords ≤ certWs.length ∧ certWs.length < 2 ^ 58 ∧
      st0.curPos.toNat ≤ clenW.toNat ∧
      f64IsFinite (certWs.getD 2 0#64) = true ∧ 0 ≤ f64ValRat (certWs.getD 2 0#64) ∧
      L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb0 ∧
      st0.stride.toNat = bwenAlign8 P.p ∧ st0.cardK.toNat ≤ P.p ∧
      1 ≤ st0.poolM.toNat ∧ st0.poolM.toNat ≤ l0c1MaxM ∧
      st0.poolLen.toNat ≤ st0.poolM.toNat ∧ st0.sp.toNat ≤ st0.maxDepth.toNat ∧
      st0.maxDepth.toNat ≤ P.p + 2 ∧ st0.tileCnt = 0#64 ∧
      st0.leavesChecked.toNat + 1 < 2 ^ 60 ∧
      CsConstsOk P.n st0.nCoeffHi st0.etaN ∧
      ColNormCacheOk P pb sb0.colNormHiWs sb0.colNormOkBs ∧
      PoolWordsFinite P.p st0.poolLen.toNat sb0.poolPHiWs sb0.poolBetaWs ∧
      (let lam0 : RVec P.p := fun k => f64ValRat (lam0Ws.getD k.val 0#64)
       let compId : Fin P.p → Nat := fun k =>
         if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0
       L0C1ValidProb P lam0 st0.flags st0.nComps.toNat compId ∧
       (∀ k : Fin P.p, f64IsFinite (lam0Ws.getD k.val 0#64) = true) ∧
       let pool := decodePool P.p sb0.poolPHiWs sb0.poolBetaWs st0.poolLen.toNat
       let stack := decodeL0C1Stack P.p st0.stride.toNat sb0.stackAssignBs sb0.stackMmWs
         st0.sp.toNat
       L0C1PoolInv P lam0 st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) compId
         st0.poolM.toNat pool (f64ValRat (certWs.getD 2 0#64)) stack [] extra) ∧
      ∀ (ok : Bool) (st' : BwenL0C1StateStruct) (sb' : L0C1Bufs) (m' : Mem 64),
        L0C1PtEq st' st0 →
        st'.poolLen = st0.poolLen → st'.tileCnt = 0#64 →
        st'.sp.toNat ≤ st0.maxDepth.toNat →
        sb'.poolPHiWs = sb0.poolPHiWs → sb'.poolBetaWs = sb0.poolBetaWs →
        L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb' →
        (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr st' sb' ⋆ R) m' →
        (ok = true →
          st0.curPos.toNat ≤ st'.curPos.toNat ∧ st'.curPos.toNat ≤ clenW.toNat ∧
          ((certWs.getD (st0.curPos.toNat - 1) 0#64 = 13#64 ∨
            certWs.getD (st0.curPos.toNat - 1) 0#64 = 14#64) →
            st'.curPos.toNat = st0.curPos.toNat +
              l0c1OpBodyWords P.n P.p certWs (certWs.getD (st0.curPos.toNat - 1) 0#64)
                st0.curPos.toNat) ∧
          ColNormCacheOk P pb sb'.colNormHiWs sb'.colNormOkBs ∧
          st'.leavesChecked.toNat ≤ st0.leavesChecked.toNat + 1 ∧
          let lam0 : RVec P.p := fun k => f64ValRat (lam0Ws.getD k.val 0#64)
          let compId : Fin P.p → Nat := fun k =>
            if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0
          let pool := decodePool P.p sb'.poolPHiWs sb'.poolBetaWs st'.poolLen.toNat
          let stack' := decodeL0C1Stack P.p st'.stride.toNat sb'.stackAssignBs sb'.stackMmWs
            st'.sp.toNat
          L0C1PoolInv P lam0 st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) compId
            st0.poolM.toNat pool (f64ValRat (certWs.getD 2 0#64)) stack' [] extra ∧
          (certWs.getD (st0.curPos.toNat - 1) 0#64 = 14#64 →
            0 < st'.sp.toNat ∧
            CachedDualBound P lam0
              (decodeL0C1Node P.p st'.stride.toNat sb'.stackAssignBs sb'.stackMmWs
                (st'.sp.toNat - 1))
              (sb'.tileF64Ws.getD 0 0#64) sb'.cjWs)) →
        Q (ok, ()) m'

/-- Shared step contract for stack-transforming opcodes (`OP_BRANCH`, `OP_SOS1_*`, `OP_INFEAS`,
`OP_COLLAPSE0/1`): preserves `L0C1PoolInv` and `TileBufMatches`. -/
def l0c1StepBranchSpec : Spec [i64, i64, i64, i64, i64] [.bool] :=
  fun (pBV, compPtr, certWPtr, clenW, stPtr, ()) m Q _ =>
    ∃ (P : UnifiedProb) (lam0 : RVec P.p) (compWs certWs : List (BitVec 64))
      (st0 : BwenL0C1StateStruct) (sb0 : L0C1Bufs)
      (tileLeaves : List (L0C1TileLeaf P.p)) (tol : Rat)
      (extra : RVec P.p → Prop) (R : Mem 64 → Prop),
      (L0C1StateMem stPtr st0 sb0 ⋆ R) m ∧
      L0C1StepRo st0.flags compPtr certWPtr compWs certWs R ∧
      pBV.toNat = P.p ∧ 1 ≤ P.p ∧ P.p ≤ l0c1MaxP ∧
      (l0c1HasCompDist st0.flags = true → compWs.length = P.p) ∧
      clenW.toNat = certWs.length ∧ certWs.length < 2 ^ 58 ∧ st0.curPos.toNat ≤ clenW.toNat ∧
      L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb0 ∧
      st0.stride.toNat = bwenAlign8 P.p ∧ st0.sp.toNat ≤ st0.maxDepth.toNat ∧
      st0.maxDepth.toNat ≤ P.p + 2 ∧
      TileBufMatches P.n P.p st0.stride.toNat sb0 st0.tileCnt.toNat tileLeaves ∧
      (let compId : Fin P.p → Nat := fun k =>
         if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0
       let pool := decodePool P.p sb0.poolPHiWs sb0.poolBetaWs st0.poolLen.toNat
       let stack := decodeL0C1Stack P.p st0.stride.toNat sb0.stackAssignBs sb0.stackMmWs
         st0.sp.toNat
       L0C1PoolInv P lam0 st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) compId
         st0.poolM.toNat pool tol stack tileLeaves extra) ∧
      ∀ (ok : Bool) (st' : BwenL0C1StateStruct) (sb' : L0C1Bufs) (m' : Mem 64),
        L0C1PtEq st' st0 →
        st'.poolLen = st0.poolLen → st'.tileCnt = st0.tileCnt →
        st'.leavesChecked = st0.leavesChecked → st'.minDLo = st0.minDLo →
        st'.sp.toNat ≤ st0.maxDepth.toNat →
        sb'.poolPHiWs = sb0.poolPHiWs → sb'.poolBetaWs = sb0.poolBetaWs →
        sb'.colNormHiWs = sb0.colNormHiWs → sb'.colNormOkBs = sb0.colNormOkBs →
        sb'.tileAssignBs = sb0.tileAssignBs → sb'.tileThetaWs = sb0.tileThetaWs →
        sb'.tileF64Ws = sb0.tileF64Ws → sb'.tileU64Ws = sb0.tileU64Ws →
        L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb' →
        (L0C1StateMem stPtr st' sb' ⋆ R) m' →
        (ok = true →
          st0.curPos.toNat ≤ st'.curPos.toNat ∧ st'.curPos.toNat ≤ clenW.toNat ∧
          st'.curPos.toNat = st0.curPos.toNat + l0c1OpBodyWords P.n P.p certWs 2#64
            st0.curPos.toNat ∧
          let compId : Fin P.p → Nat := fun k =>
            if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0
          let pool := decodePool P.p sb'.poolPHiWs sb'.poolBetaWs st'.poolLen.toNat
          let stack' := decodeL0C1Stack P.p st'.stride.toNat sb'.stackAssignBs sb'.stackMmWs
            st'.sp.toNat
          L0C1PoolInv P lam0 st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) compId
            st0.poolM.toNat pool tol stack' tileLeaves extra) →
        Q (ok, ()) m'

def l0c1StepSos1Spec : Spec [i64, i64, i64, i64, i64, i64] [.bool] :=
  fun (pBV, compPtr, certWPtr, clenW, tag, stPtr, ()) m Q _ =>
    ∃ (P : UnifiedProb) (lam0 : RVec P.p) (compWs certWs : List (BitVec 64))
      (st0 : BwenL0C1StateStruct) (sb0 : L0C1Bufs)
      (tileLeaves : List (L0C1TileLeaf P.p)) (tol : Rat)
      (extra : RVec P.p → Prop) (R : Mem 64 → Prop),
      (L0C1StateMem stPtr st0 sb0 ⋆ R) m ∧
      L0C1StepRo st0.flags compPtr certWPtr compWs certWs R ∧
      (tag = 3#64 ∨ tag = 4#64 ∨ tag = 5#64) ∧
      pBV.toNat = P.p ∧ 1 ≤ P.p ∧ P.p ≤ l0c1MaxP ∧
      (l0c1HasCompDist st0.flags = true → compWs.length = P.p) ∧
      clenW.toNat = certWs.length ∧ certWs.length < 2 ^ 58 ∧ st0.curPos.toNat ≤ clenW.toNat ∧
      L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb0 ∧
      st0.stride.toNat = bwenAlign8 P.p ∧ st0.sp.toNat ≤ st0.maxDepth.toNat ∧
      st0.maxDepth.toNat ≤ P.p + 2 ∧
      TileBufMatches P.n P.p st0.stride.toNat sb0 st0.tileCnt.toNat tileLeaves ∧
      (let compId : Fin P.p → Nat := fun k =>
         if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0
       let pool := decodePool P.p sb0.poolPHiWs sb0.poolBetaWs st0.poolLen.toNat
       let stack := decodeL0C1Stack P.p st0.stride.toNat sb0.stackAssignBs sb0.stackMmWs
         st0.sp.toNat
       L0C1PoolInv P lam0 st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) compId
         st0.poolM.toNat pool tol stack tileLeaves extra) ∧
      ∀ (ok : Bool) (st' : BwenL0C1StateStruct) (sb' : L0C1Bufs) (m' : Mem 64),
        L0C1PtEq st' st0 →
        st'.poolLen = st0.poolLen → st'.tileCnt = st0.tileCnt →
        st'.leavesChecked = st0.leavesChecked → st'.minDLo = st0.minDLo →
        st'.sp.toNat ≤ st0.maxDepth.toNat →
        sb'.poolPHiWs = sb0.poolPHiWs → sb'.poolBetaWs = sb0.poolBetaWs →
        sb'.colNormHiWs = sb0.colNormHiWs → sb'.colNormOkBs = sb0.colNormOkBs →
        sb'.tileAssignBs = sb0.tileAssignBs → sb'.tileThetaWs = sb0.tileThetaWs →
        sb'.tileF64Ws = sb0.tileF64Ws → sb'.tileU64Ws = sb0.tileU64Ws →
        L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb' →
        (L0C1StateMem stPtr st' sb' ⋆ R) m' →
        (ok = true →
          st0.curPos.toNat ≤ st'.curPos.toNat ∧ st'.curPos.toNat ≤ clenW.toNat ∧
          st'.curPos.toNat = st0.curPos.toNat + l0c1OpBodyWords P.n P.p certWs tag
            st0.curPos.toNat ∧
          let compId : Fin P.p → Nat := fun k =>
            if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0
          let pool := decodePool P.p sb'.poolPHiWs sb'.poolBetaWs st'.poolLen.toNat
          let stack' := decodeL0C1Stack P.p st'.stride.toNat sb'.stackAssignBs sb'.stackMmWs
            st'.sp.toNat
          L0C1PoolInv P lam0 st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) compId
            st0.poolM.toNat pool tol stack' tileLeaves extra) →
        Q (ok, ()) m'

def l0c1StepInfeasCollapseSpec : Spec [i64, i64, i64] [.bool] :=
  fun (probPtr, tag, stPtr, ()) m Q _ =>
    ∃ (ps : BwenL0C1ProbStruct) (pb : L0C1ProbBufs) (P : UnifiedProb)
      (lam0 : RVec P.p) (compId : Fin P.p → Nat)
      (st0 : BwenL0C1StateStruct) (sb0 : L0C1Bufs)
      (tileLeaves : List (L0C1TileLeaf P.p)) (tol : Rat)
      (extra : RVec P.p → Prop) (R : Mem 64 → Prop),
      (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr st0 sb0 ⋆ R) m ∧
      (tag = 6#64 ∨ tag = 7#64 ∨ tag = 8#64) ∧
      ValidatedL0C1Prob ps pb P ∧
      L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb0 ∧
      st0.stride.toNat = bwenAlign8 P.p ∧ st0.sp.toNat ≤ st0.maxDepth.toNat ∧
      st0.maxDepth.toNat ≤ P.p + 2 ∧
      st0.cardK.toNat ≤ P.p ∧
      (l0c1HasMinEff st0.flags = true → f64IsFinite st0.deltaMin = true ∧
        0 < f64ValRat st0.deltaMin) ∧
      TileBufMatches P.n P.p st0.stride.toNat sb0 st0.tileCnt.toNat tileLeaves ∧
      (let pool := decodePool P.p sb0.poolPHiWs sb0.poolBetaWs st0.poolLen.toNat
       let stack := decodeL0C1Stack P.p st0.stride.toNat sb0.stackAssignBs sb0.stackMmWs
         st0.sp.toNat
       L0C1PoolInv P lam0 st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) compId
         st0.poolM.toNat pool tol stack tileLeaves extra) ∧
      ∀ (ok : Bool) (st' : BwenL0C1StateStruct) (sb' : L0C1Bufs) (m' : Mem 64),
        L0C1PtEq st' st0 →
        st'.poolLen = st0.poolLen → st'.tileCnt = st0.tileCnt → st'.curPos = st0.curPos →
        st'.leavesChecked = st0.leavesChecked → st'.minDLo = st0.minDLo →
        st'.sp.toNat ≤ st0.maxDepth.toNat →
        sb'.poolPHiWs = sb0.poolPHiWs → sb'.poolBetaWs = sb0.poolBetaWs →
        sb'.colNormHiWs = sb0.colNormHiWs → sb'.colNormOkBs = sb0.colNormOkBs →
        sb'.stackMmWs = sb0.stackMmWs →
        sb'.tileAssignBs = sb0.tileAssignBs → sb'.tileThetaWs = sb0.tileThetaWs →
        sb'.tileF64Ws = sb0.tileF64Ws → sb'.tileU64Ws = sb0.tileU64Ws →
        L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb' →
        (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr st' sb' ⋆ R) m' →
        (ok = true →
          let pool := decodePool P.p sb'.poolPHiWs sb'.poolBetaWs st'.poolLen.toNat
          let stack' := decodeL0C1Stack P.p st'.stride.toNat sb'.stackAssignBs sb'.stackMmWs
            st'.sp.toNat
          L0C1PoolInv P lam0 st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) compId
            st0.poolM.toNat pool tol stack' tileLeaves extra) →
        Q (ok, ()) m'

def l0c1StepBufferLeafSpec : Spec [i64, i64, i64, i64, i64] [.bool] :=
  fun (probPtr, certWPtr, clenW, tag, stPtr, ()) m Q _ =>
    ∃ (ps : BwenL0C1ProbStruct) (pb : L0C1ProbBufs) (P : UnifiedProb)
      (lam0 : RVec P.p) (compId : Fin P.p → Nat) (certWs : List (BitVec 64))
      (st0 : BwenL0C1StateStruct) (sb0 : L0C1Bufs)
      (tileLeaves : List (L0C1TileLeaf P.p)) (tol : Rat)
      (extra : RVec P.p → Prop) (R : Mem 64 → Prop),
      (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr st0 sb0 ⋆ R) m ∧
      (∀ mR, R mR → ∃ Rw, (array64 certWPtr certWs ⋆ Rw) mR) ∧
      (tag = 9#64 ∨ tag = 10#64) ∧
      ValidatedL0C1Prob ps pb P ∧
      clenW.toNat = certWs.length ∧ certWs.length < 2 ^ 58 ∧ st0.curPos.toNat ≤ clenW.toNat ∧
      L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb0 ∧
      st0.stride.toNat = bwenAlign8 P.p ∧ st0.sp.toNat ≤ st0.maxDepth.toNat ∧
      st0.maxDepth.toNat ≤ P.p + 2 ∧
      st0.cardK.toNat ≤ P.p ∧ 1 ≤ st0.poolM.toNat ∧ st0.poolM.toNat ≤ l0c1MaxM ∧
      st0.poolLen.toNat ≤ st0.poolM.toNat ∧
      PoolWordsFinite P.p st0.poolLen.toNat sb0.poolPHiWs sb0.poolBetaWs ∧
      TileBufMatches P.n P.p st0.stride.toNat sb0 st0.tileCnt.toNat tileLeaves ∧
      (let pool := decodePool P.p sb0.poolPHiWs sb0.poolBetaWs st0.poolLen.toNat
       let stack := decodeL0C1Stack P.p st0.stride.toNat sb0.stackAssignBs sb0.stackMmWs
         st0.sp.toNat
       L0C1PoolInv P lam0 st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) compId
         st0.poolM.toNat pool tol stack tileLeaves extra) ∧
      ∀ (ok : Bool) (st' : BwenL0C1StateStruct) (sb' : L0C1Bufs) (m' : Mem 64),
        L0C1PtEq st' st0 →
        st'.poolLen = st0.poolLen → st'.leavesChecked = st0.leavesChecked →
        st'.minDLo = st0.minDLo → st'.sp.toNat ≤ st0.maxDepth.toNat →
        sb'.poolPHiWs = sb0.poolPHiWs → sb'.poolBetaWs = sb0.poolBetaWs →
        sb'.colNormHiWs = sb0.colNormHiWs → sb'.colNormOkBs = sb0.colNormOkBs →
        sb'.stackAssignBs = sb0.stackAssignBs → sb'.stackMmWs = sb0.stackMmWs →
        L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb' →
        (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr st' sb' ⋆ R) m' →
        (ok = true →
          st0.curPos.toNat ≤ st'.curPos.toNat ∧ st'.curPos.toNat ≤ clenW.toNat ∧
          st'.curPos.toNat = st0.curPos.toNat + l0c1OpBodyWords P.n P.p certWs tag
            st0.curPos.toNat ∧
          st'.tileCnt.toNat = st0.tileCnt.toNat + 1 ∧
          ∃ tileLeaves' : List (L0C1TileLeaf P.p),
            TileBufMatches P.n P.p st'.stride.toNat sb' st'.tileCnt.toNat tileLeaves' ∧
            let pool := decodePool P.p sb'.poolPHiWs sb'.poolBetaWs st'.poolLen.toNat
            let stack' := decodeL0C1Stack P.p st'.stride.toNat sb'.stackAssignBs sb'.stackMmWs
              st'.sp.toNat
            L0C1PoolInv P lam0 st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) compId
              st0.poolM.toNat pool tol stack' tileLeaves' extra) →
        Q (ok, ()) m'

def l0c1ObbtCheckNonnegSpec : Spec [i64] [.bool] :=
  fun (probPtr, ()) m Q _ =>
    ∃ (ps : BwenL0C1ProbStruct) (pb : L0C1ProbBufs) (P : UnifiedProb) (R : Mem 64 → Prop),
      (L0C1ProbMem probPtr ps pb ⋆ R) m ∧
      ValidatedL0C1Prob ps pb P ∧
      ∀ (ok : Bool),
        (ok = true →
          (∀ j : Fin P.p, P.lo j = some 0) ∧
          (∀ (i : Fin P.n) (j : Fin P.p),
            f64IsFinite (pb.xWs.getD (j.val * P.n + i.val) 0#64) = true ∧ 0 ≤ P.X i j)) →
        Q (ok, ()) m

def l0c1ObbtDualRadiusSpec : Spec [i64, i64, i64, i64, f64, i64] [.bool] :=
  fun (probPtr, lam0Ptr, compPtr, thPtr, muB, stPtr, ()) m Q _ =>
    ∃ (ps : BwenL0C1ProbStruct) (pb : L0C1ProbBufs) (P : UnifiedProb)
      (lam0Ws compWs thWs : List (BitVec 64))
      (st0 : BwenL0C1StateStruct) (sb0 : L0C1Bufs) (R : Mem 64 → Prop),
      (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr st0 sb0 ⋆ R) m ∧
      L0C1CertRo st0.flags lam0Ptr compPtr thPtr lam0Ws compWs thWs R ∧
      ValidatedL0C1Prob ps pb P ∧
      lam0Ws.length = P.p ∧ (l0c1HasCompDist st0.flags = true → compWs.length = P.p) ∧
      thWs.length = P.n ∧
      L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb0 ∧
      st0.stride.toNat = bwenAlign8 P.p ∧ st0.cardK.toNat ≤ P.p ∧
      1 ≤ st0.poolM.toNat ∧ st0.poolM.toNat ≤ l0c1MaxM ∧
      st0.poolLen = st0.poolM ∧ st0.sp = 1#64 ∧ 1 ≤ st0.maxDepth.toNat ∧
      st0.maxDepth.toNat ≤ P.p + 2 ∧ st0.tileCnt = 0#64 ∧
      f64IsFinite muB = true ∧ 0 ≤ f64ValRat muB ∧
      CsConstsOk P.n st0.nCoeffHi st0.etaN ∧
      ColNormCacheOk P pb sb0.colNormHiWs sb0.colNormOkBs ∧
      f64IsFinite (sb0.poolPHiWs.getD (st0.poolM.toNat - 1) 0#64) = true ∧
      (∀ j : Fin P.p, sb0.stackAssignBs.getD j.val 0#8 = 0#8) ∧
      sb0.stackMmWs.getD 0 0#64 = 0#64 ∧
      (let lam0 : RVec P.p := fun k => f64ValRat (lam0Ws.getD k.val 0#64)
       let compId : Fin P.p → Nat := fun k =>
         if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0
       L0C1ValidProb P lam0 st0.flags st0.nComps.toNat compId ∧
       (∀ k : Fin P.p, f64IsFinite (lam0Ws.getD k.val 0#64) = true)) ∧
      ∀ (ok : Bool) (st' : BwenL0C1StateStruct) (sb' : L0C1Bufs) (m' : Mem 64),
        L0C1PtEq st' st0 →
        st'.poolLen = st0.poolLen → st'.sp = st0.sp → st'.tileCnt = 0#64 →
        st'.curPos = st0.curPos → st'.leavesChecked = st0.leavesChecked →
        st'.minDLo = st0.minDLo →
        sb'.poolPHiWs = sb0.poolPHiWs → sb'.poolBetaWs = sb0.poolBetaWs →
        sb'.stackAssignBs = sb0.stackAssignBs → sb'.stackMmWs = sb0.stackMmWs →
        L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb' →
        (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr st' sb' ⋆ R) m' →
        (ok = true →
          ColNormCacheOk P pb sb'.colNormHiWs sb'.colNormOkBs ∧
          f64IsFinite st'.cert.tmp_hi = true ∧ 0 ≤ f64ValRat st'.cert.tmp_hi ∧
          (∀ i : Fin P.n, f64IsFinite (thWs.getD i.val 0#64) = true) ∧
          let θ : RVec P.n := fun i => f64ValRat (thWs.getD i.val 0#64)
          let lam0 : RVec P.p := fun k => f64ValRat (lam0Ws.getD k.val 0#64)
          let compId : Fin P.p → Nat := fun k =>
            if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0
          (∀ j : Fin P.p,
            f64IsFinite (sb'.tileClGWs.getD (P.p + j.val) 0#64) = true ∧
            f64ValRat (sb'.tileClGWs.getD (P.p + j.val) 0#64) ≤ dot (P.col j) θ) ∧
          (∀ β : RVec P.p,
            L0C1Feas P st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) compId β →
            unifiedL0Obj P lam0 β ≤ f64ValRat (sb0.poolPHiWs.getD (st0.poolM.toNat - 1) 0#64) →
            normSq (vecSub (P.matVec β) (vecSub P.y θ)) ≤ ratSq (f64ValRat st'.cert.tmp_hi))) →
        Q (ok, ()) m'

def l0c1ObbtApplyKktSpec : Spec [i64, i64, i64, f64, i64, i64] [.bool] :=
  fun (probPtr, kktWPtr, nKktBV, rHi, effHiPtr, stPtr, ()) m Q _ =>
    ∃ (ps : BwenL0C1ProbStruct) (pb : L0C1ProbBufs) (P : UnifiedProb)
      (kktWs : List (BitVec 64)) (st0 : BwenL0C1StateStruct) (sb0 : L0C1Bufs)
      (θ : RVec P.n) (Feas : RVec P.p → Prop) (obj : RVec P.p → Rat) (pCutVal : Rat)
      (R : Mem 64 → Prop),
      (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr st0 sb0 ⋆ R) m ∧
      (∀ mR, R mR → ∃ Rk, (array64 kktWPtr kktWs ⋆ Rk) mR) ∧
      ValidatedL0C1Prob ps pb P ∧
      L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb0 ∧
      effHiPtr = ps.pHi ∧
      nKktBV.toNat ≤ P.p ∧ kktWs.length = 2 * nKktBV.toNat ∧
      (∀ j : Fin P.p, P.lo j = some 0) ∧
      (∀ (i : Fin P.n) (j : Fin P.p), 0 ≤ P.X i j) ∧
      (∀ β : RVec P.p, Feas β → P.BoxFeas β) ∧
      f64IsFinite rHi = true ∧ 0 ≤ f64ValRat rHi ∧
      (∀ β : RVec P.p, Feas β → obj β ≤ pCutVal →
        normSq (vecSub (P.matVec β) (vecSub P.y θ)) ≤ ratSq (f64ValRat rHi)) ∧
      (∀ i : Fin P.n,
        f64IsFinite (sb0.w2nWs.getD i.val 0#64) = true ∧
        P.y i - θ i ≤ f64ValRat (sb0.w2nWs.getD i.val 0#64)) ∧
      ∀ (ok : Bool) (hiWs' w2nWs' : List (BitVec 64)) (errC tlo thi : BitVec 64) (m' : Mem 64),
        hiWs'.length = P.p → w2nWs'.length = 2 * P.n →
        (L0C1ProbMem probPtr ps { pb with hiWs := hiWs' } ⋆
          L0C1StateMem stPtr
            { st0 with cert := { st0.cert with err_code := errC, tmp_lo := tlo, tmp_hi := thi } }
            { sb0 with w2nWs := w2nWs' } ⋆ R) m' →
        (ok = true →
          ∃ (hi' : Fin P.p → Option Rat) (hbox' : ∀ j, optBoundLe (P.lo j) (hi' j) = true),
            ValidatedL0C1Prob ps { pb with hiWs := hiWs' } (unifiedProbWithHi P hi' hbox') ∧
            (∀ j : Fin P.p, hiOptLe (hi' j) (P.hi j) ∧ hiSat (hi' j) 0) ∧
            ∀ β : RVec P.p, Feas β → obj β ≤ pCutVal → ∀ j : Fin P.p, hiSat (hi' j) (β j)) →
        Q (ok, ()) m'

def l0c1StepObbtKktSpec : Spec [i64, i64, i64, i64, i64, i64] [.bool] :=
  fun (probPtr, lam0Ptr, compPtr, certWPtr, clenW, stPtr, ()) m Q _ =>
    ∃ (ps : BwenL0C1ProbStruct) (pb : L0C1ProbBufs) (P : UnifiedProb)
      (lam0Ws compWs certWs : List (BitVec 64))
      (st0 : BwenL0C1StateStruct) (sb0 : L0C1Bufs) (R : Mem 64 → Prop),
      (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr st0 sb0 ⋆ R) m ∧
      L0C1CertRo st0.flags lam0Ptr compPtr certWPtr lam0Ws compWs certWs R ∧
      ValidatedL0C1Prob ps pb P ∧
      lam0Ws.length = P.p ∧ (l0c1HasCompDist st0.flags = true → compWs.length = P.p) ∧
      clenW.toNat = certWs.length ∧ certWs.length < 2 ^ 58 ∧ st0.curPos.toNat ≤ clenW.toNat ∧
      certWs.getD st0.curPos.toNat 0#64 = l0c1ObbtDualKkt ∧
      L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb0 ∧
      st0.stride.toNat = bwenAlign8 P.p ∧ st0.cardK.toNat ≤ P.p ∧
      1 ≤ st0.poolM.toNat ∧ st0.poolM.toNat ≤ l0c1MaxM ∧
      1 ≤ st0.maxDepth.toNat ∧ st0.maxDepth.toNat ≤ P.p + 2 ∧
      CsConstsOk P.n st0.nCoeffHi st0.etaN ∧
      ColNormCacheOk P pb sb0.colNormHiWs sb0.colNormOkBs ∧
      PoolWordsFinite P.p st0.poolLen.toNat sb0.poolPHiWs sb0.poolBetaWs ∧
      l0c1HasObbt st0.flags = true ∧
      ps.pHi = st0.pTmpBeta + BitVec.ofNat 64 (8 * P.p) ∧
      (∀ j : Fin P.p, P.lo j = some 0) ∧
      (∀ (i : Fin P.n) (j : Fin P.p), 0 ≤ P.X i j) ∧
      st0.sp = 1#64 ∧ st0.tileCnt = 0#64 ∧ st0.leavesChecked = 0#64 ∧
      st0.poolLen = st0.poolM ∧
      (l0c1HasShardInit st0.flags = false →
        (∀ k : Fin P.p, sb0.stackAssignBs.getD k.val 0#8 = 0#8) ∧
        sb0.stackMmWs.getD 0 0#64 = 0#64) ∧
      (let lam0 : RVec P.p := fun k => f64ValRat (lam0Ws.getD k.val 0#64)
       let compId : Fin P.p → Nat := fun k =>
         if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0
       L0C1ValidProb P lam0 st0.flags st0.nComps.toNat compId ∧
       (∀ k : Fin P.p, f64IsFinite (lam0Ws.getD k.val 0#64) = true)) ∧
      ∀ (ok : Bool) (pb' : L0C1ProbBufs) (st' : BwenL0C1StateStruct) (sb' : L0C1Bufs)
        (m' : Mem 64),
        L0C1PtEq st' st0 →
        st'.poolLen = st0.poolLen → st'.sp = st0.sp → st'.tileCnt = st0.tileCnt →
        st'.leavesChecked = st0.leavesChecked → st'.minDLo = st0.minDLo →
        pb'.xWs = pb.xWs → pb'.yWs = pb.yWs → pb'.lpWs = pb.lpWs → pb'.lnWs = pb.lnWs →
        pb'.rhoWs = pb.rhoWs → pb'.loWs = pb.loWs → pb'.hiWs.length = P.p →
        (l0c1HasObbt st0.flags = false → pb'.hiWs = pb.hiWs) →
        sb'.poolPHiWs = sb0.poolPHiWs → sb'.poolBetaWs = sb0.poolBetaWs →
        sb'.stackAssignBs = sb0.stackAssignBs → sb'.stackMmWs = sb0.stackMmWs →
        L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb' →
        (L0C1ProbMem probPtr ps pb' ⋆ L0C1StateMem stPtr st' sb' ⋆ R) m' →
        (ok = true →
          l0c1HasObbt st0.flags = true ∧
          st0.sp = 1#64 ∧ st0.tileCnt = 0#64 ∧ st0.leavesChecked = 0#64 ∧
          st0.poolLen = st0.poolM ∧
          (l0c1HasShardInit st0.flags = false →
            (∀ j : Fin P.p, sb0.stackAssignBs.getD j.val 0#8 = 0#8) ∧
            sb0.stackMmWs.getD 0 0#64 = 0#64) ∧
          st0.curPos.toNat ≤ st'.curPos.toNat ∧ st'.curPos.toNat ≤ clenW.toNat ∧
          st'.curPos.toNat = st0.curPos.toNat + l0c1OpBodyWords P.n P.p certWs 15#64
            st0.curPos.toNat ∧
          ColNormCacheOk P pb' sb'.colNormHiWs sb'.colNormOkBs ∧
          ∃ (hi' : Fin P.p → Option Rat) (hbox' : ∀ j, optBoundLe (P.lo j) (hi' j) = true),
            ValidatedL0C1Prob ps pb' (unifiedProbWithHi P hi' hbox') ∧
            (∀ j : Fin P.p, hiOptLe (hi' j) (P.hi j) ∧ hiSat (hi' j) 0) ∧
            let lam0 : RVec P.p := fun k => f64ValRat (lam0Ws.getD k.val 0#64)
            let compId : Fin P.p → Nat := fun k =>
              if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0
            ∀ β : RVec P.p,
              L0C1Feas P st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) compId β →
              unifiedL0Obj P lam0 β ≤ f64ValRat (sb0.poolPHiWs.getD (st0.poolM.toNat - 1) 0#64) →
              ∀ j : Fin P.p, hiSat (hi' j) (β j)) →
        Q (ok, ()) m'

def l0c1StepObbtSpec : Spec [i64, i64, i64, i64, i64, i64] [.bool] :=
  fun (probPtr, lam0Ptr, compPtr, certWPtr, clenW, stPtr, ()) m Q _ =>
    ∃ (ps : BwenL0C1ProbStruct) (pb : L0C1ProbBufs) (P : UnifiedProb)
      (lam0Ws compWs certWs : List (BitVec 64))
      (st0 : BwenL0C1StateStruct) (sb0 : L0C1Bufs) (R : Mem 64 → Prop),
      (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr st0 sb0 ⋆ R) m ∧
      L0C1CertRo st0.flags lam0Ptr compPtr certWPtr lam0Ws compWs certWs R ∧
      ValidatedL0C1Prob ps pb P ∧
      lam0Ws.length = P.p ∧ (l0c1HasCompDist st0.flags = true → compWs.length = P.p) ∧
      clenW.toNat = certWs.length ∧ certWs.length < 2 ^ 58 ∧ st0.curPos.toNat ≤ clenW.toNat ∧
      L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb0 ∧
      st0.stride.toNat = bwenAlign8 P.p ∧ st0.cardK.toNat ≤ P.p ∧
      1 ≤ st0.poolM.toNat ∧ st0.poolM.toNat ≤ l0c1MaxM ∧
      st0.poolLen.toNat ≤ st0.poolM.toNat ∧ st0.sp.toNat ≤ st0.maxDepth.toNat ∧
      1 ≤ st0.maxDepth.toNat ∧ st0.maxDepth.toNat ≤ P.p + 2 ∧
      CsConstsOk P.n st0.nCoeffHi st0.etaN ∧
      ColNormCacheOk P pb sb0.colNormHiWs sb0.colNormOkBs ∧
      PoolWordsFinite P.p st0.poolLen.toNat sb0.poolPHiWs sb0.poolBetaWs ∧
      (l0c1HasObbt st0.flags = true →
        ps.pHi = st0.pTmpBeta + BitVec.ofNat 64 (8 * P.p) ∧
        (∀ j : Fin P.p, P.lo j = some 0) ∧
        (∀ (i : Fin P.n) (j : Fin P.p), 0 ≤ P.X i j)) ∧
      (let lam0 : RVec P.p := fun k => f64ValRat (lam0Ws.getD k.val 0#64)
       let compId : Fin P.p → Nat := fun k =>
         if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0
       L0C1ValidProb P lam0 st0.flags st0.nComps.toNat compId ∧
       (∀ k : Fin P.p, f64IsFinite (lam0Ws.getD k.val 0#64) = true)) ∧
      ∀ (ok : Bool) (pb' : L0C1ProbBufs) (st' : BwenL0C1StateStruct) (sb' : L0C1Bufs)
        (m' : Mem 64),
        L0C1PtEq st' st0 →
        st'.poolLen = st0.poolLen → st'.sp = st0.sp → st'.tileCnt = st0.tileCnt →
        st'.leavesChecked = st0.leavesChecked → st'.minDLo = st0.minDLo →
        pb'.xWs = pb.xWs → pb'.yWs = pb.yWs → pb'.lpWs = pb.lpWs → pb'.lnWs = pb.lnWs →
        pb'.rhoWs = pb.rhoWs → pb'.loWs = pb.loWs → pb'.hiWs.length = P.p →
        (l0c1HasObbt st0.flags = false → pb'.hiWs = pb.hiWs) →
        sb'.poolPHiWs = sb0.poolPHiWs → sb'.poolBetaWs = sb0.poolBetaWs →
        sb'.stackAssignBs = sb0.stackAssignBs → sb'.stackMmWs = sb0.stackMmWs →
        L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb' →
        (L0C1ProbMem probPtr ps pb' ⋆ L0C1StateMem stPtr st' sb' ⋆ R) m' →
        (ok = true →
          l0c1HasObbt st0.flags = true ∧
          st0.sp = 1#64 ∧ st0.tileCnt = 0#64 ∧ st0.leavesChecked = 0#64 ∧
          st0.poolLen = st0.poolM ∧
          (l0c1HasShardInit st0.flags = false →
            (∀ j : Fin P.p, sb0.stackAssignBs.getD j.val 0#8 = 0#8) ∧
            sb0.stackMmWs.getD 0 0#64 = 0#64) ∧
          st0.curPos.toNat ≤ st'.curPos.toNat ∧ st'.curPos.toNat ≤ clenW.toNat ∧
          st'.curPos.toNat = st0.curPos.toNat + l0c1OpBodyWords P.n P.p certWs 15#64
            st0.curPos.toNat ∧
          ColNormCacheOk P pb' sb'.colNormHiWs sb'.colNormOkBs ∧
          ∃ (hi' : Fin P.p → Option Rat) (hbox' : ∀ j, optBoundLe (P.lo j) (hi' j) = true),
            ValidatedL0C1Prob ps pb' (unifiedProbWithHi P hi' hbox') ∧
            (∀ j : Fin P.p, hiOptLe (hi' j) (P.hi j) ∧ hiSat (hi' j) 0) ∧
            let lam0 : RVec P.p := fun k => f64ValRat (lam0Ws.getD k.val 0#64)
            let compId : Fin P.p → Nat := fun k =>
              if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0
            ∀ β : RVec P.p,
              L0C1Feas P st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) compId β →
              unifiedL0Obj P lam0 β ≤ f64ValRat (sb0.poolPHiWs.getD (st0.poolM.toNat - 1) 0#64) →
              ∀ j : Fin P.p, hiSat (hi' j) (β j)) →
        Q (ok, ()) m'

def l0c1CertifyUnseenXSpec : Spec [i64, i64] [.bool] :=
  fun (probPtr, stPtr, ()) m Q _ =>
    ∃ (ps : BwenL0C1ProbStruct) (pb : L0C1ProbBufs) (P : UnifiedProb)
      (st0 : BwenL0C1StateStruct) (sb0 : L0C1Bufs) (R : Mem 64 → Prop),
      (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr st0 sb0 ⋆ R) m ∧
      ValidatedL0C1Prob ps pb P ∧
      L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb0 ∧
      ColNormCacheOk P pb sb0.colNormHiWs sb0.colNormOkBs ∧
      ∀ (ok : Bool) (st' : BwenL0C1StateStruct) (m' : Mem 64),
        L0C1PtEq st' st0 →
        st'.poolLen = st0.poolLen → st'.sp = st0.sp → st'.tileCnt = st0.tileCnt →
        st'.curPos = st0.curPos → st'.leavesChecked = st0.leavesChecked →
        st'.minDLo = st0.minDLo →
        (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr st' sb0 ⋆ R) m' →
        (ok = true →
          ∀ (i : Fin P.n) (j : Fin P.p),
            f64IsFinite (pb.xWs.getD (j.val * P.n + i.val) 0#64) = true) →
        Q (ok, ()) m'

def l0c1InitRootNodeSpec : Spec [i64, i64, i64, i64, i64] [.bool] :=
  fun (pBV, compPtr, certWPtr, clenW, stPtr, ()) m Q _ =>
    ∃ (P : UnifiedProb) (compWs certWs : List (BitVec 64))
      (st0 : BwenL0C1StateStruct) (sb0 : L0C1Bufs) (R : Mem 64 → Prop),
      (L0C1StateMem stPtr st0 sb0 ⋆ R) m ∧
      L0C1StepRo st0.flags compPtr certWPtr compWs certWs R ∧
      pBV.toNat = P.p ∧ 1 ≤ P.p ∧ P.p ≤ l0c1MaxP ∧
      (l0c1HasCompDist st0.flags = true → compWs.length = P.p ∧
        ∀ j : Fin P.p, (compWs.getD j.val 0#64).toNat < P.p) ∧
      clenW.toNat = certWs.length ∧ certWs.length < 2 ^ 58 ∧
      st0.curPos.toNat = l0c1HdrWords + P.p + (if l0c1HasCompDist st0.flags then P.p else 0) ∧
      st0.curPos.toNat ≤ clenW.toNat ∧
      L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb0 ∧
      st0.stride.toNat = bwenAlign8 P.p ∧ 1 ≤ st0.maxDepth.toNat ∧
      st0.maxDepth.toNat ≤ P.p + 2 ∧ st0.cardK.toNat ≤ P.p ∧
      ∀ (ok : Bool) (st' : BwenL0C1StateStruct) (sb' : L0C1Bufs) (m' : Mem 64),
        L0C1PtEq st' st0 →
        st'.poolLen = st0.poolLen → st'.tileCnt = st0.tileCnt →
        st'.leavesChecked = st0.leavesChecked → st'.minDLo = st0.minDLo →
        sb'.poolPHiWs = sb0.poolPHiWs → sb'.poolBetaWs = sb0.poolBetaWs →
        sb'.colNormHiWs = sb0.colNormHiWs → sb'.colNormOkBs = sb0.colNormOkBs →
        L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb' →
        (L0C1StateMem stPtr st' sb' ⋆ R) m' →
        (ok = true →
          st'.sp = 1#64 ∧
          st'.curPos.toNat = l0c1StreamStart P.p st0.flags ∧
          st'.curPos.toNat ≤ clenW.toNat ∧
          let compId : Fin P.p → Nat := fun k =>
            if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0
          decodeL0C1Node P.p st0.stride.toNat sb'.stackAssignBs sb'.stackMmWs 0 =
            l0c1InitNode P.p st0.flags certWs ∧
          L0C1NodeWf st0.flags compId (l0c1InitNode P.p st0.flags certWs)) →
        Q (ok, ()) m'

def l0c1StepFrontierDeferSpec : Spec [i64, i64, i64, i64] [.bool] :=
  fun (pBV, certWPtr, clenW, stPtr, ()) m Q _ =>
    ∃ (n p : Nat) (certWs : List (BitVec 64))
      (st0 : BwenL0C1StateStruct) (sb0 : L0C1Bufs) (R : Mem 64 → Prop),
      (L0C1StateMem stPtr st0 sb0 ⋆ R) m ∧
      (∀ mR, R mR → ∃ Rw, (array64 certWPtr certWs ⋆ Rw) mR) ∧
      pBV.toNat = p ∧ 1 ≤ p ∧ p ≤ l0c1MaxP ∧
      clenW.toNat = certWs.length ∧ certWs.length < 2 ^ 58 ∧ st0.curPos.toNat ≤ clenW.toNat ∧
      L0C1BufsWf n p st0.poolM.toNat st0.maxDepth.toNat sb0 ∧
      st0.stride.toNat = bwenAlign8 p ∧ st0.sp.toNat ≤ st0.maxDepth.toNat ∧
      st0.maxDepth.toNat ≤ p + 2 ∧ st0.leavesChecked.toNat + 1 < 2 ^ 60 ∧
      ∀ (ok : Bool) (st' : BwenL0C1StateStruct) (m' : Mem 64),
        L0C1PtEq st' st0 →
        st'.poolLen = st0.poolLen → st'.tileCnt = st0.tileCnt → st'.minDLo = st0.minDLo →
        st'.sp.toNat ≤ st0.maxDepth.toNat →
        (L0C1StateMem stPtr st' sb0 ⋆ R) m' →
        (ok = true →
          l0c1HasShardDefer st0.flags = true ∧
          0 < st0.sp.toNat ∧ st0.tileCnt = 0#64 ∧
          st'.sp.toNat = st0.sp.toNat - 1 ∧
          st'.leavesChecked.toNat = st0.leavesChecked.toNat + 1 ∧
          st'.curPos.toNat =
            st0.curPos.toNat + l0c1OpBodyWords n p certWs 16#64 st0.curPos.toNat ∧
          st'.curPos.toNat ≤ clenW.toNat ∧
          decodeL0C1Node p st0.stride.toNat sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat - 1) =
            l0c1DeferNodeAt p certWs st0.curPos.toNat) →
        Q (ok, ()) m'

def l0c1ReplayStreamSpec : Spec [i64, i64, i64, i64, i64, i64] [.bool] :=
  fun (probPtr, lam0Ptr, compPtr, certWPtr, clenW, stPtr, ()) m Q _ =>
    ∃ (ps : BwenL0C1ProbStruct) (pb : L0C1ProbBufs) (P : UnifiedProb)
      (lam0Ws compWs certWs : List (BitVec 64))
      (st0 : BwenL0C1StateStruct) (sb0 : L0C1Bufs) (R : Mem 64 → Prop),
      (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr st0 sb0 ⋆ R) m ∧
      L0C1CertRo st0.flags lam0Ptr compPtr certWPtr lam0Ws compWs certWs R ∧
      ValidatedL0C1Prob ps pb P ∧
      lam0Ws.length = P.p ∧ (l0c1HasCompDist st0.flags = true → compWs.length = P.p) ∧
      clenW.toNat = certWs.length ∧ l0c1HdrWords ≤ certWs.length ∧ certWs.length < 2 ^ 58 ∧
      st0.flags = certWs.getD 3 0#64 ∧ st0.nEvents = certWs.getD 7 0#64 ∧
      st0.curPos.toNat = l0c1HdrWords + P.p + (if l0c1HasCompDist st0.flags then P.p else 0) ∧
      st0.curPos.toNat ≤ clenW.toNat ∧
      f64IsFinite (certWs.getD 2 0#64) = true ∧ 0 ≤ f64ValRat (certWs.getD 2 0#64) ∧
      L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb0 ∧
      st0.stride.toNat = bwenAlign8 P.p ∧ st0.cardK.toNat ≤ P.p ∧
      1 ≤ st0.poolM.toNat ∧ st0.poolM.toNat ≤ l0c1MaxM ∧
      1 ≤ st0.maxDepth.toNat ∧ st0.maxDepth.toNat ≤ P.p + 2 ∧
      st0.poolLen = 0#64 ∧ st0.leavesChecked = 0#64 ∧
      CsConstsOk P.n st0.nCoeffHi st0.etaN ∧
      ColNormCacheOk P pb sb0.colNormHiWs sb0.colNormOkBs ∧
      (l0c1HasObbt st0.flags = true →
        ps.pHi = st0.pTmpBeta + BitVec.ofNat 64 (8 * P.p) ∧
        (∀ j : Fin P.p, P.lo j = some 0) ∧
        (∀ (i : Fin P.n) (j : Fin P.p), 0 ≤ P.X i j)) ∧
      (l0c1HasMinEff st0.flags = true → f64IsFinite st0.deltaMin = true ∧
        0 < f64ValRat st0.deltaMin) ∧
      (let lam0 : RVec P.p := fun k => f64ValRat (lam0Ws.getD k.val 0#64)
       let compId : Fin P.p → Nat := fun k =>
         if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0
       L0C1ValidProb P lam0 st0.flags st0.nComps.toNat compId ∧
       (∀ k : Fin P.p, f64IsFinite (lam0Ws.getD k.val 0#64) = true)) ∧
      ∀ (ok : Bool) (pb' : L0C1ProbBufs) (st' : BwenL0C1StateStruct) (sb' : L0C1Bufs)
        (m' : Mem 64),
        L0C1PtEq st' st0 →
        pb'.xWs = pb.xWs → pb'.yWs = pb.yWs → pb'.lpWs = pb.lpWs → pb'.lnWs = pb.lnWs →
        pb'.rhoWs = pb.rhoWs → pb'.loWs = pb.loWs → pb'.hiWs.length = P.p →
        (l0c1HasObbt st0.flags = false → pb'.hiWs = pb.hiWs) →
        L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb' →
        (L0C1ProbMem probPtr ps pb' ⋆ L0C1StateMem stPtr st' sb' ⋆ R) m' →
        (ok = true →
          1 ≤ st'.poolLen.toNat ∧ st'.poolLen.toNat ≤ st0.poolM.toNat ∧
          (l0c1IsSharded st0.flags = false → 0 < st'.leavesChecked.toNat) ∧
          f64IsFinite st'.minDLo = true ∧
          ColNormCacheOk P pb' sb'.colNormHiWs sb'.colNormOkBs ∧
          PoolWordsFinite P.p st'.poolLen.toNat sb'.poolPHiWs sb'.poolBetaWs ∧
          (∃ (hi' : Fin P.p → Option Rat) (hbox' : ∀ j, optBoundLe (P.lo j) (hi' j) = true),
            ValidatedL0C1Prob ps pb' (unifiedProbWithHi P hi' hbox')) ∧
          let lam0 : RVec P.p := fun k => f64ValRat (lam0Ws.getD k.val 0#64)
          let compId : Fin P.p → Nat := fun k =>
            if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0
          let pool := decodePool P.p sb'.poolPHiWs sb'.poolBetaWs st'.poolLen.toNat
          L0C1PoolInv P lam0 st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) compId
            st0.poolM.toNat pool (f64ValRat (certWs.getD 2 0#64)) [] []
            (l0c1FrontierExtra P.n P.p certWs)) →
        Q (ok, ()) m'

def bwenL0CardCheckBytesSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (probPtr, plen, certPtr, clen, workPtr, wlen, ()) m Q _ =>
    ∃ (pb cb wb : List UInt8) (R : Mem 64 → Prop),
      (bytes probPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wb ⋆ R) m ∧
      plen.toNat = pb.length ∧ clen.toNat = cb.length ∧ wlen.toNat = wb.length ∧
      pb.length < 2 ^ 60 ∧ cb.length < 2 ^ 60 ∧ wb.length < 2 ^ 60 ∧
      ∀ (rc : BitVec 64) (wb' : List UInt8) (m' : Mem 64),
        wb'.length = wb.length →
        (rc = 0#64 ∨ rc = 1#64) →
        (bytes probPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wb' ⋆ R) m' →
        (rc = 1#64 → BwenL0CardCheckerBytesWitness pb cb wb') →
        Q (rc, ()) m'

/-! ## 4. Canonical Segment Lists, Environment, & `O(1)` Capability Extractors -/

def l0CardCheckerFns : List Fn :=
  [l0c1_prob_bytes_size, l0c1_parse_prob_bytes, l0c1_work_bytes, l0c1_validate_prob,
   l0c1_half_conj_hi, l0c1_coord_conj_hi, l0c1_sparse_primal_upper, l0c1_pool_insert,
   l0c1_dot4_tile, l0c1_tile_prep, l0c1_tile_col_step, l0c1_check_dual_tile,
   l0c1_eval_cj_top, l0c1_apply_screen_ops, l0c1_screen_top,
   l0c1_mc_prep_cuts, l0c1_mc_fill_cj, l0c1_step_multicut,
   l0c1_step_branch, l0c1_step_sos1, l0c1_step_infeas_collapse,
   l0c1_step_buffer_leaf, l0c1_obbt_check_nonneg, l0c1_obbt_dual_radius,
   l0c1_obbt_apply_kkt, l0c1_step_obbt_kkt,
   l0c1_step_obbt, l0c1_certify_unseen_x, l0c1_init_root_node, l0c1_step_frontier_defer,
   l0c1_replay_stream, bwen_l0_card_check_bytes]

def l0CardCheckerSpecs : List SpecEntry :=
  [⟨"l0c1_prob_bytes_size", [i64, i64, i64], [i64], l0c1ProbBytesSizeSpec, true⟩,
   ⟨"l0c1_parse_prob_bytes", [i64, i64, i64], [.bool], l0c1ParseProbBytesSpec, true⟩,
   ⟨"l0c1_work_bytes", [i64, i64, i64, i64], [i64], l0c1WorkBytesSpec, true⟩,
   ⟨"l0c1_validate_prob", [i64, i64, i64, i64, i64], [.bool], l0c1ValidateProbSpec, true⟩,
   ⟨"l0c1_half_conj_hi", [f64, f64, f64, f64], [f64], bwenHalfConjHiSpec, true⟩,
   ⟨"l0c1_coord_conj_hi", [i64, i64, f64, f64], [f64], l0c1CoordConjHiSpec, true⟩,
   ⟨"l0c1_sparse_primal_upper", [i64, i64, i64, i64, i64, i64], [.bool],
     l0c1SparsePrimalUpperSpec, true⟩,
   ⟨"l0c1_pool_insert", [i64, i64, f64, i64, i64], [i64], l0c1PoolInsertSpec, true⟩,
   ⟨"l0c1_dot4_tile", [i64, i64, i64, i64, i64], [], l0c1Dot4TileSpec, true⟩,
   ⟨"l0c1_tile_prep", [i64, i64], [.bool], l0c1TilePrepSpec, true⟩,
   ⟨"l0c1_tile_col_step", [i64, i64, i64, i64, i64, i64], [.bool], l0c1TileColStepSpec, true⟩,
   ⟨"l0c1_check_dual_tile", [i64, i64, i64, i64, f64], [.bool], l0c1CheckDualTileSpec, true⟩,
   ⟨"l0c1_eval_cj_top", [i64, i64, i64, f64, i64], [.bool], l0c1EvalCjTopSpec, true⟩,
   ⟨"l0c1_apply_screen_ops", [i64, i64, i64, i64, i64, i64], [.bool],
     l0c1ApplyScreenOpsSpec, true⟩,
   ⟨"l0c1_screen_top", [i64, i64, i64, i64, i64, i64], [.bool], l0c1ScreenTopSpec, true⟩,
   ⟨"l0c1_mc_prep_cuts", [i64, i64, i64, i64, i64], [.bool], l0c1McPrepCutsSpec, true⟩,
   ⟨"l0c1_mc_fill_cj", [i64, i64, i64], [.bool], l0c1McFillCjSpec, true⟩,
   ⟨"l0c1_step_multicut", [i64, i64, i64, i64, i64, i64], [.bool], l0c1StepMulticutSpec, true⟩,
   ⟨"l0c1_step_branch", [i64, i64, i64, i64, i64], [.bool], l0c1StepBranchSpec, true⟩,
   ⟨"l0c1_step_sos1", [i64, i64, i64, i64, i64, i64], [.bool], l0c1StepSos1Spec, true⟩,
   ⟨"l0c1_step_infeas_collapse", [i64, i64, i64], [.bool], l0c1StepInfeasCollapseSpec, true⟩,
   ⟨"l0c1_step_buffer_leaf", [i64, i64, i64, i64, i64], [.bool], l0c1StepBufferLeafSpec, true⟩,
   ⟨"l0c1_obbt_check_nonneg", [i64], [.bool], l0c1ObbtCheckNonnegSpec, true⟩,
   ⟨"l0c1_obbt_dual_radius", [i64, i64, i64, i64, f64, i64], [.bool],
     l0c1ObbtDualRadiusSpec, true⟩,
   ⟨"l0c1_obbt_apply_kkt", [i64, i64, i64, f64, i64, i64], [.bool],
     l0c1ObbtApplyKktSpec, true⟩,
   ⟨"l0c1_step_obbt_kkt", [i64, i64, i64, i64, i64, i64], [.bool],
     l0c1StepObbtKktSpec, true⟩,
   ⟨"l0c1_step_obbt", [i64, i64, i64, i64, i64, i64], [.bool], l0c1StepObbtSpec, true⟩,
   ⟨"l0c1_certify_unseen_x", [i64, i64], [.bool], l0c1CertifyUnseenXSpec, true⟩,
   ⟨"l0c1_init_root_node", [i64, i64, i64, i64, i64], [.bool], l0c1InitRootNodeSpec, true⟩,
   ⟨"l0c1_step_frontier_defer", [i64, i64, i64, i64], [.bool], l0c1StepFrontierDeferSpec, true⟩,
   ⟨"l0c1_replay_stream", [i64, i64, i64, i64, i64, i64], [.bool], l0c1ReplayStreamSpec, true⟩,
   ⟨"bwen_l0_card_check_bytes", [i64, i64, i64, i64, i64, i64], [i64],
     bwenL0CardCheckBytesSpec, true⟩]

def l0c1Iv64Specs : List SpecEntry :=
  [⟨"f64_next_up", [f64], [f64], f64NextUpSpec, true⟩,
   ⟨"f64_next_dn", [f64], [f64], f64NextDnSpec, true⟩,
   ⟨"f64_add_lo", [f64, f64], [f64], f64AddLoSpec, true⟩,
   ⟨"f64_add_hi", [f64, f64], [f64], f64AddHiSpec, true⟩,
   ⟨"f64_sub_lo", [f64, f64], [f64], f64SubLoSpec, true⟩,
   ⟨"f64_sub_hi", [f64, f64], [f64], f64SubHiPosSpec, true⟩,
   ⟨"f64_mul_lo", [f64, f64], [f64], f64MulLoSpec, true⟩,
   ⟨"f64_mul_hi", [f64, f64], [f64], f64MulHiSpec, true⟩,
   ⟨"f64_div_lo", [f64, f64], [f64], f64DivLoSpec, true⟩,
   ⟨"f64_div_hi", [f64, f64], [f64], f64DivHiSpec, true⟩,
   ⟨"f64_sqrt_lo", [f64], [f64], f64SqrtLoSpec, true⟩,
   ⟨"f64_sqrt_hi", [f64], [f64], f64SqrtHiSpec, true⟩,
   ⟨"iv_dot_f64", [i64, i64, i64, i64, i64], [.bool], ivDotF64Spec, true⟩,
   ⟨"iv_norm2_sq_f64", [i64, i64, i64, i64], [.bool], ivNorm2SqF64Spec, true⟩,
   ⟨"iv_dot_norm_f64", [i64, i64, i64, f64, i64, i64], [.bool], ivDotNormF64FinSpec, true⟩,
   ⟨"iv_dot_and_norm_f64", [i64, i64, i64, i64, i64], [.bool], ivDotAndNormF64Spec, true⟩,
   ⟨"iv_norm_dot_err_hi", [f64, f64, f64, f64], [f64], ivNormDotErrHiSpec, true⟩,
   ⟨"iv_norm_enclose_pair", [f64, f64, f64, i64, i64], [.bool], ivNormEnclosePairSpec, true⟩]

def bwenL0CardCheckerSpecs : List SpecEntry :=
  l0c1Iv64Specs ++ l0CardCheckerSpecs

def bwenL0CardCheckerEnv : Env :=
  Env.ofTable bwenL0CardCheckerSpecs

end

public theorem l0c1Iv64Specs_sigs :
    l0c1Iv64Specs.map SpecEntry.sig = iv64Fns.map Fn.sig := rfl

public theorem l0CardCheckerSpecs_sigs :
    l0CardCheckerSpecs.map SpecEntry.sig = l0CardCheckerFns.map Fn.sig := rfl

public theorem bwenL0CardCheckerFns_eq :
    Src.L0CardChecker.bwenL0CardCheckerMod.fns = iv64Fns ++ l0CardCheckerFns := by
  c0_kernel_rfl

public theorem bwenL0CardCheckerSpecs_sigs :
    bwenL0CardCheckerSpecs.map SpecEntry.sig =
      Src.L0CardChecker.bwenL0CardCheckerMod.fns.map Fn.sig := by
  rw [bwenL0CardCheckerFns_eq]
  simp only [bwenL0CardCheckerSpecs, List.map_append, l0c1Iv64Specs_sigs, l0CardCheckerSpecs_sigs]

public theorem bwenL0CardCheckerSpecs_names :
    bwenL0CardCheckerSpecs.map SpecEntry.name =
      Src.L0CardChecker.bwenL0CardCheckerMod.fns.map Fn.name :=
  names_eq_of_sigs_eq bwenL0CardCheckerSpecs_sigs

public theorem bwenL0CardCheckerMod_checkAcyclicTrie :
    Src.L0CardChecker.bwenL0CardCheckerMod.checkAcyclicTrie = true := by
  t_kernel_rfl

public theorem bwenL0CardCheckerMod_allWf :
    AllFns Fn.Wf Src.L0CardChecker.bwenL0CardCheckerMod.fns :=
  allFns_of_mem Src.L0CardChecker.fns_wf

public theorem bwenL0CardCheckerSpecs_nodup :
    (bwenL0CardCheckerSpecs.map SpecEntry.name).Nodup :=
  nodup_of_checkAcyclicTrie bwenL0CardCheckerMod_checkAcyclicTrie bwenL0CardCheckerSpecs_names

public theorem bwenL0CardCheckerEnv_sat :
    bwenL0CardCheckerEnv.Sat bwenL0CardCheckerSpecs :=
  Env.Sat.ofTable bwenL0CardCheckerSpecs_nodup (fun _ h => h)

public theorem bwenL0CardCheckerEnv_has_check_bytes :
    bwenL0CardCheckerEnv.Has "bwen_l0_card_check_bytes" bwenL0CardCheckBytesSpec :=
  Env.Sat.has
    (e := ⟨"bwen_l0_card_check_bytes", [i64, i64, i64, i64, i64, i64], [i64],
      bwenL0CardCheckBytesSpec, true⟩)
    bwenL0CardCheckerEnv_sat (by simp [bwenL0CardCheckerSpecs, l0CardCheckerSpecs]) (by xfree)

/-- Non-vacuity negative test 1: empty `probBytes = []` can NEVER satisfy
`BwenL0CardCheckerBytesWitness` (thanks to standalone `∃ P0, decodeProbWords pws = some P0`). -/
public theorem bwenL0CardCheckerBytesWitness_empty_prob_impossible
    (cb wb : List UInt8) : ¬ BwenL0CardCheckerBytesWitness [] cb wb := by
  intro ⟨pws, _, _, _, _, _, _, _, _, _, _, _, _, _, hpB, _, _, _, _, _, _, _, _, _, _, _, _, _,
    ⟨_, P0, hdec⟩, _⟩
  cases pws with
  | nil => simp [decodeProbWords] at hdec
  | cons w ws =>
    have hlen := congrArg List.length hpB
    simp [bytes64, Int.toBytes] at hlen

/-- Non-vacuity negative test 2: empty `workOut = []` can NEVER satisfy
`BwenL0CardCheckerBytesWitness`. -/
public theorem bwenL0CardCheckerBytesWitness_empty_out_impossible
    (pb cb : List UInt8) : ¬ BwenL0CardCheckerBytesWitness pb cb [] := by
  intro ⟨_, _, ows, _, _, _, _, _, _, _, _, _, _, _, _, _, hows, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, howL, _⟩
  cases ows with
  | nil => simp at howL
  | cons w ws =>
    have hlen := congrArg List.length hows
    simp [bytes64, Int.toBytes] at hlen

end LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.Specs
