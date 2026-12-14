/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Spec.L0.L0CardDuality
public import LeanQbe.T.Examples.NumOpt.Spec.L0.L0Path
public import LeanQbe.T.Examples.NumOpt.Spec.L0.L0TopMPool
public import LeanQbe.T.Examples.NumOpt.Src.L0.L0CardSolver
public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerSpecs
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Frontend.C0.ProjectElab
meta import LeanQbe.T.Frontend.C0.ProjectElab

/-!
# `NumOpt.Proofs.L0CardSpecs`: Specs for Unified Verified `ℓ₀`-Card / Path / Top-`M` Solver

Decouples all `Proofs/L0Card/*` leaves and reuses the entire 39-function `CheckerSpecs` prefix
verbatim via `bwenL0CardSolverFns_eq`:
1. `BwenL0CardStateStruct/Mem` (`192` B = `24` words), `L0CardBufs`, `L0CardBufsWf`,
   `L0CardStateMem`, `bwenL0CardWorkBytes`.
2. Pure `UnifiedProb` `ℓ₀`-Card / Path / Top-`M` Rashomon semantics:
   `L0CardValidProb`, `unifiedL0Obj`, `decodeNodeState/Assign/Stack/Pool`, `PoolWordsFinite`,
   `ConjBounds`, `L0CardNodeDualCert`, `UnifiedTopMPoolValid`, `UnifiedL0TopMPoolInv`,
   `UnifiedL0CardOptAt`, `UnifiedL0CardPathCertified`, `BwenL0CardBytesWitness`,
   `BwenL0CardPathBytesWitness`.
3. All `13` canonical `Spec` definitions (`bwenL0CardWorkBytesSpec` .. `bwenL0CardPathBytesSpec`).
4. `l0CardSolverFns/Specs`, `bwenL0CardSolverSpecs/Env`, signature/acyclic/nodup/sat proofs.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.L0CardSpecs

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.L0CardSolver
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs

@[expose] public section

/-! ## 1. Constants, `ℓ₀`-Card / Top-`M` / Path Semantics on `UnifiedProb` -/

def l0CardMaxP : Nat := 16384
def l0CardMaxM : Nat := 64
def l0CardCfgHdrBytes : Nat := 32
def l0CardDefNodes : Nat := 65536
def l0CardDefLeafIt : Nat := 256
def l0CardMaxLeafIt : Nat := 4294967296

/-- Valid `ℓ₀`-BWEN problem predicate on `UnifiedProb` (`ng = 0`, all blocks `.bwen`, `p ≤ 16384`,
`0 ∈ [lo, hi]`, `lam0 ≥ 0`; allows `lam0 = 0` pure Best Subset Selection!). -/
def L0CardValidProb (P : UnifiedProb) (lam0 : RVec P.p) : Prop :=
  P.ng = 0 ∧ (∀ g : Fin P.effNg, P.gKind g = .bwen) ∧ P.p ≤ l0CardMaxP ∧
  ∀ j : Fin P.p, loSat (P.lo j) 0 ∧ hiSat (P.hi j) 0 ∧ 0 ≤ lam0 j

/-- `ℓ₀ + BWEN` primal objective on `UnifiedProb` (when `P.ng = 0`). -/
def unifiedL0Obj (P : UnifiedProb) (lam0 : RVec P.p) (β : RVec P.p) : Rat :=
  (1 / 2) * normSq (P.res β) +
    finSum (fun j : Fin P.p => (if β j = 0 then 0 else lam0 j) + P.penCoord j (β j))

/-- Decode cardinality mode from `flags` bit 0 and cardinality cap `K`. -/
def decodeCardMode (flags : BitVec 64) (K : Nat) : CardMode :=
  if (flags &&& 1#64) != 0#64 then .exact K else .atMost K

/-- Decode a C0 `u8` node state (`1#8 = fixed0`, `2#8 = fixed1`, else `undec`). -/
def decodeNodeState (b : BitVec 8) : NodeState :=
  if b = 1#8 then .fixed0
  else if b = 2#8 then .fixed1
  else .undec

/-- Decode an assignment array `bs[0..p)` into `Fin p → NodeState`. -/
def decodeAssign (p : Nat) (bs : List (BitVec 8)) : Fin p → NodeState :=
  fun j => decodeNodeState (bs.getD j.val 0#8)

/-- Decode slot `k` (`stack_buf[k*stride .. k*stride+p)`) into `Fin p → NodeState`. -/
def decodeStackSlot (p stride : Nat) (sbs : List (BitVec 8)) (k : Nat) : Fin p → NodeState :=
  fun j => decodeNodeState (sbs.getD (k * stride + j.val) 0#8)

/-- Decode the top `sp` open DFS nodes (top-of-stack = head of list). -/
def decodeStack (p stride : Nat) (sbs : List (BitVec 8)) : Nat → List (Fin p → NodeState)
  | 0 => []
  | sp + 1 => decodeStackSlot p stride sbs sp :: decodeStack p stride sbs sp

/-- Decode entry `a` from `(pool_pHi, pool_beta)` backing word arrays. -/
def decodePoolEntry (p : Nat) (pHiWs betaWs : List (BitVec 64)) (a : Nat) : TopMEntry p where
  beta := fun j => f64ValRat (betaWs.getD (a * p + j.val) 0#64)
  pHi := f64ValRat (pHiWs.getD a 0#64)

/-- Decode the first `len` entries of `(pool_pHi, pool_beta)` into a `TopMPool p`. -/
def decodePool (p : Nat) (pHiWs betaWs : List (BitVec 64)) (len : Nat) : TopMPool p :=
  ⟨(List.range len).map (decodePoolEntry p pHiWs betaWs)⟩

/-- Finiteness of the first `len` pool entries (`pool_pHi[a]` and `pool_beta[a*p + j]`). -/
def PoolWordsFinite (p len : Nat) (pHiWs betaWs : List (BitVec 64)) : Prop :=
  ∀ a : Nat, a < len →
    f64IsFinite (pHiWs.getD a 0#64) = true ∧
    ∀ j : Fin p, f64IsFinite (betaWs.getD (a * p + j.val) 0#64) = true

/-- Per-coordinate Fenchel upper bounds stored in `cj_buf[0..p)` for non-`fixed0` coordinates. -/
def ConjBounds (P : UnifiedProb) (assign : Fin P.p → NodeState) (θ : RVec P.n)
    (cjWs : List (BitVec 64)) : Prop :=
  ∀ j : Fin P.p, assign j ≠ .fixed0 →
    f64IsFinite (cjWs.getD j.val 0#64) = true ∧
    ∀ z : Rat, loSat (P.lo j) z → hiSat (P.hi j) z →
      P.xtVec θ j * z ≤ P.penCoord j z + f64ValRat (cjWs.getD j.val 0#64)

/-- Certified `μ`-shifted `TopSum_r` cardinality node dual lower bound on `UnifiedProb`,
parameterized explicitly by the per-coordinate upper bounds `C : Fin P.p → Rat` so BOTH weak
duality AND simultaneous `FIXED0` / `FIXED1` screening share the exact same `C`! -/
def L0CardNodeDualCert (P : UnifiedProb) (lam0 : RVec P.p)
    (assign : Fin P.p → NodeState) (K : Nat) (θ : RVec P.n)
    (μ D_lo : Rat) (C : Fin P.p → Rat) : Prop :=
  (∀ j : Fin P.p, assign j ≠ .fixed0 →
    ∀ z : Rat, loSat (P.lo j) z → hiSat (P.hi j) z →
      P.xtVec θ j * z ≤ P.penCoord j z + C j) ∧
  0 ≤ μ ∧
  nodeFixed1Count assign ≤ K ∧
  D_lo ≤ dot P.y θ - (1 / 2) * normSq θ -
    ((K - nodeFixed1Count assign : Nat) : Rat) * μ +
    finSum (fun j : Fin P.p => if assign j = .fixed1 then lam0 j else 0) -
    finSum (fun j : Fin P.p =>
      match assign j with
      | .fixed0 => 0
      | .fixed1 => C j
      | .undec => max 0 (C j - lam0 j - μ))

/-- Validity invariant for a sorted pairwise-distinct Top-`M` pool on `UnifiedProb`. -/
def UnifiedTopMPoolValid (P : UnifiedProb) (lam0 : RVec P.p) (mode : CardMode)
    (M : Nat) (pool : TopMPool P.p) : Prop :=
  pool.len ≤ M ∧
  (∀ a : Nat, a < pool.len →
    P.BoxFeas (pool.beta a) ∧ CardFeas mode (pool.beta a) ∧
    unifiedL0Obj P lam0 (pool.beta a) ≤ pool.pHi a) ∧
  (∀ a b : Nat, a < pool.len → b < pool.len → a ≠ b → ¬ suppEq (pool.beta a) (pool.beta b)) ∧
  (∀ a b : Nat, a ≤ b → b < pool.len → pool.pHi a ≤ pool.pHi b)

/-- 3-clause single-pass Top-`M` Rashomon BnB open-stack invariant on `UnifiedProb`. -/
def UnifiedL0TopMPoolInv (P : UnifiedProb) (lam0 : RVec P.p) (mode : CardMode)
    (M : Nat) (pool : TopMPool P.p) (tol : Rat)
    (stack : List (Fin P.p → NodeState)) : Prop :=
  UnifiedTopMPoolValid P lam0 mode M pool ∧
    ∀ β : RVec P.p, P.BoxFeas β → CardFeas mode β →
      (∃ a : Nat, a < pool.len ∧ suppEq β (pool.beta a) ∧
        pool.pHi a - unifiedL0Obj P lam0 β ≤ tol) ∨
      (∃ ν ∈ stack, Consistent ν β) ∨
      (pool.len = M ∧ 0 < M ∧ pool.pHi (M - 1) - unifiedL0Obj P lam0 β ≤ tol)

/-- Single-cardinality `tol`-optimality certificate at cap `q` (`‖β‖₀ ≤ q`) on `UnifiedProb`. -/
def UnifiedL0CardOptAt (P : UnifiedProb) (lam0 : RVec P.p) (q : Nat)
    (tol pHi : Rat) (β : RVec P.p) : Prop :=
  P.BoxFeas β ∧ supportCount β ≤ q ∧ unifiedL0Obj P lam0 β ≤ pHi ∧
    ∀ γ : RVec P.p, P.BoxFeas γ → supportCount γ ≤ q →
      pHi - unifiedL0Obj P lam0 γ ≤ tol ∧
      unifiedL0Obj P lam0 β - unifiedL0Obj P lam0 γ ≤ tol

/-- Full certified cardinality path over `q = 1..Q` on `UnifiedProb`. -/
def UnifiedL0CardPathCertified (P : UnifiedProb) (lam0 : RVec P.p) (Q : Nat)
    (tol : Rat) (pHi : Nat → Rat) (path : Nat → RVec P.p) : Prop :=
  ∀ q : Nat, 1 ≤ q → q ≤ Q → UnifiedL0CardOptAt P lam0 q tol (pHi q) (path q)

/-! ## 2. `BwenL0CardState` Struct Model (`24` words = `192` B) & Scratch Sizing -/

/-- Pure 24-word (`192`-byte) model of `BwenL0CardState`. -/
structure BwenL0CardStateStruct where
  cert : BwenCertOutStruct
  pPoolPHi : BitVec 64
  pPoolBeta : BitVec 64
  pBetaCand : BitVec 64
  pThetaCand : BitVec 64
  pRCand : BitVec 64
  pWork2n : BitVec 64
  pCjBuf : BitVec 64
  pGBuf : BitVec 64
  pCurAssign : BitVec 64
  pStackBuf : BitVec 64
  cardK : BitVec 64
  poolM : BitVec 64
  poolLen : BitVec 64
  minDLo : BitVec 64
  nodesExplored : BitVec 64
  deriving DecidableEq, Repr

def BwenL0CardStateStruct.toWords (st : BwenL0CardStateStruct) : List (BitVec 64) :=
  st.cert.toWords ++
  [st.pPoolPHi, st.pPoolBeta, st.pBetaCand, st.pThetaCand, st.pRCand, st.pWork2n,
   st.pCjBuf, st.pGBuf, st.pCurAssign, st.pStackBuf, st.cardK, st.poolM,
   st.poolLen, st.minDLo, st.nodesExplored]

def BwenL0CardStateMem (addr : BitVec 64) (st : BwenL0CardStateStruct) : Mem 64 → Prop :=
  array64 addr st.toWords

/-- All 10 backing buffers owned by `BwenL0CardState`. -/
structure L0CardBufs where
  poolPHiWs : List (BitVec 64)
  poolBetaWs : List (BitVec 64)
  betaCandWs : List (BitVec 64)
  thetaCandWs : List (BitVec 64)
  rCandWs : List (BitVec 64)
  w2nWs : List (BitVec 64)
  cjWs : List (BitVec 64)
  gWs : List (BitVec 64)
  curAssignBs : List (BitVec 8)
  stackBs : List (BitVec 8)

/-- Exact length invariants for `L0CardBufs`. -/
def L0CardBufsWf (n p M : Nat) (sb : L0CardBufs) : Prop :=
  let stride := bwenAlign8 p
  sb.poolPHiWs.length = M ∧
  sb.poolBetaWs.length = M * p ∧
  sb.betaCandWs.length = p ∧
  sb.thetaCandWs.length = n ∧
  sb.rCandWs.length = n ∧
  sb.w2nWs.length = 2 * n ∧
  sb.cjWs.length = p ∧
  sb.gWs.length = p ∧
  sb.curAssignBs.length = stride ∧
  sb.stackBs.length = (p + 2) * stride

/-- Disjoint separation-logic heap ownership of `BwenL0CardState` and its 10 backing arrays. -/
def L0CardStateMem (stPtr : BitVec 64) (st : BwenL0CardStateStruct) (sb : L0CardBufs) :
    Mem 64 → Prop :=
  BwenL0CardStateMem stPtr st ⋆
  array64 st.pPoolPHi sb.poolPHiWs ⋆
  array64 st.pPoolBeta sb.poolBetaWs ⋆
  array64 st.pBetaCand sb.betaCandWs ⋆
  array64 st.pThetaCand sb.thetaCandWs ⋆
  array64 st.pRCand sb.rCandWs ⋆
  array64 st.pWork2n sb.w2nWs ⋆
  array64 st.pCjBuf sb.cjWs ⋆
  array64 st.pGBuf sb.gWs ⋆
  array (t := i8) st.pCurAssign sb.curAssignBs ⋆
  array (t := i8) st.pStackBuf sb.stackBs

/-- Pointer-preservation predicate for `BwenL0CardStateStruct`. -/
def L0CardPtEq (st st0 : BwenL0CardStateStruct) : Prop :=
  st.pPoolPHi = st0.pPoolPHi ∧ st.pPoolBeta = st0.pPoolBeta ∧
  st.pBetaCand = st0.pBetaCand ∧ st.pThetaCand = st0.pThetaCand ∧
  st.pRCand = st0.pRCand ∧ st.pWork2n = st0.pWork2n ∧
  st.pCjBuf = st0.pCjBuf ∧ st.pGBuf = st0.pGBuf ∧
  st.pCurAssign = st0.pCurAssign ∧ st.pStackBuf = st0.pStackBuf ∧
  st.cardK = st0.cardK ∧ st.poolM = st0.poolM

/-- Exact scratch sizing formula matching `bwen_l0_card_work_bytes`. -/
def bwenL0CardWorkBytes (n p slots flags : Nat) : Nat :=
  if n == 0 || p == 0 || slots == 0 || n > bwenMaxDim || p > l0CardMaxP then 0
  else if (flags &&& 8) == 0 && slots > l0CardMaxM then 0
  else if (flags &&& 8) != 0 && slots > p then 0
  else
    let stride := bwenAlign8 p
    bwenOutHdrBytes + slots * 8 + slots * p * 8 + bwenAlign8 104 + bwenAlign8 192 +
    2 * n * 8 + p * 8 + n * 8 + n * 8 + p * 8 + p * 8 + stride + (p + 2) * stride

/-! ## 3. Byte-Level Certified Witnesses (Zero Dropped Wire Fields!) -/

/-- Byte-level certified Top-`M` Rashomon & Cardinality-Capped Global Optimality witness for
`bwen_l0_card_solve_bytes` (covers BOTH Extension 1 `M = 1` and Extension 3 `M ∈ [1, 64]`,
with ALL wire bindings explicitly preserved!). -/
def BwenL0CardBytesWitness (probBytes cfgBytes workOut : List UInt8) : Prop :=
  ∃ (pws cws ows pHiWs pBetaWs : List (BitVec 64)) (P : UnifiedProb) (lam0 : RVec P.p)
    (tolBit maxNodesBit flagsBit kBit : BitVec 64) (poolLen poolM : Nat),
    bytes64 pws = probBytes ∧
    bytes64 cws = cfgBytes ∧
    bytes64 ows = workOut.take bwenOutHdrBytes ∧
    bytes64 pHiWs = (workOut.drop bwenOutHdrBytes).take (8 * poolM) ∧
    bytes64 pBetaWs = (workOut.drop (bwenOutHdrBytes + 8 * poolM)).take (8 * (poolM * P.p)) ∧
    decodeProbWords pws = some P ∧
    L0CardValidProb P lam0 ∧
    cws.getD 0 0#64 = tolBit ∧
    cws.getD 1 0#64 = maxNodesBit ∧
    cws.getD 2 0#64 = flagsBit ∧
    cws.getD 3 0#64 = kBit ∧
    f64IsFinite tolBit = true ∧ 0 ≤ f64ValRat tolBit ∧
    (flagsBit &&& 8#64) = 0#64 ∧
    poolM = ((flagsBit >>> 8) &&& 255#64).toNat ∧
    1 ≤ poolM ∧ poolM ≤ l0CardMaxM ∧
    kBit.toNat ≤ P.p ∧
    (if (flagsBit &&& 4#64) == 0#64 then
       cws.length = 4 + P.p
     else
       ∃ warmCnt : Nat,
         cws.getD (4 + P.p) 0#64 = BitVec.ofNat 64 warmCnt ∧
         warmCnt ≤ poolM ∧
         cws.length = 5 + P.p + warmCnt * P.p) ∧
    (∀ j : Fin P.p,
      f64IsFinite (cws.getD (4 + j.val) 0#64) = true ∧
      f64ValRat (cws.getD (4 + j.val) 0#64) = lam0 j) ∧
    ows.length = 8 ∧
    ows.getD 0 0#64 = 1#64 ∧
    f64IsFinite (ows.getD 1 0#64) = true ∧
    f64IsFinite (ows.getD 2 0#64) = true ∧
    f64IsFinite (ows.getD 3 0#64) = true ∧
    ows.getD 6 0#64 = BitVec.ofNat 64 poolLen ∧
    ows.getD 7 0#64 = BitVec.ofNat 64 poolM ∧
    pHiWs.length = poolM ∧
    pBetaWs.length = poolM * P.p ∧
    1 ≤ poolLen ∧ poolLen ≤ poolM ∧
    PoolWordsFinite P.p poolLen pHiWs pBetaWs ∧
    let mode := decodeCardMode flagsBit kBit.toNat
    let pool := decodePool P.p pHiWs pBetaWs poolLen
    UnifiedL0TopMPoolInv P lam0 mode poolM pool (f64ValRat tolBit) []

/-- Byte-level certified Globally-Optimal Cardinality-Capped Path (`‖β‖₀ ≤ q`, `q = 1..Q`) witness
for `bwen_l0_card_path_bytes` (Extension 2, ALL wire bindings explicitly preserved!). -/
def BwenL0CardPathBytesWitness (probBytes cfgBytes workOut : List UInt8) : Prop :=
  ∃ (pws cws ows pHiWs pBetaWs : List (BitVec 64)) (P : UnifiedProb) (lam0 : RVec P.p)
    (tolBit maxNodesBit flagsBit qBit : BitVec 64) (Q : Nat),
    bytes64 pws = probBytes ∧
    bytes64 cws = cfgBytes ∧
    bytes64 ows = workOut.take bwenOutHdrBytes ∧
    bytes64 pHiWs = (workOut.drop bwenOutHdrBytes).take (8 * Q) ∧
    bytes64 pBetaWs = (workOut.drop (bwenOutHdrBytes + 8 * Q)).take (8 * (Q * P.p)) ∧
    decodeProbWords pws = some P ∧
    L0CardValidProb P lam0 ∧
    cws.length = 4 + P.p ∧
    cws.getD 0 0#64 = tolBit ∧
    cws.getD 1 0#64 = maxNodesBit ∧
    cws.getD 2 0#64 = flagsBit ∧
    cws.getD 3 0#64 = qBit ∧
    f64IsFinite tolBit = true ∧ 0 ≤ f64ValRat tolBit ∧
    (flagsBit &&& 13#64) = 8#64 ∧
    ((flagsBit >>> 8) &&& 255#64) = 1#64 ∧
    Q = qBit.toNat ∧ 1 ≤ Q ∧ Q ≤ P.p ∧
    (∀ j : Fin P.p,
      f64IsFinite (cws.getD (4 + j.val) 0#64) = true ∧
      f64ValRat (cws.getD (4 + j.val) 0#64) = lam0 j) ∧
    ows.length = 8 ∧
    ows.getD 0 0#64 = 1#64 ∧
    ows.getD 1 0#64 = qBit ∧
    ows.getD 6 0#64 = BitVec.ofNat 64 P.n ∧
    ows.getD 7 0#64 = BitVec.ofNat 64 P.p ∧
    pHiWs.length = Q ∧
    pBetaWs.length = Q * P.p ∧
    PoolWordsFinite P.p Q pHiWs pBetaWs ∧
    let pathPHi : Nat → Rat := fun q => f64ValRat (pHiWs.getD (q - 1) 0#64)
    let pathBeta : Nat → RVec P.p := fun q j =>
      f64ValRat (pBetaWs.getD ((q - 1) * P.p + j.val) 0#64)
    UnifiedL0CardPathCertified P lam0 Q (f64ValRat tolBit) pathPHi pathBeta ∧
    (∀ q₁ q₂ : Nat, 1 ≤ q₁ → q₁ ≤ q₂ → q₂ ≤ Q →
      unifiedL0Obj P lam0 (pathBeta q₂) ≤ unifiedL0Obj P lam0 (pathBeta q₁) + f64ValRat tolBit)

/-! ## 4. Canonical Contracts for All 13 `bwen_l0_card_solver.h` Functions -/

def bwenL0CardWorkBytesSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (n, p, slots, flags, ()) m Q _ =>
    Q (BitVec.ofNat 64 (bwenL0CardWorkBytes n.toNat p.toNat slots.toNat flags.toNat), ()) m

def bwenL0CardValidateProbSpec : Spec [i64, i64] [.bool] :=
  fun (probPtr, lam0Ptr, ()) m Q _ =>
    ∃ (ps : BwenProbStruct) (pb : ProbBufs) (lam0Ws : List (BitVec 64)) (R : Mem 64 → Prop),
      (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆ R) m ∧
      (ps.n.toNat ≤ bwenMaxDim → ps.p.toNat ≤ bwenMaxDim →
        pb.xWs.length = ps.n.toNat * ps.p.toNat ∧ pb.yWs.length = ps.n.toNat ∧
        pb.lpWs.length = ps.p.toNat ∧ pb.lnWs.length = ps.p.toNat ∧
        pb.rhoWs.length = ps.p.toNat ∧ pb.loWs.length = ps.p.toNat ∧
        pb.hiWs.length = ps.p.toNat ∧
        lam0Ws.length = ps.p.toNat ∧
        (ps.nGroups.toNat > 0 → ps.nGroups.toNat ≤ ps.p.toNat →
          pb.gPtrWs.length = ps.nGroups.toNat + 1 ∧
          pb.gKindWs.length = ps.nGroups.toNat ∧
          pb.gWws.length = ps.nGroups.toNat)) ∧
      ∀ ok : Bool,
        (ok = true →
          ∃ (P : UnifiedProb) (lam0 : RVec P.p),
            ValidatedProb ps pb P ∧ L0CardValidProb P lam0 ∧
            ∀ j : Fin P.p,
              f64IsFinite (lam0Ws.getD j.val 0#64) = true ∧
              f64ValRat (lam0Ws.getD j.val 0#64) = lam0 j) →
        Q (ok, ()) m

def bwenL0CardPrimalUpperSpec : Spec [i64, i64, i64, i64, i64] [.bool] :=
  fun (probPtr, lam0Ptr, betaPtr, work2nPtr, outPtr, ()) m Q _ =>
    ∃ (ps : BwenProbStruct) (pb : ProbBufs) (P : UnifiedProb) (lam0 : RVec P.p)
      (lam0Ws betaWs w2nWs : List (BitVec 64)) (out0 : BwenCertOutStruct) (R : Mem 64 → Prop),
      (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆ array64 betaPtr betaWs ⋆
        array64 work2nPtr w2nWs ⋆ BwenCertOutMem outPtr out0 ⋆ R) m ∧
      ValidatedProb ps pb P ∧ L0CardValidProb P lam0 ∧
      lam0Ws.length = P.p ∧ betaWs.length = P.p ∧ w2nWs.length = 2 * P.n ∧
      (∀ j : Fin P.p,
        f64IsFinite (lam0Ws.getD j.val 0#64) = true ∧
        f64ValRat (lam0Ws.getD j.val 0#64) = lam0 j) ∧
      ∀ (ok : Bool) (w2nWs' : List (BitVec 64)) (out' : BwenCertOutStruct) (m' : Mem 64),
        w2nWs'.length = 2 * P.n →
        (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆ array64 betaPtr betaWs ⋆
          array64 work2nPtr w2nWs' ⋆ BwenCertOutMem outPtr out' ⋆ R) m' →
        (ok = true →
          f64IsFinite out'.P_hi = true ∧
          (∀ j : Fin P.p, f64IsFinite (betaWs.getD j.val 0#64) = true) ∧
          let β : RVec P.p := fun j => f64ValRat (betaWs.getD j.val 0#64)
          P.BoxFeas β ∧
          unifiedL0Obj P lam0 β ≤ f64ValRat out'.P_hi) →
        Q (ok, ()) m'

def bwenL0CardPoolInsertSpec : Spec [i64, i64, f64, i64, i64] [i64] :=
  fun (stPtr, betaPtr, pHiBit, pBV, mBV, ()) m Q _ =>
    ∃ (st0 : BwenL0CardStateStruct) (pHiWs pBetaWs candWs : List (BitVec 64))
      (R : Mem 64 → Prop),
      (BwenL0CardStateMem stPtr st0 ⋆
        array64 st0.pPoolPHi pHiWs ⋆ array64 st0.pPoolBeta pBetaWs ⋆
        array64 betaPtr candWs ⋆ R) m ∧
      1 ≤ pBV.toNat ∧ pBV.toNat ≤ l0CardMaxP ∧
      1 ≤ mBV.toNat ∧ mBV.toNat ≤ l0CardMaxM ∧
      st0.poolLen.toNat ≤ mBV.toNat ∧
      pHiWs.length = mBV.toNat ∧
      pBetaWs.length = mBV.toNat * pBV.toNat ∧
      candWs.length = pBV.toNat ∧
      PoolWordsFinite pBV.toNat st0.poolLen.toNat pHiWs pBetaWs ∧
      f64IsFinite pHiBit = true ∧
      (∀ j : Fin pBV.toNat, f64IsFinite (candWs.getD j.val 0#64) = true) ∧
      ∀ (retLen : BitVec 64) (pHiWs' pBetaWs' : List (BitVec 64)) (m' : Mem 64),
        let p := pBV.toNat
        let M := mBV.toNat
        let len0 := st0.poolLen.toNat
        let st' : BwenL0CardStateStruct := { st0 with poolLen := retLen }
        let pool0 := decodePool p pHiWs pBetaWs len0
        let pool' := decodePool p pHiWs' pBetaWs' retLen.toNat
        let cand : TopMEntry p :=
          ⟨fun j => f64ValRat (candWs.getD j.val 0#64), f64ValRat pHiBit⟩
        pHiWs'.length = M →
        pBetaWs'.length = M * p →
        len0 ≤ retLen.toNat →
        retLen.toNat ≤ M →
        PoolWordsFinite p retLen.toNat pHiWs' pBetaWs' →
        (BwenL0CardStateMem stPtr st' ⋆
          array64 st0.pPoolPHi pHiWs' ⋆ array64 st0.pPoolBeta pBetaWs' ⋆
          array64 betaPtr candWs ⋆ R) m' →
        ((∀ a b : Nat, a ≤ b → b < len0 → pool0.pHi a ≤ pool0.pHi b) →
         (∀ a b : Nat, a < len0 → b < len0 → a ≠ b → ¬ suppEq (pool0.beta a) (pool0.beta b)) →
         pool' = pool0 ∨
         (∃ idx : Nat, idx < len0 ∧ suppEq cand.beta (pool0.beta idx) ∧
            cand.pHi ≤ pool0.pHi idx ∧ pool' = poolUpdateSameSupp pool0 idx cand) ∨
         ((∀ a : Nat, a < len0 → ¬ suppEq cand.beta (pool0.beta a)) ∧
            (len0 < M ∨ (len0 = M ∧ cand.pHi ≤ pool0.pHi (M - 1))) ∧
            pool' = poolInsertDistinct M pool0 cand)) →
        Q (retLen, ()) m'

def bwenL0CardTryCloseLeafSpec : Spec [i64, f64, f64, i64] [.bool] :=
  fun (stPtr, dLoBit, tolBit, pBV, ()) m Q _ =>
    ∃ (st0 : BwenL0CardStateStruct) (pHiWs pBetaWs : List (BitVec 64))
      (curBs : List (BitVec 8)) (M : Nat) (R : Mem 64 → Prop),
      (BwenL0CardStateMem stPtr st0 ⋆
        array64 st0.pPoolPHi pHiWs ⋆ array64 st0.pPoolBeta pBetaWs ⋆
        array (t := i8) st0.pCurAssign curBs ⋆ R) m ∧
      1 ≤ pBV.toNat ∧ pBV.toNat ≤ l0CardMaxP ∧
      1 ≤ M ∧ M ≤ l0CardMaxM ∧
      st0.poolLen.toNat ≤ M ∧
      pHiWs.length = M ∧
      pBetaWs.length = M * pBV.toNat ∧
      pBV.toNat ≤ curBs.length ∧ curBs.length < 2 ^ 58 ∧
      PoolWordsFinite pBV.toNat st0.poolLen.toNat pHiWs pBetaWs ∧
      f64IsFinite dLoBit = true ∧
      f64IsFinite tolBit = true ∧
      ∀ ok : Bool,
        (ok = true →
          let p := pBV.toNat
          let pool := decodePool p pHiWs pBetaWs st0.poolLen.toNat
          ∃ a : Nat, a < st0.poolLen.toNat ∧
            Consistent (decodeAssign p curBs) (pool.beta a) ∧
            pool.pHi a - f64ValRat dLoBit ≤ f64ValRat tolBit) →
        Q (ok, ()) m

def bwenL0CardComputeConjSpec : Spec [i64, i64, i64, i64, i64] [.bool] :=
  fun (probPtr, assignPtr, thetaPtr, cjPtr, outPtr, ()) m Q _ =>
    ∃ (ps : BwenProbStruct) (pb : ProbBufs) (P : UnifiedProb)
      (thetaWs cjWs : List (BitVec 64)) (assignBs : List (BitVec 8))
      (out0 : BwenCertOutStruct) (R : Mem 64 → Prop),
      (ProbMem probPtr ps pb ⋆ array (t := i8) assignPtr assignBs ⋆
        array64 thetaPtr thetaWs ⋆ array64 cjPtr cjWs ⋆
        BwenCertOutMem outPtr out0 ⋆ R) m ∧
      ValidatedProb ps pb P ∧ P.p ≤ l0CardMaxP ∧
      P.p ≤ assignBs.length ∧ assignBs.length < 2 ^ 58 ∧
      thetaWs.length = P.n ∧ cjWs.length = P.p ∧
      ∀ (ok : Bool) (cjWs' : List (BitVec 64)) (out' : BwenCertOutStruct) (m' : Mem 64),
        cjWs'.length = P.p →
        (ProbMem probPtr ps pb ⋆ array (t := i8) assignPtr assignBs ⋆
          array64 thetaPtr thetaWs ⋆ array64 cjPtr cjWs' ⋆
          BwenCertOutMem outPtr out' ⋆ R) m' →
        (ok = true →
          (∀ i : Fin P.n, f64IsFinite (thetaWs.getD i.val 0#64) = true) ∧
          let θ : RVec P.n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
          ConjBounds P (decodeAssign P.p assignBs) θ cjWs') →
        Q (ok, ()) m'

/-- Pure memory-safety WP spec for the untrusted `O(p)` Quickselect `μ = g_(r+1)` helper. -/
def bwenL0CardSelectMuSpec : Spec [i64, i64, i64, i64, i64, i64] [f64] :=
  fun (lam0Ptr, assignPtr, cjPtr, gPtr, pBV, _rBV, ()) m Q _ =>
    ∃ (lam0Ws cjWs gWs : List (BitVec 64)) (assignBs : List (BitVec 8)) (R : Mem 64 → Prop),
      (array64 lam0Ptr lam0Ws ⋆ array (t := i8) assignPtr assignBs ⋆
        array64 cjPtr cjWs ⋆ array64 gPtr gWs ⋆ R) m ∧
      1 ≤ pBV.toNat ∧ pBV.toNat ≤ l0CardMaxP ∧
      lam0Ws.length = pBV.toNat ∧
      pBV.toNat ≤ assignBs.length ∧ assignBs.length < 2 ^ 58 ∧
      cjWs.length = pBV.toNat ∧ gWs.length = pBV.toNat ∧
      ∀ (muBit : BitVec 64) (gWs' : List (BitVec 64)) (m' : Mem 64),
        gWs'.length = pBV.toNat →
        (array64 lam0Ptr lam0Ws ⋆ array (t := i8) assignPtr assignBs ⋆
          array64 cjPtr cjWs ⋆ array64 gPtr gWs' ⋆ R) m' →
        Q (muBit, ()) m'

def bwenL0CardNodeDualLowerSpec : Spec [i64, i64, i64, i64, f64] [.bool] :=
  fun (probPtr, lam0Ptr, stPtr, kBV, muBit, ()) m Q _ =>
    ∃ (ps : BwenProbStruct) (pb : ProbBufs) (P : UnifiedProb) (lam0 : RVec P.p)
      (lam0Ws thetaWs cjWs : List (BitVec 64)) (curBs : List (BitVec 8))
      (st0 : BwenL0CardStateStruct) (R : Mem 64 → Prop),
      (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
        BwenL0CardStateMem stPtr st0 ⋆
        array64 st0.pThetaCand thetaWs ⋆ array64 st0.pCjBuf cjWs ⋆
        array (t := i8) st0.pCurAssign curBs ⋆ R) m ∧
      ValidatedProb ps pb P ∧ L0CardValidProb P lam0 ∧
      lam0Ws.length = P.p ∧ thetaWs.length = P.n ∧ cjWs.length = P.p ∧
      P.p ≤ curBs.length ∧ curBs.length < 2 ^ 58 ∧
      kBV.toNat ≤ P.p ∧
      (∀ j : Fin P.p,
        f64IsFinite (lam0Ws.getD j.val 0#64) = true ∧
        f64ValRat (lam0Ws.getD j.val 0#64) = lam0 j) ∧
      (∀ i : Fin P.n, f64IsFinite (thetaWs.getD i.val 0#64) = true) ∧
      ConjBounds P (decodeAssign P.p curBs)
        (fun i => f64ValRat (thetaWs.getD i.val 0#64)) cjWs ∧
      ∀ (ok : Bool) (cert' : BwenCertOutStruct) (m' : Mem 64),
        let st' : BwenL0CardStateStruct := { st0 with cert := cert' }
        (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
          BwenL0CardStateMem stPtr st' ⋆
          array64 st0.pThetaCand thetaWs ⋆ array64 st0.pCjBuf cjWs ⋆
          array (t := i8) st0.pCurAssign curBs ⋆ R) m' →
        (ok = true →
          f64IsFinite cert'.D_lo = true ∧
          f64IsFinite muBit = true ∧ 0 ≤ f64ValRat muBit ∧
          let θ : RVec P.n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
          let C : Fin P.p → Rat := fun j => f64ValRat (cjWs.getD j.val 0#64)
          L0CardNodeDualCert P lam0 (decodeAssign P.p curBs) kBV.toNat θ
            (f64ValRat muBit) (f64ValRat cert'.D_lo) C) →
        Q (ok, ()) m'

def bwenL0CardScreenNodeSpec : Spec [i64, i64, i64, i64, f64, f64] [i64] :=
  fun (lam0Ptr, assignPtr, cjPtr, pBV, muBit, gapHiBit, ()) m Q _ =>
    ∃ (lam0Ws cjWs : List (BitVec 64)) (assignBs : List (BitVec 8)) (R : Mem 64 → Prop),
      (array64 lam0Ptr lam0Ws ⋆ array (t := i8) assignPtr assignBs ⋆
        array64 cjPtr cjWs ⋆ R) m ∧
      1 ≤ pBV.toNat ∧ pBV.toNat ≤ l0CardMaxP ∧
      lam0Ws.length = pBV.toNat ∧ cjWs.length = pBV.toNat ∧
      pBV.toNat ≤ assignBs.length ∧ assignBs.length < 2 ^ 58 ∧
      (∀ j : Fin pBV.toNat, f64IsFinite (lam0Ws.getD j.val 0#64) = true) ∧
      ∀ (cnt : BitVec 64) (assignBs' : List (BitVec 8)) (m' : Mem 64),
        assignBs'.length = assignBs.length →
        (array64 lam0Ptr lam0Ws ⋆ array (t := i8) assignPtr assignBs' ⋆
          array64 cjPtr cjWs ⋆ R) m' →
        (let p := pBV.toNat
         let a := decodeAssign p assignBs
         let a' := decodeAssign p assignBs'
         ∀ j : Fin p,
           a' j = a j ∨
           (a j = .undec ∧ a' j = .fixed0 ∧
            f64IsFinite muBit = true ∧ 0 ≤ f64ValRat muBit ∧
            f64IsFinite gapHiBit = true ∧ 0 ≤ f64ValRat gapHiBit ∧
            f64IsFinite (cjWs.getD j.val 0#64) = true ∧
            f64ValRat (cjWs.getD j.val 0#64) + f64ValRat gapHiBit <
              f64ValRat (lam0Ws.getD j.val 0#64) + f64ValRat muBit) ∨
           (a j = .undec ∧ a' j = .fixed1 ∧
            f64IsFinite muBit = true ∧ 0 ≤ f64ValRat muBit ∧
            f64IsFinite gapHiBit = true ∧ 0 ≤ f64ValRat gapHiBit ∧
            f64IsFinite (cjWs.getD j.val 0#64) = true ∧
            f64ValRat (lam0Ws.getD j.val 0#64) + f64ValRat muBit + f64ValRat gapHiBit <
              f64ValRat (cjWs.getD j.val 0#64))) →
        Q (cnt, ()) m'

/-- Pure memory-safety WP spec for the untrusted node/leaf proposal helper. -/
def bwenL0CardNodeProposeSpec : Spec [i64, i64, i64, i64, i64, f64] [] :=
  fun (probPtr, lam0Ptr, stPtr, _uBV, _sweepsBV, _tolBV, ()) m Q _ =>
    ∃ (ps : BwenProbStruct) (pb : ProbBufs) (P : UnifiedProb) (lam0 : RVec P.p)
      (lam0Ws betaCandWs thetaCandWs rCandWs : List (BitVec 64)) (curBs : List (BitVec 8))
      (st0 : BwenL0CardStateStruct) (R : Mem 64 → Prop),
      (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
        BwenL0CardStateMem stPtr st0 ⋆
        array64 st0.pBetaCand betaCandWs ⋆
        array64 st0.pThetaCand thetaCandWs ⋆
        array64 st0.pRCand rCandWs ⋆
        array (t := i8) st0.pCurAssign curBs ⋆ R) m ∧
      ValidatedProb ps pb P ∧ L0CardValidProb P lam0 ∧
      lam0Ws.length = P.p ∧ betaCandWs.length = P.p ∧
      thetaCandWs.length = P.n ∧ rCandWs.length = P.n ∧
      P.p ≤ curBs.length ∧ curBs.length < 2 ^ 58 ∧
      ∀ (betaCandWs' thetaCandWs' rCandWs' : List (BitVec 64)) (m' : Mem 64),
        betaCandWs'.length = P.p → thetaCandWs'.length = P.n → rCandWs'.length = P.n →
        (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
          BwenL0CardStateMem stPtr st0 ⋆
          array64 st0.pBetaCand betaCandWs' ⋆
          array64 st0.pThetaCand thetaCandWs' ⋆
          array64 st0.pRCand rCandWs' ⋆
          array (t := i8) st0.pCurAssign curBs ⋆ R) m' →
        Q () m'

def bwenL0CardDfsCoreSpec : Spec [i64, i64, i64, f64, i64, i64] [.bool] :=
  fun (probPtr, lam0Ptr, stPtr, tolBit, _maxNodes, flagsBit, ()) m Q _ =>
    ∃ (ps : BwenProbStruct) (pb : ProbBufs) (P : UnifiedProb) (lam0 : RVec P.p)
      (lam0Ws : List (BitVec 64)) (st0 : BwenL0CardStateStruct) (sb0 : L0CardBufs)
      (M : Nat) (R : Mem 64 → Prop),
      (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆ L0CardStateMem stPtr st0 sb0 ⋆ R) m ∧
      ValidatedProb ps pb P ∧ L0CardValidProb P lam0 ∧
      1 ≤ M ∧ M ≤ l0CardMaxM ∧
      st0.poolM.toNat = M ∧
      st0.cardK.toNat ≤ P.p ∧
      st0.poolLen.toNat ≤ M ∧
      L0CardBufsWf P.n P.p M sb0 ∧
      lam0Ws.length = P.p ∧
      (∀ j : Fin P.p,
        f64IsFinite (lam0Ws.getD j.val 0#64) = true ∧
        f64ValRat (lam0Ws.getD j.val 0#64) = lam0 j) ∧
      f64IsFinite tolBit = true ∧ 0 ≤ f64ValRat tolBit ∧
      PoolWordsFinite P.p st0.poolLen.toNat sb0.poolPHiWs sb0.poolBetaWs ∧
      UnifiedTopMPoolValid P lam0 (decodeCardMode flagsBit st0.cardK.toNat) M
        (decodePool P.p sb0.poolPHiWs sb0.poolBetaWs st0.poolLen.toNat) ∧
      ∀ (ok : Bool) (st' : BwenL0CardStateStruct) (sb' : L0CardBufs) (m' : Mem 64),
        L0CardBufsWf P.n P.p M sb' →
        L0CardPtEq st' st0 →
        st'.poolLen.toNat ≤ M →
        PoolWordsFinite P.p st'.poolLen.toNat sb'.poolPHiWs sb'.poolBetaWs →
        (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆ L0CardStateMem stPtr st' sb' ⋆ R) m' →
        (ok = true →
          1 ≤ st'.poolLen.toNat ∧
          f64IsFinite st'.minDLo = true ∧
          UnifiedL0TopMPoolInv P lam0 (decodeCardMode flagsBit st0.cardK.toNat) M
            (decodePool P.p sb'.poolPHiWs sb'.poolBetaWs st'.poolLen.toNat)
            (f64ValRat tolBit) []) →
        Q (ok, ()) m'

def bwenL0CardParseProbArenaSpec : Spec [i64, i64, i64] [.bool] :=
  fun (bufPtr, blen, probOutPtr, ()) m Q _ =>
    ∃ (pBs : List UInt8) (ps0 : BwenProbStruct) (R : Mem 64 → Prop),
      (bytes bufPtr pBs ⋆ BwenProbMem probOutPtr ps0 ⋆ R) m ∧
      blen.toNat = pBs.length ∧ pBs.length < 2 ^ 60 ∧
      ∀ (ok : Bool) (ps' : BwenProbStruct) (m' : Mem 64),
        (bytes bufPtr pBs ⋆ BwenProbMem probOutPtr ps' ⋆ R) m' →
        (probOutPtr ≠ 0#64 → (blen &&& 7#64) = 0#64 →
          (∃ pws P, bytes64 pws = pBs ∧ decodeProbWords pws = some P) → ok = true) →
        (ok = true →
          probOutPtr ≠ 0#64 ∧
          ∃ (pws : List (BitVec 64)) (pb : ProbBufs) (Rtail : Mem 64 → Prop),
            bytes64 pws = pBs ∧
            ParsedProbLayout bufPtr pws ps' pb ∧
            (∀ m0, (bytes bufPtr pBs ⋆ BwenProbMem probOutPtr ps' ⋆ R) m0 →
              (ProbMem probOutPtr ps' pb ⋆ Rtail) m0) ∧
            (∀ m0, (ProbMem probOutPtr ps' pb ⋆ Rtail) m0 →
              (bytes bufPtr pBs ⋆ BwenProbMem probOutPtr ps' ⋆ R) m0)) →
        Q (ok, ()) m'

def bwenL0CardSolveBytesSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (probPtr, plen, cfgPtr, clen, workPtr, wlen, ()) m Q _ =>
    ∃ (pBs cBs wBs : List UInt8) (R : Mem 64 → Prop),
      (bytes probPtr pBs ⋆ bytes cfgPtr cBs ⋆ bytes workPtr wBs ⋆ R) m ∧
      plen.toNat = pBs.length ∧ clen.toNat = cBs.length ∧ wlen.toNat = wBs.length ∧
      pBs.length < 2 ^ 60 ∧ cBs.length < 2 ^ 60 ∧ wBs.length < 2 ^ 60 ∧
      ∀ (rc : BitVec 64) (wBs' : List UInt8) (m' : Mem 64),
        wBs'.length = wBs.length →
        (rc = 0#64 ∨ rc = 1#64) →
        (bytes probPtr pBs ⋆ bytes cfgPtr cBs ⋆ bytes workPtr wBs' ⋆ R) m' →
        (rc = 1#64 → BwenL0CardBytesWitness pBs cBs wBs') →
        Q (rc, ()) m'

def bwenL0CardPathBytesSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (probPtr, plen, cfgPtr, clen, workPtr, wlen, ()) m Q _ =>
    ∃ (pBs cBs wBs : List UInt8) (R : Mem 64 → Prop),
      (bytes probPtr pBs ⋆ bytes cfgPtr cBs ⋆ bytes workPtr wBs ⋆ R) m ∧
      plen.toNat = pBs.length ∧ clen.toNat = cBs.length ∧ wlen.toNat = wBs.length ∧
      pBs.length < 2 ^ 60 ∧ cBs.length < 2 ^ 60 ∧ wBs.length < 2 ^ 60 ∧
      ∀ (rc : BitVec 64) (wBs' : List UInt8) (m' : Mem 64),
        wBs'.length = wBs.length →
        (rc = 0#64 ∨ rc = 1#64) →
        (bytes probPtr pBs ⋆ bytes cfgPtr cBs ⋆ bytes workPtr wBs' ⋆ R) m' →
        (rc = 1#64 → BwenL0CardPathBytesWitness pBs cBs wBs') →
        Q (rc, ()) m'

/-! ## 5. Segment & Module Table Assembly (`52` fns = `39` Checker + `13` L0Card) -/

def l0CardSolverFns : List Fn :=
  [bwen_l0_card_work_bytes, bwen_l0_card_validate_prob,
   bwen_l0_card_primal_upper, bwen_l0_card_pool_insert,
   bwen_l0_card_try_close_leaf, bwen_l0_card_compute_conj,
   bwen_l0_card_select_mu, bwen_l0_card_node_dual_lower,
   bwen_l0_card_screen_node, bwen_l0_card_node_propose,
   bwen_l0_card_dfs_core, bwen_l0_card_parse_prob_arena,
   bwen_l0_card_solve_arena, bwen_l0_card_solve_bytes,
   bwen_l0_card_path_arena, bwen_l0_card_path_bytes]

def l0CardSolverSpecs : List SpecEntry :=
  [⟨"bwen_l0_card_work_bytes", [i64, i64, i64, i64], [i64],
     bwenL0CardWorkBytesSpec, true⟩,
   ⟨"bwen_l0_card_validate_prob", [i64, i64], [.bool],
     bwenL0CardValidateProbSpec, true⟩,
   ⟨"bwen_l0_card_primal_upper", [i64, i64, i64, i64, i64], [.bool],
     bwenL0CardPrimalUpperSpec, true⟩,
   ⟨"bwen_l0_card_pool_insert", [i64, i64, f64, i64, i64], [i64],
     bwenL0CardPoolInsertSpec, true⟩,
   ⟨"bwen_l0_card_try_close_leaf", [i64, f64, f64, i64], [.bool],
     bwenL0CardTryCloseLeafSpec, true⟩,
   ⟨"bwen_l0_card_compute_conj", [i64, i64, i64, i64, i64], [.bool],
     bwenL0CardComputeConjSpec, true⟩,
   ⟨"bwen_l0_card_select_mu", [i64, i64, i64, i64, i64, i64], [f64],
     bwenL0CardSelectMuSpec, true⟩,
   ⟨"bwen_l0_card_node_dual_lower", [i64, i64, i64, i64, f64], [.bool],
     bwenL0CardNodeDualLowerSpec, true⟩,
   ⟨"bwen_l0_card_screen_node", [i64, i64, i64, i64, f64, f64], [i64],
     bwenL0CardScreenNodeSpec, true⟩,
   ⟨"bwen_l0_card_node_propose", [i64, i64, i64, i64, i64, f64], [],
     bwenL0CardNodeProposeSpec, true⟩,
   ⟨"bwen_l0_card_dfs_core", [i64, i64, i64, f64, i64, i64], [.bool],
     bwenL0CardDfsCoreSpec, true⟩,
   ⟨"bwen_l0_card_parse_prob_arena", [i64, i64, i64], [.bool],
     bwenL0CardParseProbArenaSpec, true⟩,
   ⟨"bwen_l0_card_solve_arena", [i64, i64, i64, i64, i64, i64], [i64],
     bwenL0CardSolveBytesSpec, true⟩,
   ⟨"bwen_l0_card_solve_bytes", [i64, i64, i64, i64, i64, i64], [i64],
     bwenL0CardSolveBytesSpec, true⟩,
   ⟨"bwen_l0_card_path_arena", [i64, i64, i64, i64, i64, i64], [i64],
     bwenL0CardPathBytesSpec, true⟩,
   ⟨"bwen_l0_card_path_bytes", [i64, i64, i64, i64, i64, i64], [i64],
     bwenL0CardPathBytesSpec, true⟩]

def bwenL0CardSolverSpecs : List SpecEntry :=
  bwenCheckerSpecs ++ l0CardSolverSpecs

def bwenL0CardSolverEnv : Env :=
  Env.ofTable bwenL0CardSolverSpecs

end

public theorem bwenL0CardStateStruct_toWords_length (st : BwenL0CardStateStruct) :
    st.toWords.length = 24 := rfl

public theorem l0CardPtEq_refl (st0 : BwenL0CardStateStruct) : L0CardPtEq st0 st0 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

public theorem l0CardSolverSpecs_sigs :
    l0CardSolverSpecs.map SpecEntry.sig = l0CardSolverFns.map Fn.sig := rfl

public theorem bwenL0CardSolverFns_eq :
    Src.L0CardSolver.bwenL0CardSolverMod.fns =
      Src.Checker.bwenCheckerMod.fns ++ l0CardSolverFns := by
  c0_kernel_rfl

public theorem bwenL0CardSolverSpecs_sigs :
    bwenL0CardSolverSpecs.map SpecEntry.sig =
      Src.L0CardSolver.bwenL0CardSolverMod.fns.map Fn.sig := by
  rw [bwenL0CardSolverFns_eq]
  simp only [bwenL0CardSolverSpecs, List.map_append, bwenCheckerSpecs_sigs,
    l0CardSolverSpecs_sigs]

public theorem bwenL0CardSolverSpecs_names :
    bwenL0CardSolverSpecs.map SpecEntry.name =
      Src.L0CardSolver.bwenL0CardSolverMod.fns.map Fn.name :=
  names_eq_of_sigs_eq bwenL0CardSolverSpecs_sigs

public theorem bwenL0CardSolverMod_checkAcyclicTrie :
    Src.L0CardSolver.bwenL0CardSolverMod.checkAcyclicTrie = true := by
  t_kernel_rfl

public theorem bwenL0CardSolverMod_allWf :
    AllFns Fn.Wf Src.L0CardSolver.bwenL0CardSolverMod.fns :=
  allFns_of_mem Src.L0CardSolver.fns_wf

public theorem bwenL0CardSolverSpecs_nodup :
    (bwenL0CardSolverSpecs.map SpecEntry.name).Nodup :=
  nodup_of_checkAcyclicTrie bwenL0CardSolverMod_checkAcyclicTrie
    bwenL0CardSolverSpecs_names

public theorem bwenL0CardSolverEnv_sat :
    bwenL0CardSolverEnv.Sat bwenL0CardSolverSpecs :=
  Env.Sat.ofTable bwenL0CardSolverSpecs_nodup (fun _ h => h)

public theorem bwenL0CardSolverEnv_has_solve_arena :
    bwenL0CardSolverEnv.Has "bwen_l0_card_solve_arena" bwenL0CardSolveBytesSpec :=
  Env.Sat.has
    (e := ⟨"bwen_l0_card_solve_arena", [i64, i64, i64, i64, i64, i64], [i64],
      bwenL0CardSolveBytesSpec, true⟩)
    bwenL0CardSolverEnv_sat
    (by simp [bwenL0CardSolverSpecs, l0CardSolverSpecs]) (by xfree)

public theorem bwenL0CardSolverEnv_has_solve_bytes :
    bwenL0CardSolverEnv.Has "bwen_l0_card_solve_bytes" bwenL0CardSolveBytesSpec :=
  Env.Sat.has
    (e := ⟨"bwen_l0_card_solve_bytes", [i64, i64, i64, i64, i64, i64], [i64],
      bwenL0CardSolveBytesSpec, true⟩)
    bwenL0CardSolverEnv_sat
    (by simp [bwenL0CardSolverSpecs, l0CardSolverSpecs]) (by xfree)

public theorem bwenL0CardSolverEnv_has_path_arena :
    bwenL0CardSolverEnv.Has "bwen_l0_card_path_arena" bwenL0CardPathBytesSpec :=
  Env.Sat.has
    (e := ⟨"bwen_l0_card_path_arena", [i64, i64, i64, i64, i64, i64], [i64],
      bwenL0CardPathBytesSpec, true⟩)
    bwenL0CardSolverEnv_sat
    (by simp [bwenL0CardSolverSpecs, l0CardSolverSpecs]) (by xfree)

public theorem bwenL0CardSolverEnv_has_path_bytes :
    bwenL0CardSolverEnv.Has "bwen_l0_card_path_bytes" bwenL0CardPathBytesSpec :=
  Env.Sat.has
    (e := ⟨"bwen_l0_card_path_bytes", [i64, i64, i64, i64, i64, i64], [i64],
      bwenL0CardPathBytesSpec, true⟩)
    bwenL0CardSolverEnv_sat
    (by simp [bwenL0CardSolverSpecs, l0CardSolverSpecs]) (by xfree)

end LeanQbe.T.Examples.NumOpt.Proofs.L0CardSpecs
