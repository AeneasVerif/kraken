/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Spec.L0.L0PwqDuality
public import LeanQbe.T.Examples.NumOpt.Spec.L0.L0TopMPool
public import LeanQbe.T.Examples.NumOpt.Src.L0.PwqChecker
public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerSpecs
public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardSpecs
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Frontend.C0.ProjectElab
meta import LeanQbe.T.Frontend.C0.ProjectElab
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.L0.PwqChecker.Specs`: Canonical Specs for `bwen_pwq_l0_checker.h` (`36` Fns)

Hoisted specifications decoupling all `Proofs/L0/PwqChecker/*` procedure proof modules:
1. `PWQ1` / `PWC1` wire constants, `PwqProbData` & zero-bloat `decodePwqProbWords`,
   `PwqNode` / `PwqNodeConsistentRaw` / `PwqFeas` / `PwqPoolInv` (with bridges to
   `Spec.PwqTopMPoolInv` and `Spec.PwqTopMMinEffectPoolInv`) + `PwqObbtBoxRefines`.
2. Exact SysV LP64 struct layouts (`BwenPwqProbStruct` 104 B, `BwenPwqOutStruct` 56 B,
   `BwenPwqStateStruct` 304 B), `PwqProbBufs`/`PwqProbMem`, `PwqBufs`/`PwqBufsWf`/`PwqStateMem`,
   `PwqPtEq`, `ValidatedPwqProb`, `PwqColNormCacheOk`, and `BwenPwqL0CheckerBytesWitness`.
3. Canonical `Spec` definitions for all `18` `bwen_pwq_l0_checker.h` functions on top of
   `pwqIv64Specs` (`18` fns, `36` total), plus `bwenPwqL0CheckerFns_eq` and `O(1)` capability
   extractors (`<= std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.L0.PwqChecker.Specs

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.L0.PwqChecker
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardSpecs

@[expose] public section

/-! ## 1. `PWQ1` / `PWC1` Wire Constants & Bit Helpers -/

def pwq1Magic : BitVec 64 := 0x31515750#64
def pwc1Magic : BitVec 64 := 0x31435750#64
def pwq1Version : BitVec 64 := 1#64
def pwq1ProbHdrBytes : Nat := 64
def pwq1OutHdrBytes : Nat := 64
def pwc1HdrWords : Nat := 8
def pwq1MaxDim : Nat := 1048576
def pwq1MaxP : Nat := 16384
def pwq1MaxM : Nat := 64

def pwq1FlagExactK : BitVec 64 := 1#64
def pwq1FlagCompDist : BitVec 64 := 2#64
def pwq1FlagMinEff : BitVec 64 := 4#64
def pwq1FlagObbt : BitVec 64 := 8#64
def pwq1Flags : List (BitVec 64) :=
  [pwq1FlagExactK, pwq1FlagCompDist, pwq1FlagMinEff, pwq1FlagObbt]

def pwq1OpSparseBeta : BitVec 64 := 1#64
def pwq1OpBranch : BitVec 64 := 2#64
def pwq1OpSos1Branch : BitVec 64 := 3#64
def pwq1OpSos1Split : BitVec 64 := 4#64
def pwq1OpSos1Singleton : BitVec 64 := 5#64
def pwq1OpInfeas : BitVec 64 := 6#64
def pwq1OpCollapse0 : BitVec 64 := 7#64
def pwq1OpCollapse1 : BitVec 64 := 8#64
def pwq1OpDualPrune : BitVec 64 := 9#64
def pwq1OpCloseLeaf : BitVec 64 := 10#64
def pwq1OpScreen : BitVec 64 := 11#64
def pwq1OpObbt : BitVec 64 := 12#64
def pwq1Ops : List (BitVec 64) :=
  [pwq1OpSparseBeta, pwq1OpBranch, pwq1OpSos1Branch, pwq1OpSos1Split,
   pwq1OpSos1Singleton, pwq1OpInfeas, pwq1OpCollapse0, pwq1OpCollapse1,
   pwq1OpDualPrune, pwq1OpCloseLeaf, pwq1OpScreen, pwq1OpObbt]

def pwq1ScrKindFix0 : BitVec 64 := 0#64
def pwq1ScrKindFix1 : BitVec 64 := 1#64
def pwq1ScrKindMpComp : BitVec 64 := 2#64
def pwq1ScrKindMpDom0 : BitVec 64 := 3#64

def pwq1Undec : BitVec 8 := 0#8
def pwq1Fixed0 : BitVec 8 := 1#8
def pwq1Fixed1 : BitVec 8 := 2#8
def pwq1MpBase : BitVec 8 := 3#8

def pwq1ErrOk : BitVec 64 := 0#64
def pwq1ErrBadProb : BitVec 64 := 1#64
def pwq1ErrPrimalInfeas : BitVec 64 := 2#64
def pwq1ErrPrimalNonfin : BitVec 64 := 3#64
def pwq1ErrDualInfeas : BitVec 64 := 4#64
def pwq1ErrDualNonfin : BitVec 64 := 5#64
def pwq1ErrGapAboveTol : BitVec 64 := 6#64
def pwq1ErrBadBuf : BitVec 64 := 7#64
def pwq1ErrBadCert : BitVec 64 := 8#64

def pwq1HasExactK (flags : BitVec 64) : Bool := (flags &&& pwq1FlagExactK) != 0#64
def pwq1HasCompDist (flags : BitVec 64) : Bool := (flags &&& pwq1FlagCompDist) != 0#64
def pwq1HasMinEff (flags : BitVec 64) : Bool := (flags &&& pwq1FlagMinEff) != 0#64
def pwq1HasObbt (flags : BitVec 64) : Bool := (flags &&& pwq1FlagObbt) != 0#64
def pwq1PoolM (flags : BitVec 64) : Nat := ((flags >>> 8) &&& 255#64).toNat
def pwq1MaxDepth (flags : BitVec 64) : Nat := ((flags >>> 16) &&& 65535#64).toNat

def pwq1CardMode (flags : BitVec 64) (K : Nat) : CardMode :=
  if pwq1HasExactK flags then .exact K else .atMost K

/-- Exact `PWQ1` problem buffer byte size (`0` on invalid dims). -/
def pwq1ProbBytesSize (n p : Nat) : Nat :=
  if n == 0 || p == 0 || n > pwq1MaxDim || p > pwq1MaxP then 0
  else pwq1ProbHdrBytes + n * p * 8 + n * 40 + p * 40

/-- Exact 8-byte-aligned scratch size matching `pwq1_work_bytes` (`0` on invalid dims). -/
def pwq1WorkBytes (n p poolM maxD : Nat) : Nat :=
  if n == 0 || p == 0 || poolM == 0 || maxD == 0 ||
     n > pwq1MaxDim || p > pwq1MaxP || poolM > pwq1MaxM || maxD > p + 2 then 0
  else
    let stride := bwenAlign8 p
    pwq1OutHdrBytes + poolM * 8 + poolM * p * 8 + bwenAlign8 104 + bwenAlign8 304 +
    2 * n * 8 + p * 8 + stride + maxD * stride + maxD * 8 +
    p * 8 + 64 * 8 + 64 * 8 + 4 * p * 8

/-! ## 2. Pure `PWQ1` Semantics, Node Model, `PwqPoolInv`, `PwqObbtBoxRefines`, & Wire Decoder -/

/-- Replace `P.hi` with tightened upper bounds `hi'` (preserving `n, p, X, y, lo, penalties`
definitionally for zero-cast `PwqObbtBoxRefines` replay). -/
def pwqUnifiedProbWithHi (P : UnifiedProb) (hi' : Fin P.p → Option Rat)
    (hbox' : ∀ j, optBoundLe (P.lo j) (hi' j) = true) : UnifiedProb where
  n := P.n; p := P.p; ng := P.ng; hn := P.hn; hp := P.hp; hng := P.hng
  X := P.X; y := P.y; lamPos := P.lamPos; lamNeg := P.lamNeg; rho := P.rho
  lo := P.lo; hi := hi'; hlamPos := P.hlamPos; hlamNeg := P.hlamNeg; hrho := P.hrho
  hbox := hbox'; gPtr := P.gPtr; gKind := P.gKind; gWeight := P.gWeight
  hgPtr0 := P.hgPtr0; hgPtrLast := P.hgPtrLast; hgPtrMono := P.hgPtrMono; hgWeight := P.hgWeight

/-- Upper-bound order `a ≤ b` where `none` represents `+∞`. -/
def pwqHiOptLe (a b : Option Rat) : Prop :=
  match a, b with
  | _, none => True
  | none, some _ => False
  | some x, some y => x ≤ y

/-- Nat-indexed compound-cluster mutual exclusion (`COMP_DISTINCT`). -/
def PwqCompDisjointFeasNat {p : Nat} (compId : Fin p → Nat) (β : RVec p) : Prop :=
  ∀ j₁ j₂ : Fin p, j₁ ≠ j₂ → compId j₁ = compId j₂ → β j₁ = 0 ∨ β j₂ = 0

/-- Valid `PWQ1` problem predicate on `(P, ch, lam0, flags, nComps, compId)`. -/
def PwqValidProb (P : UnifiedProb) (ch : PwqChannels P.n) (lam0 : RVec P.p)
    (flags : BitVec 64) (nComps : Nat) (compId : Fin P.p → Nat) : Prop :=
  P.ng = 0 ∧ (∀ g : Fin P.effNg, P.gKind g = .bwen) ∧ P.p ≤ pwq1MaxP ∧
  PwqValidChannels ch ∧
  (∀ j : Fin P.p, loSat (P.lo j) 0 ∧ hiSat (P.hi j) 0 ∧ 0 ≤ lam0 j) ∧
  (if pwq1HasCompDist flags then 1 ≤ nComps ∧ nComps ≤ P.p ∧ ∀ j : Fin P.p, compId j < nComps
   else nComps = 0)

/-- Full `PWQ1` primal feasibility combining Box, Cardinality, optional MinEffect, and optional
`COMP_DISTINCT`. -/
def PwqFeas (P : UnifiedProb) (flags : BitVec 64) (K : Nat) (dmin : Rat)
    (compId : Fin P.p → Nat) (β : RVec P.p) : Prop :=
  P.BoxFeas β ∧ CardFeas (pwq1CardMode flags K) β ∧
  (pwq1HasMinEff flags = true → MinEffectFeas dmin β) ∧
  (pwq1HasCompDist flags = true → PwqCompDisjointFeasNat compId β)

/-- Sublevel OBBT refinement invariant linking original `P` to tightened upper bounds `hi'`:
every `P`-feasible `β` either satisfies `hi'` or is already dominated by `pool[M - 1]` within
`tol`. -/
def PwqObbtBoxRefines (P : UnifiedProb) (ch : PwqChannels P.n) (lam0 : RVec P.p)
    (flags : BitVec 64) (K : Nat) (dmin : Rat) (compId : Fin P.p → Nat)
    (M : Nat) (pool : TopMPool P.p) (tol : Rat) (hi' : Fin P.p → Option Rat) : Prop :=
  (∀ j : Fin P.p, pwqHiOptLe (hi' j) (P.hi j) ∧ hiSat (hi' j) 0) ∧
  ∀ β : RVec P.p, PwqFeas P flags K dmin compId β →
    (∀ j : Fin P.p, hiSat (hi' j) (β j)) ∨
    (pool.len = M ∧ 0 < M ∧ pool.pHi (M - 1) - pwqL0Obj P ch lam0 β ≤ tol)

/-- A single `PWC1` BnB node `(raw[0..p), mm)` where `0 = UNDEC`, `1 = FIXED0`, `2 = FIXED1`,
`3 + g = MUST_PICK(g)` (`g < 64`). -/
structure PwqNode (p : Nat) where
  raw : Fin p → BitVec 8
  mm : BitVec 64

/-- Semantic consistency of `β` with a `PwqNode` (`FIXED0`, `FIXED1`, and active `MUST_PICK`). -/
def PwqNodeConsistentRaw {p : Nat} (nd : PwqNode p) (β : RVec p) : Prop :=
  (∀ j : Fin p, nd.raw j = 1#8 → β j = 0) ∧
  (∀ j : Fin p, nd.raw j = 2#8 → β j ≠ 0) ∧
  (∀ g : Fin 64, ((nd.mm >>> g.val) &&& 1#64) = 1#64 →
    ∃ j : Fin p, nd.raw j = BitVec.ofNat 8 (3 + g.val) ∧ β j ≠ 0)

/-- Well-formedness of a `PwqNode`: every byte is `< 67`, every `3 + g` byte has bit `g` set in
`mm`, and under `COMP_DISTINCT` every `MUST_PICK` group lies inside a single compound cluster. -/
def PwqNodeWf {p : Nat} (flags : BitVec 64) (compId : Fin p → Nat) (nd : PwqNode p) : Prop :=
  (∀ j : Fin p, nd.raw j = 0#8 ∨ nd.raw j = 1#8 ∨ nd.raw j = 2#8 ∨
    ∃ g : Fin 64, nd.raw j = BitVec.ofNat 8 (3 + g.val) ∧ ((nd.mm >>> g.val) &&& 1#64) = 1#64) ∧
  (pwq1HasCompDist flags = true →
    ∀ (g : Fin 64) (j₁ j₂ : Fin p),
      nd.raw j₁ = BitVec.ofNat 8 (3 + g.val) →
      nd.raw j₂ = BitVec.ofNat 8 (3 + g.val) → compId j₁ = compId j₂)

/-- Root node (all `UNDEC`, `mm = 0`). -/
def pwqRootNode (p : Nat) : PwqNode p := ⟨fun _ => 0#8, 0#64⟩

/-- Decode node slot `k` from `(assignBs, mmWs)`. -/
def decodePwqNode (p stride : Nat) (assignBs : List (BitVec 8)) (mmWs : List (BitVec 64))
    (k : Nat) : PwqNode p where
  raw := fun j => assignBs.getD (k * stride + j.val) 0#8
  mm := mmWs.getD k 0#64

/-- Decode top `sp` DFS stack nodes (top-of-stack = head). -/
def decodePwqStack (p stride : Nat) (assignBs : List (BitVec 8)) (mmWs : List (BitVec 64)) :
    Nat → List (PwqNode p)
  | 0 => []
  | sp + 1 => decodePwqNode p stride assignBs mmWs sp :: decodePwqStack p stride assignBs mmWs sp

/-- Top-`M` pool validity under `PwqFeas` and `pwqL0Obj`. -/
def PwqPoolValid (P : UnifiedProb) (ch : PwqChannels P.n) (lam0 : RVec P.p)
    (flags : BitVec 64) (K : Nat) (dmin : Rat) (compId : Fin P.p → Nat)
    (M : Nat) (pool : TopMPool P.p) : Prop :=
  pool.len ≤ M ∧
  (∀ a : Nat, a < pool.len →
    PwqFeas P flags K dmin compId (pool.beta a) ∧
    pwqL0Obj P ch lam0 (pool.beta a) ≤ pool.pHi a) ∧
  (∀ a b : Nat, a < pool.len → b < pool.len → a ≠ b → ¬ suppEq (pool.beta a) (pool.beta b)) ∧
  (∀ a b : Nat, a ≤ b → b < pool.len → pool.pHi a ≤ pool.pHi b)

/-- 3-clause Top-`M` + SOS1 open-DFS-stack invariant maintained across the entire `PWC1` replay. -/
def PwqPoolInv (P : UnifiedProb) (ch : PwqChannels P.n) (lam0 : RVec P.p)
    (flags : BitVec 64) (K : Nat) (dmin : Rat) (compId : Fin P.p → Nat)
    (M : Nat) (pool : TopMPool P.p) (tol : Rat)
    (stack : List (PwqNode P.p)) : Prop :=
  PwqPoolValid P ch lam0 flags K dmin compId M pool ∧
  (∀ nd ∈ stack, PwqNodeWf flags compId nd) ∧
  ∀ β : RVec P.p, PwqFeas P flags K dmin compId β →
    (∃ a : Nat, a < pool.len ∧ suppEq β (pool.beta a) ∧
      pool.pHi a - pwqL0Obj P ch lam0 β ≤ tol) ∨
    (∃ nd ∈ stack, PwqNodeConsistentRaw nd β) ∨
    (pool.len = M ∧ 0 < M ∧ pool.pHi (M - 1) - pwqL0Obj P ch lam0 β ≤ tol)

/-- Decoded `PWQ1` problem payload `(prob, ch, hValid)` (before certificate `lam0`). -/
structure PwqProbData where
  prob : UnifiedProb
  ch : PwqChannels prob.n
  hValid : PwqValidChannels ch

/-- Boolean check that all `n` PWQ channels at `(offWp, offWn, offDl, offDh)` are valid. -/
def pwqChansOk (pws : List (BitVec 64)) (n offWp offWn offDl offDh : Nat) : Bool :=
  (List.finRange n).all fun i =>
    let wpB := pws.getD (offWp + i.val) 0#64
    let wnB := pws.getD (offWn + i.val) 0#64
    let dlB := pws.getD (offDl + i.val) 0#64
    let dhB := pws.getD (offDh + i.val) 0#64
    let wp := f64ValRat wpB
    let wn := f64ValRat wnB
    f64IsFinite wpB && decide (0 ≤ wp) &&
    f64IsFinite wnB && decide (0 ≤ wn) &&
    match decodeLoBound dlB, decodeHiBound dhB with
    | some dlO, some dhO =>
      (match dlO with | none => true | some dl => decide (dl ≤ 0)) &&
      (match dhO with | none => true | some dh => decide (0 ≤ dh)) &&
      (if wp == 0 then decide (dhO = some 0) else true) &&
      (if wn == 0 then decide (dlO = some 0) else true)
    | _, _ => false

/-- Boolean check that `lo[j] ≤ 0 ≤ hi[j]` for all `j < p`. -/
def pwqBoxZeroOk (pws : List (BitVec 64)) (p offLo offHi : Nat) : Bool :=
  (List.finRange p).all fun j =>
    match decodeLoBound (pws.getD (offLo + j.val) 0#64),
          decodeHiBound (pws.getD (offHi + j.val) 0#64) with
    | some loO, some hiO =>
      (match loO with | none => true | some l => decide (l ≤ 0)) &&
      (match hiO with | none => true | some h => decide (0 ≤ h))
    | _, _ => false

end

public theorem pwqChansOk_sound {pws : List (BitVec 64)} {n offWp offWn offDl offDh : Nat}
    (h : pwqChansOk pws n offWp offWn offDl offDh = true) :
    PwqValidChannels (n := n)
      { wPos := fun (i : Fin n) => f64ValRat (pws.getD (offWp + i.val) 0#64)
        wNeg := fun (i : Fin n) => f64ValRat (pws.getD (offWn + i.val) 0#64)
        dLo := fun (i : Fin n) => (decodeLoBound (pws.getD (offDl + i.val) 0#64)).getD none
        dHi := fun (i : Fin n) => (decodeHiBound (pws.getD (offDh + i.val) 0#64)).getD none } := by
  intro i
  have hi := checkAllFin_sound _ h i
  simp only [Bool.and_eq_true] at hi
  rcases hi with ⟨⟨⟨⟨_, hwp⟩, _⟩, hwn⟩, hrest⟩
  have hwp' : 0 ≤ f64ValRat (pws.getD (offWp + i.val) 0#64) := of_decide_eq_true hwp
  have hwn' : 0 ≤ f64ValRat (pws.getD (offWn + i.val) 0#64) := of_decide_eq_true hwn
  unfold PwqChannelValid; dsimp only
  cases hdl : decodeLoBound (pws.getD (offDl + i.val) 0#64) with
  | none => rw [hdl] at hrest; cases hrest
  | some dlO =>
    cases hdh : decodeHiBound (pws.getD (offDh + i.val) 0#64) with
    | none => rw [hdl, hdh] at hrest; cases hrest
    | some dhO =>
      rw [hdl, hdh] at hrest
      simp only [Bool.and_eq_true] at hrest
      rcases hrest with ⟨⟨⟨hdl0, hdh0⟩, hzP⟩, hzN⟩
      dsimp only [Option.getD_some]
      refine ⟨hwp', hwn', ?_, ?_, ?_, ?_⟩
      · cases dlO with
        | none => trivial
        | some dl => exact of_decide_eq_true hdl0
      · cases dhO with
        | none => trivial
        | some dh => exact of_decide_eq_true hdh0
      · intro hw0
        have hbeq : (f64ValRat (pws.getD (offWp + i.val) 0#64) == 0) = true :=
          beq_iff_eq.mpr hw0
        rw [hbeq] at hzP; simp only [↓reduceIte] at hzP; exact of_decide_eq_true hzP
      · intro hw0
        have hbeq : (f64ValRat (pws.getD (offWn + i.val) 0#64) == 0) = true :=
          beq_iff_eq.mpr hw0
        rw [hbeq] at hzN; simp only [↓reduceIte] at hzN; exact of_decide_eq_true hzN

public theorem pwqBoxZeroOk_optBoundLe {pws : List (BitVec 64)} {p offLo offHi : Nat}
    (h : pwqBoxZeroOk pws p offLo offHi = true) :
    ∀ j : Fin p,
      optBoundLe ((decodeLoBound (pws.getD (offLo + j.val) 0#64)).getD none)
                 ((decodeHiBound (pws.getD (offHi + j.val) 0#64)).getD none) = true := by
  intro j
  have hj := checkAllFin_sound _ h j
  cases hdl : decodeLoBound (pws.getD (offLo + j.val) 0#64) with
  | none => rw [hdl] at hj; cases hj
  | some loO =>
    cases hdh : decodeHiBound (pws.getD (offHi + j.val) 0#64) with
    | none => rw [hdl, hdh] at hj; cases hj
    | some hiO =>
      rw [hdl, hdh] at hj; simp only [Bool.and_eq_true] at hj
      dsimp only [Option.getD_some, optBoundLe]
      cases loO with
      | none => rfl
      | some l =>
        cases hiO with
        | none => rfl
        | some u =>
          exact decide_eq_true (Rat.le_trans (of_decide_eq_true hj.1) (of_decide_eq_true hj.2))

public theorem pwq_gPtr_mono_one (p : Nat) (hp : 1 ≤ p) :
    ∀ g : Fin (if (0 : Nat) == 0 then 1 else 0),
      (if g.castSucc.val = 0 then 0 else p) < (if g.succ.val = 0 then 0 else p) := by
  intro g
  have h0 : g.val = 0 := Nat.eq_zero_of_le_zero (Nat.le_sub_one_of_lt g.isLt)
  change (if g.val = 0 then 0 else p) < (if g.val + 1 = 0 then 0 else p)
  rw [h0]; simp [Nat.lt_of_lt_of_le Nat.zero_lt_one hp]

public theorem pwq_gPtr_last_one (p : Nat) :
    (if (⟨if (0 : Nat) == 0 then 1 else 0, Nat.lt_succ_self _⟩ :
        Fin ((if (0 : Nat) == 0 then 1 else 0) + 1)).val = 0 then 0 else p) = p := rfl

@[expose] public section

/-- Non-telescopic `PwqProbData` builder (zero inline `by` proofs ⇒ zero `.olean` bloat). -/
def buildPwqProbDataFromValidated (pws : List (BitVec 64)) (n p : Nat)
    (hn : 1 ≤ n ∧ n ≤ bwenMaxDim) (hp : 1 ≤ p ∧ p ≤ bwenMaxDim) : Option PwqProbData :=
  let offX := 8
  let offY := offX + n * p
  let offWp := offY + n
  let offWn := offWp + n
  let offDl := offWn + n
  let offDh := offDl + n
  let offLp := offDh + n
  let offLn := offLp + p
  let offRho := offLn + p
  let offLo := offRho + p
  let offHi := offLo + p
  let xOk := (List.finRange n).all fun i =>
    (List.finRange p).all fun j => f64IsFinite (pws.getD (offX + j.val * n + i.val) 0#64)
  if hval : xOk = true ∧
      probYOk pws n offY = true ∧
      pwqChansOk pws n offWp offWn offDl offDh = true ∧
      probNonnegVecOk pws p offLp = true ∧
      probNonnegVecOk pws p offLn = true ∧
      probNonnegVecOk pws p offRho = true ∧
      pwqBoxZeroOk pws p offLo offHi = true then
    let P : UnifiedProb := {
      n := n
      p := p
      ng := 0
      hn := hn
      hp := hp
      hng := Nat.zero_le p
      X := fun i j => f64ValRat (pws.getD (offX + j.val * n + i.val) 0#64)
      y := fun i => f64ValRat (pws.getD (offY + i.val) 0#64)
      lamPos := fun j => f64ValRat (pws.getD (offLp + j.val) 0#64)
      lamNeg := fun j => f64ValRat (pws.getD (offLn + j.val) 0#64)
      rho := fun j => f64ValRat (pws.getD (offRho + j.val) 0#64)
      lo := fun j => (decodeLoBound (pws.getD (offLo + j.val) 0#64)).getD none
      hi := fun j => (decodeHiBound (pws.getD (offHi + j.val) 0#64)).getD none
      hlamPos := probNonnegVec_sound hval.2.2.2.1
      hlamNeg := probNonnegVec_sound hval.2.2.2.2.1
      hrho := probNonnegVec_sound hval.2.2.2.2.2.1
      hbox := pwqBoxZeroOk_optBoundLe hval.2.2.2.2.2.2
      gPtr := fun k => if k.val = 0 then 0 else p
      gKind := fun _ => .bwen
      gWeight := fun _ => 0
      hgPtr0 := rfl
      hgPtrLast := pwq_gPtr_last_one p
      hgPtrMono := pwq_gPtr_mono_one p hp.1
      hgWeight := fun _ => Rat.le_refl
    }
    let ch : PwqChannels P.n := {
      wPos := fun i => f64ValRat (pws.getD (offWp + i.val) 0#64)
      wNeg := fun i => f64ValRat (pws.getD (offWn + i.val) 0#64)
      dLo := fun i => (decodeLoBound (pws.getD (offDl + i.val) 0#64)).getD none
      dHi := fun i => (decodeHiBound (pws.getD (offDh + i.val) 0#64)).getD none
    }
    some ⟨P, ch, pwqChansOk_sound hval.2.2.1⟩
  else none

/-- Decode and validate a `PWQ1` flat 64-bit word list into a `PwqProbData`. -/
def decodePwqProbWords (pws : List (BitVec 64)) : Option PwqProbData :=
  if pws.length < 8 then none
  else
    let magic := pws.getD 0 0#64
    let ver := pws.getD 1 0#64
    let n := (pws.getD 2 0#64).toNat
    let p := (pws.getD 3 0#64).toNat
    let ng := pws.getD 4 0#64
    let flags := pws.getD 5 0#64
    let resv := pws.getD 6 0#64
    let totalBytes := (pws.getD 7 0#64).toNat
    let expected := pwq1ProbBytesSize n p
    if hhdr : magic = pwq1Magic ∧ ver = pwq1Version ∧ ng = 0#64 ∧
        flags = 0#64 ∧ resv = 0#64 ∧
        1 ≤ n ∧ n ≤ pwq1MaxDim ∧ 1 ≤ p ∧ p ≤ pwq1MaxP ∧
        expected ≠ 0 ∧ totalBytes = expected ∧ pws.length * 8 = expected then
      buildPwqProbDataFromValidated pws n p
        ⟨hhdr.2.2.2.2.2.1, hhdr.2.2.2.2.2.2.1⟩
        ⟨hhdr.2.2.2.2.2.2.2.1, Nat.le_trans hhdr.2.2.2.2.2.2.2.2.1 (by decide)⟩
    else none

end

/-- Direct bridge from empty-stack `PwqPoolInv` (no `COMP_DISTINCT`/`MIN_EFFECT`) to
`Spec.PwqTopMPoolInv`. -/
public theorem pwqPoolInv_to_spec_topm {P : UnifiedProb} {ch : PwqChannels P.n} {lam0 : RVec P.p}
    {flags : BitVec 64} {K M : Nat} {dmin tol : Rat} {compId : Fin P.p → Nat}
    {pool : TopMPool P.p}
    (hNoComp : pwq1HasCompDist flags = false)
    (hNoMin : pwq1HasMinEff flags = false)
    (hInv : PwqPoolInv P ch lam0 flags K dmin compId M pool tol []) :
    PwqTopMPoolInv P ch lam0 (pwq1CardMode flags K) M pool tol [] := by
  rcases hInv with ⟨⟨hlen, hval, hdist, hsort⟩, _, hcov⟩
  refine ⟨⟨hlen, fun a ha => ⟨(hval a ha).1.1, (hval a ha).1.2.1, (hval a ha).2⟩, hdist, hsort⟩,
    fun β hβ hcard => ?_⟩
  have hfeas : PwqFeas P flags K dmin compId β :=
    ⟨hβ, hcard, (fun h => by rw [hNoMin] at h; cases h),
      (fun h => by rw [hNoComp] at h; cases h)⟩
  rcases hcov β hfeas with h1 | ⟨_, hmem, _⟩ | h3
  · exact Or.inl h1
  · cases hmem
  · exact Or.inr (Or.inr h3)

/-- Direct bridge from empty-stack `PwqPoolInv` (with `MIN_EFFECT`, no `COMP_DISTINCT`) to
`Spec.PwqTopMMinEffectPoolInv`. -/
public theorem pwqPoolInv_to_spec_min_effect {P : UnifiedProb} {ch : PwqChannels P.n}
    {lam0 : RVec P.p} {flags : BitVec 64} {K M : Nat} {dmin tol : Rat} {compId : Fin P.p → Nat}
    {pool : TopMPool P.p}
    (hNoComp : pwq1HasCompDist flags = false)
    (hMin : pwq1HasMinEff flags = true)
    (hInv : PwqPoolInv P ch lam0 flags K dmin compId M pool tol []) :
    PwqTopMMinEffectPoolInv P ch lam0 (pwq1CardMode flags K) dmin M pool tol [] := by
  rcases hInv with ⟨⟨hlen, hval, hdist, hsort⟩, _, hcov⟩
  refine ⟨⟨⟨hlen, fun a ha => ⟨(hval a ha).1.1, (hval a ha).1.2.1, (hval a ha).2⟩, hdist, hsort⟩,
      fun a ha => (hval a ha).1.2.2.1 hMin⟩,
    fun β hβ hcard hme => ?_⟩
  have hfeas : PwqFeas P flags K dmin compId β :=
    ⟨hβ, hcard, (fun _ => hme), (fun h => by rw [hNoComp] at h; cases h)⟩
  rcases hcov β hfeas with h1 | ⟨_, hmem, _⟩ | h3
  · exact Or.inl h1
  · cases hmem
  · exact Or.inr (Or.inr h3)

/-! ## 3. Exact SysV LP64 Struct Models & Memory Predicates -/

@[expose] public section

/-- Exact SysV LP64 layout of `BwenPwqProb` (`13` words = `104` bytes). -/
structure BwenPwqProbStruct where
  (n p pX pY pWPos pWNeg pDLo pDHi pLamPos pLamNeg pRho pLo pHi : BitVec 64)
  deriving DecidableEq, Repr

def BwenPwqProbStruct.toWords (s : BwenPwqProbStruct) : List (BitVec 64) :=
  [s.n, s.p, s.pX, s.pY, s.pWPos, s.pWNeg, s.pDLo, s.pDHi,
   s.pLamPos, s.pLamNeg, s.pRho, s.pLo, s.pHi]

def BwenPwqProbMem (addr : BitVec 64) (s : BwenPwqProbStruct) : Mem 64 → Prop :=
  array64 addr s.toWords

structure PwqProbBufs where
  (xWs yWs wPosWs wNegWs dLoWs dHiWs lpWs lnWs rhoWs loWs hiWs : List (BitVec 64))

def PwqProbMem (probPtr : BitVec 64) (s : BwenPwqProbStruct) (b : PwqProbBufs) :
    Mem 64 → Prop :=
  BwenPwqProbMem probPtr s ⋆
  array64 s.pX b.xWs ⋆ array64 s.pY b.yWs ⋆
  array64 s.pWPos b.wPosWs ⋆ array64 s.pWNeg b.wNegWs ⋆
  array64 s.pDLo b.dLoWs ⋆ array64 s.pDHi b.dHiWs ⋆
  array64 s.pLamPos b.lpWs ⋆ array64 s.pLamNeg b.lnWs ⋆
  array64 s.pRho b.rhoWs ⋆ array64 s.pLo b.loWs ⋆ array64 s.pHi b.hiWs

/-- Exact SysV LP64 layout of `BwenPwqOut` (`7` words = `56` bytes). -/
structure BwenPwqOutStruct where
  (certified D_lo P_hi gap_hi err_code tmp_lo tmp_hi : BitVec 64)
  deriving DecidableEq, Repr

def BwenPwqOutStruct.toWords (o : BwenPwqOutStruct) : List (BitVec 64) :=
  [o.certified, o.D_lo, o.P_hi, o.gap_hi, o.err_code, o.tmp_lo, o.tmp_hi]

/-- Exact SysV LP64 layout of `BwenPwqState` (`38` words = `304` bytes). -/
structure BwenPwqStateStruct where
  cert : BwenPwqOutStruct
  (pPoolPHi pPoolBeta pWork2n pColNormHi pColNormOk pStackAssign pStackMm : BitVec 64)
  (pClG pMpMax pMpCnt pCjBuf pDhpBuf pTmpBeta pEffHi : BitVec 64)
  (flags cardK poolM maxDepth nComps nEvents stride poolLen sp curPos leavesChecked : BitVec 64)
  (deltaMin nCoeffHi etaN minDLo curDualFit curCtHi : BitVec 64)
  deriving DecidableEq, Repr

def BwenPwqStateStruct.toWords (st : BwenPwqStateStruct) : List (BitVec 64) :=
  st.cert.toWords ++
  [st.pPoolPHi, st.pPoolBeta, st.pWork2n, st.pColNormHi, st.pColNormOk,
   st.pStackAssign, st.pStackMm, st.pClG, st.pMpMax, st.pMpCnt,
   st.pCjBuf, st.pDhpBuf, st.pTmpBeta, st.pEffHi,
   st.flags, st.cardK, st.poolM, st.maxDepth, st.nComps, st.nEvents,
   st.stride, st.poolLen, st.sp, st.curPos, st.leavesChecked,
   st.deltaMin, st.nCoeffHi, st.etaN, st.minDLo, st.curDualFit, st.curCtHi]

def BwenPwqStateMem (addr : BitVec 64) (st : BwenPwqStateStruct) : Mem 64 → Prop :=
  array64 addr st.toWords

/-- Mutable backing arrays owned by `BwenPwqState` (note `pEffHi` is owned by `PwqProbMem` via
`ps.pHi = st.pEffHi` when `PWQ1_FLAG_OBBT` is active, and sits in the caller frame otherwise). -/
structure PwqBufs where
  (poolPHiWs poolBetaWs w2nWs colNormHiWs : List (BitVec 64))
  (colNormOkBs stackAssignBs : List (BitVec 8))
  (stackMmWs clGWs mpMaxWs mpCntWs cjWs dhpWs tmpBetaWs : List (BitVec 64))

def PwqBufsWf (n p M maxD : Nat) (sb : PwqBufs) : Prop :=
  let stride := bwenAlign8 p
  sb.poolPHiWs.length = M ∧ sb.poolBetaWs.length = M * p ∧
  sb.w2nWs.length = 2 * n ∧ sb.colNormHiWs.length = p ∧ sb.colNormOkBs.length = stride ∧
  sb.stackAssignBs.length = maxD * stride ∧ sb.stackMmWs.length = maxD ∧
  sb.clGWs.length = p ∧ sb.mpMaxWs.length = 64 ∧ sb.mpCntWs.length = 64 ∧
  sb.cjWs.length = p ∧ sb.dhpWs.length = p ∧ sb.tmpBetaWs.length = p

def PwqStateMem (stPtr : BitVec 64) (st : BwenPwqStateStruct) (sb : PwqBufs) : Mem 64 → Prop :=
  BwenPwqStateMem stPtr st ⋆
  array64 st.pPoolPHi sb.poolPHiWs ⋆ array64 st.pPoolBeta sb.poolBetaWs ⋆
  array64 st.pWork2n sb.w2nWs ⋆ array64 st.pColNormHi sb.colNormHiWs ⋆
  array (t := i8) st.pColNormOk sb.colNormOkBs ⋆
  array (t := i8) st.pStackAssign sb.stackAssignBs ⋆ array64 st.pStackMm sb.stackMmWs ⋆
  array64 st.pClG sb.clGWs ⋆ array64 st.pMpMax sb.mpMaxWs ⋆ array64 st.pMpCnt sb.mpCntWs ⋆
  array64 st.pCjBuf sb.cjWs ⋆ array64 st.pDhpBuf sb.dhpWs ⋆ array64 st.pTmpBeta sb.tmpBetaWs

/-- Pointer & immutable-config preservation for `BwenPwqStateStruct`. -/
def PwqPtEq (st st0 : BwenPwqStateStruct) : Prop :=
  st.pPoolPHi = st0.pPoolPHi ∧ st.pPoolBeta = st0.pPoolBeta ∧
  st.pWork2n = st0.pWork2n ∧ st.pColNormHi = st0.pColNormHi ∧
  st.pColNormOk = st0.pColNormOk ∧ st.pStackAssign = st0.pStackAssign ∧
  st.pStackMm = st0.pStackMm ∧ st.pClG = st0.pClG ∧
  st.pMpMax = st0.pMpMax ∧ st.pMpCnt = st0.pMpCnt ∧
  st.pCjBuf = st0.pCjBuf ∧ st.pDhpBuf = st0.pDhpBuf ∧
  st.pTmpBeta = st0.pTmpBeta ∧ st.pEffHi = st0.pEffHi ∧
  st.flags = st0.flags ∧ st.cardK = st0.cardK ∧ st.poolM = st0.poolM ∧
  st.maxDepth = st0.maxDepth ∧ st.nComps = st0.nComps ∧ st.nEvents = st0.nEvents ∧
  st.stride = st0.stride ∧ st.deltaMin = st0.deltaMin ∧
  st.nCoeffHi = st0.nCoeffHi ∧ st.etaN = st0.etaN

/-- Precomputed Cauchy-Schwarz constants `(nCoeffHi, etaN)` for dimension `n`. -/
def PwqCsConstsOk (n : Nat) (nCoeffHi etaN : BitVec 64) : Prop :=
  f64IsFinite nCoeffHi = true ∧ f64IsFinite etaN = true ∧
  ∃ nu_hi denom_lo : BitVec 64,
    f64IsFinite nu_hi = true ∧ f64IsFinite denom_lo = true ∧
    (n : Rat) * u64 ≤ f64ValRat nu_hi ∧
    f64ValRat denom_lo ≤ 1 - f64ValRat nu_hi ∧
    0 < f64ValRat denom_lo ∧
    f64ValRat nu_hi / f64ValRat denom_lo ≤ f64ValRat nCoeffHi ∧
    ((n : Rat) * eta64) / f64ValRat denom_lo ≤ f64ValRat etaN

/-- Lazy column-norm cache invariant for `PwqProbBufs`. -/
def PwqColNormCacheOk (P : UnifiedProb) (pb : PwqProbBufs)
    (cnHiWs : List (BitVec 64)) (cnOkBs : List (BitVec 8)) : Prop :=
  ∀ j : Fin P.p, cnOkBs.getD j.val 0#8 ≠ 0#8 →
    f64IsFinite (cnHiWs.getD j.val 0#64) = true ∧
    0 ≤ f64ValRat (cnHiWs.getD j.val 0#64) ∧
    (∀ i : Fin P.n, f64IsFinite (pb.xWs.getD (j.val * P.n + i.val) 0#64) = true) ∧
    normSq (P.col j) ≤ ratSq (f64ValRat (cnHiWs.getD j.val 0#64))

/-- Validated `BwenPwqProb` tied to `(P, ch)` (zero upfront `X` scan). -/
structure ValidatedPwqProb (s : BwenPwqProbStruct) (b : PwqProbBufs)
    (P : UnifiedProb) (ch : PwqChannels P.n) : Prop where
  hn : s.n.toNat = P.n
  hp : s.p.toNat = P.p
  hPng : P.ng = 0
  hPkind : ∀ g : Fin P.effNg, P.gKind g = .bwen
  hPgWeight : ∀ g : Fin P.effNg, P.gWeight g = 0
  hn1 : 1 ≤ P.n
  hnM : P.n ≤ pwq1MaxDim
  hp1 : 1 ≤ P.p
  hpM : P.p ≤ pwq1MaxP
  hxL : b.xWs.length = P.n * P.p
  hyL : b.yWs.length = P.n
  hwPosL : b.wPosWs.length = P.n
  hwNegL : b.wNegWs.length = P.n
  hdLoL : b.dLoWs.length = P.n
  hdHiL : b.dHiWs.length = P.n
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
  hwPosFin : ∀ i : Fin P.n,
    f64IsFinite (b.wPosWs.getD i.val 0#64) = true ∧
    f64ValRat (b.wPosWs.getD i.val 0#64) = ch.wPos i ∧ 0 ≤ ch.wPos i
  hwNegFin : ∀ i : Fin P.n,
    f64IsFinite (b.wNegWs.getD i.val 0#64) = true ∧
    f64ValRat (b.wNegWs.getD i.val 0#64) = ch.wNeg i ∧ 0 ≤ ch.wNeg i
  hdLoDec : ∀ i : Fin P.n, decodeLoBound (b.dLoWs.getD i.val 0#64) = some (ch.dLo i)
  hdHiDec : ∀ i : Fin P.n, decodeHiBound (b.dHiWs.getD i.val 0#64) = some (ch.dHi i)
  hChValid : PwqValidChannels ch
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

/-- Exact `PWQ1` wire layout proof witness for `pwq1_parse_prob_bytes`. -/
def ParsedPwqProbLayout (bufPtr : BitVec 64) (pws : List (BitVec 64))
    (ps : BwenPwqProbStruct) (pb : PwqProbBufs) : Prop :=
  let n := ps.n.toNat; let p := ps.p.toNat
  (bufPtr.toNat % 8 = 0) ∧
  pws.getD 0 0#64 = pwq1Magic ∧ pws.getD 1 0#64 = pwq1Version ∧
  pws.getD 2 0#64 = ps.n ∧ pws.getD 3 0#64 = ps.p ∧
  pws.getD 4 0#64 = 0#64 ∧ pws.getD 5 0#64 = 0#64 ∧ pws.getD 6 0#64 = 0#64 ∧
  1 ≤ n ∧ n ≤ pwq1MaxDim ∧ 1 ≤ p ∧ p ≤ pwq1MaxP ∧
  8 * pws.length = pwq1ProbBytesSize n p ∧
  pws.getD 7 0#64 = BitVec.ofNat 64 (8 * pws.length) ∧
  ps.pX = bufPtr + 64#64 ∧
  ps.pY = ps.pX + BitVec.ofNat 64 (8 * (n * p)) ∧
  ps.pWPos = ps.pY + BitVec.ofNat 64 (8 * n) ∧
  ps.pWNeg = ps.pWPos + BitVec.ofNat 64 (8 * n) ∧
  ps.pDLo = ps.pWNeg + BitVec.ofNat 64 (8 * n) ∧
  ps.pDHi = ps.pDLo + BitVec.ofNat 64 (8 * n) ∧
  ps.pLamPos = ps.pDHi + BitVec.ofNat 64 (8 * n) ∧
  ps.pLamNeg = ps.pLamPos + BitVec.ofNat 64 (8 * p) ∧
  ps.pRho = ps.pLamNeg + BitVec.ofNat 64 (8 * p) ∧
  ps.pLo = ps.pRho + BitVec.ofNat 64 (8 * p) ∧
  ps.pHi = ps.pLo + BitVec.ofNat 64 (8 * p) ∧
  pb.xWs = (pws.drop 8).take (n * p) ∧
  pb.yWs = (pws.drop (8 + n * p)).take n ∧
  pb.wPosWs = (pws.drop (8 + n * p + n)).take n ∧
  pb.wNegWs = (pws.drop (8 + n * p + 2 * n)).take n ∧
  pb.dLoWs = (pws.drop (8 + n * p + 3 * n)).take n ∧
  pb.dHiWs = (pws.drop (8 + n * p + 4 * n)).take n ∧
  pb.lpWs = (pws.drop (8 + n * p + 5 * n)).take p ∧
  pb.lnWs = (pws.drop (8 + n * p + 5 * n + p)).take p ∧
  pb.rhoWs = (pws.drop (8 + n * p + 5 * n + 2 * p)).take p ∧
  pb.loWs = (pws.drop (8 + n * p + 5 * n + 3 * p)).take p ∧
  pb.hiWs = (pws.drop (8 + n * p + 5 * n + 4 * p)).take p

/-- Read-only framing witnesses allowing `lam0`, `comp_id`, `th`, and `cert_w` to alias sub-slices
of `cert_buf` inside `R`. -/
def PwqCertRo (flags : BitVec 64) (lam0Ptr compPtr certWPtr : BitVec 64)
    (lam0Ws compWs certWs : List (BitVec 64)) (R : Mem 64 → Prop) : Prop :=
  ∀ mR, R mR →
    (∃ Rl, (array64 lam0Ptr lam0Ws ⋆ Rl) mR) ∧
    (pwq1HasCompDist flags = true → ∃ Rc, (array64 compPtr compWs ⋆ Rc) mR) ∧
    (∃ Rw, (array64 certWPtr certWs ⋆ Rw) mR)

def PwqStepRo (flags : BitVec 64) (compPtr certWPtr : BitVec 64)
    (compWs certWs : List (BitVec 64)) (R : Mem 64 → Prop) : Prop :=
  ∀ mR, R mR →
    (pwq1HasCompDist flags = true → ∃ Rc, (array64 compPtr compWs ⋆ Rc) mR) ∧
    (∃ Rw, (array64 certWPtr certWs ⋆ Rw) mR)

/-- Exact postcondition of `pwq1_eval_dual_top` at stack top `nd` (packaging dual fit, coordinate
conjugate bounds `cj_buf`, `UNDEC` excesses `dhp_buf`, cluster caps `cl_g`, `MUST_PICK` caps
`mp_max`/`mp_cnt`, and the outward-rounded dual lower bound `D_lo`). -/
def PwqEvalDualTopPost (P : UnifiedProb) (ch : PwqChannels P.n) (lam0 : RVec P.p)
    (flags : BitVec 64) (nComps K : Nat) (dmin : Rat) (compId : Fin P.p → Nat)
    (nd : PwqNode P.p) (thWs : List (BitVec 64)) (muB fitBit dLoBit : BitVec 64)
    (clgWs mmaxWs mcntWs cjWs dhpWs : List (BitVec 64)) : Prop :=
  let θ : RVec P.n := fun i => f64ValRat (thWs.getD i.val 0#64)
  let C : Fin P.p → Rat := fun j => f64ValRat (cjWs.getD j.val 0#64)
  let D : Fin P.p → Rat := fun j => f64ValRat (dhpWs.getD j.val 0#64)
  let clG : Nat → Rat := fun c => f64ValRat (clgWs.getD c 0#64)
  let mpMax : Fin 64 → Rat := fun g => f64ValRat (mmaxWs.getD g.val 0#64)
  let k1 := finCount (fun j : Fin P.p => nd.raw j == 2#8)
  let mu := f64ValRat muB
  f64IsFinite muB = true ∧ 0 ≤ mu ∧
  f64IsFinite fitBit = true ∧ f64IsFinite dLoBit = true ∧
  (∀ i : Fin P.n, f64IsFinite (thWs.getD i.val 0#64) = true ∧
    pwqDualFeas (ch.dLo i) (ch.dHi i) (θ i)) ∧
  f64ValRat fitBit ≤ pwqDataFitDual P.y ch θ ∧
  k1 ≤ K ∧
  (∀ j : Fin P.p, nd.raw j ≠ 1#8 →
    f64IsFinite (cjWs.getD j.val 0#64) = true ∧
    ∀ z : Rat, loSat (P.lo j) z → hiSat (P.hi j) z → z ≠ 0 →
      (pwq1HasMinEff flags = true → dmin ≤ z.abs) →
      P.xtVec θ j * z ≤ P.penCoord j z + C j) ∧
  (∀ j : Fin P.p, nd.raw j = 0#8 →
    f64IsFinite (dhpWs.getD j.val 0#64) = true ∧ 0 ≤ D j ∧ C j - lam0 j - mu ≤ D j) ∧
  (∀ g : Fin 64, (((nd.mm >>> g.val) &&& 1#64) == 1#64) = true →
    0 < (mcntWs.getD g.val 0#64).toNat ∧
    f64IsFinite (mmaxWs.getD g.val 0#64) = true ∧
    ∀ j : Fin P.p, nd.raw j = BitVec.ofNat 8 (3 + g.val) → C j - lam0 j ≤ mpMax g) ∧
  (pwq1HasCompDist flags = true →
    ∀ c : Nat, c < nComps →
      f64IsFinite (clgWs.getD c 0#64) = true ∧ 0 ≤ clG c ∧
      ∀ j : Fin P.p, compId j = c → nd.raw j = 0#8 → D j ≤ clG c) ∧
  f64ValRat dLoBit ≤ f64ValRat fitBit - ((K - k1 : Nat) : Rat) * mu +
    finSum (fun j : Fin P.p => if nd.raw j = 2#8 then lam0 j else 0) +
    finSum (fun g : Fin 64 =>
      if (((nd.mm >>> g.val) &&& 1#64) == 1#64) then max 0 (mu - mpMax g) else 0) -
    (if pwq1HasCompDist flags then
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

/-- Byte-level certified witness for `bwen_pwq_l0_check_bytes` (all wire bindings preserved,
with standalone non-vacuous `decodePwqProbWords` witness). -/
def BwenPwqL0CheckerBytesWitness (probBytes certBytes workOut : List UInt8) : Prop :=
  ∃ (pws cws ows pHiWs pBetaWs : List (BitVec 64))
    (tolBit flagsBit kBit dminBit nCompsBit nEventsBit : BitVec 64)
    (poolLen poolM maxD : Nat),
    bytes64 pws = probBytes ∧
    bytes64 cws = certBytes ∧
    bytes64 ows = workOut.take pwq1OutHdrBytes ∧
    cws.length ≥ pwc1HdrWords ∧
    cws.getD 0 0#64 = pwc1Magic ∧ cws.getD 1 0#64 = pwq1Version ∧
    cws.getD 2 0#64 = tolBit ∧ cws.getD 3 0#64 = flagsBit ∧
    cws.getD 4 0#64 = kBit ∧ cws.getD 5 0#64 = dminBit ∧
    cws.getD 6 0#64 = nCompsBit ∧ cws.getD 7 0#64 = nEventsBit ∧
    f64IsFinite tolBit = true ∧ 0 ≤ f64ValRat tolBit ∧
    ((flagsBit &&& 0xFFFFFFFF000000F0#64) = 0#64 ∧
      ∃ D0 : PwqProbData, decodePwqProbWords pws = some D0) ∧
    poolM = pwq1PoolM flagsBit ∧ 1 ≤ poolM ∧ poolM ≤ pwq1MaxM ∧
    maxD = pwq1MaxDepth flagsBit ∧ 1 ≤ maxD ∧
    (if pwq1HasMinEff flagsBit then f64IsFinite dminBit = true ∧ 0 < f64ValRat dminBit
     else dminBit = 0#64) ∧
    ows.length = 8 ∧ ows.getD 0 0#64 = 1#64 ∧
    f64IsFinite (ows.getD 1 0#64) = true ∧
    f64IsFinite (ows.getD 2 0#64) = true ∧
    f64IsFinite (ows.getD 3 0#64) = true ∧
    ows.getD 4 0#64 = pwq1ErrOk ∧
    0 < (ows.getD 5 0#64).toNat ∧
    ows.getD 6 0#64 = BitVec.ofNat 64 poolLen ∧
    ows.getD 7 0#64 = BitVec.ofNat 64 poolM ∧
    1 ≤ poolLen ∧ poolLen ≤ poolM ∧
    ∀ D : PwqProbData, decodePwqProbWords pws = some D →
      let P := D.prob
      let ch := D.ch
      bytes64 pHiWs = (workOut.drop pwq1OutHdrBytes).take (8 * poolM) ∧
      bytes64 pBetaWs = (workOut.drop (pwq1OutHdrBytes + 8 * poolM)).take (8 * (poolM * P.p)) ∧
      pHiWs.length = poolM ∧ pBetaWs.length = poolM * P.p ∧
      kBit.toNat ≤ P.p ∧ maxD ≤ P.p + 2 ∧
      PoolWordsFinite P.p poolLen pHiWs pBetaWs ∧
      let lam0 : RVec P.p := fun j => f64ValRat (cws.getD (pwc1HdrWords + j.val) 0#64)
      let compId : Fin P.p → Nat := fun j =>
        if pwq1HasCompDist flagsBit then (cws.getD (pwc1HdrWords + P.p + j.val) 0#64).toNat else 0
      PwqValidProb P ch lam0 flagsBit nCompsBit.toNat compId ∧
      (∀ j : Fin P.p, f64IsFinite (cws.getD (pwc1HdrWords + j.val) 0#64) = true) ∧
      let pool := decodePool P.p pHiWs pBetaWs poolLen
      PwqPoolInv P ch lam0 flagsBit kBit.toNat (f64ValRat dminBit) compId poolM pool
        (f64ValRat tolBit) []

/-! ## 4. Strengthened `iv64` Contracts & All 18 `bwen_pwq_l0_checker.h` Specs -/

/-- Strengthened `f64MulLoSpec` also exporting `r ≠ ivPInfBits` (since `f64_next_dn` never produces
`+Inf`), certifying unchecked `f64_mul_lo(w, u) >= d` comparisons in `pwq1_point_f_hi`. -/
def f64MulLoNoPInfSpec : Spec [f64, f64] [f64] :=
  fun (a, b, ()) m Q _ =>
    ∀ r : BitVec 64,
      ((f64IsFinite r = true →
          f64IsFinite a = true ∧ f64IsFinite b = true ∧
          f64ValRat r ≤ f64ValRat a * f64ValRat b) ∧
       r ≠ ivPInfBits) →
      Q (r, ()) m

/-- Strengthened `f64MulHiSpec` also exporting `r ≠ ivNInfBits` (since `f64_next_up` never produces
`-Inf`), ensuring `pwq1_point_f_hi` never returns `-Inf`. -/
def f64MulHiNoNInfSpec : Spec [f64, f64] [f64] :=
  fun (a, b, ()) m Q _ =>
    ∀ r : BitVec 64,
      ((f64IsFinite r = true →
          f64IsFinite a = true ∧ f64IsFinite b = true ∧
          f64ValRat a * f64ValRat b ≤ f64ValRat r) ∧
       r ≠ ivNInfBits) →
      Q (r, ()) m

/-- Strengthened `ivDotNormF64Spec` also exporting `1 ≤ n.toNat → f64IsFinite errHi = true`. -/
def pwqIvDotNormF64FinSpec : Spec [i64, i64, i64, f64, i64, i64] [.bool] :=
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

/-- 1. `pwq1_prob_bytes_size` -/
def pwq1ProbBytesSizeSpec : Spec [i64, i64] [i64] :=
  fun (n, p, ()) m Q _ =>
    Q (BitVec.ofNat 64 (pwq1ProbBytesSize n.toNat p.toNat), ()) m

/-- 2. `pwq1_work_bytes` -/
def pwq1WorkBytesSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (n, p, poolM, maxD, ()) m Q _ =>
    Q (BitVec.ofNat 64 (pwq1WorkBytes n.toNat p.toNat poolM.toNat maxD.toNat), ()) m

/-- 3. `pwq1_parse_prob_bytes` -/
def pwq1ParseProbBytesSpec : Spec [i64, i64, i64] [.bool] :=
  fun (bufPtr, blen, probOutPtr, ()) m Q _ =>
    ∃ (pBs : List UInt8) (ps0 : BwenPwqProbStruct) (R : Mem 64 → Prop),
      (bytes bufPtr pBs ⋆ BwenPwqProbMem probOutPtr ps0 ⋆ R) m ∧
      blen.toNat = pBs.length ∧ pBs.length < 2 ^ 60 ∧
      ∀ (ok : Bool) (ps' : BwenPwqProbStruct) (m' : Mem 64),
        (bytes bufPtr pBs ⋆ BwenPwqProbMem probOutPtr ps' ⋆ R) m' →
        (ok = true →
          bufPtr ≠ 0#64 ∧ probOutPtr ≠ 0#64 ∧
          ∃ (pws : List (BitVec 64)) (pb : PwqProbBufs) (Rtail : Mem 64 → Prop),
            bytes64 pws = pBs ∧ ParsedPwqProbLayout bufPtr pws ps' pb ∧
            (∀ m0, (bytes bufPtr pBs ⋆ BwenPwqProbMem probOutPtr ps' ⋆ R) m0 →
              (PwqProbMem probOutPtr ps' pb ⋆ Rtail) m0) ∧
            (∀ m0, (PwqProbMem probOutPtr ps' pb ⋆ Rtail) m0 →
              (bytes bufPtr pBs ⋆ BwenPwqProbMem probOutPtr ps' ⋆ R) m0)) →
        Q (ok, ()) m'

/-- 4. `pwq1_validate_prob` -/
def pwq1ValidateProbSpec : Spec [i64, i64, i64, i64, i64] [.bool] :=
  fun (probPtr, lam0Ptr, compPtr, nComps, flags, ()) m Q _ =>
    ∃ (ps : BwenPwqProbStruct) (pb : PwqProbBufs) (lam0Ws compWs : List (BitVec 64))
      (R : Mem 64 → Prop),
      (PwqProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
        (if pwq1HasCompDist flags then array64 compPtr compWs else emp) ⋆ R) m ∧
      (pwq1HasCompDist flags = true → compWs.length = ps.p.toNat) ∧
      pb.xWs.length = ps.n.toNat * ps.p.toNat ∧ pb.yWs.length = ps.n.toNat ∧
      pb.wPosWs.length = ps.n.toNat ∧ pb.wNegWs.length = ps.n.toNat ∧
      pb.dLoWs.length = ps.n.toNat ∧ pb.dHiWs.length = ps.n.toNat ∧
      pb.lpWs.length = ps.p.toNat ∧ pb.lnWs.length = ps.p.toNat ∧
      pb.rhoWs.length = ps.p.toNat ∧ pb.loWs.length = ps.p.toNat ∧
      pb.hiWs.length = ps.p.toNat ∧ lam0Ws.length = ps.p.toNat ∧
      ∀ (ok : Bool),
        (ok = true →
          ∃ (P : UnifiedProb) (ch : PwqChannels P.n),
            ValidatedPwqProb ps pb P ch ∧
            let lam0 : RVec P.p := fun j => f64ValRat (lam0Ws.getD j.val 0#64)
            let compId : Fin P.p → Nat := fun j =>
              if pwq1HasCompDist flags then (compWs.getD j.val 0#64).toNat else 0
            PwqValidProb P ch lam0 flags nComps.toNat compId ∧
            (∀ j : Fin P.p, f64IsFinite (lam0Ws.getD j.val 0#64) = true)) →
        Q (ok, ()) m

/-- 5. `pwq1_point_f_hi` -/
def pwq1PointFHiSpec : Spec [f64, f64, f64, f64, f64] [f64] :=
  fun (rB, wpB, wnB, dlB, dhB, ()) m Q _ =>
    ∃ (dLo dHi : Option Rat),
      f64IsFinite wpB = true ∧ f64IsFinite wnB = true ∧
      decodeLoBound dlB = some dLo ∧ decodeHiBound dhB = some dHi ∧
      PwqChannelValid (f64ValRat wpB) (f64ValRat wnB) dLo dHi ∧
      ∀ res : BitVec 64,
        res ≠ ivNInfBits →
        (f64IsFinite res = true →
          f64IsFinite rB = true ∧
          pwqPointLoss (f64ValRat wpB) (f64ValRat wnB) dLo dHi (f64ValRat rB) ≤
            f64ValRat res) →
        Q (res, ()) m

/-- 6. `pwq1_half_conj_hi` -/
def pwq1HalfConjHiSpec : Spec [f64, f64, f64, f64] [f64] :=
  bwenHalfConjHiSpec

/-- 7. `pwq1_coord_conj_hi` (with optional `MIN_EFFECT` lower threshold `dmin`) -/
def pwq1CoordConjHiSpec : Spec [i64, i64, f64, f64, f64] [f64] :=
  fun (probPtr, j, vLo, vHi, dminB, ()) m Q _ =>
    ∃ (ps : BwenPwqProbStruct) (pb : PwqProbBufs) (P : UnifiedProb) (ch : PwqChannels P.n)
      (R : Mem 64 → Prop) (hj : j.toNat < P.p),
      (PwqProbMem probPtr ps pb ⋆ R) m ∧
      ValidatedPwqProb ps pb P ch ∧
      f64IsFinite dminB = true ∧ 0 ≤ f64ValRat dminB ∧
      ∀ res : BitVec 64,
        (f64IsFinite res = true →
          f64IsFinite vLo = true ∧ f64IsFinite vHi = true ∧
          ∀ (v z : Rat), f64ValRat vLo ≤ v → v ≤ f64ValRat vHi →
            loSat (P.lo ⟨j.toNat, hj⟩) z → hiSat (P.hi ⟨j.toNat, hj⟩) z →
            (f64ValRat dminB = 0 ∨ (z ≠ 0 ∧ f64ValRat dminB ≤ z.abs)) →
            v * z ≤ P.penCoord ⟨j.toNat, hj⟩ z + f64ValRat res) →
        (res = ivNInfBits →
          ∀ z : Rat, loSat (P.lo ⟨j.toNat, hj⟩) z → hiSat (P.hi ⟨j.toNat, hj⟩) z →
            z ≠ 0 → ¬(f64ValRat dminB ≤ z.abs)) →
        Q (res, ()) m

/-- 8. `pwq1_sparse_primal_upper` -/
def pwq1SparsePrimalUpperSpec : Spec [i64, i64, i64, i64, i64, i64] [.bool] :=
  fun (probPtr, lam0Ptr, compPtr, certWPtr, clenW, stPtr, ()) m Q _ =>
    ∃ (ps : BwenPwqProbStruct) (pb : PwqProbBufs) (P : UnifiedProb) (ch : PwqChannels P.n)
      (lam0Ws compWs certWs : List (BitVec 64))
      (st0 : BwenPwqStateStruct) (sb0 : PwqBufs) (R : Mem 64 → Prop),
      (PwqProbMem probPtr ps pb ⋆ PwqStateMem stPtr st0 sb0 ⋆ R) m ∧
      PwqCertRo st0.flags lam0Ptr compPtr certWPtr lam0Ws compWs certWs R ∧
      ValidatedPwqProb ps pb P ch ∧
      lam0Ws.length = P.p ∧ (pwq1HasCompDist st0.flags = true → compWs.length = P.p) ∧
      clenW.toNat = certWs.length ∧ certWs.length < 2 ^ 58 ∧ st0.curPos.toNat ≤ clenW.toNat ∧
      PwqBufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb0 ∧
      st0.cardK.toNat ≤ P.p ∧ 1 ≤ st0.poolM.toNat ∧ st0.poolM.toNat ≤ pwq1MaxM ∧
      (pwq1HasMinEff st0.flags = true → f64IsFinite st0.deltaMin = true ∧
        0 < f64ValRat st0.deltaMin) ∧
      (∀ j : Fin P.p, f64IsFinite (lam0Ws.getD j.val 0#64) = true ∧
        0 ≤ f64ValRat (lam0Ws.getD j.val 0#64)) ∧
      ∀ (ok : Bool) (st' : BwenPwqStateStruct) (sb' : PwqBufs) (m' : Mem 64),
        PwqPtEq st' st0 →
        st'.poolLen = st0.poolLen → st'.sp = st0.sp →
        st'.leavesChecked = st0.leavesChecked → st'.minDLo = st0.minDLo →
        st'.curDualFit = st0.curDualFit → st'.curCtHi = st0.curCtHi →
        sb'.poolPHiWs = sb0.poolPHiWs → sb'.poolBetaWs = sb0.poolBetaWs →
        sb'.colNormHiWs = sb0.colNormHiWs → sb'.colNormOkBs = sb0.colNormOkBs →
        sb'.stackAssignBs = sb0.stackAssignBs → sb'.stackMmWs = sb0.stackMmWs →
        sb'.clGWs = sb0.clGWs → sb'.mpMaxWs = sb0.mpMaxWs → sb'.mpCntWs = sb0.mpCntWs →
        sb'.cjWs = sb0.cjWs → sb'.dhpWs = sb0.dhpWs →
        PwqBufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb' →
        (PwqProbMem probPtr ps pb ⋆ PwqStateMem stPtr st' sb' ⋆ R) m' →
        (ok = true →
          st0.curPos.toNat ≤ st'.curPos.toNat ∧ st'.curPos.toNat ≤ clenW.toNat ∧
          f64IsFinite st'.cert.P_hi = true ∧
          (∀ j : Fin P.p, f64IsFinite (sb'.tmpBetaWs.getD j.val 0#64) = true) ∧
          let lam0 : RVec P.p := fun j => f64ValRat (lam0Ws.getD j.val 0#64)
          let compId : Fin P.p → Nat := fun j =>
            if pwq1HasCompDist st0.flags then (compWs.getD j.val 0#64).toNat else 0
          let β : RVec P.p := fun j => f64ValRat (sb'.tmpBetaWs.getD j.val 0#64)
          PwqFeas P st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) compId β ∧
          pwqL0Obj P ch lam0 β ≤ f64ValRat st'.cert.P_hi) →
        Q (ok, ()) m'

/-- 9. `pwq1_pool_insert` -/
def pwq1PoolInsertSpec : Spec [i64, i64, f64, i64, i64] [i64] :=
  fun (stPtr, betaPtr, pHiBit, pBV, mBV, ()) m Q _ =>
    ∃ (st0 : BwenPwqStateStruct) (poolPHi0 poolBeta0 betaWs : List (BitVec 64))
      (R : Mem 64 → Prop),
      (BwenPwqStateMem stPtr st0 ⋆
        array64 st0.pPoolPHi poolPHi0 ⋆ array64 st0.pPoolBeta poolBeta0 ⋆
        array64 betaPtr betaWs ⋆ R) m ∧
      1 ≤ pBV.toNat ∧ pBV.toNat ≤ pwq1MaxP ∧ 1 ≤ mBV.toNat ∧ mBV.toNat ≤ pwq1MaxM ∧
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
        (BwenPwqStateMem stPtr { st0 with poolLen := retLen } ⋆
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

/-- 10. `pwq1_dual_fit_lo` -/
def pwq1DualFitLoSpec : Spec [i64, i64, i64] [.bool] :=
  fun (probPtr, thPtr, stPtr, ()) m Q _ =>
    ∃ (ps : BwenPwqProbStruct) (pb : PwqProbBufs) (P : UnifiedProb) (ch : PwqChannels P.n)
      (thWs : List (BitVec 64)) (st0 : BwenPwqStateStruct) (R : Mem 64 → Prop),
      (PwqProbMem probPtr ps pb ⋆ BwenPwqStateMem stPtr st0 ⋆ R) m ∧
      (∀ mR, R mR → ∃ Rt, (array64 thPtr thWs ⋆ Rt) mR) ∧
      ValidatedPwqProb ps pb P ch ∧
      thWs.length = P.n ∧
      PwqCsConstsOk P.n st0.nCoeffHi st0.etaN ∧
      ∀ (ok : Bool) (st' : BwenPwqStateStruct) (m' : Mem 64),
        PwqPtEq st' st0 →
        st'.poolLen = st0.poolLen → st'.sp = st0.sp → st'.curPos = st0.curPos →
        st'.leavesChecked = st0.leavesChecked → st'.minDLo = st0.minDLo →
        st'.cert.D_lo = st0.cert.D_lo → st'.cert.P_hi = st0.cert.P_hi →
        (PwqProbMem probPtr ps pb ⋆ BwenPwqStateMem stPtr st' ⋆ R) m' →
        (ok = true →
          f64IsFinite st'.curDualFit = true ∧
          f64IsFinite st'.curCtHi = true ∧ 0 ≤ f64ValRat st'.curCtHi ∧
          (∀ i : Fin P.n, f64IsFinite (thWs.getD i.val 0#64) = true ∧
            pwqDualFeas (ch.dLo i) (ch.dHi i) (f64ValRat (thWs.getD i.val 0#64))) ∧
          let θ : RVec P.n := fun i => f64ValRat (thWs.getD i.val 0#64)
          f64ValRat st'.curDualFit ≤ pwqDataFitDual P.y ch θ ∧
          ∃ tau_hi : BitVec 64,
            f64IsFinite tau_hi = true ∧ 0 ≤ f64ValRat tau_hi ∧
            normSq θ ≤ ratSq (f64ValRat tau_hi) ∧
            f64ValRat st0.nCoeffHi * f64ValRat tau_hi ≤ f64ValRat st'.curCtHi) →
        Q (ok, ()) m'

/-- 11. `pwq1_eval_dual_top` -/
def pwq1EvalDualTopSpec : Spec [i64, i64, i64, f64, i64, i64] [.bool] :=
  fun (probPtr, lam0Ptr, compPtr, muB, thPtr, stPtr, ()) m Q _ =>
    ∃ (ps : BwenPwqProbStruct) (pb : PwqProbBufs) (P : UnifiedProb) (ch : PwqChannels P.n)
      (lam0Ws compWs thWs : List (BitVec 64))
      (st0 : BwenPwqStateStruct) (sb0 : PwqBufs) (R : Mem 64 → Prop),
      (PwqProbMem probPtr ps pb ⋆ PwqStateMem stPtr st0 sb0 ⋆ R) m ∧
      PwqCertRo st0.flags lam0Ptr compPtr thPtr lam0Ws compWs thWs R ∧
      ValidatedPwqProb ps pb P ch ∧
      lam0Ws.length = P.p ∧ (pwq1HasCompDist st0.flags = true → compWs.length = P.p) ∧
      thWs.length = P.n ∧
      PwqBufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb0 ∧
      st0.stride.toNat = bwenAlign8 P.p ∧ st0.cardK.toNat ≤ P.p ∧
      1 ≤ st0.sp.toNat ∧ st0.sp.toNat ≤ st0.maxDepth.toNat ∧ st0.maxDepth.toNat ≤ P.p + 2 ∧
      PwqCsConstsOk P.n st0.nCoeffHi st0.etaN ∧
      PwqColNormCacheOk P pb sb0.colNormHiWs sb0.colNormOkBs ∧
      (pwq1HasMinEff st0.flags = true → f64IsFinite st0.deltaMin = true ∧
        0 < f64ValRat st0.deltaMin) ∧
      (let lam0 : RVec P.p := fun k => f64ValRat (lam0Ws.getD k.val 0#64)
       let compId : Fin P.p → Nat := fun k =>
         if pwq1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0
       let ndTop := decodePwqNode P.p st0.stride.toNat sb0.stackAssignBs sb0.stackMmWs
         (st0.sp.toNat - 1)
       PwqValidProb P ch lam0 st0.flags st0.nComps.toNat compId ∧
       (∀ k : Fin P.p, f64IsFinite (lam0Ws.getD k.val 0#64) = true) ∧
       PwqNodeWf st0.flags compId ndTop) ∧
      ∀ (ok : Bool) (st' : BwenPwqStateStruct) (sb' : PwqBufs) (m' : Mem 64),
        PwqPtEq st' st0 →
        st'.poolLen = st0.poolLen → st'.sp = st0.sp → st'.curPos = st0.curPos →
        st'.leavesChecked = st0.leavesChecked → st'.minDLo = st0.minDLo →
        sb'.poolPHiWs = sb0.poolPHiWs → sb'.poolBetaWs = sb0.poolBetaWs →
        sb'.stackAssignBs = sb0.stackAssignBs → sb'.stackMmWs = sb0.stackMmWs →
        PwqBufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb' →
        (PwqProbMem probPtr ps pb ⋆ PwqStateMem stPtr st' sb' ⋆ R) m' →
        (ok = true →
          PwqColNormCacheOk P pb sb'.colNormHiWs sb'.colNormOkBs ∧
          let lam0 : RVec P.p := fun k => f64ValRat (lam0Ws.getD k.val 0#64)
          let compId : Fin P.p → Nat := fun k =>
            if pwq1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0
          let ndTop := decodePwqNode P.p st0.stride.toNat sb0.stackAssignBs sb0.stackMmWs
            (st0.sp.toNat - 1)
          PwqEvalDualTopPost P ch lam0 st0.flags st0.nComps.toNat st0.cardK.toNat
            (f64ValRat st0.deltaMin) compId ndTop thWs muB st'.curDualFit st'.cert.D_lo
            sb'.clGWs sb'.mpMaxWs sb'.mpCntWs sb'.cjWs sb'.dhpWs) →
        Q (ok, ()) m'

/-- 12. `pwq1_step_dual_leaf` -/
def pwq1StepDualLeafSpec : Spec [i64, i64, i64, i64, i64, i64] [.bool] :=
  fun (probPtr, lam0Ptr, compPtr, certWPtr, clenW, stPtr, ()) m Q _ =>
    ∃ (ps : BwenPwqProbStruct) (pb : PwqProbBufs) (P : UnifiedProb) (ch : PwqChannels P.n)
      (lam0Ws compWs certWs : List (BitVec 64))
      (st0 : BwenPwqStateStruct) (sb0 : PwqBufs) (R : Mem 64 → Prop),
      (PwqProbMem probPtr ps pb ⋆ PwqStateMem stPtr st0 sb0 ⋆ R) m ∧
      PwqCertRo st0.flags lam0Ptr compPtr certWPtr lam0Ws compWs certWs R ∧
      ValidatedPwqProb ps pb P ch ∧
      lam0Ws.length = P.p ∧ (pwq1HasCompDist st0.flags = true → compWs.length = P.p) ∧
      clenW.toNat = certWs.length ∧ pwc1HdrWords ≤ certWs.length ∧ certWs.length < 2 ^ 58 ∧
      1 ≤ st0.curPos.toNat ∧ st0.curPos.toNat ≤ clenW.toNat ∧
      (certWs.getD (st0.curPos.toNat - 1) 0#64 = pwq1OpDualPrune ∨
        certWs.getD (st0.curPos.toNat - 1) 0#64 = pwq1OpCloseLeaf) ∧
      f64IsFinite (certWs.getD 2 0#64) = true ∧ 0 ≤ f64ValRat (certWs.getD 2 0#64) ∧
      PwqBufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb0 ∧
      st0.stride.toNat = bwenAlign8 P.p ∧ st0.cardK.toNat ≤ P.p ∧
      1 ≤ st0.poolM.toNat ∧ st0.poolM.toNat ≤ pwq1MaxM ∧
      st0.poolLen.toNat ≤ st0.poolM.toNat ∧ st0.sp.toNat ≤ st0.maxDepth.toNat ∧
      st0.maxDepth.toNat ≤ P.p + 2 ∧
      st0.leavesChecked.toNat + 1 < 2 ^ 60 ∧
      (0 < st0.leavesChecked.toNat → f64IsFinite st0.minDLo = true) ∧
      PwqCsConstsOk P.n st0.nCoeffHi st0.etaN ∧
      PwqColNormCacheOk P pb sb0.colNormHiWs sb0.colNormOkBs ∧
      PoolWordsFinite P.p st0.poolLen.toNat sb0.poolPHiWs sb0.poolBetaWs ∧
      (pwq1HasMinEff st0.flags = true → f64IsFinite st0.deltaMin = true ∧
        0 < f64ValRat st0.deltaMin) ∧
      (let lam0 : RVec P.p := fun k => f64ValRat (lam0Ws.getD k.val 0#64)
       let compId : Fin P.p → Nat := fun k =>
         if pwq1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0
       let pool := decodePool P.p sb0.poolPHiWs sb0.poolBetaWs st0.poolLen.toNat
       let stack := decodePwqStack P.p st0.stride.toNat sb0.stackAssignBs sb0.stackMmWs
         st0.sp.toNat
       PwqValidProb P ch lam0 st0.flags st0.nComps.toNat compId ∧
       (∀ k : Fin P.p, f64IsFinite (lam0Ws.getD k.val 0#64) = true) ∧
       PwqPoolInv P ch lam0 st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) compId
         st0.poolM.toNat pool (f64ValRat (certWs.getD 2 0#64)) stack) ∧
      ∀ (ok : Bool) (st' : BwenPwqStateStruct) (sb' : PwqBufs) (m' : Mem 64),
        PwqPtEq st' st0 →
        st'.poolLen = st0.poolLen → st'.sp.toNat ≤ st0.maxDepth.toNat →
        sb'.poolPHiWs = sb0.poolPHiWs → sb'.poolBetaWs = sb0.poolBetaWs →
        sb'.stackAssignBs = sb0.stackAssignBs → sb'.stackMmWs = sb0.stackMmWs →
        PwqBufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb' →
        (PwqProbMem probPtr ps pb ⋆ PwqStateMem stPtr st' sb' ⋆ R) m' →
        (ok = true →
          st0.curPos.toNat ≤ st'.curPos.toNat ∧ st'.curPos.toNat ≤ clenW.toNat ∧
          st'.leavesChecked.toNat = st0.leavesChecked.toNat + 1 ∧
          f64IsFinite st'.minDLo = true ∧
          PwqColNormCacheOk P pb sb'.colNormHiWs sb'.colNormOkBs ∧
          let lam0 : RVec P.p := fun k => f64ValRat (lam0Ws.getD k.val 0#64)
          let compId : Fin P.p → Nat := fun k =>
            if pwq1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0
          let pool := decodePool P.p sb'.poolPHiWs sb'.poolBetaWs st'.poolLen.toNat
          let stack' := decodePwqStack P.p st'.stride.toNat sb'.stackAssignBs sb'.stackMmWs
            st'.sp.toNat
          PwqPoolInv P ch lam0 st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) compId
            st0.poolM.toNat pool (f64ValRat (certWs.getD 2 0#64)) stack') →
        Q (ok, ()) m'

/-- 13. `pwq1_step_screen` -/
def pwq1StepScreenSpec : Spec [i64, i64, i64, i64, i64, i64] [.bool] :=
  fun (probPtr, lam0Ptr, compPtr, certWPtr, clenW, stPtr, ()) m Q _ =>
    ∃ (ps : BwenPwqProbStruct) (pb : PwqProbBufs) (P : UnifiedProb) (ch : PwqChannels P.n)
      (lam0Ws compWs certWs : List (BitVec 64))
      (st0 : BwenPwqStateStruct) (sb0 : PwqBufs) (tol : Rat) (R : Mem 64 → Prop),
      (PwqProbMem probPtr ps pb ⋆ PwqStateMem stPtr st0 sb0 ⋆ R) m ∧
      PwqCertRo st0.flags lam0Ptr compPtr certWPtr lam0Ws compWs certWs R ∧
      ValidatedPwqProb ps pb P ch ∧
      lam0Ws.length = P.p ∧ (pwq1HasCompDist st0.flags = true → compWs.length = P.p) ∧
      clenW.toNat = certWs.length ∧ certWs.length < 2 ^ 58 ∧ st0.curPos.toNat ≤ clenW.toNat ∧
      PwqBufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb0 ∧
      st0.stride.toNat = bwenAlign8 P.p ∧ st0.cardK.toNat ≤ P.p ∧
      1 ≤ st0.poolM.toNat ∧ st0.poolM.toNat ≤ pwq1MaxM ∧
      st0.poolLen.toNat ≤ st0.poolM.toNat ∧ st0.sp.toNat ≤ st0.maxDepth.toNat ∧
      st0.maxDepth.toNat ≤ P.p + 2 ∧ 0 ≤ tol ∧
      PwqCsConstsOk P.n st0.nCoeffHi st0.etaN ∧
      PwqColNormCacheOk P pb sb0.colNormHiWs sb0.colNormOkBs ∧
      PoolWordsFinite P.p st0.poolLen.toNat sb0.poolPHiWs sb0.poolBetaWs ∧
      (pwq1HasMinEff st0.flags = true → f64IsFinite st0.deltaMin = true ∧
        0 < f64ValRat st0.deltaMin) ∧
      (let lam0 : RVec P.p := fun k => f64ValRat (lam0Ws.getD k.val 0#64)
       let compId : Fin P.p → Nat := fun k =>
         if pwq1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0
       let pool := decodePool P.p sb0.poolPHiWs sb0.poolBetaWs st0.poolLen.toNat
       let stack := decodePwqStack P.p st0.stride.toNat sb0.stackAssignBs sb0.stackMmWs
         st0.sp.toNat
       PwqValidProb P ch lam0 st0.flags st0.nComps.toNat compId ∧
       (∀ k : Fin P.p, f64IsFinite (lam0Ws.getD k.val 0#64) = true) ∧
       PwqPoolInv P ch lam0 st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) compId
         st0.poolM.toNat pool tol stack) ∧
      ∀ (ok : Bool) (st' : BwenPwqStateStruct) (sb' : PwqBufs) (m' : Mem 64),
        PwqPtEq st' st0 →
        st'.poolLen = st0.poolLen → st'.sp = st0.sp →
        st'.leavesChecked = st0.leavesChecked → st'.minDLo = st0.minDLo →
        sb'.poolPHiWs = sb0.poolPHiWs → sb'.poolBetaWs = sb0.poolBetaWs →
        PwqBufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb' →
        (PwqProbMem probPtr ps pb ⋆ PwqStateMem stPtr st' sb' ⋆ R) m' →
        (ok = true →
          st0.curPos.toNat ≤ st'.curPos.toNat ∧ st'.curPos.toNat ≤ clenW.toNat ∧
          PwqColNormCacheOk P pb sb'.colNormHiWs sb'.colNormOkBs ∧
          let lam0 : RVec P.p := fun k => f64ValRat (lam0Ws.getD k.val 0#64)
          let compId : Fin P.p → Nat := fun k =>
            if pwq1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0
          let pool := decodePool P.p sb'.poolPHiWs sb'.poolBetaWs st'.poolLen.toNat
          let stack' := decodePwqStack P.p st'.stride.toNat sb'.stackAssignBs sb'.stackMmWs
            st'.sp.toNat
          PwqPoolInv P ch lam0 st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) compId
            st0.poolM.toNat pool tol stack') →
        Q (ok, ()) m'

/-- 14. `pwq1_step_branch_sos1` -/
def pwq1StepBranchSos1Spec : Spec [i64, i64, i64, i64, i64, i64] [.bool] :=
  fun (pBV, compPtr, certWPtr, clenW, tag, stPtr, ()) m Q _ =>
    ∃ (P : UnifiedProb) (ch : PwqChannels P.n) (lam0 : RVec P.p)
      (compWs certWs : List (BitVec 64))
      (st0 : BwenPwqStateStruct) (sb0 : PwqBufs) (tol : Rat) (R : Mem 64 → Prop),
      (PwqStateMem stPtr st0 sb0 ⋆ R) m ∧
      PwqStepRo st0.flags compPtr certWPtr compWs certWs R ∧
      (tag = pwq1OpBranch ∨ tag = pwq1OpSos1Branch ∨
        tag = pwq1OpSos1Split ∨ tag = pwq1OpSos1Singleton) ∧
      pBV.toNat = P.p ∧ 1 ≤ P.p ∧ P.p ≤ pwq1MaxP ∧
      (pwq1HasCompDist st0.flags = true → compWs.length = P.p) ∧
      clenW.toNat = certWs.length ∧ certWs.length < 2 ^ 58 ∧ st0.curPos.toNat ≤ clenW.toNat ∧
      PwqBufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb0 ∧
      st0.stride.toNat = bwenAlign8 P.p ∧ st0.sp.toNat ≤ st0.maxDepth.toNat ∧
      st0.maxDepth.toNat ≤ P.p + 2 ∧
      (let compId : Fin P.p → Nat := fun k =>
         if pwq1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0
       let pool := decodePool P.p sb0.poolPHiWs sb0.poolBetaWs st0.poolLen.toNat
       let stack := decodePwqStack P.p st0.stride.toNat sb0.stackAssignBs sb0.stackMmWs
         st0.sp.toNat
       PwqPoolInv P ch lam0 st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) compId
         st0.poolM.toNat pool tol stack) ∧
      ∀ (ok : Bool) (st' : BwenPwqStateStruct) (sb' : PwqBufs) (m' : Mem 64),
        PwqPtEq st' st0 →
        st'.poolLen = st0.poolLen → st'.leavesChecked = st0.leavesChecked →
        st'.minDLo = st0.minDLo → st'.sp.toNat ≤ st0.maxDepth.toNat →
        sb'.poolPHiWs = sb0.poolPHiWs → sb'.poolBetaWs = sb0.poolBetaWs →
        sb'.colNormHiWs = sb0.colNormHiWs → sb'.colNormOkBs = sb0.colNormOkBs →
        PwqBufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb' →
        (PwqStateMem stPtr st' sb' ⋆ R) m' →
        (ok = true →
          st0.curPos.toNat ≤ st'.curPos.toNat ∧ st'.curPos.toNat ≤ clenW.toNat ∧
          let compId : Fin P.p → Nat := fun k =>
            if pwq1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0
          let pool := decodePool P.p sb'.poolPHiWs sb'.poolBetaWs st'.poolLen.toNat
          let stack' := decodePwqStack P.p st'.stride.toNat sb'.stackAssignBs sb'.stackMmWs
            st'.sp.toNat
          PwqPoolInv P ch lam0 st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) compId
            st0.poolM.toNat pool tol stack') →
        Q (ok, ()) m'

/-- 15. `pwq1_step_infeas_collapse` -/
def pwq1StepInfeasCollapseSpec : Spec [i64, i64, i64, i64] [.bool] :=
  fun (probPtr, compPtr, tag, stPtr, ()) m Q _ =>
    ∃ (ps : BwenPwqProbStruct) (pb : PwqProbBufs) (P : UnifiedProb) (ch : PwqChannels P.n)
      (lam0 : RVec P.p) (compWs : List (BitVec 64))
      (st0 : BwenPwqStateStruct) (sb0 : PwqBufs) (tol : Rat) (R : Mem 64 → Prop),
      (PwqProbMem probPtr ps pb ⋆ PwqStateMem stPtr st0 sb0 ⋆ R) m ∧
      (pwq1HasCompDist st0.flags = true → ∀ mR, R mR → ∃ Rc, (array64 compPtr compWs ⋆ Rc) mR) ∧
      (tag = pwq1OpInfeas ∨ tag = pwq1OpCollapse0 ∨ tag = pwq1OpCollapse1) ∧
      ValidatedPwqProb ps pb P ch ∧
      (pwq1HasCompDist st0.flags = true → compWs.length = P.p) ∧
      PwqBufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb0 ∧
      st0.stride.toNat = bwenAlign8 P.p ∧ st0.cardK.toNat ≤ P.p ∧
      st0.sp.toNat ≤ st0.maxDepth.toNat ∧ st0.maxDepth.toNat ≤ P.p + 2 ∧
      (pwq1HasMinEff st0.flags = true → f64IsFinite st0.deltaMin = true ∧
        0 < f64ValRat st0.deltaMin) ∧
      (let compId : Fin P.p → Nat := fun k =>
         if pwq1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0
       let pool := decodePool P.p sb0.poolPHiWs sb0.poolBetaWs st0.poolLen.toNat
       let stack := decodePwqStack P.p st0.stride.toNat sb0.stackAssignBs sb0.stackMmWs
         st0.sp.toNat
       PwqValidProb P ch lam0 st0.flags st0.nComps.toNat compId ∧
       PwqPoolInv P ch lam0 st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) compId
         st0.poolM.toNat pool tol stack) ∧
      ∀ (ok : Bool) (st' : BwenPwqStateStruct) (sb' : PwqBufs) (m' : Mem 64),
        PwqPtEq st' st0 →
        st'.poolLen = st0.poolLen → st'.curPos = st0.curPos →
        st'.leavesChecked = st0.leavesChecked → st'.minDLo = st0.minDLo →
        st'.sp.toNat ≤ st0.maxDepth.toNat →
        sb'.poolPHiWs = sb0.poolPHiWs → sb'.poolBetaWs = sb0.poolBetaWs →
        sb'.colNormHiWs = sb0.colNormHiWs → sb'.colNormOkBs = sb0.colNormOkBs →
        PwqBufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb' →
        (PwqProbMem probPtr ps pb ⋆ PwqStateMem stPtr st' sb' ⋆ R) m' →
        (ok = true →
          let compId : Fin P.p → Nat := fun k =>
            if pwq1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0
          let pool := decodePool P.p sb'.poolPHiWs sb'.poolBetaWs st'.poolLen.toNat
          let stack' := decodePwqStack P.p st'.stride.toNat sb'.stackAssignBs sb'.stackMmWs
            st'.sp.toNat
          PwqPoolInv P ch lam0 st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) compId
            st0.poolM.toNat pool tol stack') →
        Q (ok, ()) m'

/-- 16. `pwq1_step_obbt` -/
def pwq1StepObbtSpec : Spec [i64, i64] [.bool] :=
  fun (probPtr, stPtr, ()) m Q _ =>
    ∃ (ps : BwenPwqProbStruct) (pb : PwqProbBufs) (P : UnifiedProb) (ch : PwqChannels P.n)
      (st0 : BwenPwqStateStruct) (sb0 : PwqBufs) (R : Mem 64 → Prop),
      (PwqProbMem probPtr ps pb ⋆ PwqStateMem stPtr st0 sb0 ⋆ R) m ∧
      ValidatedPwqProb ps pb P ch ∧
      PwqBufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb0 ∧
      st0.stride.toNat = bwenAlign8 P.p ∧
      1 ≤ st0.poolM.toNat ∧ st0.poolM.toNat ≤ pwq1MaxM ∧
      st0.poolLen.toNat ≤ st0.poolM.toNat ∧
      st0.sp.toNat ≤ st0.maxDepth.toNat ∧ 1 ≤ st0.maxDepth.toNat ∧ st0.maxDepth.toNat ≤ P.p + 2 ∧
      (pwq1HasObbt st0.flags = true → ps.pHi = st0.pEffHi) ∧
      ∀ (ok : Bool) (pb' : PwqProbBufs) (st' : BwenPwqStateStruct) (m' : Mem 64),
        PwqPtEq st' st0 →
        st'.poolLen = st0.poolLen → st'.sp = st0.sp → st'.curPos = st0.curPos →
        st'.leavesChecked = st0.leavesChecked → st'.minDLo = st0.minDLo →
        st'.curDualFit = st0.curDualFit → st'.curCtHi = st0.curCtHi →
        pb'.xWs = pb.xWs → pb'.yWs = pb.yWs →
        pb'.wPosWs = pb.wPosWs → pb'.wNegWs = pb.wNegWs →
        pb'.dLoWs = pb.dLoWs → pb'.dHiWs = pb.dHiWs →
        pb'.lpWs = pb.lpWs → pb'.lnWs = pb.lnWs →
        pb'.rhoWs = pb.rhoWs → pb'.loWs = pb.loWs → pb'.hiWs.length = P.p →
        (pwq1HasObbt st0.flags = false → pb'.hiWs = pb.hiWs) →
        (PwqProbMem probPtr ps pb' ⋆ PwqStateMem stPtr st' sb0 ⋆ R) m' →
        (ok = true →
          pwq1HasObbt st0.flags = true ∧
          st0.sp = 1#64 ∧ st0.leavesChecked = 0#64 ∧ st0.poolLen = st0.poolM ∧
          (∀ j : Fin P.p, sb0.stackAssignBs.getD j.val 0#8 = 0#8) ∧
          sb0.stackMmWs.getD 0 0#64 = 0#64 ∧
          ∃ (hi' : Fin P.p → Option Rat) (hbox' : ∀ j, optBoundLe (P.lo j) (hi' j) = true),
            ValidatedPwqProb ps pb' (pwqUnifiedProbWithHi P hi' hbox') ch ∧
            (∀ j : Fin P.p, pwqHiOptLe (hi' j) (P.hi j) ∧ hiSat (hi' j) 0) ∧
            ∀ (lam0 : RVec P.p), (∀ k : Fin P.p, 0 ≤ lam0 k) →
            ∀ (β : RVec P.p), P.BoxFeas β →
              pwqL0Obj P ch lam0 β ≤ f64ValRat (sb0.poolPHiWs.getD (st0.poolM.toNat - 1) 0#64) →
              ∀ j : Fin P.p, hiSat (hi' j) (β j)) →
        Q (ok, ()) m'

/-- 17. `pwq1_replay_stream` -/
def pwq1ReplayStreamSpec : Spec [i64, i64, i64, i64, i64, i64] [.bool] :=
  fun (probPtr, lam0Ptr, compPtr, certWPtr, clenW, stPtr, ()) m Q _ =>
    ∃ (ps : BwenPwqProbStruct) (pb : PwqProbBufs) (P : UnifiedProb) (ch : PwqChannels P.n)
      (lam0Ws compWs certWs : List (BitVec 64))
      (st0 : BwenPwqStateStruct) (sb0 : PwqBufs) (R : Mem 64 → Prop),
      (PwqProbMem probPtr ps pb ⋆ PwqStateMem stPtr st0 sb0 ⋆ R) m ∧
      PwqCertRo st0.flags lam0Ptr compPtr certWPtr lam0Ws compWs certWs R ∧
      ValidatedPwqProb ps pb P ch ∧
      lam0Ws.length = P.p ∧ (pwq1HasCompDist st0.flags = true → compWs.length = P.p) ∧
      clenW.toNat = certWs.length ∧ pwc1HdrWords ≤ certWs.length ∧ certWs.length < 2 ^ 58 ∧
      st0.flags = certWs.getD 3 0#64 ∧ st0.nEvents = certWs.getD 7 0#64 ∧
      st0.curPos.toNat = pwc1HdrWords + P.p + (if pwq1HasCompDist st0.flags then P.p else 0) ∧
      st0.curPos.toNat ≤ clenW.toNat ∧
      f64IsFinite (certWs.getD 2 0#64) = true ∧ 0 ≤ f64ValRat (certWs.getD 2 0#64) ∧
      PwqBufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb0 ∧
      st0.stride.toNat = bwenAlign8 P.p ∧ st0.cardK.toNat ≤ P.p ∧
      1 ≤ st0.poolM.toNat ∧ st0.poolM.toNat ≤ pwq1MaxM ∧
      1 ≤ st0.maxDepth.toNat ∧ st0.maxDepth.toNat ≤ P.p + 2 ∧
      st0.poolLen = 0#64 ∧ st0.leavesChecked = 0#64 ∧
      PwqCsConstsOk P.n st0.nCoeffHi st0.etaN ∧
      PwqColNormCacheOk P pb sb0.colNormHiWs sb0.colNormOkBs ∧
      (pwq1HasObbt st0.flags = true → ps.pHi = st0.pEffHi) ∧
      (pwq1HasMinEff st0.flags = true → f64IsFinite st0.deltaMin = true ∧
        0 < f64ValRat st0.deltaMin) ∧
      (let lam0 : RVec P.p := fun k => f64ValRat (lam0Ws.getD k.val 0#64)
       let compId : Fin P.p → Nat := fun k =>
         if pwq1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0
       PwqValidProb P ch lam0 st0.flags st0.nComps.toNat compId ∧
       (∀ k : Fin P.p, f64IsFinite (lam0Ws.getD k.val 0#64) = true)) ∧
      ∀ (ok : Bool) (pb' : PwqProbBufs) (st' : BwenPwqStateStruct) (sb' : PwqBufs)
        (m' : Mem 64),
        PwqPtEq st' st0 →
        pb'.xWs = pb.xWs → pb'.yWs = pb.yWs →
        pb'.wPosWs = pb.wPosWs → pb'.wNegWs = pb.wNegWs →
        pb'.dLoWs = pb.dLoWs → pb'.dHiWs = pb.dHiWs →
        pb'.lpWs = pb.lpWs → pb'.lnWs = pb.lnWs →
        pb'.rhoWs = pb.rhoWs → pb'.loWs = pb.loWs → pb'.hiWs.length = P.p →
        (pwq1HasObbt st0.flags = false → pb'.hiWs = pb.hiWs) →
        PwqBufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb' →
        (PwqProbMem probPtr ps pb' ⋆ PwqStateMem stPtr st' sb' ⋆ R) m' →
        (ok = true →
          1 ≤ st'.poolLen.toNat ∧ st'.poolLen.toNat ≤ st0.poolM.toNat ∧
          0 < st'.leavesChecked.toNat ∧
          f64IsFinite st'.minDLo = true ∧
          PwqColNormCacheOk P pb' sb'.colNormHiWs sb'.colNormOkBs ∧
          PoolWordsFinite P.p st'.poolLen.toNat sb'.poolPHiWs sb'.poolBetaWs ∧
          (∃ (hi' : Fin P.p → Option Rat) (hbox' : ∀ j, optBoundLe (P.lo j) (hi' j) = true),
            ValidatedPwqProb ps pb' (pwqUnifiedProbWithHi P hi' hbox') ch) ∧
          let lam0 : RVec P.p := fun k => f64ValRat (lam0Ws.getD k.val 0#64)
          let compId : Fin P.p → Nat := fun k =>
            if pwq1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0
          let pool := decodePool P.p sb'.poolPHiWs sb'.poolBetaWs st'.poolLen.toNat
          PwqPoolInv P ch lam0 st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) compId
            st0.poolM.toNat pool (f64ValRat (certWs.getD 2 0#64)) []) →
        Q (ok, ()) m'

/-- 18. `bwen_pwq_l0_check_bytes` -/
def bwenPwqL0CheckBytesSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (probPtr, plen, certPtr, clen, workPtr, wlen, ()) m Q _ =>
    ∃ (pb cb wb : List UInt8) (R : Mem 64 → Prop),
      (bytes probPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wb ⋆ R) m ∧
      plen.toNat = pb.length ∧ clen.toNat = cb.length ∧ wlen.toNat = wb.length ∧
      pb.length < 2 ^ 60 ∧ cb.length < 2 ^ 60 ∧ wb.length < 2 ^ 60 ∧
      ∀ (rc : BitVec 64) (wb' : List UInt8) (m' : Mem 64),
        wb'.length = wb.length →
        (rc = 0#64 ∨ rc = 1#64) →
        (bytes probPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wb' ⋆ R) m' →
        (rc = 1#64 → BwenPwqL0CheckerBytesWitness pb cb wb') →
        Q (rc, ()) m'

/-! ## 5. Canonical Segment Lists, Environment, & `O(1)` Capability Extractors -/

def pwqIv64Specs : List SpecEntry :=
  [⟨"f64_next_up", [f64], [f64], f64NextUpSpec, true⟩,
   ⟨"f64_next_dn", [f64], [f64], f64NextDnSpec, true⟩,
   ⟨"f64_add_lo", [f64, f64], [f64], f64AddLoSpec, true⟩,
   ⟨"f64_add_hi", [f64, f64], [f64], f64AddHiSpec, true⟩,
   ⟨"f64_sub_lo", [f64, f64], [f64], f64SubLoSpec, true⟩,
   ⟨"f64_sub_hi", [f64, f64], [f64], f64SubHiSpec, true⟩,
   ⟨"f64_mul_lo", [f64, f64], [f64], f64MulLoNoPInfSpec, true⟩,
   ⟨"f64_mul_hi", [f64, f64], [f64], f64MulHiNoNInfSpec, true⟩,
   ⟨"f64_div_lo", [f64, f64], [f64], f64DivLoSpec, true⟩,
   ⟨"f64_div_hi", [f64, f64], [f64], f64DivHiSpec, true⟩,
   ⟨"f64_sqrt_lo", [f64], [f64], f64SqrtLoSpec, true⟩,
   ⟨"f64_sqrt_hi", [f64], [f64], f64SqrtHiSpec, true⟩,
   ⟨"iv_dot_f64", [i64, i64, i64, i64, i64], [.bool], ivDotF64Spec, true⟩,
   ⟨"iv_norm2_sq_f64", [i64, i64, i64, i64], [.bool], ivNorm2SqF64Spec, true⟩,
   ⟨"iv_dot_norm_f64", [i64, i64, i64, f64, i64, i64], [.bool], pwqIvDotNormF64FinSpec, true⟩,
   ⟨"iv_dot_and_norm_f64", [i64, i64, i64, i64, i64], [.bool], ivDotAndNormF64Spec, true⟩,
   ⟨"iv_norm_dot_err_hi", [f64, f64, f64, f64], [f64], ivNormDotErrHiSpec, true⟩,
   ⟨"iv_norm_enclose_pair", [f64, f64, f64, i64, i64], [.bool], ivNormEnclosePairSpec, true⟩]

def pwqCheckerFns : List Fn :=
  [pwq1_prob_bytes_size, pwq1_work_bytes, pwq1_parse_prob_bytes, pwq1_validate_prob,
   pwq1_point_f_hi, pwq1_half_conj_hi, pwq1_coord_conj_hi, pwq1_sparse_primal_upper,
   pwq1_pool_insert, pwq1_dual_fit_lo, pwq1_eval_dual_top, pwq1_step_dual_leaf,
   pwq1_step_screen, pwq1_step_branch_sos1, pwq1_step_infeas_collapse, pwq1_step_obbt,
   pwq1_replay_stream, bwen_pwq_l0_check_bytes]

def pwqCheckerSpecs : List SpecEntry :=
  [⟨"pwq1_prob_bytes_size", [i64, i64], [i64], pwq1ProbBytesSizeSpec, true⟩,
   ⟨"pwq1_work_bytes", [i64, i64, i64, i64], [i64], pwq1WorkBytesSpec, true⟩,
   ⟨"pwq1_parse_prob_bytes", [i64, i64, i64], [.bool], pwq1ParseProbBytesSpec, true⟩,
   ⟨"pwq1_validate_prob", [i64, i64, i64, i64, i64], [.bool], pwq1ValidateProbSpec, true⟩,
   ⟨"pwq1_point_f_hi", [f64, f64, f64, f64, f64], [f64], pwq1PointFHiSpec, true⟩,
   ⟨"pwq1_half_conj_hi", [f64, f64, f64, f64], [f64], pwq1HalfConjHiSpec, true⟩,
   ⟨"pwq1_coord_conj_hi", [i64, i64, f64, f64, f64], [f64], pwq1CoordConjHiSpec, true⟩,
   ⟨"pwq1_sparse_primal_upper", [i64, i64, i64, i64, i64, i64], [.bool],
     pwq1SparsePrimalUpperSpec, true⟩,
   ⟨"pwq1_pool_insert", [i64, i64, f64, i64, i64], [i64], pwq1PoolInsertSpec, true⟩,
   ⟨"pwq1_dual_fit_lo", [i64, i64, i64], [.bool], pwq1DualFitLoSpec, true⟩,
   ⟨"pwq1_eval_dual_top", [i64, i64, i64, f64, i64, i64], [.bool], pwq1EvalDualTopSpec, true⟩,
   ⟨"pwq1_step_dual_leaf", [i64, i64, i64, i64, i64, i64], [.bool], pwq1StepDualLeafSpec, true⟩,
   ⟨"pwq1_step_screen", [i64, i64, i64, i64, i64, i64], [.bool], pwq1StepScreenSpec, true⟩,
   ⟨"pwq1_step_branch_sos1", [i64, i64, i64, i64, i64, i64], [.bool],
     pwq1StepBranchSos1Spec, true⟩,
   ⟨"pwq1_step_infeas_collapse", [i64, i64, i64, i64], [.bool],
     pwq1StepInfeasCollapseSpec, true⟩,
   ⟨"pwq1_step_obbt", [i64, i64], [.bool], pwq1StepObbtSpec, true⟩,
   ⟨"pwq1_replay_stream", [i64, i64, i64, i64, i64, i64], [.bool], pwq1ReplayStreamSpec, true⟩,
   ⟨"bwen_pwq_l0_check_bytes", [i64, i64, i64, i64, i64, i64], [i64],
     bwenPwqL0CheckBytesSpec, true⟩]

def bwenPwqL0CheckerSpecs : List SpecEntry :=
  pwqIv64Specs ++ pwqCheckerSpecs

def bwenPwqL0CheckerEnv : Env :=
  Env.ofTable bwenPwqL0CheckerSpecs

end

public theorem has_f64MulLo_of_noPInf {Γ : Env}
    (h : Γ.Has "f64_mul_lo" f64MulLoNoPInfSpec) : Γ.Has "f64_mul_lo" f64MulLoSpec :=
  fun ⟨a, b, ()⟩ m Q X hQ => h (a, b, ()) m Q X fun r hr => hQ r hr.1

public theorem has_f64MulHi_of_noNInf {Γ : Env}
    (h : Γ.Has "f64_mul_hi" f64MulHiNoNInfSpec) : Γ.Has "f64_mul_hi" f64MulHiSpec :=
  fun ⟨a, b, ()⟩ m Q X hQ => h (a, b, ()) m Q X fun r hr => hQ r hr.1

public theorem bwenPwqProbStruct_toWords_length (s : BwenPwqProbStruct) :
    s.toWords.length = 13 := rfl

public theorem bwenPwqOutStruct_toWords_length (o : BwenPwqOutStruct) :
    o.toWords.length = 7 := rfl

public theorem bwenPwqStateStruct_toWords_length (st : BwenPwqStateStruct) :
    st.toWords.length = 38 := rfl

public theorem pwqPtEq_refl (st : BwenPwqStateStruct) : PwqPtEq st st :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

public theorem pwqIv64Specs_sigs :
    pwqIv64Specs.map SpecEntry.sig = iv64Fns.map Fn.sig := rfl

public theorem pwqCheckerSpecs_sigs :
    pwqCheckerSpecs.map SpecEntry.sig = pwqCheckerFns.map Fn.sig := rfl

public theorem bwenPwqL0CheckerFns_eq :
    Src.L0.PwqChecker.bwenPwqL0CheckerMod.fns = iv64Fns ++ pwqCheckerFns := by
  c0_kernel_rfl

public theorem bwenPwqL0CheckerSpecs_sigs :
    bwenPwqL0CheckerSpecs.map SpecEntry.sig =
      Src.L0.PwqChecker.bwenPwqL0CheckerMod.fns.map Fn.sig := by
  rw [bwenPwqL0CheckerFns_eq]
  simp only [bwenPwqL0CheckerSpecs, List.map_append, pwqIv64Specs_sigs, pwqCheckerSpecs_sigs]

public theorem bwenPwqL0CheckerSpecs_names :
    bwenPwqL0CheckerSpecs.map SpecEntry.name =
      Src.L0.PwqChecker.bwenPwqL0CheckerMod.fns.map Fn.name :=
  names_eq_of_sigs_eq bwenPwqL0CheckerSpecs_sigs

public theorem bwenPwqL0CheckerMod_checkAcyclicTrie :
    Src.L0.PwqChecker.bwenPwqL0CheckerMod.checkAcyclicTrie = true := by
  t_kernel_rfl

public theorem bwenPwqL0CheckerMod_allWf :
    AllFns Fn.Wf Src.L0.PwqChecker.bwenPwqL0CheckerMod.fns :=
  allFns_of_mem Src.L0.PwqChecker.fns_wf

public theorem bwenPwqL0CheckerSpecs_nodup :
    (bwenPwqL0CheckerSpecs.map SpecEntry.name).Nodup :=
  nodup_of_checkAcyclicTrie bwenPwqL0CheckerMod_checkAcyclicTrie bwenPwqL0CheckerSpecs_names

public theorem bwenPwqL0CheckerEnv_sat :
    bwenPwqL0CheckerEnv.Sat bwenPwqL0CheckerSpecs :=
  Env.Sat.ofTable bwenPwqL0CheckerSpecs_nodup (fun _ h => h)

public theorem bwenPwqL0CheckerEnv_has_check_bytes :
    bwenPwqL0CheckerEnv.Has "bwen_pwq_l0_check_bytes" bwenPwqL0CheckBytesSpec :=
  Env.Sat.has
    (e := ⟨"bwen_pwq_l0_check_bytes", [i64, i64, i64, i64, i64, i64], [i64],
      bwenPwqL0CheckBytesSpec, true⟩)
    bwenPwqL0CheckerEnv_sat (by simp [bwenPwqL0CheckerSpecs, pwqCheckerSpecs]) (by xfree)

/-- Non-vacuity test 1: empty `probBytes = []` can NEVER satisfy `BwenPwqL0CheckerBytesWitness`. -/
public theorem bwenPwqL0CheckerBytesWitness_empty_prob_impossible
    (cb wb : List UInt8) : ¬ BwenPwqL0CheckerBytesWitness [] cb wb := by
  intro ⟨pws, _, _, _, _, _, _, _, _, _, _, _, _, _, hpB, _, _, _, _, _, _, _, _, _, _, _, _, _,
    ⟨_, D0, hdec⟩, _⟩
  cases pws with
  | nil => simp [decodePwqProbWords] at hdec
  | cons w ws =>
    have hlen := congrArg List.length hpB
    simp [bytes64, Int.toBytes] at hlen

/-- Non-vacuity test 2: empty `workOut = []` can NEVER satisfy `BwenPwqL0CheckerBytesWitness`. -/
public theorem bwenPwqL0CheckerBytesWitness_empty_out_impossible
    (pb cb : List UInt8) : ¬ BwenPwqL0CheckerBytesWitness pb cb [] := by
  intro ⟨_, _, ows, _, _, _, _, _, _, _, _, _, _, _, _, _, hows, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, howL, _⟩
  cases ows with
  | nil => simp at howL
  | cons w ws =>
    have hlen := congrArg List.length hows
    simp [bytes64, Int.toBytes] at hlen

#assert_std3 pwqChansOk_sound
#assert_std3 pwqBoxZeroOk_optBoundLe
#assert_std3 pwqPoolInv_to_spec_topm
#assert_std3 pwqPoolInv_to_spec_min_effect
#assert_std3 has_f64MulLo_of_noPInf
#assert_std3 has_f64MulHi_of_noNInf
#assert_std3 pwqIv64Specs_sigs
#assert_std3 pwqCheckerSpecs_sigs
#assert_std3 bwenPwqL0CheckerFns_eq
#assert_std3 bwenPwqL0CheckerSpecs_sigs
#assert_std3 bwenPwqL0CheckerSpecs_names
#assert_std3 bwenPwqL0CheckerMod_checkAcyclicTrie
#assert_std3 bwenPwqL0CheckerMod_allWf
#assert_std3 bwenPwqL0CheckerSpecs_nodup
#assert_std3 bwenPwqL0CheckerEnv_sat
#assert_std3 bwenPwqL0CheckerEnv_has_check_bytes
#assert_std3 bwenPwqL0CheckerBytesWitness_empty_prob_impossible
#assert_std3 bwenPwqL0CheckerBytesWitness_empty_out_impossible

end LeanQbe.T.Examples.NumOpt.Proofs.L0.PwqChecker.Specs
