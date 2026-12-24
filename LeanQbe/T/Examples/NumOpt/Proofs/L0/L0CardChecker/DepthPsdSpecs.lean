/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Spec.L0.L0DepthPsd
public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.Specs
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Frontend.C0.ProjectElab
meta import LeanQbe.T.Frontend.C0.ProjectElab
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.L0CardChecker.DepthPsdSpecs`: Shared Noninvasive Specs for DepthPSD

Frozen shared layout, invariant, and canonical `Spec` leaf for all 7 functions of
`bwen_l0_card_depth_psd.h` (`<= std3`, `0` sorry):
1. Constants (`l0c1FlagNodePsd`, `l0c1MaxPsdM`, `l0c1HasNodePsd`, `l0c1PsdStateBytes`),
   sizing (`l0c1PsdMc`, `l0c1PsdExtraBytes`), and pointer helper (`l0c1PsdPtr`).
2. Exact 144-byte SysV LP64 layout `BwenL0C1PsdStateStruct` (`18` `BitVec 64` words),
   backing buffers `L0C1PsdBufs` / `L0C1PsdBufsWf`, `L0C1PsdMem`, `L0C1PsdOptMem`,
   `L0C1PsdPtEq`, `L0C1PsdLayout`, and byte-rejoin helper `l0c1PsdMem_to_bytes`.
3. `PsdActiveInv`: active subspace SDD AM–GM PSD split invariant tying `BwenL0C1PsdStateStruct` +
   `L0C1PsdBufs` to `Spec.L0DepthPsd` (`SortedCols`, `IsLowerTri`, row-norm bounds, `X_Sᵀ y`
   enclosures, nonnegative `rho_eff`, and the `sdd_psd_split_quad_ge` PSD split inequality).
4. Canonical `Spec` definitions for all 7 functions:
   `l0c1PsdExtraBytesSpec`, `l0c1PsdInitSpec`, `l0c1CoordConjHiRhoSpec`, `l0c1PsdCheckSddSpec`,
   `l0c1StepNodePsdSpec`, `l0c1PsdFillCjSpec`, `l0c1PsdFinishPruneSpec`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.DepthPsdSpecs

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.RegionBytes FC.Head
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.L0CardChecker
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.Specs
open LeanQbe.T.Examples.GrindCheckers.Common

@[expose] public section

/-! ## 1. DepthPSD Constants & Sizing -/

def l0c1FlagNodePsd : BitVec 64 := 64#64
def l0c1MaxPsdM : Nat := 512
def l0c1HasNodePsd (flags : BitVec 64) : Bool := (flags &&& l0c1FlagNodePsd) != 0#64
def l0c1PsdStateBytes : Nat := 144

def l0c1OpNodePsd : BitVec 64 := 18#64
def l0c1OpPsdPrune : BitVec 64 := 19#64
def l0c1OpPsdMcPrune : BitVec 64 := 20#64
def l0c1OpPsdScreen : BitVec 64 := 21#64

def l0c1PsdMc (n p : Nat) : Nat := min p (min n l0c1MaxPsdM)

def l0c1PsdExtraBytes (n p : Nat) : Nat :=
  let mc := l0c1PsdMc n p
  if mc < 2 then 144 else 144 + bwenAlign8 (4 * mc) + mc * mc * 8 + 6 * mc * 8

/-- Exact pointer returned by `l0c1_get_psd(prob, st)`. -/
def l0c1PsdPtr (p : Nat) (flags pTmpBeta : BitVec 64) : BitVec 64 :=
  if l0c1HasNodePsd flags then
    let offF64 := p + (if l0c1HasObbt flags then p else 0)
    pTmpBeta + BitVec.ofNat 64 (8 * offF64)
  else 0#64

/-! ## 2. Exact LP64 Layout of `BwenL0C1PsdState` (144 Bytes) & Backing Buffers -/

/-- Exact LP64 layout of `BwenL0C1PsdState` (`18` `BitVec 64` words = `144` bytes,
offsets `0, 8, ..., 136`). -/
structure BwenL0C1PsdStateStruct where
  pCols : BitVec 64
  pL : BitVec 64
  pLNormHi : BitVec 64
  pRhoEff : BitVec 64
  pRowErr : BitVec 64
  pXtyLo : BitVec 64
  pXtyHi : BitVec 64
  pEtaBuf : BitVec 64
  mCap : BitVec 64
  active : BitVec 64
  ownerSp : BitVec 64
  m : BitVec 64
  y2Ok : BitVec 64
  y2Lo : BitVec 64
  fixOff : BitVec 64
  nFix : BitVec 64
  nextPos : BitVec 64
  pad0 : BitVec 64
  deriving DecidableEq, Repr

def BwenL0C1PsdStateStruct.toWords (ps : BwenL0C1PsdStateStruct) : List (BitVec 64) :=
  [ps.pCols, ps.pL, ps.pLNormHi, ps.pRhoEff, ps.pRowErr, ps.pXtyLo, ps.pXtyHi, ps.pEtaBuf,
   ps.mCap, ps.active, ps.ownerSp, ps.m, ps.y2Ok, ps.y2Lo, ps.fixOff, ps.nFix, ps.nextPos, ps.pad0]

def BwenL0C1PsdStateMem (addr : BitVec 64) (ps : BwenL0C1PsdStateStruct) : Mem 64 → Prop :=
  array64 addr ps.toWords

/-- Backing buffers owned by `BwenL0C1PsdState` when `2 ≤ mCap`. -/
structure L0C1PsdBufs where
  colsUs : List (BitVec 32)
  colsPadBs : List (BitVec 8)
  lWs : List (BitVec 64)
  lNormHiWs : List (BitVec 64)
  rhoEffWs : List (BitVec 64)
  rowErrWs : List (BitVec 64)
  xtyLoWs : List (BitVec 64)
  xtyHiWs : List (BitVec 64)
  etaBufWs : List (BitVec 64)

def L0C1PsdBufsWf (mc : Nat) (pb : L0C1PsdBufs) : Prop :=
  if mc < 2 then
    pb.colsUs = [] ∧ pb.colsPadBs = [] ∧ pb.lWs = [] ∧ pb.lNormHiWs = [] ∧
    pb.rhoEffWs = [] ∧ pb.rowErrWs = [] ∧ pb.xtyLoWs = [] ∧ pb.xtyHiWs = [] ∧
    pb.etaBufWs = []
  else
    pb.colsUs.length = mc ∧
    pb.colsPadBs.length = bwenAlign8 (4 * mc) - 4 * mc ∧
    pb.lWs.length = mc * mc ∧
    pb.lNormHiWs.length = mc ∧
    pb.rhoEffWs.length = mc ∧
    pb.rowErrWs.length = mc ∧
    pb.xtyLoWs.length = mc ∧
    pb.xtyHiWs.length = mc ∧
    pb.etaBufWs.length = mc

def L0C1PsdMem (psdPtr : BitVec 64) (ps : BwenL0C1PsdStateStruct) (pb : L0C1PsdBufs) :
    Mem 64 → Prop :=
  BwenL0C1PsdStateMem psdPtr ps ⋆
  (if 2 ≤ ps.mCap.toNat then
    array (t := i32) ps.pCols pb.colsUs ⋆
    array (t := i8) (ps.pCols + BitVec.ofNat 64 (4 * ps.mCap.toNat)) pb.colsPadBs ⋆
    array64 ps.pL pb.lWs ⋆
    array64 ps.pLNormHi pb.lNormHiWs ⋆
    array64 ps.pRhoEff pb.rhoEffWs ⋆
    array64 ps.pRowErr pb.rowErrWs ⋆
    array64 ps.pXtyLo pb.xtyLoWs ⋆
    array64 ps.pXtyHi pb.xtyHiWs ⋆
    array64 ps.pEtaBuf pb.etaBufWs
   else emp)

/-- Optional PSD state memory: `L0C1PsdMem` when `psdPtr ≠ 0#64`, `emp` when `psdPtr = 0#64`. -/
def L0C1PsdOptMem (psdPtr : BitVec 64) (ps : BwenL0C1PsdStateStruct) (pb : L0C1PsdBufs) :
    Mem 64 → Prop :=
  if psdPtr ≠ 0#64 then L0C1PsdMem psdPtr ps pb else emp

/-- Pointer and capacity preservation for `BwenL0C1PsdStateStruct`. -/
def L0C1PsdPtEq (ps ps0 : BwenL0C1PsdStateStruct) : Prop :=
  ps.pCols = ps0.pCols ∧ ps.pL = ps0.pL ∧ ps.pLNormHi = ps0.pLNormHi ∧
  ps.pRhoEff = ps0.pRhoEff ∧ ps.pRowErr = ps0.pRowErr ∧ ps.pXtyLo = ps0.pXtyLo ∧
  ps.pXtyHi = ps0.pXtyHi ∧ ps.pEtaBuf = ps0.pEtaBuf ∧ ps.mCap = ps0.mCap

/-- Exact carved tail-buffer pointer layout established by `l0c1_psd_init` and preserved by
`L0C1PsdPtEq`, enabling 1-line byte rejoin in `bwen_l0_card_check_bytes`. -/
def L0C1PsdLayout (tailPtr : BitVec 64) (n p : Nat) (ps : BwenL0C1PsdStateStruct) : Prop :=
  let mc := l0c1PsdMc n p
  if mc < 2 then
    ps.mCap = 0#64 ∧ ps.pCols = 0#64 ∧ ps.pL = 0#64 ∧ ps.pLNormHi = 0#64 ∧
    ps.pRhoEff = 0#64 ∧ ps.pRowErr = 0#64 ∧ ps.pXtyLo = 0#64 ∧
    ps.pXtyHi = 0#64 ∧ ps.pEtaBuf = 0#64
  else
    let oCols := l0c1PsdStateBytes
    let oL := oCols + bwenAlign8 (4 * mc)
    let oLNorm := oL + mc * mc * 8
    let oRho := oLNorm + mc * 8
    let oRow := oRho + mc * 8
    let oXtyLo := oRow + mc * 8
    let oXtyHi := oXtyLo + mc * 8
    let oEta := oXtyHi + mc * 8
    ps.mCap = BitVec.ofNat 64 mc ∧
    ps.pCols = tailPtr + BitVec.ofNat 64 oCols ∧
    ps.pL = tailPtr + BitVec.ofNat 64 oL ∧
    ps.pLNormHi = tailPtr + BitVec.ofNat 64 oLNorm ∧
    ps.pRhoEff = tailPtr + BitVec.ofNat 64 oRho ∧
    ps.pRowErr = tailPtr + BitVec.ofNat 64 oRow ∧
    ps.pXtyLo = tailPtr + BitVec.ofNat 64 oXtyLo ∧
    ps.pXtyHi = tailPtr + BitVec.ofNat 64 oXtyHi ∧
    ps.pEtaBuf = tailPtr + BitVec.ofNat 64 oEta

/-! ## 3. Active Subspace SDD AM–GM PSD Split Invariant (`PsdActiveInv`) -/

/-- Subspace Gram quadratic form `xᵀ (X_Sᵀ X_S) x = ∑_a ∑_b (subGram cols P.X a b) * x a * x b`. -/
def subQuadGram (P : UnifiedProb) {m : Nat} (cols : Fin m → Fin P.p) (x : RVec m) : Rat :=
  finSum fun a : Fin m => finSum fun b : Fin m => subGram cols P.X a b * x a * x b

/-- Core DepthPSD state invariant maintained across the entire `L0C1` replay stream. -/
def PsdActiveInv (P : UnifiedProb) (ps : BwenL0C1PsdStateStruct) (pb : L0C1PsdBufs)
    (sp : Nat) : Prop :=
  (ps.y2Ok ≠ 0#64 → f64IsFinite ps.y2Lo = true ∧ f64ValRat ps.y2Lo ≤ dot P.y P.y) ∧
  (ps.active ≠ 0#64 →
    let m := ps.m.toNat
    2 ≤ m ∧ m ≤ min P.n (min P.p l0c1MaxPsdM) ∧ m ≤ ps.mCap.toNat ∧
    1 ≤ ps.ownerSp.toNat ∧ ps.ownerSp.toNat ≤ sp ∧
    ps.y2Ok ≠ 0#64 ∧
    ∃ (hColsLt : ∀ a : Fin m, (pb.colsUs.getD a.val 0#32).toNat < P.p),
      let cols : Fin m → Fin P.p := fun a => ⟨(pb.colsUs.getD a.val 0#32).toNat, hColsLt a⟩
      let L_mat : Fin m → Fin m → Rat := fun a b =>
        f64ValRat (pb.lWs.getD (a.val * m + b.val) 0#64)
      SortedCols cols ∧
      (∀ a b : Fin m,
        f64IsFinite (pb.lWs.getD (a.val * m + b.val) 0#64) = true ∧
        (a.val < b.val → L_mat a b = 0)) ∧
      (∀ a : Fin m,
        f64IsFinite (pb.lNormHiWs.getD a.val 0#64) = true ∧
        0 ≤ f64ValRat (pb.lNormHiWs.getD a.val 0#64) ∧
        normSq (fun k : Fin (a.val + 1) =>
          f64ValRat (pb.lWs.getD (a.val * m + k.val) 0#64)) ≤
          ratSq (f64ValRat (pb.lNormHiWs.getD a.val 0#64))) ∧
      (∀ a : Fin m,
        f64IsFinite (pb.xtyLoWs.getD a.val 0#64) = true ∧
        f64IsFinite (pb.xtyHiWs.getD a.val 0#64) = true ∧
        f64ValRat (pb.xtyLoWs.getD a.val 0#64) ≤ dot (P.col (cols a)) P.y ∧
        dot (P.col (cols a)) P.y ≤ f64ValRat (pb.xtyHiWs.getD a.val 0#64)) ∧
      (∀ a : Fin m,
        f64IsFinite (pb.rhoEffWs.getD a.val 0#64) = true ∧
        0 ≤ f64ValRat (pb.rhoEffWs.getD a.val 0#64)) ∧
      ∃ (B_diag : RVec m) (e : Fin m → Fin m → Rat),
        (∀ a b : Fin m,
          (subGram cols P.X a b - (if a = b then B_diag a else 0) - matMulT L_mat a b).abs ≤
            e a b) ∧
        (∀ a b : Fin m, e a b = e b a) ∧
        (∀ a : Fin m,
          f64ValRat (pb.rhoEffWs.getD a.val 0#64) ≤ P.rho (cols a) + B_diag a - rowErr e a))

/-! ## 4. Canonical Contracts for All 7 `bwen_l0_card_depth_psd.h` Functions -/

/-- 1. `l0c1_psd_extra_bytes(n, p)`: exact 8-byte-aligned extra workspace tail size. -/
def l0c1PsdExtraBytesSpec : Spec [i64, i64] [i64] :=
  fun (n, p, ()) m Q _ =>
    Q (BitVec.ofNat 64 (l0c1PsdExtraBytes n.toNat p.toNat), ()) m

/-- 2. `l0c1_psd_init(tail, n, p)`: zero-initializes `BwenL0C1PsdState` and carves its 8 backing
arrays from `tail[0..l0c1PsdExtraBytes n p)`. -/
def l0c1PsdInitSpec : Spec [i64, i64, i64] [] :=
  fun (tailPtr, nBV, pBV, ()) m Q _ =>
    ∃ (bs : List UInt8) (R : Mem 64 → Prop),
      (bytes tailPtr bs ⋆ R) m ∧
      bs.length = l0c1PsdExtraBytes nBV.toNat pBV.toNat ∧
      ∀ (ps : BwenL0C1PsdStateStruct) (pb : L0C1PsdBufs) (m' : Mem 64),
        (L0C1PsdMem tailPtr ps pb ⋆ R) m' →
        L0C1PsdLayout tailPtr nBV.toNat pBV.toNat ps →
        L0C1PsdBufsWf (l0c1PsdMc nBV.toNat pBV.toNat) pb →
        L0C1PsdBufsWf ps.mCap.toNat pb →
        ps.mCap.toNat ≤ l0c1PsdMc nBV.toNat pBV.toNat →
        ps.active = 0#64 →
        ps.y2Ok = 0#64 →
        (∀ (P : UnifiedProb) (sp : Nat), PsdActiveInv P ps pb sp) →
        Q () m'

/-- 3. `l0c1_coord_conj_hi_rho(prob, j, rho_eff, v_lo, v_hi)`: outward-rounded 1D coordinate
conjugate upper bound with lifted effective ridge `rho_eff ≥ 0`
(monotone for all `rhoTrue ≥ rhoEff`). -/
def l0c1CoordConjHiRhoSpec : Spec [i64, i64, f64, f64, f64] [f64] :=
  fun (probPtr, j, rhoEff, vLo, vHi, ()) m Q _ =>
    ∃ (ps : BwenL0C1ProbStruct) (pb : L0C1ProbBufs) (P : UnifiedProb) (R : Mem 64 → Prop)
      (hj : j.toNat < P.p),
      (L0C1ProbMem probPtr ps pb ⋆ R) m ∧
      ValidatedL0C1Prob ps pb P ∧
      ∀ res : BitVec 64,
        (f64IsFinite res = true →
          f64IsFinite vLo = true ∧ f64IsFinite vHi = true ∧
          f64IsFinite rhoEff = true ∧ 0 ≤ f64ValRat rhoEff ∧
          ∀ (rhoTrue v z : Rat),
            f64ValRat rhoEff ≤ rhoTrue →
            f64ValRat vLo ≤ v → v ≤ f64ValRat vHi →
            loSat (P.lo ⟨j.toNat, hj⟩) z → hiSat (P.hi ⟨j.toNat, hj⟩) z →
            v * z ≤ penCoordWithRho (P.lamPos ⟨j.toNat, hj⟩) (P.lamNeg ⟨j.toNat, hj⟩)
              rhoTrue z + f64ValRat res) →
        Q (res, ()) m

/-- 4a. `l0c1_psd_check_sdd(prob, st, psd, m_coeff, m_eta)`: 1-pass outward-rounded SDD AM–GM
residual verification updating `psd->row_err` and `psd->rho_eff`. -/
def l0c1PsdCheckSddSpec : Spec [i64, i64, i64, f64, f64] [.bool] :=
  fun (probPtr, stPtr, psdPtr, mCoeff, mEta, ()) m Q _ =>
    ∃ (ps : BwenL0C1ProbStruct) (pb : L0C1ProbBufs) (P : UnifiedProb)
      (st0 : BwenL0C1StateStruct) (sb0 : L0C1Bufs)
      (psd0 : BwenL0C1PsdStateStruct) (psdb0 : L0C1PsdBufs)
      (R : Mem 64 → Prop)
      (hColsLt : ∀ a : Fin psd0.m.toNat, (psdb0.colsUs.getD a.val 0#32).toNat < P.p),
      (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr st0 sb0 ⋆
        L0C1PsdMem psdPtr psd0 psdb0 ⋆ R) m ∧
      ValidatedL0C1Prob ps pb P ∧
      L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb0 ∧
      L0C1PsdBufsWf psd0.mCap.toNat psdb0 ∧
      2 ≤ psd0.m.toNat ∧ psd0.m.toNat ≤ psd0.mCap.toNat ∧
      psd0.mCap.toNat ≤ l0c1PsdMc P.n P.p ∧
      CsConstsOk P.n st0.nCoeffHi st0.etaN ∧
      CsConstsOk psd0.m.toNat mCoeff mEta ∧
      ColNormCacheOk P pb sb0.colNormHiWs sb0.colNormOkBs ∧
      (let mN := psd0.m.toNat
       let cols : Fin mN → Fin P.p := fun a => ⟨(psdb0.colsUs.getD a.val 0#32).toNat, hColsLt a⟩
       (∀ a : Fin mN, sb0.colNormOkBs.getD (cols a).val 0#8 ≠ 0#8) ∧
       (∀ a b : Fin mN,
         f64IsFinite (psdb0.lWs.getD (a.val * mN + b.val) 0#64) = true ∧
         (a.val < b.val → f64ValRat (psdb0.lWs.getD (a.val * mN + b.val) 0#64) = 0)) ∧
       (∀ a : Fin mN,
         f64IsFinite (psdb0.lNormHiWs.getD a.val 0#64) = true ∧
         0 ≤ f64ValRat (psdb0.lNormHiWs.getD a.val 0#64) ∧
         normSq (fun k : Fin (a.val + 1) =>
           f64ValRat (psdb0.lWs.getD (a.val * mN + k.val) 0#64)) ≤
           ratSq (f64ValRat (psdb0.lNormHiWs.getD a.val 0#64))) ∧
       (∀ a : Fin mN,
         f64IsFinite (psdb0.rhoEffWs.getD a.val 0#64) = true ∧
         f64IsFinite (psdb0.rowErrWs.getD a.val 0#64) = true ∧
         f64ValRat (psdb0.rowErrWs.getD a.val 0#64) = 0)) ∧
      ∀ (ok : Bool) (st' : BwenL0C1StateStruct) (psdb' : L0C1PsdBufs) (m' : Mem 64),
        L0C1PtEq st' st0 →
        st'.poolLen = st0.poolLen → st'.sp = st0.sp → st'.tileCnt = st0.tileCnt →
        st'.curPos = st0.curPos → st'.leavesChecked = st0.leavesChecked →
        st'.minDLo = st0.minDLo →
        st'.cert.certified = st0.cert.certified → st'.cert.D_lo = st0.cert.D_lo →
        st'.cert.P_hi = st0.cert.P_hi → st'.cert.gap_hi = st0.cert.gap_hi →
        psdb'.colsUs = psdb0.colsUs → psdb'.colsPadBs = psdb0.colsPadBs →
        psdb'.lWs = psdb0.lWs → psdb'.lNormHiWs = psdb0.lNormHiWs →
        psdb'.xtyLoWs = psdb0.xtyLoWs → psdb'.xtyHiWs = psdb0.xtyHiWs →
        psdb'.etaBufWs = psdb0.etaBufWs →
        L0C1PsdBufsWf psd0.mCap.toNat psdb' →
        (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr st' sb0 ⋆
          L0C1PsdMem psdPtr psd0 psdb' ⋆ R) m' →
        (ok = true →
          let mN := psd0.m.toNat
          let cols : Fin mN → Fin P.p := fun a => ⟨(psdb0.colsUs.getD a.val 0#32).toNat, hColsLt a⟩
          let L_mat : Fin mN → Fin mN → Rat := fun a b =>
            f64ValRat (psdb0.lWs.getD (a.val * mN + b.val) 0#64)
          (∀ a : Fin mN,
            f64IsFinite (psdb'.rhoEffWs.getD a.val 0#64) = true ∧
            0 ≤ f64ValRat (psdb'.rhoEffWs.getD a.val 0#64)) ∧
          ∃ (B_diag : RVec mN) (e : Fin mN → Fin mN → Rat),
            (∀ a b : Fin mN,
              (subGram cols P.X a b - (if a = b then B_diag a else 0) - matMulT L_mat a b).abs ≤
                e a b) ∧
            (∀ a b : Fin mN, e a b = e b a) ∧
            (∀ a : Fin mN,
              f64ValRat (psdb'.rhoEffWs.getD a.val 0#64) ≤
                P.rho (cols a) + B_diag a - rowErr e a)) →
        Q (ok, ()) m'

/-- 4b. `l0c1_step_node_psd(prob, cert_w, clen_w, st, psd)`: verifies `OP_NODE_PSD` (tag 18),
populating `cols`, `y2_lo`, `col_norm_hi`, `xty_lo/hi`, `B_diag`, `L`, certifying SDD AM–GM,
and activating `PsdActiveInv` at `owner_sp = st->sp`. -/
def l0c1StepNodePsdSpec : Spec [i64, i64, i64, i64, i64] [.bool] :=
  fun (probPtr, certWPtr, clenW, stPtr, psdPtr, ()) m Q _ =>
    ∃ (ps : BwenL0C1ProbStruct) (pb : L0C1ProbBufs) (P : UnifiedProb)
      (certWs : List (BitVec 64))
      (st0 : BwenL0C1StateStruct) (sb0 : L0C1Bufs)
      (psd0 : BwenL0C1PsdStateStruct) (psdb0 : L0C1PsdBufs)
      (R : Mem 64 → Prop),
      (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr st0 sb0 ⋆
        L0C1PsdOptMem psdPtr psd0 psdb0 ⋆ R) m ∧
      (∀ mR, R mR → ∃ Rw, (array64 certWPtr certWs ⋆ Rw) mR) ∧
      ValidatedL0C1Prob ps pb P ∧
      clenW.toNat = certWs.length ∧ certWs.length < 2 ^ 58 ∧ st0.curPos.toNat ≤ clenW.toNat ∧
      L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb0 ∧
      st0.stride.toNat = bwenAlign8 P.p ∧
      st0.sp.toNat ≤ st0.maxDepth.toNat ∧ st0.maxDepth.toNat ≤ P.p + 2 ∧
      CsConstsOk P.n st0.nCoeffHi st0.etaN ∧
      ColNormCacheOk P pb sb0.colNormHiWs sb0.colNormOkBs ∧
      (psdPtr ≠ 0#64 →
        psd0.mCap.toNat ≤ l0c1PsdMc P.n P.p ∧
        L0C1PsdBufsWf psd0.mCap.toNat psdb0 ∧
        PsdActiveInv P psd0 psdb0 st0.sp.toNat) ∧
      ∀ (ok : Bool) (st' : BwenL0C1StateStruct) (sb' : L0C1Bufs)
        (psd' : BwenL0C1PsdStateStruct) (psdb' : L0C1PsdBufs) (m' : Mem 64),
        L0C1PtEq st' st0 →
        st'.poolLen = st0.poolLen → st'.sp = st0.sp → st'.tileCnt = st0.tileCnt →
        st'.leavesChecked = st0.leavesChecked → st'.minDLo = st0.minDLo →
        sb'.poolPHiWs = sb0.poolPHiWs → sb'.poolBetaWs = sb0.poolBetaWs →
        sb'.w2nWs = sb0.w2nWs →
        sb'.stackAssignBs = sb0.stackAssignBs → sb'.stackMmWs = sb0.stackMmWs →
        sb'.tileAssignBs = sb0.tileAssignBs → sb'.tileThetaWs = sb0.tileThetaWs →
        sb'.tileF64Ws = sb0.tileF64Ws → sb'.tileU64Ws = sb0.tileU64Ws →
        sb'.tileClGWs = sb0.tileClGWs → sb'.tileMpMaxWs = sb0.tileMpMaxWs →
        sb'.tileMpCntWs = sb0.tileMpCntWs → sb'.cjWs = sb0.cjWs →
        sb'.tmpBetaWs = sb0.tmpBetaWs →
        L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb' →
        L0C1PsdPtEq psd' psd0 →
        (psdPtr ≠ 0#64 → L0C1PsdBufsWf psd0.mCap.toNat psdb') →
        (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr st' sb' ⋆
          L0C1PsdOptMem psdPtr psd' psdb' ⋆ R) m' →
        (ok = true →
          l0c1HasNodePsd st0.flags = true ∧ psdPtr ≠ 0#64 ∧
          0 < st0.sp.toNat ∧ st0.tileCnt = 0#64 ∧
          st0.curPos.toNat ≤ st'.curPos.toNat ∧ st'.curPos.toNat ≤ clenW.toNat ∧
          st'.curPos.toNat = st0.curPos.toNat + psd'.m.toNat +
            psd'.m.toNat * (psd'.m.toNat + 1) / 2 ∧
          ColNormCacheOk P pb sb'.colNormHiWs sb'.colNormOkBs ∧
          psd'.active = 1#64 ∧ psd'.ownerSp = st0.sp ∧
          PsdActiveInv P psd' psdb' st0.sp.toNat) →
        Q (ok, ()) m'

/-- 5. `l0c1_psd_fill_cj(prob, cert_w, clen_w, tag, st, psd)`: fills `st->cj_buf`,
`tile_f64[SCR_FIT/SCR_MU]`, and `psd->{fix_off,n_fix,next_pos}` for tags `19`/`20`/`21`,
establishing `CachedDualBound` for the current stack-top node. -/
def l0c1PsdFillCjSpec : Spec [i64, i64, i64, i64, i64, i64] [.bool] :=
  fun (probPtr, certWPtr, clenW, tag, stPtr, psdPtr, ()) m Q _ =>
    ∃ (ps : BwenL0C1ProbStruct) (pb : L0C1ProbBufs) (P : UnifiedProb) (lam0 : RVec P.p)
      (certWs : List (BitVec 64))
      (st0 : BwenL0C1StateStruct) (sb0 : L0C1Bufs)
      (psd0 : BwenL0C1PsdStateStruct) (psdb0 : L0C1PsdBufs)
      (R : Mem 64 → Prop),
      (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr st0 sb0 ⋆
        L0C1PsdOptMem psdPtr psd0 psdb0 ⋆ R) m ∧
      (∀ mR, R mR → ∃ Rw, (array64 certWPtr certWs ⋆ Rw) mR) ∧
      ValidatedL0C1Prob ps pb P ∧
      clenW.toNat = certWs.length ∧ certWs.length < 2 ^ 58 ∧ st0.curPos.toNat ≤ clenW.toNat ∧
      L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb0 ∧
      st0.stride.toNat = bwenAlign8 P.p ∧
      1 ≤ st0.poolM.toNat ∧ st0.poolM.toNat ≤ l0c1MaxM ∧
      st0.sp.toNat ≤ st0.maxDepth.toNat ∧ st0.maxDepth.toNat ≤ P.p + 2 ∧
      (psdPtr ≠ 0#64 →
        (psd0.mCap.toNat = 0 ∨ 2 ≤ psd0.mCap.toNat) ∧
        psd0.mCap.toNat ≤ l0c1PsdMc P.n P.p ∧
        L0C1PsdBufsWf psd0.mCap.toNat psdb0 ∧
        PsdActiveInv P psd0 psdb0 st0.sp.toNat) ∧
      ∀ (ok : Bool) (st' : BwenL0C1StateStruct) (sb' : L0C1Bufs)
        (psd' : BwenL0C1PsdStateStruct) (psdb' : L0C1PsdBufs) (m' : Mem 64),
        L0C1PtEq st' st0 →
        st'.poolLen = st0.poolLen → st'.sp = st0.sp → st'.tileCnt = st0.tileCnt →
        st'.curPos = st0.curPos → st'.leavesChecked = st0.leavesChecked →
        st'.minDLo = st0.minDLo →
        sb'.poolPHiWs = sb0.poolPHiWs → sb'.poolBetaWs = sb0.poolBetaWs →
        sb'.colNormHiWs = sb0.colNormHiWs → sb'.colNormOkBs = sb0.colNormOkBs →
        sb'.stackAssignBs = sb0.stackAssignBs → sb'.stackMmWs = sb0.stackMmWs →
        sb'.tileAssignBs = sb0.tileAssignBs → sb'.tileThetaWs = sb0.tileThetaWs →
        sb'.tileU64Ws = sb0.tileU64Ws → sb'.tileClGWs = sb0.tileClGWs →
        sb'.tileMpMaxWs = sb0.tileMpMaxWs → sb'.tileMpCntWs = sb0.tileMpCntWs →
        sb'.tmpBetaWs = sb0.tmpBetaWs →
        L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb' →
        L0C1PsdPtEq psd' psd0 →
        psd'.active = psd0.active → psd'.ownerSp = psd0.ownerSp →
        psd'.m = psd0.m → psd'.y2Ok = psd0.y2Ok → psd'.y2Lo = psd0.y2Lo →
        (psdPtr ≠ 0#64 → L0C1PsdBufsWf psd0.mCap.toNat psdb' ∧
          PsdActiveInv P psd' psdb' st0.sp.toNat) →
        (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr st' sb' ⋆
          L0C1PsdOptMem psdPtr psd' psdb' ⋆ R) m' →
        (ok = true →
          psdPtr ≠ 0#64 ∧ l0c1HasNodePsd st0.flags = true ∧
          1 ≤ st0.sp.toNat ∧ st0.poolLen = st0.poolM ∧
          psd0.active ≠ 0#64 ∧ psd0.ownerSp.toNat ≤ st0.sp.toNat ∧
          st0.curPos.toNat < psd'.nextPos.toNat ∧ psd'.nextPos.toNat ≤ clenW.toNat ∧
          (tag = l0c1OpPsdScreen →
            1 ≤ psd'.nFix.toNat ∧ psd'.nFix.toNat ≤ 2 * P.p ∧
            psd'.fixOff.toNat + psd'.nFix.toNat ≤ clenW.toNat) ∧
          f64IsFinite (sb'.tileF64Ws.getD 0 0#64) = true ∧
          f64IsFinite (sb'.tileF64Ws.getD 2 0#64) = true ∧
          0 ≤ f64ValRat (sb'.tileF64Ws.getD 2 0#64) ∧
          CachedDualBound P lam0
            (decodeL0C1Node P.p st0.stride.toNat sb0.stackAssignBs sb0.stackMmWs
              (st0.sp.toNat - 1))
            (sb'.tileF64Ws.getD 0 0#64) sb'.cjWs) →
        Q (ok, ()) m'

/-- 6. `l0c1_psd_finish_prune(tol, st, psd)`: verifies `gap ≤ tol`, updates `min_D_lo` &
`leaves_checked`, pops `st->sp`, preserves `L0C1PoolInv`, and runs `l0c1_psd_pop_scope`. -/
def l0c1PsdFinishPruneSpec : Spec [f64, i64, i64] [.bool] :=
  fun (tolBit, stPtr, psdPtr, ()) m Q _ =>
    ∃ (P : UnifiedProb) (lam0 : RVec P.p) (compId : Fin P.p → Nat)
      (st0 : BwenL0C1StateStruct) (sb0 : L0C1Bufs)
      (psd0 : BwenL0C1PsdStateStruct) (psdb0 : L0C1PsdBufs)
      (extra : RVec P.p → Prop) (R : Mem 64 → Prop),
      (L0C1StateMem stPtr st0 sb0 ⋆ L0C1PsdOptMem psdPtr psd0 psdb0 ⋆ R) m ∧
      L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb0 ∧
      st0.stride.toNat = bwenAlign8 P.p ∧ st0.cardK.toNat ≤ P.p ∧
      1 ≤ st0.poolM.toNat ∧ st0.poolM.toNat ≤ l0c1MaxM ∧ st0.poolLen = st0.poolM ∧
      1 ≤ st0.sp.toNat ∧ st0.sp.toNat ≤ st0.maxDepth.toNat ∧ st0.maxDepth.toNat ≤ P.p + 2 ∧
      st0.tileCnt = 0#64 ∧ st0.leavesChecked.toNat + 1 < 2 ^ 60 ∧
      f64IsFinite tolBit = true ∧ 0 ≤ f64ValRat tolBit ∧
      f64IsFinite (sb0.tileF64Ws.getD 2 0#64) = true ∧
      0 ≤ f64ValRat (sb0.tileF64Ws.getD 2 0#64) ∧
      L0C1ValidProb P lam0 st0.flags st0.nComps.toNat compId ∧
      (let pool := decodePool P.p sb0.poolPHiWs sb0.poolBetaWs st0.poolLen.toNat
       let stack := decodeL0C1Stack P.p st0.stride.toNat sb0.stackAssignBs sb0.stackMmWs
         st0.sp.toNat
       let ndTop := decodeL0C1Node P.p st0.stride.toNat sb0.stackAssignBs sb0.stackMmWs
         (st0.sp.toNat - 1)
       L0C1PoolInv P lam0 st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) compId
         st0.poolM.toNat pool (f64ValRat tolBit) stack [] extra ∧
       CachedDualBound P lam0 ndTop (sb0.tileF64Ws.getD 0 0#64) sb0.cjWs ∧
       EvalCjTopPost P lam0 st0.flags st0.nComps.toNat st0.cardK.toNat st0.poolM.toNat
         compId ndTop sb0.poolPHiWs (sb0.tileF64Ws.getD 0 0#64) (sb0.tileF64Ws.getD 2 0#64)
         st0.cert.D_lo sb0.tileF64Ws sb0.tileClGWs sb0.tileMpMaxWs sb0.tileMpCntWs
         sb0.cjWs sb0.tmpBetaWs) ∧
      (psdPtr ≠ 0#64 →
        (psd0.mCap.toNat = 0 ∨ 2 ≤ psd0.mCap.toNat) ∧
        psd0.mCap.toNat ≤ l0c1PsdMc P.n P.p ∧
        L0C1PsdBufsWf psd0.mCap.toNat psdb0 ∧
        PsdActiveInv P psd0 psdb0 st0.sp.toNat) ∧
      ∀ (ok : Bool) (st' : BwenL0C1StateStruct) (psd' : BwenL0C1PsdStateStruct) (m' : Mem 64),
        L0C1PtEq st' st0 →
        st'.poolLen = st0.poolLen → st'.tileCnt = 0#64 → st'.curPos = st0.curPos →
        L0C1PsdPtEq psd' psd0 →
        psd'.ownerSp = psd0.ownerSp → psd'.m = psd0.m →
        psd'.y2Ok = psd0.y2Ok → psd'.y2Lo = psd0.y2Lo →
        psd'.fixOff = psd0.fixOff → psd'.nFix = psd0.nFix → psd'.nextPos = psd0.nextPos →
        (L0C1StateMem stPtr st' sb0 ⋆ L0C1PsdOptMem psdPtr psd' psdb0 ⋆ R) m' →
        (ok = true →
          f64ValRat (sb0.tileF64Ws.getD 1 0#64) ≤ f64ValRat tolBit ∧
          st'.sp.toNat = st0.sp.toNat - 1 ∧
          st'.leavesChecked.toNat = st0.leavesChecked.toNat + 1 ∧
          L0C1PoolInv P lam0 st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) compId
            st0.poolM.toNat (decodePool P.p sb0.poolPHiWs sb0.poolBetaWs st'.poolLen.toNat)
            (f64ValRat tolBit)
            (decodeL0C1Stack P.p st'.stride.toNat sb0.stackAssignBs sb0.stackMmWs st'.sp.toNat)
            [] extra ∧
          (psdPtr ≠ 0#64 → PsdActiveInv P psd' psdb0 st'.sp.toNat)) →
        Q (ok, ()) m'

/-- 7. `l0c1_replay_stream`: single-pass DFS `L0C1` proof-tree stream verifier (tags `1..16`,
`18..21`), noninvasively carrying optional `L0C1PsdOptMem`. -/
def l0c1ReplayStreamSpec : Spec [i64, i64, i64, i64, i64, i64] [.bool] :=
  fun (probPtr, lam0Ptr, compPtr, certWPtr, clenW, stPtr, ()) m Q _ =>
    ∃ (ps : BwenL0C1ProbStruct) (pb : L0C1ProbBufs) (P : UnifiedProb)
      (lam0Ws compWs certWs : List (BitVec 64))
      (st0 : BwenL0C1StateStruct) (sb0 : L0C1Bufs)
      (psd0 : BwenL0C1PsdStateStruct) (psdb0 : L0C1PsdBufs)
      (R : Mem 64 → Prop),
      let psdPtr := l0c1PsdPtr P.p st0.flags st0.pTmpBeta
      (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr st0 sb0 ⋆
        L0C1PsdOptMem psdPtr psd0 psdb0 ⋆ R) m ∧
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
      (l0c1HasNodePsd st0.flags = true →
        l0c1HasShardDefer st0.flags = false ∧
        (psdPtr ≠ 0#64 →
          (psd0.mCap.toNat = 0 ∨ 2 ≤ psd0.mCap.toNat) ∧
          psd0.mCap.toNat ≤ l0c1PsdMc P.n P.p ∧
          L0C1PsdBufsWf psd0.mCap.toNat psdb0 ∧
          PsdActiveInv P psd0 psdb0 0)) ∧
      (l0c1HasMinEff st0.flags = true → f64IsFinite st0.deltaMin = true ∧
        0 < f64ValRat st0.deltaMin) ∧
      (let lam0 : RVec P.p := fun k => f64ValRat (lam0Ws.getD k.val 0#64)
       let compId : Fin P.p → Nat := fun k =>
         if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0
       L0C1ValidProb P lam0 st0.flags st0.nComps.toNat compId ∧
       (∀ k : Fin P.p, f64IsFinite (lam0Ws.getD k.val 0#64) = true)) ∧
      ∀ (ok : Bool) (pb' : L0C1ProbBufs) (st' : BwenL0C1StateStruct) (sb' : L0C1Bufs)
        (psd' : BwenL0C1PsdStateStruct) (psdb' : L0C1PsdBufs) (m' : Mem 64),
        L0C1PtEq st' st0 →
        pb'.xWs = pb.xWs → pb'.yWs = pb.yWs → pb'.lpWs = pb.lpWs → pb'.lnWs = pb.lnWs →
        pb'.rhoWs = pb.rhoWs → pb'.loWs = pb.loWs → pb'.hiWs.length = P.p →
        (l0c1HasObbt st0.flags = false → pb'.hiWs = pb.hiWs) →
        L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb' →
        L0C1PsdPtEq psd' psd0 →
        (psdPtr ≠ 0#64 → L0C1PsdBufsWf psd0.mCap.toNat psdb') →
        (L0C1ProbMem probPtr ps pb' ⋆ L0C1StateMem stPtr st' sb' ⋆
          L0C1PsdOptMem psdPtr psd' psdb' ⋆ R) m' →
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

/-- Canonical 7-function slice for `bwen_l0_card_depth_psd.h`. -/
def l0CardCheckerPsdFns : List Fn :=
  [l0c1_psd_extra_bytes, l0c1_psd_init, l0c1_coord_conj_hi_rho, l0c1_psd_check_sdd,
   l0c1_step_node_psd, l0c1_psd_fill_cj, l0c1_psd_finish_prune]

/-- Canonical 7-spec slice matching `l0CardCheckerPsdFns`. -/
def l0CardCheckerPsdSpecs : List SpecEntry :=
  [⟨"l0c1_psd_extra_bytes", [i64, i64], [i64], l0c1PsdExtraBytesSpec, true⟩,
   ⟨"l0c1_psd_init", [i64, i64, i64], [], l0c1PsdInitSpec, true⟩,
   ⟨"l0c1_coord_conj_hi_rho", [i64, i64, f64, f64, f64], [f64], l0c1CoordConjHiRhoSpec, true⟩,
   ⟨"l0c1_psd_check_sdd", [i64, i64, i64, f64, f64], [.bool], l0c1PsdCheckSddSpec, true⟩,
   ⟨"l0c1_step_node_psd", [i64, i64, i64, i64, i64], [.bool], l0c1StepNodePsdSpec, true⟩,
   ⟨"l0c1_psd_fill_cj", [i64, i64, i64, i64, i64, i64], [.bool], l0c1PsdFillCjSpec, true⟩,
   ⟨"l0c1_psd_finish_prune", [f64, i64, i64], [.bool], l0c1PsdFinishPruneSpec, true⟩]

/-- Full `39`-function checker list (`bwen_l0_card_kkt_obbt.h` + `bwen_l0_card_depth_psd.h` +
`bwen_l0_card_checker.h`, `57` fns total with `iv64Fns`). -/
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
   l0c1_psd_extra_bytes, l0c1_psd_init, l0c1_coord_conj_hi_rho, l0c1_psd_check_sdd,
   l0c1_step_node_psd, l0c1_psd_fill_cj, l0c1_psd_finish_prune,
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
   ⟨"l0c1_psd_extra_bytes", [i64, i64], [i64], l0c1PsdExtraBytesSpec, true⟩,
   ⟨"l0c1_psd_init", [i64, i64, i64], [], l0c1PsdInitSpec, true⟩,
   ⟨"l0c1_coord_conj_hi_rho", [i64, i64, f64, f64, f64], [f64], l0c1CoordConjHiRhoSpec, true⟩,
   ⟨"l0c1_psd_check_sdd", [i64, i64, i64, f64, f64], [.bool], l0c1PsdCheckSddSpec, true⟩,
   ⟨"l0c1_step_node_psd", [i64, i64, i64, i64, i64], [.bool], l0c1StepNodePsdSpec, true⟩,
   ⟨"l0c1_psd_fill_cj", [i64, i64, i64, i64, i64, i64], [.bool], l0c1PsdFillCjSpec, true⟩,
   ⟨"l0c1_psd_finish_prune", [f64, i64, i64], [.bool], l0c1PsdFinishPruneSpec, true⟩,
   ⟨"l0c1_replay_stream", [i64, i64, i64, i64, i64, i64], [.bool], l0c1ReplayStreamSpec, true⟩,
   ⟨"bwen_l0_card_check_bytes", [i64, i64, i64, i64, i64, i64], [i64],
     bwenL0CardCheckBytesSpec, true⟩]

def bwenL0CardCheckerSpecs : List SpecEntry :=
  l0c1Iv64Specs ++ l0CardCheckerSpecs

def bwenL0CardCheckerEnv : Env :=
  Env.ofTable bwenL0CardCheckerSpecs

end

/-! ## 5. Reusable Pure & Framing Helper Lemmas (`<= std3`) -/

public section

theorem l0CardCheckerPsdSpecs_sigs :
    l0CardCheckerPsdSpecs.map SpecEntry.sig = l0CardCheckerPsdFns.map Fn.sig := rfl

theorem l0CardCheckerSpecs_sigs :
    l0CardCheckerSpecs.map SpecEntry.sig = l0CardCheckerFns.map Fn.sig := rfl

theorem bwenL0CardCheckerFns_eq :
    Src.L0CardChecker.bwenL0CardCheckerMod.fns = iv64Fns ++ l0CardCheckerFns := by
  c0_kernel_rfl

theorem bwenL0CardCheckerSpecs_sigs :
    bwenL0CardCheckerSpecs.map SpecEntry.sig =
      Src.L0CardChecker.bwenL0CardCheckerMod.fns.map Fn.sig := by
  rw [bwenL0CardCheckerFns_eq]
  simp only [bwenL0CardCheckerSpecs, List.map_append, l0c1Iv64Specs_sigs, l0CardCheckerSpecs_sigs]

theorem bwenL0CardCheckerSpecs_names :
    bwenL0CardCheckerSpecs.map SpecEntry.name =
      Src.L0CardChecker.bwenL0CardCheckerMod.fns.map Fn.name :=
  names_eq_of_sigs_eq bwenL0CardCheckerSpecs_sigs

theorem bwenL0CardCheckerMod_checkAcyclicTrie :
    Src.L0CardChecker.bwenL0CardCheckerMod.checkAcyclicTrie = true := by
  t_kernel_rfl

theorem bwenL0CardCheckerMod_allWf :
    AllFns Fn.Wf Src.L0CardChecker.bwenL0CardCheckerMod.fns :=
  allFns_of_mem Src.L0CardChecker.fns_wf

theorem bwenL0CardCheckerSpecs_nodup :
    (bwenL0CardCheckerSpecs.map SpecEntry.name).Nodup :=
  nodup_of_checkAcyclicTrie bwenL0CardCheckerMod_checkAcyclicTrie bwenL0CardCheckerSpecs_names

theorem bwenL0CardCheckerEnv_sat :
    bwenL0CardCheckerEnv.Sat bwenL0CardCheckerSpecs :=
  Env.Sat.ofTable bwenL0CardCheckerSpecs_nodup (fun _ h => h)

theorem bwenL0CardCheckerEnv_has_check_bytes :
    bwenL0CardCheckerEnv.Has "bwen_l0_card_check_bytes" bwenL0CardCheckBytesSpec :=
  Env.Sat.has
    (e := ⟨"bwen_l0_card_check_bytes", [i64, i64, i64, i64, i64, i64], [i64],
      bwenL0CardCheckBytesSpec, true⟩)
    bwenL0CardCheckerEnv_sat (by simp [bwenL0CardCheckerSpecs, l0CardCheckerSpecs]) (by xfree)

theorem l0c1PsdLayout_mCap_cases {tailPtr : BitVec 64} {n p : Nat}
    {ps : BwenL0C1PsdStateStruct} (hlay : L0C1PsdLayout tailPtr n p ps) :
    ps.mCap.toNat = 0 ∨ 2 ≤ ps.mCap.toNat := by
  unfold L0C1PsdLayout at hlay
  have hmcLe : l0c1PsdMc n p ≤ 512 := by unfold l0c1PsdMc l0c1MaxPsdM; omega
  generalize l0c1PsdMc n p = mc at hlay hmcLe
  by_cases hlt : mc < 2
  · simp only [hlt, ↓reduceIte] at hlay
    left; rw [hlay.1]; rfl
  · simp only [hlt, ↓reduceIte] at hlay
    right; rw [hlay.1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega

theorem l0c1PsdBufsWf_mc_of_layout {tailPtr : BitVec 64} {n p : Nat}
    {ps : BwenL0C1PsdStateStruct} {pb : L0C1PsdBufs}
    (hlay : L0C1PsdLayout tailPtr n p ps) (hwf : L0C1PsdBufsWf ps.mCap.toNat pb) :
    L0C1PsdBufsWf (l0c1PsdMc n p) pb := by
  unfold L0C1PsdLayout at hlay
  have hmcLe : l0c1PsdMc n p ≤ 512 := by unfold l0c1PsdMc l0c1MaxPsdM; omega
  generalize l0c1PsdMc n p = mc at hlay hmcLe ⊢
  by_cases hlt : mc < 2
  · simp only [hlt, ↓reduceIte] at hlay
    have h0 : ps.mCap.toNat < 2 := by rw [hlay.1]; decide
    unfold L0C1PsdBufsWf at hwf ⊢; simp only [h0, hlt, ↓reduceIte] at hwf ⊢; exact hwf
  · simp only [hlt, ↓reduceIte] at hlay
    have hmEq : ps.mCap.toNat = mc := by
      rw [hlay.1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rwa [hmEq] at hwf

theorem l0c1PsdPtEq_refl (ps : BwenL0C1PsdStateStruct) : L0C1PsdPtEq ps ps :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem l0c1PsdPtEq_trans {a b c : BwenL0C1PsdStateStruct}
    (h1 : L0C1PsdPtEq a b) (h2 : L0C1PsdPtEq b c) : L0C1PsdPtEq a c :=
  ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.1.trans h2.2.2.1,
   h1.2.2.2.1.trans h2.2.2.2.1, h1.2.2.2.2.1.trans h2.2.2.2.2.1,
   h1.2.2.2.2.2.1.trans h2.2.2.2.2.2.1, h1.2.2.2.2.2.2.1.trans h2.2.2.2.2.2.2.1,
   h1.2.2.2.2.2.2.2.1.trans h2.2.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.2.trans h2.2.2.2.2.2.2.2.2⟩

theorem l0c1PsdLayout_of_ptEq {tailPtr : BitVec 64} {n p : Nat}
    {ps ps0 : BwenL0C1PsdStateStruct} (hpt : L0C1PsdPtEq ps ps0)
    (hlay : L0C1PsdLayout tailPtr n p ps0) : L0C1PsdLayout tailPtr n p ps := by
  unfold L0C1PsdLayout at hlay ⊢
  rcases hpt with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9]
  exact hlay

theorem l0c1PsdMc_le_max (n p : Nat) : l0c1PsdMc n p ≤ l0c1MaxPsdM := by
  unfold l0c1PsdMc l0c1MaxPsdM; omega

theorem l0c1PsdExtraBytes_lt_2_24 (n p : Nat) : l0c1PsdExtraBytes n p < 2 ^ 24 := by
  unfold l0c1PsdExtraBytes bwenAlign8
  dsimp only
  have hmc : l0c1PsdMc n p ≤ 512 := l0c1PsdMc_le_max n p
  split
  · decide
  · have hsq : l0c1PsdMc n p * l0c1PsdMc n p ≤ 512 * 512 := Nat.mul_le_mul hmc hmc
    omega

theorem psdActiveInv_of_inactive {P : UnifiedProb} {ps : BwenL0C1PsdStateStruct}
    {pb : L0C1PsdBufs} {sp : Nat}
    (hy2 : ps.y2Ok ≠ 0#64 → f64IsFinite ps.y2Lo = true ∧ f64ValRat ps.y2Lo ≤ dot P.y P.y)
    (hinact : ps.active = 0#64) :
    PsdActiveInv P ps pb sp :=
  ⟨hy2, fun h => absurd hinact h⟩

theorem psdActiveInv_mono_sp {P : UnifiedProb} {ps : BwenL0C1PsdStateStruct}
    {pb : L0C1PsdBufs} {sp sp' : Nat}
    (hinv : PsdActiveInv P ps pb sp) (hle : sp ≤ sp') :
    PsdActiveInv P ps pb sp' := by
  refine ⟨hinv.1, fun hact => ?_⟩
  obtain ⟨hm2, hmLe, hmCap, hosp1, hospLe, hy2, rest⟩ := hinv.2 hact
  exact ⟨hm2, hmLe, hmCap, hosp1, Nat.le_trans hospLe hle, hy2, rest⟩

theorem psdActiveInv_pop_scope {P : UnifiedProb} {ps : BwenL0C1PsdStateStruct}
    {pb : L0C1PsdBufs} {sp sp' : Nat}
    (hinv : PsdActiveInv P ps pb sp) :
    let act' := if ps.active != 0#64 && decide (sp' < ps.ownerSp.toNat) then 0#64 else ps.active
    PsdActiveInv P { ps with active := act' } pb sp' := by
  dsimp only
  by_cases hpop : (ps.active != 0#64 && decide (sp' < ps.ownerSp.toNat)) = true
  · rw [ite_eq_left hpop]
    exact psdActiveInv_of_inactive hinv.1 rfl
  · rw [ite_eq_right hpop]
    refine ⟨hinv.1, fun hact => ?_⟩
    obtain ⟨hm2, hmLe, hmCap, hosp1, _, hy2, rest⟩ := hinv.2 hact
    have hge : ps.ownerSp.toNat ≤ sp' := by
      have hb : (ps.active != 0#64) = true := bne_iff_ne.mpr hact
      by_cases hlt : sp' < ps.ownerSp.toNat
      · exact False.elim (hpop (by simp [hb, hlt]))
      · omega
    exact ⟨hm2, hmLe, hmCap, hosp1, hge, hy2, rest⟩

theorem psdActiveInv_withHi {P : UnifiedProb} {hi' : Fin P.p → Option Rat}
    {hbox' : ∀ j, optBoundLe (P.lo j) (hi' j) = true}
    {ps : BwenL0C1PsdStateStruct} {pb : L0C1PsdBufs} {sp : Nat}
    (hinv : PsdActiveInv P ps pb sp) :
    PsdActiveInv (unifiedProbWithHi P hi' hbox') ps pb sp := hinv

theorem psdActiveInv_isLowerTri {P : UnifiedProb} {ps : BwenL0C1PsdStateStruct}
    {pb : L0C1PsdBufs} {sp : Nat} (hinv : PsdActiveInv P ps pb sp) (hact : ps.active ≠ 0#64) :
    IsLowerTri (fun a b : Fin ps.m.toNat =>
      f64ValRat (pb.lWs.getD (a.val * ps.m.toNat + b.val) 0#64)) := by
  obtain ⟨_, _, _, _, _, _, _, _, hL, _⟩ := hinv.2 hact
  exact fun a b hab => (hL a b).2 hab

/-- Rejoin `L0C1PsdMem` back into a contiguous `bytes tailPtr bs` region of length
`l0c1PsdExtraBytes n p` (for `bwen_l0_card_check_bytes` teardown). -/
theorem l0c1PsdMem_to_bytes {tailPtr : BitVec 64} {n p : Nat}
    {ps : BwenL0C1PsdStateStruct} {pb : L0C1PsdBufs}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hlay : L0C1PsdLayout tailPtr n p ps)
    (hwf : L0C1PsdBufsWf (l0c1PsdMc n p) pb)
    (hm : (L0C1PsdMem tailPtr ps pb ⋆ R) m) :
    ∃ bs : List UInt8, bs.length = l0c1PsdExtraBytes n p ∧ (bytes tailPtr bs ⋆ R) m := by
  have hExLt : l0c1PsdExtraBytes n p < 2 ^ 24 := l0c1PsdExtraBytes_lt_2_24 n p
  have hExFit : l0c1PsdExtraBytes n p ≤ 2 ^ 64 := Nat.le_of_lt (Nat.lt_trans hExLt (by decide))
  unfold L0C1PsdLayout at hlay
  unfold L0C1PsdBufsWf at hwf
  unfold l0c1PsdExtraBytes at hExLt hExFit ⊢
  unfold L0C1PsdMem BwenL0C1PsdStateMem at hm
  dsimp only at hlay hExLt hExFit ⊢
  have hmcLe : l0c1PsdMc n p ≤ 512 := l0c1PsdMc_le_max n p
  generalize l0c1PsdMc n p = mc at hlay hwf hExLt hExFit hmcLe ⊢
  by_cases hlt2 : mc < 2
  · simp only [hlt2, ↓reduceIte] at hlay hwf hExLt hExFit ⊢
    have hmCap0 : ¬(2 ≤ ps.mCap.toNat) := by rw [hlay.1]; decide
    simp only [hmCap0, ↓reduceIte, sep_emp] at hm
    have hpsL : ps.toWords.length = 18 := rfl
    have h144 : 8 * ps.toWords.length = 144 := by rw [hpsL]
    have hreg : (region tailPtr 144 ⋆ R) m :=
      sep_mono (fun _ h => h144 ▸ array64_to_region_len hpsL (by decide) h) hm
    rcases sep_iff.mp hreg with ⟨m1, m2, rfl, hd, h1, h2⟩
    rcases h1 with ⟨bs, hbsL, hbs⟩
    exact ⟨bs, hbsL, sep_iff.mpr ⟨m1, m2, rfl, hd, hbs.symm, h2⟩⟩
  · simp only [hlt2, ↓reduceIte] at hlay hwf hExLt hExFit ⊢
    rcases hlay with ⟨hmCap, hpCols, hpL, hpLN, hpRho, hpRow, hpXLo, hpXHi, hpEta⟩
    rcases hwf with ⟨hColsL, hPadL, hLL, hLNL, hRhoL, hRowL, hXLoL, hXHiL, hEtaL⟩
    have hmCapNat : ps.mCap.toNat = mc := by
      rw [hmCap, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hge2 : 2 ≤ mc := by omega
    rw [hmCapNat] at hm
    simp only [hge2, ↓reduceIte] at hm
    have hAlignGe : 4 * mc ≤ bwenAlign8 (4 * mc) := by
      unfold bwenAlign8
      have h1 := Nat.div_add_mod (4 * mc + 7) 8
      have h2 : (4 * mc + 7) % 8 ≤ 7 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
      rw [Nat.mul_comm] at h1; omega
    have hpsL : ps.toWords.length = 18 := rfl
    have hArrI8ToReg : ∀ (a : BitVec 64) (xs : List (BitVec 8)) (k : Nat),
        xs.length = k → k ≤ 2 ^ 64 → ∀ m0, array (t := i8) a xs m0 → region a k m0 := by
      intro a xs k hk hfit m0 h0
      have h1 := array_eq_bytesOf (t := i8) a xs (by change 1 * xs.length ≤ 2 ^ 64; omega) h0
      exact ⟨bytesOf (t := i8) xs, by rw [bytesOf_length]; change 1 * xs.length = k; omega, h1⟩
    have hPadFit : bwenAlign8 (4 * mc) - 4 * mc ≤ 2 ^ 64 := by omega
    have hColsFit : 4 * mc ≤ 2 ^ 64 := by omega
    have hLFit : 8 * (mc * mc) ≤ 2 ^ 64 := by
      have : mc * mc ≤ 512 * 512 := Nat.mul_le_mul hmcLe hmcLe; omega
    have hMcFit : 8 * mc ≤ 2 ^ 64 := by omega
    have hConv : (region tailPtr 144 ⋆
        region ps.pCols (4 * mc) ⋆
        region (ps.pCols + BitVec.ofNat 64 (4 * mc)) (bwenAlign8 (4 * mc) - 4 * mc) ⋆
        region ps.pL (8 * (mc * mc)) ⋆
        region ps.pLNormHi (8 * mc) ⋆
        region ps.pRhoEff (8 * mc) ⋆
        region ps.pRowErr (8 * mc) ⋆
        region ps.pXtyLo (8 * mc) ⋆
        region ps.pXtyHi (8 * mc) ⋆
        region ps.pEtaBuf (8 * mc) ⋆ R) m := by
      have hA : ∀ m0, array64 tailPtr ps.toWords m0 → region tailPtr 144 m0 :=
        fun _ h => array64_to_region_len hpsL (by decide) h
      have hB : ∀ m0, array (t := i32) ps.pCols pb.colsUs m0 → region ps.pCols (4 * mc) m0 :=
        fun _ h => array_i32_to_region_len hColsL hColsFit h
      have hC : ∀ m0, array (t := i8) (ps.pCols + BitVec.ofNat 64 (4 * mc)) pb.colsPadBs m0 →
          region (ps.pCols + BitVec.ofNat 64 (4 * mc)) (bwenAlign8 (4 * mc) - 4 * mc) m0 :=
        hArrI8ToReg _ _ _ hPadL hPadFit
      have hD : ∀ m0, array64 ps.pL pb.lWs m0 → region ps.pL (8 * (mc * mc)) m0 :=
        fun _ h => array64_to_region_len hLL hLFit h
      have hE : ∀ m0, array64 ps.pLNormHi pb.lNormHiWs m0 → region ps.pLNormHi (8 * mc) m0 :=
        fun _ h => array64_to_region_len hLNL hMcFit h
      have hF : ∀ m0, array64 ps.pRhoEff pb.rhoEffWs m0 → region ps.pRhoEff (8 * mc) m0 :=
        fun _ h => array64_to_region_len hRhoL hMcFit h
      have hG : ∀ m0, array64 ps.pRowErr pb.rowErrWs m0 → region ps.pRowErr (8 * mc) m0 :=
        fun _ h => array64_to_region_len hRowL hMcFit h
      have hH : ∀ m0, array64 ps.pXtyLo pb.xtyLoWs m0 → region ps.pXtyLo (8 * mc) m0 :=
        fun _ h => array64_to_region_len hXLoL hMcFit h
      have hI : ∀ m0, array64 ps.pXtyHi pb.xtyHiWs m0 → region ps.pXtyHi (8 * mc) m0 :=
        fun _ h => array64_to_region_len hXHiL hMcFit h
      have hJ : ∀ m0, array64 ps.pEtaBuf pb.etaBufWs m0 → region ps.pEtaBuf (8 * mc) m0 :=
        fun _ h => array64_to_region_len hEtaL hMcFit h
      have hm' : (array64 tailPtr ps.toWords ⋆
          (array (t := i32) ps.pCols pb.colsUs ⋆
          (array (t := i8) (ps.pCols + BitVec.ofNat 64 (4 * mc)) pb.colsPadBs ⋆
          (array64 ps.pL pb.lWs ⋆ (array64 ps.pLNormHi pb.lNormHiWs ⋆
          (array64 ps.pRhoEff pb.rhoEffWs ⋆ (array64 ps.pRowErr pb.rowErrWs ⋆
          (array64 ps.pXtyLo pb.xtyLoWs ⋆ (array64 ps.pXtyHi pb.xtyHiWs ⋆
          (array64 ps.pEtaBuf pb.etaBufWs ⋆ R)))))))))) m := by
        simpa only [sep_assoc] using hm
      have hstep : ∀ {A A' B B' : Mem 64 → Prop},
          (∀ m0, A m0 → A' m0) → (∀ m0, B m0 → B' m0) → ∀ m0, (A ⋆ B) m0 → (A' ⋆ B') m0 :=
        fun h1 h2 _ h => sep_mono h1 (sep_mono_r h2 h)
      have hR := hstep hA (hstep hB (hstep hC (hstep hD (hstep hE (hstep hF (hstep hG
        (hstep hH (hstep hI (hstep hJ (fun _ h => h)))))))))) m hm'
      simpa only [sep_assoc] using hR
    have hM1 : (region ps.pCols (4 * mc) ⋆
        region (ps.pCols + BitVec.ofNat 64 (4 * mc)) (bwenAlign8 (4 * mc) - 4 * mc)) =
        region ps.pCols (bwenAlign8 (4 * mc)) :=
      region_merge_of_sum rfl (Nat.add_sub_of_le hAlignGe) (by omega)
    have hOff0 : ps.pCols = tailPtr + BitVec.ofNat 64 144 := hpCols
    have hM2 : (region tailPtr 144 ⋆ region ps.pCols (bwenAlign8 (4 * mc))) =
        region tailPtr (144 + bwenAlign8 (4 * mc)) :=
      region_merge_of_sum hOff0 rfl (by omega)
    have hM3 : (region tailPtr (144 + bwenAlign8 (4 * mc)) ⋆ region ps.pL (8 * (mc * mc))) =
        region tailPtr (144 + bwenAlign8 (4 * mc) + mc * mc * 8) :=
      region_merge_of_sum hpL (by omega) (by omega)
    have hM4 : (region tailPtr (144 + bwenAlign8 (4 * mc) + mc * mc * 8) ⋆
        region ps.pLNormHi (8 * mc)) =
        region tailPtr (144 + bwenAlign8 (4 * mc) + mc * mc * 8 + mc * 8) :=
      region_merge_of_sum hpLN (by omega) (by omega)
    have hM5 : (region tailPtr (144 + bwenAlign8 (4 * mc) + mc * mc * 8 + mc * 8) ⋆
        region ps.pRhoEff (8 * mc)) =
        region tailPtr (144 + bwenAlign8 (4 * mc) + mc * mc * 8 + mc * 8 + mc * 8) :=
      region_merge_of_sum hpRho (by omega) (by omega)
    have hM6 : (region tailPtr (144 + bwenAlign8 (4 * mc) + mc * mc * 8 + mc * 8 + mc * 8) ⋆
        region ps.pRowErr (8 * mc)) =
        region tailPtr (144 + bwenAlign8 (4 * mc) + mc * mc * 8 + mc * 8 + mc * 8 + mc * 8) :=
      region_merge_of_sum hpRow (by omega) (by omega)
    have hM7 : (region tailPtr
          (144 + bwenAlign8 (4 * mc) + mc * mc * 8 + mc * 8 + mc * 8 + mc * 8) ⋆
        region ps.pXtyLo (8 * mc)) =
        region tailPtr
          (144 + bwenAlign8 (4 * mc) + mc * mc * 8 + mc * 8 + mc * 8 + mc * 8 + mc * 8) :=
      region_merge_of_sum hpXLo (by omega) (by omega)
    have hM8 : (region tailPtr
          (144 + bwenAlign8 (4 * mc) + mc * mc * 8 + mc * 8 + mc * 8 + mc * 8 + mc * 8) ⋆
        region ps.pXtyHi (8 * mc)) =
        region tailPtr
          (144 + bwenAlign8 (4 * mc) + mc * mc * 8 + mc * 8 + mc * 8 + mc * 8 + mc * 8 + mc * 8) :=
      region_merge_of_sum hpXHi (by omega) (by omega)
    have hM9 : (region tailPtr
          (144 + bwenAlign8 (4 * mc) + mc * mc * 8 + mc * 8 + mc * 8 + mc * 8 + mc * 8 + mc * 8) ⋆
        region ps.pEtaBuf (8 * mc)) =
        region tailPtr (144 + bwenAlign8 (4 * mc) + mc * mc * 8 + 6 * mc * 8) :=
      region_merge_of_sum hpEta (by omega) (by omega)
    have hFinal :
        (region tailPtr (144 + bwenAlign8 (4 * mc) + mc * mc * 8 + 6 * mc * 8) ⋆ R) m := by
      have h1 : (region tailPtr 144 ⋆
          (region ps.pCols (4 * mc) ⋆
            region (ps.pCols + BitVec.ofNat 64 (4 * mc)) (bwenAlign8 (4 * mc) - 4 * mc)) ⋆
          region ps.pL (8 * (mc * mc)) ⋆ region ps.pLNormHi (8 * mc) ⋆
          region ps.pRhoEff (8 * mc) ⋆ region ps.pRowErr (8 * mc) ⋆
          region ps.pXtyLo (8 * mc) ⋆ region ps.pXtyHi (8 * mc) ⋆
          region ps.pEtaBuf (8 * mc) ⋆ R) m := by
        simpa only [sep_assoc] using hConv
      rw [hM1] at h1
      have h2 : (((((((((region tailPtr 144 ⋆ region ps.pCols (bwenAlign8 (4 * mc))) ⋆
          region ps.pL (8 * (mc * mc))) ⋆ region ps.pLNormHi (8 * mc)) ⋆
          region ps.pRhoEff (8 * mc)) ⋆ region ps.pRowErr (8 * mc)) ⋆
          region ps.pXtyLo (8 * mc)) ⋆ region ps.pXtyHi (8 * mc)) ⋆
          region ps.pEtaBuf (8 * mc)) ⋆ R) m := by
        simpa only [sep_assoc] using h1
      rwa [hM2, hM3, hM4, hM5, hM6, hM7, hM8, hM9] at h2
    rcases sep_iff.mp hFinal with ⟨m1, m2, rfl, hd, h1, h2⟩
    rcases h1 with ⟨bs, hbsL, hbs⟩
    exact ⟨bs, hbsL, sep_iff.mpr ⟨m1, m2, rfl, hd, hbs.symm, h2⟩⟩

end

/-! ## 6. Strict `<= std3` Compile-Time Axiom Guards -/

#assert_std3 l0CardCheckerPsdSpecs_sigs
#assert_std3 l0c1PsdPtEq_refl
#assert_std3 l0c1PsdPtEq_trans
#assert_std3 l0c1PsdLayout_of_ptEq
#assert_std3 l0c1PsdMc_le_max
#assert_std3 l0c1PsdExtraBytes_lt_2_24
#assert_std3 psdActiveInv_of_inactive
#assert_std3 psdActiveInv_mono_sp
#assert_std3 psdActiveInv_pop_scope
#assert_std3 psdActiveInv_withHi
#assert_std3 psdActiveInv_isLowerTri
#assert_std3 l0c1PsdMem_to_bytes

end LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.DepthPsdSpecs
