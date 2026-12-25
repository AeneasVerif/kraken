/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.DepthPsdSpecs
public import LeanQbe.T.Logic.FrameCalcExt.SubExprLemmas
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.DepthPsdCheckSdd
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.FrameHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.MathHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.ObbtDualRadius
public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.L0CardChecker.DepthPsdStepHelpers`: `OP_NODE_PSD` Parse-L & Finish WPs (`<= std3`)

Step shields, `c0_subexpr!` AST slices, and FrameCalc V2 WP proofs for the lower-triangular
`L` parsing and SDD-check/activation phases of `l0c1_step_node_psd`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true
set_option framecalc.normIdx true

namespace LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.DepthPsdStepHelpers

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext
open FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.L0CardChecker
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.DepthPsdSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.DepthPsdCheckSdd
  (d_true n_sub_succ_lt n_lt_succ_ne zext32_toNat array64_chunk_off array64_cons_off)
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.FrameHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.MathHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.ObbtDualRadius
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

/-! ## 1. `OP_NODE_PSD` Helpers, Shields, `c0_subexpr!` Slices & Parse-L WP -/

private theorem tri_succ (a : Nat) : a * (a + 1) / 2 + (a + 1) = (a + 1) * (a + 2) / 2 := by
  have h : (a + 1) * (a + 2) = a * (a + 1) + (a + 1) * 2 := by
    rw [Nat.mul_comm (a + 1) 2, Nat.mul_add, Nat.mul_comm a (a + 1)]
    omega
  rw [h, Nat.add_mul_div_right _ _ (by decide)]

private theorem tri_mono {a m : Nat} (h : a ≤ m) : a * (a + 1) / 2 ≤ m * (m + 1) / 2 :=
  Nat.div_le_div_right (Nat.mul_le_mul h (Nat.succ_le_succ h))

public theorem n_le_align8 (p : Nat) : p ≤ bwenAlign8 p := by
  unfold bwenAlign8
  have h1 : p + (p + 7) % 8 ≤ 8 * ((p + 7) / 8) + (p + 7) % 8 := by
    rw [Nat.div_add_mod]
    exact Nat.add_le_add_left (Nat.le_of_lt_succ (Nat.mod_lt _ (d_true rfl))) p
  rw [Nat.mul_comm] at h1; exact Nat.le_of_add_le_add_right h1

public theorem trunc32_toNat_of_lt {x : BitVec 64} (h : x.toNat < 2 ^ 32) :
    (BitVec.truncate 32 x).toNat = x.toNat := by
  simp only [BitVec.truncate, BitVec.toNat_setWidth, Nat.mod_eq_of_lt h]

private theorem array64_row_split_sub {base : BitVec 64} {xs : List (BitVec 64)}
    {mCap m : Nat} {aBV mBV : BitVec 64}
    (hlen : xs.length = mCap * mCap) (hmLe : m ≤ mCap) (ha : aBV.toNat < m)
    (hmEq : mBV.toNat = m) (hm512 : mCap ≤ 512) :
    array64 base xs =
      (array64 (base + aBV * mBV * 8#64) ((xs.drop (aBV.toNat * m)).take m) ⋆
        (array64 base (xs.take (aBV.toNat * m)) ⋆
         array64 (base + BitVec.ofNat 64 (8 * (aBV.toNat * m + m)))
           (xs.drop (aBV.toNat * m + m)))) := by
  have hm2 : m * m ≤ mCap * mCap := Nat.mul_le_mul hmLe hmLe
  have h1 : aBV.toNat * m ≤ xs.length := by
    rw [hlen]; exact Nat.le_trans (Nat.mul_le_mul_right m (Nat.le_of_lt ha)) hm2
  have h2 : aBV.toNat * m + m ≤ xs.length := by
    rw [hlen, show aBV.toNat * m + m = (aBV.toNat + 1) * m from (Nat.succ_mul _ _).symm]
    exact Nat.le_trans (Nat.mul_le_mul_right m ha) hm2
  have hprod : aBV.toNat * m < 512 * 512 := by
    have := Nat.mul_le_mul_right m ha
    have := Nat.mul_le_mul hmLe hmLe
    have := Nat.mul_le_mul hm512 hm512
    have hsucc : aBV.toNat * m + m = (aBV.toNat + 1) * m := (Nat.succ_mul _ _).symm
    omega
  have haddr : base + BitVec.ofNat 64 (8 * (aBV.toNat * m)) = base + aBV * mBV * 8#64 := by
    congr 1; apply BitVec.eq_of_toNat_eq
    have h8m : 8 % 2 ^ 64 = 8 := rfl
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, hmEq, h8m, Nat.mod_mul_mod]
    rw [Nat.mul_comm]
  have haddr2 :
      base + BitVec.ofNat 64 (8 * (aBV.toNat * m)) + BitVec.ofNat 64 (8 * m) =
        base + BitVec.ofNat 64 (8 * (aBV.toNat * m + m)) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  rw [array64_split_at base xs (aBV.toNat * m) h1,
    array64_split_at (base + BitVec.ofNat 64 (8 * (aBV.toNat * m)))
      (xs.drop (aBV.toNat * m)) m (by simp; omega),
    List.drop_drop, haddr2, haddr]
  ac_rfl

private theorem array64_row_rejoin_sub {base : BitVec 64} {xs rowNew : List (BitVec 64)}
    {mCap m : Nat} {aBV mBV : BitVec 64}
    (hlen : xs.length = mCap * mCap) (hrow : rowNew.length = m)
    (hmLe : m ≤ mCap) (ha : aBV.toNat < m) (hmEq : mBV.toNat = m) (hm512 : mCap ≤ 512) :
    let xs' := xs.take (aBV.toNat * m) ++ rowNew ++ xs.drop (aBV.toNat * m + m)
    xs'.length = mCap * mCap ∧
    (∀ i : Nat, i < m → ∀ j : Nat, j < m →
      xs'.getD (i * m + j) 0#64 =
        if i = aBV.toNat then rowNew.getD j 0#64 else xs.getD (i * m + j) 0#64) ∧
    (array64 (base + aBV * mBV * 8#64) rowNew ⋆
      (array64 base (xs.take (aBV.toNat * m)) ⋆
       array64 (base + BitVec.ofNat 64 (8 * (aBV.toNat * m + m)))
         (xs.drop (aBV.toNat * m + m)))) = array64 base xs' := by
  have hm2 : m * m ≤ mCap * mCap := Nat.mul_le_mul hmLe hmLe
  have h1 : aBV.toNat * m ≤ xs.length := by
    rw [hlen]; exact Nat.le_trans (Nat.mul_le_mul_right m (Nat.le_of_lt ha)) hm2
  have h2 : aBV.toNat * m + m ≤ xs.length := by
    rw [hlen, show aBV.toNat * m + m = (aBV.toNat + 1) * m from (Nat.succ_mul _ _).symm]
    exact Nat.le_trans (Nat.mul_le_mul_right m ha) hm2
  have hlen' : (xs.take (aBV.toNat * m) ++ rowNew ++ xs.drop (aBV.toNat * m + m)).length =
      mCap * mCap := by
    simp only [List.length_append, List.length_take, List.length_drop, hrow, hlen]; omega
  refine ⟨hlen', ?_, ?_⟩
  · intro i hi j hj
    have hlt1 : (xs.take (aBV.toNat * m)).length = aBV.toNat * m := by simp; omega
    by_cases hlt : i < aBV.toNat
    · have hidx : i * m + j < aBV.toNat * m := by
        have : (i + 1) * m ≤ aBV.toNat * m := Nat.mul_le_mul_right m hlt
        rw [Nat.succ_mul] at this; omega
      have hne : i ≠ aBV.toNat := by omega
      simp only [hne, ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_append_left
        (by simp; omega : i * m + j < (xs.take (aBV.toNat * m) ++ rowNew).length),
        List.getElem?_append_left (by omega : i * m + j < (xs.take (aBV.toNat * m)).length),
        List.getElem?_take, hidx, ↓reduceIte]
    · by_cases heq : i = aBV.toNat
      · subst heq
        simp only [↓reduceIte, List.getD_eq_getElem?_getD,
          List.getElem?_append_left (by simp; omega :
            aBV.toNat * m + j < (xs.take (aBV.toNat * m) ++ rowNew).length),
          List.getElem?_append_right (by omega :
            (xs.take (aBV.toNat * m)).length ≤ aBV.toNat * m + j),
          hlt1, show aBV.toNat * m + j - aBV.toNat * m = j by omega]
      · have hgt : aBV.toNat < i := by omega
        have hge : aBV.toNat * m + m ≤ i * m + j := by
          have : (aBV.toNat + 1) * m ≤ i * m := Nat.mul_le_mul_right m hgt
          rw [Nat.succ_mul] at this; omega
        simp only [heq, ↓reduceIte, List.getD_eq_getElem?_getD,
          List.getElem?_append_right (by simp; omega :
            (xs.take (aBV.toNat * m) ++ rowNew).length ≤ i * m + j),
          List.length_append, hlt1, hrow, List.getElem?_drop,
          show aBV.toNat * m + m + (i * m + j - (aBV.toNat * m + m)) = i * m + j by omega]
  · symm
    have hsp := array64_row_split_sub (base := base)
      (xs := xs.take (aBV.toNat * m) ++ rowNew ++ xs.drop (aBV.toNat * m + m))
      hlen' hmLe ha hmEq hm512
    have hlt1 : (xs.take (aBV.toNat * m)).length = aBV.toNat * m := by simp; omega
    have htake : (xs.take (aBV.toNat * m) ++ rowNew ++ xs.drop (aBV.toNat * m + m)).take
        (aBV.toNat * m) = xs.take (aBV.toNat * m) := by
      rw [List.append_assoc, List.take_append_of_le_length (by omega),
        List.take_of_length_le (by omega)]
    have hmid : ((xs.take (aBV.toNat * m) ++ rowNew ++ xs.drop (aBV.toNat * m + m)).drop
        (aBV.toNat * m)).take m = rowNew := by
      rw [List.append_assoc, List.drop_append_of_le_length (by omega),
        List.drop_of_length_le (by omega), List.nil_append,
        List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    have hdrop : (xs.take (aBV.toNat * m) ++ rowNew ++ xs.drop (aBV.toNat * m + m)).drop
        (aBV.toNat * m + m) = xs.drop (aBV.toNat * m + m) := by
      rw [List.drop_append_of_le_length (by simp; omega),
        List.drop_of_length_le (by simp; omega), List.nil_append]
    rw [htake, hmid, hdrop] at hsp
    exact hsp

public theorem step_psd_mk_sb_wf {n p M md : Nat} {sb0 : L0C1Bufs}
    {cnHi : List (BitVec 64)} {cnOk : List (BitVec 8)}
    (hsb : L0C1BufsWf n p M md sb0) (h1 : cnHi.length = p) (h2 : cnOk.length = bwenAlign8 p) :
    L0C1BufsWf n p M md { sb0 with colNormHiWs := cnHi, colNormOkBs := cnOk } :=
  ⟨hsb.1, hsb.2.1, hsb.2.2.1, h1, h2, hsb.2.2.2.2.2.1, hsb.2.2.2.2.2.2.1,
    hsb.2.2.2.2.2.2.2.1, hsb.2.2.2.2.2.2.2.2.1, hsb.2.2.2.2.2.2.2.2.2.1,
    hsb.2.2.2.2.2.2.2.2.2.2.1, hsb.2.2.2.2.2.2.2.2.2.2.2.1,
    hsb.2.2.2.2.2.2.2.2.2.2.2.2.1, hsb.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hsb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hsb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

private theorem mk_psd_csConstsOk {mBV mNu mDen mCoeff mEtaNum mEta : BitVec 64}
    (hmLe : mBV.toNat ≤ 512)
    (hNu : f64IsFinite mNu = true →
      f64IsFinite (f64OfInt (mBV.toNat : Int)) = true ∧ f64IsFinite 0x3CA0000000000000#64 = true ∧
      f64ValRat (f64OfInt (mBV.toNat : Int)) * f64ValRat 0x3CA0000000000000#64 ≤ f64ValRat mNu)
    (hDen : f64IsFinite mDen = true →
      f64IsFinite 0x3FF0000000000000#64 = true ∧ f64IsFinite mNu = true ∧
      f64ValRat mDen ≤ f64ValRat 0x3FF0000000000000#64 - f64ValRat mNu)
    (hDenF : f64IsFinite mDen = true) (hDenPos : 0 < f64ValRat mDen)
    (hCoeff : f64IsFinite mCoeff = true →
      f64IsFinite mNu = true ∧ f64IsFinite mDen = true ∧ f64ValRat mDen ≠ 0 ∧
      f64ValRat mNu / f64ValRat mDen ≤ f64ValRat mCoeff)
    (hEtaNum : f64IsFinite mEtaNum = true →
      f64IsFinite (f64OfInt (mBV.toNat : Int)) = true ∧ f64IsFinite 1#64 = true ∧
      f64ValRat (f64OfInt (mBV.toNat : Int)) * f64ValRat 1#64 ≤ f64ValRat mEtaNum)
    (hEta : f64IsFinite mEta = true →
      f64IsFinite mEtaNum = true ∧ f64IsFinite mDen = true ∧ f64ValRat mDen ≠ 0 ∧
      f64ValRat mEtaNum / f64ValRat mDen ≤ f64ValRat mEta)
    (hCoeffF : f64IsFinite mCoeff = true) (hEtaF : f64IsFinite mEta = true) :
    CsConstsOk mBV.toNat mCoeff mEta := by
  obtain ⟨_, hNuF, hDenLe⟩ := hDen hDenF
  rw [f64ValRat_one] at hDenLe
  obtain ⟨_, _, hNuGe⟩ := hNu hNuF
  have hmEx := uitofp64_exact_lt_2_53 mBV.toNat (by omega)
  rw [hmEx.2, f64ValRat_u64] at hNuGe
  obtain ⟨_, _, _, hCoeffGe⟩ := hCoeff hCoeffF
  obtain ⟨hEtaNumF, _, _, hEtaGe⟩ := hEta hEtaF
  obtain ⟨_, _, hEtaNumGe⟩ := hEtaNum hEtaNumF
  rw [hmEx.2, f64ValRat_ivEta] at hEtaNumGe
  have hEtaPos : (0 : Rat) ≤ eta64 := Rat.le_of_lt eta64_pos
  have hMnn : (0 : Rat) ≤ (mBV.toNat : Rat) := by exact_mod_cast Nat.zero_le mBV.toNat
  have h1 : (mBV.toNat : Rat) * eta64 ≤ f64ValRat mEtaNum := by
    have hle : eta64 ≤ 2 * eta64 := by grind
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hle hMnn) hEtaNumGe
  have hDiv : ((mBV.toNat : Rat) * eta64) / f64ValRat mDen ≤
      f64ValRat mEtaNum / f64ValRat mDen := by
    have hInv : (0 : Rat) ≤ (f64ValRat mDen)⁻¹ := Rat.le_of_lt (Rat.inv_pos.mpr hDenPos)
    rw [Rat.div_def, Rat.div_def]
    exact Rat.mul_le_mul_of_nonneg_right h1 hInv
  exact ⟨hCoeffF, hEtaF, mNu, mDen, hNuF, hDenF, hNuGe, hDenLe, hDenPos, hCoeffGe,
    Rat.le_trans hDiv hEtaGe⟩

/-! ### Minimal Shielded Cell Splits for `l0c1_step_node_psd` -/

@[expose] public def stepProbShield (probPtr : BitVec 64)
    (ps : BwenL0C1ProbStruct) : Mem 64 → Prop :=
  Shield (cell64 (probPtr + 16#64) ps.nGroups ⋆
    array64 (probPtr + 40#64) [ps.pLamPos, ps.pLamNeg, ps.pRho, ps.pLo, ps.pHi])

public abbrev stepProbCells (probPtr : BitVec 64) (ps : BwenL0C1ProbStruct) : Mem 64 → Prop :=
  cell64 probPtr ps.n ⋆ cell64 (probPtr + 8#64) ps.p ⋆
  cell64 (probPtr + 24#64) ps.pX ⋆ cell64 (probPtr + 32#64) ps.pY ⋆
  stepProbShield probPtr ps

fc_unfold stepProbCells

public theorem probMem_split_step (probPtr : BitVec 64) (ps : BwenL0C1ProbStruct) :
    BwenL0C1ProbMem probPtr ps = stepProbCells probPtr ps := by
  unfold BwenL0C1ProbMem BwenL0C1ProbStruct.toWords stepProbCells stepProbShield Shield
  let a5 := [ps.pLamPos, ps.pLamNeg, ps.pRho, ps.pLo, ps.pHi]
  change array64 probPtr (ps.n :: ps.p :: ps.nGroups :: ps.pX :: ps.pY :: a5) = _
  rw [array64_cons, show probPtr + 8 = probPtr + 8#64 from rfl,
    array64_cons_off probPtr 8#64 16#64 _ _ rfl,
    array64_cons_off probPtr 16#64 24#64 _ _ rfl,
    array64_cons_off probPtr 24#64 32#64 _ _ rfl,
    array64_cons_off probPtr 32#64 40#64 _ _ rfl]
  sep_perm!

@[expose] public def stepStShield (stPtr : BitVec 64) (st : BwenL0C1StateStruct) : Mem 64 → Prop :=
  Shield (array64 stPtr [st.cert.certified, st.cert.D_lo, st.cert.P_hi, st.cert.gap_hi] ⋆
    array64 (stPtr + 56#64) [st.pPoolPHi, st.pPoolBeta, st.pWork2n] ⋆
    array64 (stPtr + 104#64) [st.pStackMm, st.pTileAssign, st.pTileTheta, st.pTileF64,
      st.pTileU64, st.pTileClG, st.pTileMpMax, st.pTileMpCnt, st.pCjBuf, st.pTmpBeta] ⋆
    array64 (stPtr + 192#64) [st.cardK, st.poolM, st.maxDepth, st.nComps, st.nEvents] ⋆
    cell64 (stPtr + 240#64) st.poolLen ⋆
    array64 (stPtr + 272#64) [st.leavesChecked, st.deltaMin, st.nCoeffHi, st.etaN, st.minDLo])

public abbrev stepStCells (stPtr : BitVec 64) (st : BwenL0C1StateStruct)
    (errC tlo thi curP : BitVec 64) : Mem 64 → Prop :=
  cell64 (stPtr + 32#64) errC ⋆ cell64 (stPtr + 40#64) tlo ⋆ cell64 (stPtr + 48#64) thi ⋆
  cell64 (stPtr + 80#64) st.pColNormHi ⋆ cell64 (stPtr + 88#64) st.pColNormOk ⋆
  cell64 (stPtr + 96#64) st.pStackAssign ⋆ cell64 (stPtr + 184#64) st.flags ⋆
  cell64 (stPtr + 232#64) st.stride ⋆ cell64 (stPtr + 248#64) st.sp ⋆
  cell64 (stPtr + 256#64) st.tileCnt ⋆ cell64 (stPtr + 264#64) curP ⋆
  stepStShield stPtr st

@[expose] public def stepStNoTmp (stPtr : BitVec 64) (st : BwenL0C1StateStruct)
    (errC curP : BitVec 64) : Mem 64 → Prop :=
  cell64 (stPtr + 32#64) errC ⋆
  cell64 (stPtr + 80#64) st.pColNormHi ⋆ cell64 (stPtr + 88#64) st.pColNormOk ⋆
  cell64 (stPtr + 96#64) st.pStackAssign ⋆ cell64 (stPtr + 184#64) st.flags ⋆
  cell64 (stPtr + 232#64) st.stride ⋆ cell64 (stPtr + 248#64) st.sp ⋆
  cell64 (stPtr + 256#64) st.tileCnt ⋆ cell64 (stPtr + 264#64) curP ⋆
  stepStShield stPtr st

fc_unfold stepStCells

public theorem stepStCells_split_tmp (stPtr : BitVec 64) (st : BwenL0C1StateStruct)
    (errC tlo thi curP : BitVec 64) :
    stepStCells stPtr st errC tlo thi curP =
      (cell64 (stPtr + 40#64) tlo ⋆ cell64 (stPtr + 48#64) thi ⋆
        stepStNoTmp stPtr st errC curP) := by
  unfold stepStCells stepStNoTmp; sep_perm!

public theorem stMem_split_step (stPtr : BitVec 64) (st : BwenL0C1StateStruct) :
    BwenL0C1StateMem stPtr st =
      stepStCells stPtr st st.cert.err_code st.cert.tmp_lo st.cert.tmp_hi st.curPos := by
  unfold BwenL0C1StateMem stepStCells stepStShield Shield
  rw [l0c1StList_eq]; unfold l0c1StList
  let a0 := [st.cert.certified, st.cert.D_lo, st.cert.P_hi, st.cert.gap_hi]
  let a1 := [st.pPoolPHi, st.pPoolBeta, st.pWork2n]
  let a2 := [st.pStackMm, st.pTileAssign, st.pTileTheta, st.pTileF64,
      st.pTileU64, st.pTileClG, st.pTileMpMax, st.pTileMpCnt, st.pCjBuf, st.pTmpBeta]
  let a3 := [st.cardK, st.poolM, st.maxDepth, st.nComps, st.nEvents]
  let a4 := [st.leavesChecked, st.deltaMin, st.nCoeffHi, st.etaN, st.minDLo]
  change array64 stPtr (a0 ++ st.cert.err_code :: st.cert.tmp_lo :: st.cert.tmp_hi ::
    (a1 ++ st.pColNormHi :: st.pColNormOk :: st.pStackAssign ::
      (a2 ++ st.flags :: (a3 ++ st.stride :: st.poolLen :: st.sp :: st.tileCnt ::
        st.curPos :: a4)))) = _
  rw [array64_append, show BitVec.ofNat 64 (8 * a0.length) = 32#64 from rfl,
    array64_cons_off stPtr 32#64 40#64 _ _ rfl, array64_cons_off stPtr 40#64 48#64 _ _ rfl,
    array64_cons_off stPtr 48#64 56#64 _ _ rfl, array64_chunk_off stPtr 56#64 80#64 a1 _ rfl,
    array64_cons_off stPtr 80#64 88#64 _ _ rfl, array64_cons_off stPtr 88#64 96#64 _ _ rfl,
    array64_cons_off stPtr 96#64 104#64 _ _ rfl, array64_chunk_off stPtr 104#64 184#64 a2 _ rfl,
    array64_cons_off stPtr 184#64 192#64 _ _ rfl, array64_chunk_off stPtr 192#64 232#64 a3 _ rfl,
    array64_cons_off stPtr 232#64 240#64 _ _ rfl, array64_cons_off stPtr 240#64 248#64 _ _ rfl,
    array64_cons_off stPtr 248#64 256#64 _ _ rfl, array64_cons_off stPtr 256#64 264#64 _ _ rfl,
    array64_cons_off stPtr 264#64 272#64 _ _ rfl]
  sep_perm!

public theorem stMem_join_step (stPtr : BitVec 64) (st : BwenL0C1StateStruct)
    (errC tlo thi curP : BitVec 64) :
    stepStCells stPtr st errC tlo thi curP =
      BwenL0C1StateMem stPtr
        { st with
          cert := { st.cert with err_code := errC, tmp_lo := tlo, tmp_hi := thi },
          curPos := curP } :=
  (stMem_split_step stPtr
    { st with
      cert := { st.cert with err_code := errC, tmp_lo := tlo, tmp_hi := thi },
      curPos := curP }).symm

@[expose] public def stepPsdShield (psdPtr : BitVec 64)
    (psd : BwenL0C1PsdStateStruct) : Mem 64 → Prop :=
  Shield (cell64 (psdPtr + 56#64) psd.pEtaBuf ⋆
    array64 (psdPtr + 112#64) [psd.fixOff, psd.nFix, psd.nextPos, psd.pad0])

public abbrev stepPsdCells (psdPtr : BitVec 64) (psd : BwenL0C1PsdStateStruct)
    (act ownerS mF y2OkF y2LoF : BitVec 64) : Mem 64 → Prop :=
  cell64 psdPtr psd.pCols ⋆ cell64 (psdPtr + 8#64) psd.pL ⋆
  cell64 (psdPtr + 16#64) psd.pLNormHi ⋆ cell64 (psdPtr + 24#64) psd.pRhoEff ⋆
  cell64 (psdPtr + 32#64) psd.pRowErr ⋆ cell64 (psdPtr + 40#64) psd.pXtyLo ⋆
  cell64 (psdPtr + 48#64) psd.pXtyHi ⋆ cell64 (psdPtr + 64#64) psd.mCap ⋆
  cell64 (psdPtr + 72#64) act ⋆ cell64 (psdPtr + 80#64) ownerS ⋆
  cell64 (psdPtr + 88#64) mF ⋆ cell64 (psdPtr + 96#64) y2OkF ⋆
  cell64 (psdPtr + 104#64) y2LoF ⋆ stepPsdShield psdPtr psd

fc_unfold stepPsdCells

public theorem psdMem_split_step (psdPtr : BitVec 64) (psd : BwenL0C1PsdStateStruct) :
    BwenL0C1PsdStateMem psdPtr psd =
      stepPsdCells psdPtr psd psd.active psd.ownerSp psd.m psd.y2Ok psd.y2Lo := by
  unfold BwenL0C1PsdStateMem BwenL0C1PsdStateStruct.toWords stepPsdCells stepPsdShield Shield
  let a4 := [psd.fixOff, psd.nFix, psd.nextPos, psd.pad0]
  change array64 psdPtr (psd.pCols :: psd.pL :: psd.pLNormHi :: psd.pRhoEff :: psd.pRowErr ::
    psd.pXtyLo :: psd.pXtyHi :: psd.pEtaBuf :: psd.mCap :: psd.active :: psd.ownerSp ::
    psd.m :: psd.y2Ok :: psd.y2Lo :: a4) = _
  rw [array64_cons, show psdPtr + 8 = psdPtr + 8#64 from rfl,
    array64_cons_off psdPtr 8#64 16#64 _ _ rfl, array64_cons_off psdPtr 16#64 24#64 _ _ rfl,
    array64_cons_off psdPtr 24#64 32#64 _ _ rfl, array64_cons_off psdPtr 32#64 40#64 _ _ rfl,
    array64_cons_off psdPtr 40#64 48#64 _ _ rfl, array64_cons_off psdPtr 48#64 56#64 _ _ rfl,
    array64_cons_off psdPtr 56#64 64#64 _ _ rfl, array64_cons_off psdPtr 64#64 72#64 _ _ rfl,
    array64_cons_off psdPtr 72#64 80#64 _ _ rfl, array64_cons_off psdPtr 80#64 88#64 _ _ rfl,
    array64_cons_off psdPtr 88#64 96#64 _ _ rfl, array64_cons_off psdPtr 96#64 104#64 _ _ rfl,
    array64_cons_off psdPtr 104#64 112#64 _ _ rfl]
  sep_perm!

public theorem psdMem_join_step (psdPtr : BitVec 64) (psd : BwenL0C1PsdStateStruct)
    (act ownerS mF y2OkF y2LoF : BitVec 64) :
    stepPsdCells psdPtr psd act ownerS mF y2OkF y2LoF =
      BwenL0C1PsdStateMem psdPtr
        { psd with active := act, ownerSp := ownerS, m := mF, y2Ok := y2OkF, y2Lo := y2LoF } :=
  (psdMem_split_step psdPtr
    { psd with active := act, ownerSp := ownerS, m := mF, y2Ok := y2OkF, y2Lo := y2LoF }).symm

/-! ### 5 `c0_subexpr!` Slices for `l0c1_step_node_psd` -/

c0_subexpr! stepPsdScanSub from l0c1_step_node_psd_body at [to_loop 1]
c0_subexpr! stepPsdY2Sub from stepPsdScanSub at
  [body 0, to_jnz 1, jnzF, to_group 1, entry, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF,
   to_jnz 1, jnzF]
c0_subexpr! stepPsdCacheLoopSub from stepPsdY2Sub at [body 0]
c0_subexpr! stepPsdParseLSub from stepPsdCacheLoopSub at [body 0, to_jnz 1, jnzF]
private c0_subexpr! stepPsdParseLRowSub from stepPsdParseLSub at
  [to_loop 1, body 0, to_jnz 1, jnzT, to_loop 1]
private c0_subexpr! stepPsdFinishSub from stepPsdParseLSub at [to_loop 1, body 0, to_jnz 1, jnzF]

/-! ### Phase 5: Compute `(m_coeff, m_eta)`, call `l0c1_psd_check_sdd`, activate `PsdActiveInv` -/

private theorem step_psd_finish_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hDivHi : Γ.Has "f64_div_hi" f64DivHiSpec)
    (hCheckSdd : Γ.Has "l0c1_psd_check_sdd" l0c1PsdCheckSddSpec)
    {probPtr clenW stPtr psdPtr mBV posEnd tlo0 thi0 y2Ok1 y2Lo1 : BitVec 64}
    {ps : BwenL0C1ProbStruct} {pb : L0C1ProbBufs} {P : UnifiedProb}
    {st0 : BwenL0C1StateStruct} {sb0 : L0C1Bufs}
    {psd0 : BwenL0C1PsdStateStruct} {psdb0 : L0C1PsdBufs}
    {cnHiWs lWs lNormHiWs rhoEffWs rowErrWs xtyLoWs xtyHiWs : List (BitVec 64)}
    {cnOkBs : List (BitVec 8)} {colsUs : List (BitVec 32)}
    {R : Mem 64 → Prop} {m0 : Mem 64}
    (hVal : ValidatedL0C1Prob ps pb P)
    (hsbWf : L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb0)
    (hFlag : l0c1HasNodePsd st0.flags = true) (hPsdNe : psdPtr ≠ 0#64)
    (hSpPos : 0 < st0.sp.toNat) (hTc0 : st0.tileCnt = 0#64)
    (hCsN : CsConstsOk P.n st0.nCoeffHi st0.etaN)
    (hmCapLe : psd0.mCap.toNat ≤ l0c1PsdMc P.n P.p)
    (hm2 : 2 ≤ mBV.toNat) (hmLeCap : mBV.toNat ≤ psd0.mCap.toNat)
    (hmLeN : mBV.toNat ≤ P.n) (hmLeP : mBV.toNat ≤ P.p) (hm512 : mBV.toNat ≤ l0c1MaxPsdM)
    (hPosLe : st0.curPos.toNat ≤ posEnd.toNat) (hPosClen : posEnd.toNat ≤ clenW.toNat)
    (hPosEq : posEnd.toNat = st0.curPos.toNat + mBV.toNat + mBV.toNat * (mBV.toNat + 1) / 2)
    (hCnHiL : cnHiWs.length = P.p) (hCnOkL : cnOkBs.length = bwenAlign8 P.p)
    (hCn : ColNormCacheOk P pb cnHiWs cnOkBs)
    (hColsL : colsUs.length = psd0.mCap.toNat)
    (hPadL : psdb0.colsPadBs.length = bwenAlign8 (4 * psd0.mCap.toNat) - 4 * psd0.mCap.toNat)
    (hLL : lWs.length = psd0.mCap.toNat * psd0.mCap.toNat)
    (hLNL : lNormHiWs.length = psd0.mCap.toNat)
    (hRhoL : rhoEffWs.length = psd0.mCap.toNat)
    (hRowL : rowErrWs.length = psd0.mCap.toNat)
    (hXLoL : xtyLoWs.length = psd0.mCap.toNat)
    (hXHiL : xtyHiWs.length = psd0.mCap.toNat)
    (hEtaL : psdb0.etaBufWs.length = psd0.mCap.toNat)
    (hy2OkNe : y2Ok1 ≠ 0#64)
    (hy2Bd : f64IsFinite y2Lo1 = true ∧ f64ValRat y2Lo1 ≤ dot P.y P.y)
    (hColsLt : ∀ a : Fin mBV.toNat, (colsUs.getD a.val 0#32).toNat < P.p)
    (hSorted : SortedCols (fun a : Fin mBV.toNat => ⟨(colsUs.getD a.val 0#32).toNat, hColsLt a⟩))
    (hCnOk : ∀ a : Fin mBV.toNat, cnOkBs.getD (colsUs.getD a.val 0#32).toNat 0#8 ≠ 0#8)
    (hXty : ∀ a : Fin mBV.toNat,
      f64IsFinite (xtyLoWs.getD a.val 0#64) = true ∧
      f64IsFinite (xtyHiWs.getD a.val 0#64) = true ∧
      f64ValRat (xtyLoWs.getD a.val 0#64) ≤
        dot (P.col ⟨(colsUs.getD a.val 0#32).toNat, hColsLt a⟩) P.y ∧
      dot (P.col ⟨(colsUs.getD a.val 0#32).toNat, hColsLt a⟩) P.y ≤
        f64ValRat (xtyHiWs.getD a.val 0#64))
    (hInitArr : ∀ a : Fin mBV.toNat,
      f64IsFinite (rhoEffWs.getD a.val 0#64) = true ∧
      f64IsFinite (rowErrWs.getD a.val 0#64) = true ∧
      f64ValRat (rowErrWs.getD a.val 0#64) = 0)
    (hLTri : ∀ a b : Fin mBV.toNat,
      f64IsFinite (lWs.getD (a.val * mBV.toNat + b.val) 0#64) = true ∧
      (a.val < b.val → f64ValRat (lWs.getD (a.val * mBV.toNat + b.val) 0#64) = 0))
    (hLNorm : ∀ a : Fin mBV.toNat,
      f64IsFinite (lNormHiWs.getD a.val 0#64) = true ∧
      0 ≤ f64ValRat (lNormHiWs.getD a.val 0#64) ∧
      normSq (fun k : Fin (a.val + 1) => f64ValRat (lWs.getD (a.val * mBV.toNat + k.val) 0#64)) ≤
        ratSq (f64ValRat (lNormHiWs.getD a.val 0#64)))
    (hm0 :
      (L0C1ProbMem probPtr ps pb ⋆
        L0C1StateMem stPtr { st0 with cert := { st0.cert with tmp_lo := tlo0, tmp_hi := thi0 } }
          { sb0 with colNormHiWs := cnHiWs, colNormOkBs := cnOkBs } ⋆
        L0C1PsdMem psdPtr { psd0 with y2Ok := y2Ok1, y2Lo := y2Lo1 }
          ⟨colsUs, psdb0.colsPadBs, lWs, lNormHiWs, rhoEffWs, rowErrWs, xtyLoWs, xtyHiWs,
            psdb0.etaBufWs⟩ ⋆
        R) m0)
    (hQ : ∀ (ok : Bool) (st' : BwenL0C1StateStruct) (sb' : L0C1Bufs)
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
      Q (ok, ()) m') :
    wp Γ Q X (stepPsdFinishSub probPtr stPtr psdPtr mBV posEnd) m0 := by
  unfold stepPsdFinishSub
  have hge2Cap : 2 ≤ psd0.mCap.toNat := Nat.le_trans hm2 hmLeCap
  have hnotLtCap : ¬(psd0.mCap.toNat < 2) := by omega
  let st1 := { st0 with cert := { st0.cert with tmp_lo := tlo0, tmp_hi := thi0 } }
  let sb1 := { sb0 with colNormHiWs := cnHiWs, colNormOkBs := cnOkBs }
  let psd1 := { psd0 with y2Ok := y2Ok1, y2Lo := y2Lo1 }
  let psdb1 : L0C1PsdBufs :=
    ⟨colsUs, psdb0.colsPadBs, lWs, lNormHiWs, rhoEffWs, rowErrWs, xtyLoWs, xtyHiWs, psdb0.etaBufWs⟩
  have hsb1Wf : L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb1 :=
    step_psd_mk_sb_wf hsbWf hCnHiL hCnOkL
  have hpsdb1Wf : L0C1PsdBufsWf psd0.mCap.toNat psdb1 := by
    unfold L0C1PsdBufsWf; simp only [hnotLtCap, ↓reduceIte]
    exact ⟨hColsL, hPadL, hLL, hLNL, hRhoL, hRowL, hXLoL, hXHiL, hEtaL⟩
  have hFail5 : ∀ mF,
      (L0C1ProbMem probPtr ps pb ⋆
        L0C1StateMem stPtr { st1 with cert := { st1.cert with err_code := 5#64 } } sb1 ⋆
        L0C1PsdMem psdPtr psd1 psdb1 ⋆ R) mF →
      Q (false, ()) mF := fun mF hmF =>
    hQ false { st1 with cert := { st1.cert with err_code := 5#64 } } sb1 psd1 psdb1 mF
      (l0c1PtEq_refl st0) rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hsb1Wf
      (l0c1PsdPtEq_refl psd0) (fun _ => hpsdb1Wf)
      (by unfold L0C1PsdOptMem; rw [ite_eq_left hPsdNe]; exact hmF) (fun h => nomatch h)
  let RallSh : Mem 64 → Prop :=
    Shield (L0C1ProbMem probPtr ps pb ⋆
      array64 st0.pPoolPHi sb0.poolPHiWs ⋆ array64 st0.pPoolBeta sb0.poolBetaWs ⋆
      array64 st0.pWork2n sb0.w2nWs ⋆ array64 st0.pColNormHi cnHiWs ⋆
      array (t := i8) st0.pColNormOk cnOkBs ⋆
      array (t := i8) st0.pStackAssign sb0.stackAssignBs ⋆ array64 st0.pStackMm sb0.stackMmWs ⋆
      array (t := i8) st0.pTileAssign sb0.tileAssignBs ⋆ array64 st0.pTileTheta sb0.tileThetaWs ⋆
      array64 st0.pTileF64 sb0.tileF64Ws ⋆ array64 st0.pTileU64 sb0.tileU64Ws ⋆
      array64 st0.pTileClG sb0.tileClGWs ⋆ array64 st0.pTileMpMax sb0.tileMpMaxWs ⋆
      array64 st0.pTileMpCnt sb0.tileMpCntWs ⋆ array64 st0.pCjBuf sb0.cjWs ⋆
      array64 st0.pTmpBeta sb0.tmpBetaWs ⋆
      (if 2 ≤ psd0.mCap.toNat then
        array (t := i32) psd0.pCols psdb1.colsUs ⋆
        array (t := i8) (psd0.pCols + BitVec.ofNat 64 (4 * psd0.mCap.toNat)) psdb1.colsPadBs ⋆
        array64 psd0.pL psdb1.lWs ⋆ array64 psd0.pLNormHi psdb1.lNormHiWs ⋆
        array64 psd0.pRhoEff psdb1.rhoEffWs ⋆ array64 psd0.pRowErr psdb1.rowErrWs ⋆
        array64 psd0.pXtyLo psdb1.xtyLoWs ⋆ array64 psd0.pXtyHi psdb1.xtyHiWs ⋆
        array64 psd0.pEtaBuf psdb1.etaBufWs
       else emp) ⋆ R)
  have hmU : (stepStCells stPtr st0 st0.cert.err_code tlo0 thi0 st0.curPos ⋆
      stepPsdCells psdPtr psd0 psd0.active psd0.ownerSp psd0.m y2Ok1 y2Lo1 ⋆ RallSh) m0 := by
    unfold L0C1StateMem L0C1PsdMem at hm0
    rw [← stMem_join_step stPtr st0 st0.cert.err_code tlo0 thi0 st0.curPos,
      ← psdMem_join_step psdPtr psd0 psd0.active psd0.ownerSp psd0.m y2Ok1 y2Lo1] at hm0
    dsimp only [st1, sb1, psd1, psdb1] at hm0
    dsimp only [RallSh]; unfold Shield; fperm hm0
  have hPackFail : ∀ mF,
      (stepStCells stPtr st0 5#64 tlo0 thi0 st0.curPos ⋆
        stepPsdCells psdPtr psd0 psd0.active psd0.ownerSp psd0.m y2Ok1 y2Lo1 ⋆ RallSh) mF →
      Q (false, ()) mF := by
    intro mF hmF
    refine hFail5 mF ?_
    unfold L0C1StateMem L0C1PsdMem
    dsimp only [st1, sb1, psd1, psdb1]
    rw [← stMem_join_step stPtr st0 5#64 tlo0 thi0 st0.curPos,
      ← psdMem_join_step psdPtr psd0 psd0.active psd0.ownerSp psd0.m y2Ok1 y2Lo1]
    dsimp only [RallSh] at hmF; unfold Shield at hmF; fperm hmF
  clear hm0
  sym =>
    fsteps_nogrp
    fcall hMulHi; rename_i mNu hMNu
    fcall hSubLo; rename_i mDen hMDen
    fsteps_nogrp
    ftactic =>
      refine wp_join_group (ts := [])
        (fun () mF =>
          (stepStCells stPtr st0 st0.cert.err_code tlo0 thi0 st0.curPos ⋆
            stepPsdCells psdPtr psd0 psd0.active psd0.ownerSp psd0.m y2Ok1 y2Lo1 ⋆ RallSh) mF)
        (fun _ () mF hmF => by
          sym => fsteps; tactic => exact hPackFail _ (by fperm))
        (fun Jf1 hJf1 => by
          sym =>
            fsteps_nogrp
            · fcall hDivHi; rename_i mCoeff hMCoeff
              fsteps_nogrp
              fcall hMulHi; rename_i mEtaNum hMEtaNum
              fcall hDivHi; rename_i mEta hMEta
              fsteps_nogrp
              tactic =>
                have hDenF : f64IsFinite mDen = true :=
                  (f64IsFinite_iff_expMask mDen).mpr (by assumption)
                have hDenPos : 0 < f64ValRat mDen :=
                  (fcmpLeaf_gt_zero_iff hDenF).mp (by assumption)
                refine wp_join_group (ts := [])
                  (fun () mF =>
                    (stepStCells stPtr st0 st0.cert.err_code tlo0 thi0 st0.curPos ⋆
                      stepPsdCells psdPtr psd0 psd0.active psd0.ownerSp psd0.m y2Ok1 y2Lo1 ⋆
                      RallSh) mF)
                  (fun _ () mF hmF => by
                    sym => fsteps; tactic => exact hPackFail _ (by fperm))
                  (fun Jf2 hJf2 => by
                    sym =>
                      fsteps_nogrp
                      · tactic =>
                          have hCoeffF : f64IsFinite mCoeff = true :=
                            (f64IsFinite_iff_expMask mCoeff).mpr (by assumption)
                          have hEtaF : f64IsFinite mEta = true :=
                            (f64IsFinite_iff_expMask mEta).mpr (by assumption)
                          have hCsM : CsConstsOk mBV.toNat mCoeff mEta :=
                            mk_psd_csConstsOk hm512 hMNu hMDen hDenF hDenPos hMCoeff
                              hMEtaNum hMEta hCoeffF hEtaF
                          let psd2 := { psd1 with m := mBV }
                          have hPackCall : ∀ mC,
                              (stepStCells stPtr st0 st0.cert.err_code tlo0 thi0 st0.curPos ⋆
                                stepPsdCells psdPtr psd0 psd0.active psd0.ownerSp mBV y2Ok1 y2Lo1 ⋆
                                RallSh) mC →
                              (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr st1 sb1 ⋆
                                L0C1PsdMem psdPtr psd2 psdb1 ⋆ R) mC := by
                            intro mC hmC
                            unfold L0C1StateMem L0C1PsdMem
                            dsimp only [st1, sb1, psd2, psd1, psdb1]
                            rw [← stMem_join_step stPtr st0 st0.cert.err_code tlo0 thi0 st0.curPos,
                              ← psdMem_join_step psdPtr psd0
                                psd0.active psd0.ownerSp mBV y2Ok1 y2Lo1]
                            dsimp only [RallSh] at hmC; unfold Shield at hmC; fperm hmC
                          refine head_wp_call
                            (vs := (probPtr, stPtr, psdPtr, mCoeff, mEta, ())) rfl
                            (hCheckSdd (probPtr, stPtr, psdPtr, mCoeff, mEta, ()) _ _ X
                              ⟨ps, pb, P, st1, sb1, psd2, psdb1, R, hColsLt,
                                hPackCall _ (by fperm),
                                hVal, hsb1Wf, hpsdb1Wf, hm2, hmLeCap, hmCapLe, hCsN, hCsM, hCn,
                                ⟨hCnOk, hLTri, hLNorm, hInitArr⟩,
                                fun okS stS psdbS mS hPtS hplS hspS htcS hcpS hlcS hmdS
                                  _ _ _ _ hColsS hPadS hLS hLNS hXLoS hXHiS hEtaS hpsdbSWf
                                  hmS hokS => ?_⟩)
                          cases okS
                          · sym => fsteps; tactic =>
                              exact hQ false stS sb1 psd2 psdbS mS hPtS hplS hspS htcS hlcS hmdS
                                rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hsb1Wf
                                (l0c1PsdPtEq_refl psd0) (fun _ => hpsdbSWf)
                                (by unfold L0C1PsdOptMem; rw [ite_eq_left hPsdNe]; exact hmS)
                                (fun h => nomatch h)
                          · obtain ⟨hRhoFinNN, hSplitIneq⟩ := hokS rfl
                            dsimp only
                            rw [wp_jnz]
                            refine ⟨fun _ => ?_, fun h => nomatch h⟩
                            let RfinSh : Mem 64 → Prop :=
                              Shield (L0C1ProbMem probPtr ps pb ⋆
                                array64 stS.pPoolPHi sb1.poolPHiWs ⋆
                                array64 stS.pPoolBeta sb1.poolBetaWs ⋆
                                array64 stS.pWork2n sb1.w2nWs ⋆
                                array64 stS.pColNormHi sb1.colNormHiWs ⋆
                                array (t := i8) stS.pColNormOk sb1.colNormOkBs ⋆
                                array (t := i8) stS.pStackAssign sb1.stackAssignBs ⋆
                                array64 stS.pStackMm sb1.stackMmWs ⋆
                                array (t := i8) stS.pTileAssign sb1.tileAssignBs ⋆
                                array64 stS.pTileTheta sb1.tileThetaWs ⋆
                                array64 stS.pTileF64 sb1.tileF64Ws ⋆
                                array64 stS.pTileU64 sb1.tileU64Ws ⋆
                                array64 stS.pTileClG sb1.tileClGWs ⋆
                                array64 stS.pTileMpMax sb1.tileMpMaxWs ⋆
                                array64 stS.pTileMpCnt sb1.tileMpCntWs ⋆
                                array64 stS.pCjBuf sb1.cjWs ⋆
                                array64 stS.pTmpBeta sb1.tmpBetaWs ⋆
                                (if 2 ≤ psd2.mCap.toNat then
                                  array (t := i32) psd2.pCols psdbS.colsUs ⋆
                                  array (t := i8)
                                    (psd2.pCols + BitVec.ofNat 64 (4 * psd2.mCap.toNat))
                                    psdbS.colsPadBs ⋆
                                  array64 psd2.pL psdbS.lWs ⋆
                                  array64 psd2.pLNormHi psdbS.lNormHiWs ⋆
                                  array64 psd2.pRhoEff psdbS.rhoEffWs ⋆
                                  array64 psd2.pRowErr psdbS.rowErrWs ⋆
                                  array64 psd2.pXtyLo psdbS.xtyLoWs ⋆
                                  array64 psd2.pXtyHi psdbS.xtyHiWs ⋆
                                  array64 psd2.pEtaBuf psdbS.etaBufWs
                                 else emp) ⋆ R)
                            have hmSU : (stepStCells stPtr stS stS.cert.err_code stS.cert.tmp_lo
                                stS.cert.tmp_hi stS.curPos ⋆
                                stepPsdCells psdPtr psd2 psd2.active psd2.ownerSp psd2.m
                                  psd2.y2Ok psd2.y2Lo ⋆ RfinSh) mS := by
                              unfold L0C1StateMem L0C1PsdMem at hmS
                              rw [stMem_split_step, psdMem_split_step] at hmS
                              dsimp only [RfinSh]; unfold Shield; fperm hmS
                            have hPackFin : ∀ mF,
                                (stepStCells stPtr stS stS.cert.err_code stS.cert.tmp_lo
                                  stS.cert.tmp_hi posEnd ⋆
                                  stepPsdCells psdPtr psd2 1#64 stS.sp psd2.m
                                    psd2.y2Ok psd2.y2Lo ⋆ RfinSh) mF →
                                (L0C1ProbMem probPtr ps pb ⋆
                                  L0C1StateMem stPtr { stS with curPos := posEnd } sb1 ⋆
                                  L0C1PsdOptMem psdPtr
                                    { psd2 with active := 1#64, ownerSp := stS.sp } psdbS ⋆ R)
                                    mF := by
                              intro mF hmF
                              unfold L0C1PsdOptMem; rw [ite_eq_left hPsdNe]
                              unfold L0C1StateMem L0C1PsdMem
                              rw [← stMem_join_step stPtr stS stS.cert.err_code
                                  stS.cert.tmp_lo stS.cert.tmp_hi posEnd,
                                ← psdMem_join_step psdPtr psd2 1#64 stS.sp psd2.m
                                  psd2.y2Ok psd2.y2Lo]
                              dsimp only [RfinSh] at hmF; unfold Shield at hmF; fperm hmF
                            clear hmS
                            sym =>
                              fsteps
                              tactic =>
                                let stFin := { stS with curPos := posEnd }
                                let psdFin := { psd2 with active := 1#64, ownerSp := stS.sp }
                                refine hQ true stFin sb1 psdFin psdbS _
                                  (l0c1PtEq_trans (l0c1PtEq_refl stS) hPtS)
                                  hplS hspS htcS hlcS hmdS
                                  rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
                                  hsb1Wf (l0c1PsdPtEq_refl psd0) (fun _ => hpsdbSWf)
                                  (hPackFin _ (by fperm)) ?_
                                intro _
                                have hMinLe : mBV.toNat ≤ min P.n (min P.p l0c1MaxPsdM) := by omega
                                have hSpEq : stS.sp = st0.sp := hspS
                                refine ⟨hFlag, hPsdNe, hSpPos, hTc0, hPosLe, hPosClen, hPosEq,
                                  hCn, rfl, hSpEq, ?_⟩
                                refine ⟨fun _ => hy2Bd, fun _ => ?_⟩
                                refine ⟨hm2, hMinLe, hmLeCap,
                                  by change 1 ≤ stS.sp.toNat; rw [hSpEq]; exact hSpPos,
                                  by
                                    change stS.sp.toNat ≤ st0.sp.toNat
                                    rw [hSpEq]; exact Nat.le_refl _,
                                  hy2OkNe, ?_⟩
                                have hColsLt' : ∀ a : Fin mBV.toNat,
                                    (psdbS.colsUs.getD a.val 0#32).toNat < P.p := by
                                  rw [hColsS]; exact hColsLt
                                refine ⟨hColsLt', ?_, ?_, ?_, ?_, hRhoFinNN, ?_⟩
                                · intro a b hab; simp only [hColsS]; exact hSorted a b hab
                                · intro a b; simp only [hLS]; exact hLTri a b
                                · intro a; simp only [hLNS, hLS]; exact hLNorm a
                                · intro a; simp only [hXLoS, hXHiS, hColsS]; exact hXty a
                                · simp only [hLS, hColsS]; exact hSplitIneq
                      · tactic => exact hmU
                      · tactic => exact hmU)
            · tactic => exact hmU
            · tactic => exact hmU)

/-! ### Phase 4a: Parse Single Row `a` of Lower-Triangular `L` & Compute `L_norm_hi[a]` -/

private theorem step_psd_parse_L_row_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec)
    (hNorm : Γ.Has "iv_norm2_sq_f64" ivNorm2SqF64Spec)
    {certWPtr stPtr psdPtr mBV posBV aBV tloA thiA y2Ok1 y2Lo1 : BitVec 64}
    {certWs rowA0 lNormWs : List (BitVec 64)}
    {st0 : BwenL0C1StateStruct} {psd0 : BwenL0C1PsdStateStruct}
    {Rrest Pcert : Mem 64 → Prop} {mA : Mem 64} {Ja : Cont [i64, i64]}
    (hclen58 : certWs.length < 2 ^ 58)
    (hmLeCap : mBV.toNat ≤ psd0.mCap.toNat) (hm512 : mBV.toNat ≤ l0c1MaxPsdM)
    (hLNL : lNormWs.length = psd0.mCap.toNat)
    (haLt : aBV.toNat < mBV.toNat)
    (hPosFitRow : posBV.toNat + (aBV.toNat + 1) ≤ certWs.length)
    (hRowA0L : rowA0.length = mBV.toNat)
    (hmRow : (stepStCells stPtr st0 st0.cert.err_code tloA thiA st0.curPos ⋆
      stepPsdCells psdPtr psd0 psd0.active psd0.ownerSp psd0.m y2Ok1 y2Lo1 ⋆
      array64 (psd0.pL + aBV * mBV * 8#64) rowA0 ⋆ array64 psd0.pLNormHi lNormWs ⋆
      Rrest ⋆ array64 certWPtr certWs ⋆ Pcert) mA)
    (hFailRow : ∀ (errC tlo thi : BitVec 64) (rowCur lNormCur : List (BitVec 64)) (m' : Mem 64),
      rowCur.length = mBV.toNat → lNormCur.length = psd0.mCap.toNat →
      (stepStCells stPtr st0 errC tlo thi st0.curPos ⋆
        stepPsdCells psdPtr psd0 psd0.active psd0.ownerSp psd0.m y2Ok1 y2Lo1 ⋆
        array64 (psd0.pL + aBV * mBV * 8#64) rowCur ⋆ array64 psd0.pLNormHi lNormCur ⋆
        Rrest ⋆ array64 certWPtr certWs ⋆ Pcert) m' →
      Q (false, ()) m')
    (hNextRow : ∀ (pEnd ln2Lo ln2Hi lnHi : BitVec 64) (rowCur2 : List (BitVec 64)) (m' : Mem 64),
      pEnd.toNat = posBV.toNat + (aBV.toNat + 1) →
      rowCur2.length = mBV.toNat →
      f64IsFinite lnHi = true → 0 ≤ f64ValRat lnHi →
      (∀ k : Nat, k < mBV.toNat →
        f64IsFinite (rowCur2.getD k 0#64) = true ∧
        (aBV.toNat < k → f64ValRat (rowCur2.getD k 0#64) = 0)) →
      normSq (fun k : Fin (aBV.toNat + 1) => f64ValRat (rowCur2.getD k.val 0#64)) ≤
        ratSq (f64ValRat lnHi) →
      (stepStCells stPtr st0 st0.cert.err_code ln2Lo ln2Hi st0.curPos ⋆
        stepPsdCells psdPtr psd0 psd0.active psd0.ownerSp psd0.m y2Ok1 y2Lo1 ⋆
        array64 (psd0.pL + aBV * mBV * 8#64) rowCur2 ⋆
        array64 psd0.pLNormHi (lNormWs.set aBV.toNat lnHi) ⋆
        Rrest ⋆ array64 certWPtr certWs ⋆ Pcert) m' →
      Ja (pEnd, aBV + 1, ()) m') :
    wp Γ Q X (stepPsdParseLRowSub certWPtr stPtr psdPtr mBV (Ja, ()) posBV aBV
      (psd0.pL + aBV * mBV * 8#64)) mA := by
  unfold stepPsdParseLRowSub
  let mN := mBV.toNat
  have haCap : aBV.toNat < psd0.mCap.toNat := Nat.lt_of_lt_of_le haLt hmLeCap
  have ha1 := bv64_add1_toNat aBV
    (Nat.lt_trans (Nat.succ_lt_succ (Nat.lt_of_lt_of_le haLt hm512)) (d_true rfl))
  refine wp_loop_inv (ts := [i64, i64])
    (fun (pBV, bBV, ()) mB =>
      ∃ rowCur : List (BitVec 64),
        (stepStCells stPtr st0 st0.cert.err_code tloA thiA st0.curPos ⋆
          stepPsdCells psdPtr psd0 psd0.active psd0.ownerSp psd0.m y2Ok1 y2Lo1 ⋆
          array64 (psd0.pL + aBV * mBV * 8#64) rowCur ⋆ array64 psd0.pLNormHi lNormWs ⋆
          Rrest ⋆ array64 certWPtr certWs ⋆ Pcert) mB ∧
        rowCur.length = mN ∧ bBV.toNat ≤ aBV.toNat + 1 ∧
        pBV.toNat = posBV.toNat + bBV.toNat ∧
        (∀ k : Nat, k < bBV.toNat → f64IsFinite (rowCur.getD k 0#64) = true))
    (fun (_, bBV, ()) _ => aBV.toNat + 1 - bBV.toNat)
    (fun Jb1 hJb1 => by
      sym => fsteps; tactic =>
        exact ⟨rowA0, hmRow, hRowA0L, Nat.zero_le _, by simp,
          fun _ h => absurd h (Nat.not_lt_zero _)⟩)
    (fun Jb1 (pBV, bBV, ()) mB ⟨rowCur, hmB, hrcL, hbLe, hpEq, hFinB⟩ ihB1 => ?_)
  by_cases hbDone : aBV.toNat < bBV.toNat
  · have hbEq : bBV.toNat = aBV.toNat + 1 := by omega
    sym =>
      fsteps_nogrp
      tactic =>
        refine wp_loop_inv (ts := [i64])
          (fun (b2BV, ()) mB2 =>
            ∃ rowCur2 : List (BitVec 64),
              (stepStCells stPtr st0 st0.cert.err_code tloA thiA st0.curPos ⋆
                stepPsdCells psdPtr psd0 psd0.active psd0.ownerSp psd0.m y2Ok1 y2Lo1 ⋆
                array64 (psd0.pL + aBV * mBV * 8#64) rowCur2 ⋆
                array64 psd0.pLNormHi lNormWs ⋆
                Rrest ⋆ array64 certWPtr certWs ⋆ Pcert) mB2 ∧
              rowCur2.length = mN ∧ aBV.toNat + 1 ≤ b2BV.toNat ∧ b2BV.toNat ≤ mN ∧
              (∀ k : Nat, k < b2BV.toNat →
                f64IsFinite (rowCur2.getD k 0#64) = true ∧
                (aBV.toNat < k → f64ValRat (rowCur2.getD k 0#64) = 0)))
          (fun (b2BV, ()) _ => mN - b2BV.toNat)
          (fun Jb2 hJb2 => by
            sym => fsteps; tactic =>
              exact ⟨rowCur, hmB, hrcL, by omega, by omega,
                fun k hk => ⟨hFinB k hk, fun hgt => by omega⟩⟩)
          (fun Jb2 (b2BV, ()) mB2 ⟨rowCur2, hmB2, hrc2L, hb2Ge, hb2Le, hFin2⟩ ihB2 => ?_)
        by_cases hb2Done : mN ≤ b2BV.toNat
        · have hb2Eq : b2BV.toNat = mN := Nat.le_antisymm hb2Le hb2Done
          let rowPre := rowCur2.take (aBV.toNat + 1)
          let rowPost := rowCur2.drop (aBV.toNat + 1)
          have hRow2Split : array64 (psd0.pL + aBV * mBV * 8#64) rowCur2 =
              (array64 (psd0.pL + aBV * mBV * 8#64) rowPre ⋆
                array64 (psd0.pL + aBV * mBV * 8#64 + BitVec.ofNat 64 (8 * (aBV.toNat + 1)))
                  rowPost) :=
            array64_split_at _ rowCur2 (aBV.toNat + 1) (by omega)
          let RnormL : Mem 64 → Prop :=
            stepStNoTmp stPtr st0 st0.cert.err_code st0.curPos ⋆
            stepPsdCells psdPtr psd0 psd0.active psd0.ownerSp psd0.m y2Ok1 y2Lo1 ⋆
            array64 (psd0.pL + aBV * mBV * 8#64 + BitVec.ofNat 64 (8 * (aBV.toNat + 1))) rowPost ⋆
            array64 psd0.pLNormHi lNormWs ⋆ Rrest ⋆ array64 certWPtr certWs ⋆ Pcert
          sym =>
            fsteps_nogrp
            tactic =>
              refine head_wp_call
                (vs := (psd0.pL + aBV * mBV * 8#64, aBV + 1, stPtr + 40#64, stPtr + 48#64, ()))
                rfl
                (hNorm (psd0.pL + aBV * mBV * 8#64, aBV + 1, stPtr + 40#64, stPtr + 48#64, ())
                  mB2 _ X ⟨rowPre, tloA, thiA, RnormL,
                  by rw [hRow2Split] at hmB2; dsimp only [RnormL, stepStNoTmp]; fperm hmB2,
                  by dsimp only [rowPre]; rw [List.length_take, ha1]; omega,
                  by
                    rw [ha1]
                    exact Nat.lt_trans
                      (Nat.succ_lt_succ (Nat.lt_of_lt_of_le haLt hm512)) (d_true rfl),
                  fun okN ln2Lo ln2Hi mN2 hmN2 hokN => ?_⟩)
              have hmN2' : (stepStCells stPtr st0 st0.cert.err_code ln2Lo ln2Hi st0.curPos ⋆
                  stepPsdCells psdPtr psd0 psd0.active psd0.ownerSp psd0.m y2Ok1 y2Lo1 ⋆
                  array64 (psd0.pL + aBV * mBV * 8#64) rowCur2 ⋆
                  array64 psd0.pLNormHi lNormWs ⋆
                  Rrest ⋆ array64 certWPtr certWs ⋆ Pcert) mN2 := by
                dsimp only [RnormL] at hmN2
                rw [hRow2Split, stepStCells_split_tmp]; fperm hmN2
              clear hmN2
              cases okN
              · sym => fsteps; tactic =>
                  exact hFailRow 8#64 ln2Lo ln2Hi rowCur2 lNormWs _ hrc2L hLNL (by fperm)
              obtain ⟨_, _, _, _, _, hNormHiGe⟩ := hokN rfl
              sym =>
                fsteps_nogrp
                fcall hSqrtHi; rename_i lnHi hLnHi
                fsteps
                · tactic =>
                    have hlnF : f64IsFinite lnHi = true :=
                      (f64IsFinite_iff_expMask lnHi).mpr (by assumption)
                    obtain ⟨_, _, hlnNN, hlnSq⟩ := hLnHi hlnF
                    have hNormEq : normSq (fun i : Fin (aBV + 1).toNat =>
                        f64ValRat (rowPre.getD i.val 0#64)) =
                        normSq (fun k : Fin (aBV.toNat + 1) =>
                          f64ValRat (rowCur2.getD k.val 0#64)) := by
                      have hfn : ∀ (k' : Nat) (hkE : k' = aBV.toNat + 1),
                          normSq (fun i : Fin k' => f64ValRat (rowPre.getD i.val 0#64)) =
                          normSq (fun k : Fin (aBV.toNat + 1) =>
                            f64ValRat (rowCur2.getD k.val 0#64)) := by
                        intro k' hkE; subst hkE; unfold normSq
                        refine finSum_congr fun k => ?_
                        dsimp only [rowPre]; rw [list_getD_take_lt _ _ _ _ k.isLt]
                      exact hfn (aBV + 1).toNat ha1
                    rw [hNormEq] at hNormHiGe
                    exact hNextRow pBV ln2Lo ln2Hi lnHi rowCur2 _ (hbEq ▸ hpEq) hrc2L hlnF hlnNN
                      (fun k hk => hFin2 k (Nat.lt_of_lt_of_eq hk hb2Eq.symm))
                      (Rat.le_trans hNormHiGe hlnSq) (by subst_vars; fperm!)
                · tactic =>
                    exact hFailRow 8#64 ln2Lo ln2Hi rowCur2 lNormWs _ hrc2L hLNL (by fperm)
        · have hb2Lt : b2BV.toNat < mN := Nat.lt_of_not_ge hb2Done
          have hb2Add1 := bv64_add1_toNat b2BV
            (Nat.lt_trans (Nat.succ_lt_succ (Nat.lt_of_lt_of_le hb2Lt hm512)) (d_true rfl))
          sym =>
            fsteps
            · tactic => rw [hb2Add1]; exact n_sub_succ_lt hb2Lt
            · tactic =>
                refine ⟨rowCur2.set b2BV.toNat 0#64, by subst_vars; fperm!,
                  by simp only [List.length_set, hrc2L],
                  by rw [hb2Add1]; exact Nat.le_trans hb2Ge (Nat.le_succ _),
                  hb2Add1 ▸ hb2Lt, ?_⟩
                intro k hk
                rw [hb2Add1] at hk
                rw [list_set_getD_eq _ _ _ _ _ (hrc2L ▸ hb2Lt)]
                by_cases hkb : k = b2BV.toNat
                · simp only [hkb, ↓reduceIte]; exact ⟨f64IsFinite_zero, fun _ => f64ValRat_zero⟩
                · simp only [hkb, ↓reduceIte]; exact hFin2 k (n_lt_succ_ne hk hkb)
  · have hbLeA : bBV.toNat ≤ aBV.toNat := Nat.le_of_not_lt hbDone
    have hbLtM : bBV.toNat < mN := Nat.lt_of_le_of_lt hbLeA haLt
    have hpLtCert : pBV.toNat < certWs.length :=
      Nat.lt_of_lt_of_le (hpEq.symm ▸ Nat.add_lt_add_left (Nat.lt_succ_of_le hbLeA) _) hPosFitRow
    have hp1 := bv64_add1_toNat pBV
      (Nat.lt_trans (Nat.succ_lt_succ (Nat.lt_trans hpLtCert hclen58)) (d_true rfl))
    have hb1 := bv64_add1_toNat bBV
      (Nat.lt_trans (Nat.succ_lt_succ (Nat.lt_of_lt_of_le hbLtM hm512)) (d_true rfl))
    sym =>
      fsteps
      · tactic =>
          change aBV.toNat + 1 - (bBV + 1).toNat < aBV.toNat + 1 - bBV.toNat
          rw [hb1]; exact n_sub_succ_lt (Nat.lt_succ_of_le hbLeA)
      · tactic =>
          have hvFin : f64IsFinite (certWs[pBV.toNat]'hpLtCert) = true :=
            (f64IsFinite_iff_expMask _).mpr (by assumption)
          refine ⟨rowCur.set bBV.toNat (certWs[pBV.toNat]'hpLtCert),
            by subst_vars; fperm!, by simp only [List.length_set, hrcL],
            by rw [hb1]; exact Nat.succ_le_succ hbLeA,
            by rw [hp1, hb1, hpEq]; exact (Nat.add_assoc _ _ 1).symm, ?_⟩
          intro k hk
          rw [hb1] at hk
          rw [list_set_getD_eq _ _ _ _ _ (hrcL ▸ hbLtM)]
          by_cases hkb : k = bBV.toNat
          · simp only [hkb, ↓reduceIte]; exact hvFin
          · simp only [hkb, ↓reduceIte]; exact hFinB k (n_lt_succ_ne hk hkb)
      · tactic =>
          exact hFailRow 8#64 tloA thiA rowCur lNormWs _ hrcL hLNL (by fperm)

/-! ### Phase 4b: Parse Lower-Triangular `L` & Compute Row Norms `L_norm_hi` -/

public theorem step_psd_parse_L_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hDivHi : Γ.Has "f64_div_hi" f64DivHiSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec)
    (hNorm : Γ.Has "iv_norm2_sq_f64" ivNorm2SqF64Spec)
    (hCheckSdd : Γ.Has "l0c1_psd_check_sdd" l0c1PsdCheckSddSpec)
    {probPtr certWPtr clenW stPtr psdPtr mBV tlo0 thi0 y2Ok1 y2Lo1 : BitVec 64}
    {ps : BwenL0C1ProbStruct} {pb : L0C1ProbBufs} {P : UnifiedProb}
    {certWs : List (BitVec 64)}
    {st0 : BwenL0C1StateStruct} {sb0 : L0C1Bufs}
    {psd0 : BwenL0C1PsdStateStruct} {psdb0 : L0C1PsdBufs}
    {cnHiWs rhoEffWs rowErrWs xtyLoWs xtyHiWs : List (BitVec 64)}
    {cnOkBs : List (BitVec 8)} {colsUs : List (BitVec 32)}
    {R Pcert : Mem 64 → Prop} {m0 : Mem 64}
    (hVal : ValidatedL0C1Prob ps pb P)
    (hclenEq : clenW.toNat = certWs.length) (hclen58 : certWs.length < 2 ^ 58)
    (hsbWf : L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb0)
    (hFlag : l0c1HasNodePsd st0.flags = true) (hPsdNe : psdPtr ≠ 0#64)
    (hSpPos : 0 < st0.sp.toNat) (hTc0 : st0.tileCnt = 0#64)
    (hCsN : CsConstsOk P.n st0.nCoeffHi st0.etaN)
    (hmCapLe : psd0.mCap.toNat ≤ l0c1PsdMc P.n P.p)
    (hm2 : 2 ≤ mBV.toNat) (hmLeCap : mBV.toNat ≤ psd0.mCap.toNat)
    (hmLeN : mBV.toNat ≤ P.n) (hmLeP : mBV.toNat ≤ P.p) (hm512 : mBV.toNat ≤ l0c1MaxPsdM)
    (hPosFit : st0.curPos.toNat + mBV.toNat + mBV.toNat * (mBV.toNat + 1) / 2 ≤ certWs.length)
    (hCnHiL : cnHiWs.length = P.p) (hCnOkL : cnOkBs.length = bwenAlign8 P.p)
    (hCn : ColNormCacheOk P pb cnHiWs cnOkBs)
    (hColsL : colsUs.length = psd0.mCap.toNat)
    (hPadL : psdb0.colsPadBs.length = bwenAlign8 (4 * psd0.mCap.toNat) - 4 * psd0.mCap.toNat)
    (hLL0 : psdb0.lWs.length = psd0.mCap.toNat * psd0.mCap.toNat)
    (hLNL0 : psdb0.lNormHiWs.length = psd0.mCap.toNat)
    (hRhoL : rhoEffWs.length = psd0.mCap.toNat)
    (hRowL : rowErrWs.length = psd0.mCap.toNat)
    (hXLoL : xtyLoWs.length = psd0.mCap.toNat)
    (hXHiL : xtyHiWs.length = psd0.mCap.toNat)
    (hEtaL : psdb0.etaBufWs.length = psd0.mCap.toNat)
    (hy2OkNe : y2Ok1 ≠ 0#64)
    (hy2Bd : f64IsFinite y2Lo1 = true ∧ f64ValRat y2Lo1 ≤ dot P.y P.y)
    (hColsLt : ∀ a : Fin mBV.toNat, (colsUs.getD a.val 0#32).toNat < P.p)
    (hSorted : SortedCols (fun a : Fin mBV.toNat => ⟨(colsUs.getD a.val 0#32).toNat, hColsLt a⟩))
    (hCnOk : ∀ a : Fin mBV.toNat, cnOkBs.getD (colsUs.getD a.val 0#32).toNat 0#8 ≠ 0#8)
    (hXty : ∀ a : Fin mBV.toNat,
      f64IsFinite (xtyLoWs.getD a.val 0#64) = true ∧
      f64IsFinite (xtyHiWs.getD a.val 0#64) = true ∧
      f64ValRat (xtyLoWs.getD a.val 0#64) ≤
        dot (P.col ⟨(colsUs.getD a.val 0#32).toNat, hColsLt a⟩) P.y ∧
      dot (P.col ⟨(colsUs.getD a.val 0#32).toNat, hColsLt a⟩) P.y ≤
        f64ValRat (xtyHiWs.getD a.val 0#64))
    (hInitArr : ∀ a : Fin mBV.toNat,
      f64IsFinite (rhoEffWs.getD a.val 0#64) = true ∧
      f64IsFinite (rowErrWs.getD a.val 0#64) = true ∧
      f64ValRat (rowErrWs.getD a.val 0#64) = 0)
    (hRejCert : ∀ (B : Mem 64 → Prop) (m' : Mem 64),
      (B ⋆ (array64 certWPtr certWs ⋆ Pcert)) m' → (B ⋆ R) m')
    (hm0 :
      ((stepProbCells probPtr ps ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
        Shield (array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
          array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs) ⋆
        stepStCells stPtr st0 st0.cert.err_code tlo0 thi0 st0.curPos ⋆
        array64 st0.pColNormHi cnHiWs ⋆ array (t := i8) st0.pColNormOk cnOkBs ⋆
        array (t := i8) st0.pStackAssign sb0.stackAssignBs ⋆
        Shield (array64 st0.pPoolPHi sb0.poolPHiWs ⋆ array64 st0.pPoolBeta sb0.poolBetaWs ⋆
          array64 st0.pWork2n sb0.w2nWs ⋆ array64 st0.pStackMm sb0.stackMmWs ⋆
          array (t := i8) st0.pTileAssign sb0.tileAssignBs ⋆
          array64 st0.pTileTheta sb0.tileThetaWs ⋆ array64 st0.pTileF64 sb0.tileF64Ws ⋆
          array64 st0.pTileU64 sb0.tileU64Ws ⋆ array64 st0.pTileClG sb0.tileClGWs ⋆
          array64 st0.pTileMpMax sb0.tileMpMaxWs ⋆ array64 st0.pTileMpCnt sb0.tileMpCntWs ⋆
          array64 st0.pCjBuf sb0.cjWs ⋆ array64 st0.pTmpBeta sb0.tmpBetaWs) ⋆
        stepPsdCells psdPtr psd0 psd0.active psd0.ownerSp psd0.m y2Ok1 y2Lo1 ⋆
        array (t := i32) psd0.pCols colsUs ⋆ array64 psd0.pL psdb0.lWs ⋆
        array64 psd0.pLNormHi psdb0.lNormHiWs ⋆ array64 psd0.pRhoEff rhoEffWs ⋆
        array64 psd0.pRowErr rowErrWs ⋆ array64 psd0.pXtyLo xtyLoWs ⋆
        array64 psd0.pXtyHi xtyHiWs ⋆
        Shield (array (t := i8) (psd0.pCols + BitVec.ofNat 64 (4 * psd0.mCap.toNat))
          psdb0.colsPadBs ⋆
          array64 psd0.pEtaBuf psdb0.etaBufWs)) ⋆
        (array64 certWPtr certWs ⋆ Pcert)) m0)
    (hQ : ∀ (ok : Bool) (st' : BwenL0C1StateStruct) (sb' : L0C1Bufs)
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
      Q (ok, ()) m') :
    wp Γ Q X (stepPsdParseLSub probPtr certWPtr stPtr psdPtr st0.curPos mBV) m0 := by
  unfold stepPsdParseLSub
  have hge2Cap : 2 ≤ psd0.mCap.toNat := Nat.le_trans hm2 hmLeCap
  have hnotLtCap : ¬(psd0.mCap.toNat < 2) := by omega
  have hmCap512 : psd0.mCap.toNat ≤ 512 := Nat.le_trans hmCapLe (l0c1PsdMc_le_max P.n P.p)
  let mN := mBV.toNat
  let RprobSh : Mem 64 → Prop :=
    Shield (array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
      array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs)
  let RsbSh : Mem 64 → Prop :=
    Shield (array64 st0.pPoolPHi sb0.poolPHiWs ⋆ array64 st0.pPoolBeta sb0.poolBetaWs ⋆
      array64 st0.pWork2n sb0.w2nWs ⋆ array64 st0.pStackMm sb0.stackMmWs ⋆
      array (t := i8) st0.pTileAssign sb0.tileAssignBs ⋆
      array64 st0.pTileTheta sb0.tileThetaWs ⋆ array64 st0.pTileF64 sb0.tileF64Ws ⋆
      array64 st0.pTileU64 sb0.tileU64Ws ⋆ array64 st0.pTileClG sb0.tileClGWs ⋆
      array64 st0.pTileMpMax sb0.tileMpMaxWs ⋆ array64 st0.pTileMpCnt sb0.tileMpCntWs ⋆
      array64 st0.pCjBuf sb0.cjWs ⋆ array64 st0.pTmpBeta sb0.tmpBetaWs)
  let RpsdSh : Mem 64 → Prop :=
    Shield (array (t := i8) (psd0.pCols + BitVec.ofNat 64 (4 * psd0.mCap.toNat)) psdb0.colsPadBs ⋆
      array64 psd0.pEtaBuf psdb0.etaBufWs)
  let Rframe : Mem 64 → Prop :=
    Shield (stepProbCells probPtr ps ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆ RprobSh ⋆
      array64 st0.pColNormHi cnHiWs ⋆ array (t := i8) st0.pColNormOk cnOkBs ⋆
      array (t := i8) st0.pStackAssign sb0.stackAssignBs ⋆ RsbSh ⋆
      array (t := i32) psd0.pCols colsUs ⋆ array64 psd0.pRhoEff rhoEffWs ⋆
      array64 psd0.pRowErr rowErrWs ⋆ array64 psd0.pXtyLo xtyLoWs ⋆
      array64 psd0.pXtyHi xtyHiWs ⋆ RpsdSh)
  have hmStart : (stepStCells stPtr st0 st0.cert.err_code tlo0 thi0 st0.curPos ⋆
      stepPsdCells psdPtr psd0 psd0.active psd0.ownerSp psd0.m y2Ok1 y2Lo1 ⋆
      array64 psd0.pL psdb0.lWs ⋆ array64 psd0.pLNormHi psdb0.lNormHiWs ⋆
      Rframe ⋆ array64 certWPtr certWs ⋆ Pcert) m0 := by
    dsimp only [Rframe, RprobSh, RsbSh, RpsdSh]
    unfold Shield at hm0 ⊢; fperm hm0
  have hRejoin : ∀ (errC tlo thi : BitVec 64) (lWs lNormWs : List (BitVec 64)) (m' : Mem 64),
      (stepStCells stPtr st0 errC tlo thi st0.curPos ⋆
        stepPsdCells psdPtr psd0 psd0.active psd0.ownerSp psd0.m y2Ok1 y2Lo1 ⋆
        array64 psd0.pL lWs ⋆ array64 psd0.pLNormHi lNormWs ⋆
        Rframe ⋆ array64 certWPtr certWs ⋆ Pcert) m' →
      (L0C1ProbMem probPtr ps pb ⋆
        L0C1StateMem stPtr
          { st0 with cert := { st0.cert with err_code := errC, tmp_lo := tlo, tmp_hi := thi } }
          { sb0 with colNormHiWs := cnHiWs, colNormOkBs := cnOkBs } ⋆
        L0C1PsdMem psdPtr { psd0 with y2Ok := y2Ok1, y2Lo := y2Lo1 }
          ⟨colsUs, psdb0.colsPadBs, lWs, lNormWs, rhoEffWs, rowErrWs, xtyLoWs, xtyHiWs,
            psdb0.etaBufWs⟩ ⋆
        R) m' := by
    intro errC tlo thi lWs lNormWs m' hm'
    have h1 := hRejCert
      (L0C1ProbMem probPtr ps pb ⋆
        L0C1StateMem stPtr
          { st0 with cert := { st0.cert with err_code := errC, tmp_lo := tlo, tmp_hi := thi } }
          { sb0 with colNormHiWs := cnHiWs, colNormOkBs := cnOkBs } ⋆
        L0C1PsdMem psdPtr { psd0 with y2Ok := y2Ok1, y2Lo := y2Lo1 }
          ⟨colsUs, psdb0.colsPadBs, lWs, lNormWs, rhoEffWs, rowErrWs, xtyLoWs, xtyHiWs,
            psdb0.etaBufWs⟩)
      m'
    have h2 := h1 (by
      unfold L0C1ProbMem L0C1StateMem L0C1PsdMem
      simp only [hge2Cap, ↓reduceIte]
      rw [probMem_split_step, ← stMem_join_step stPtr st0 errC tlo thi st0.curPos,
        ← psdMem_join_step psdPtr psd0 psd0.active psd0.ownerSp psd0.m y2Ok1 y2Lo1]
      dsimp only [Rframe, RprobSh, RsbSh, RpsdSh] at hm'
      unfold Shield at hm'; fperm hm')
    fperm h2
  have hFailL : ∀ (errC tlo thi : BitVec 64) (lWs lNormWs : List (BitVec 64)) (m' : Mem 64),
      lWs.length = psd0.mCap.toNat * psd0.mCap.toNat → lNormWs.length = psd0.mCap.toNat →
      (stepStCells stPtr st0 errC tlo thi st0.curPos ⋆
        stepPsdCells psdPtr psd0 psd0.active psd0.ownerSp psd0.m y2Ok1 y2Lo1 ⋆
        array64 psd0.pL lWs ⋆ array64 psd0.pLNormHi lNormWs ⋆
        Rframe ⋆ array64 certWPtr certWs ⋆ Pcert) m' →
      Q (false, ()) m' := fun errC tlo thi lWs lNormWs m' hLL hLNL hm' =>
    hQ false { st0 with cert := { st0.cert with err_code := errC, tmp_lo := tlo, tmp_hi := thi } }
      { sb0 with colNormHiWs := cnHiWs, colNormOkBs := cnOkBs }
      { psd0 with y2Ok := y2Ok1, y2Lo := y2Lo1 }
      ⟨colsUs, psdb0.colsPadBs, lWs, lNormWs, rhoEffWs, rowErrWs, xtyLoWs, xtyHiWs, psdb0.etaBufWs⟩
      m' (l0c1PtEq_refl st0) rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (step_psd_mk_sb_wf hsbWf hCnHiL hCnOkL) (l0c1PsdPtEq_refl psd0)
      (fun _ => by unfold L0C1PsdBufsWf; simp only [hnotLtCap, ↓reduceIte]
                   exact ⟨hColsL, hPadL, hLL, hLNL, hRhoL, hRowL, hXLoL, hXHiL, hEtaL⟩)
      (by unfold L0C1PsdOptMem; rw [ite_eq_left hPsdNe]
          exact hRejoin errC tlo thi lWs lNormWs m' hm')
      (fun h => nomatch h)
  have hPos0Add : (st0.curPos + mBV).toNat = st0.curPos.toNat + mN := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  clear hm0
  sym =>
    fsteps_nogrp
    tactic =>
      refine wp_loop_inv (ts := [i64, i64])
        (fun (posBV, aBV, ()) mA =>
          ∃ (tloA thiA : BitVec 64) (lWs lNormWs : List (BitVec 64)),
            (stepStCells stPtr st0 st0.cert.err_code tloA thiA st0.curPos ⋆
              stepPsdCells psdPtr psd0 psd0.active psd0.ownerSp psd0.m y2Ok1 y2Lo1 ⋆
              array64 psd0.pL lWs ⋆ array64 psd0.pLNormHi lNormWs ⋆
              Rframe ⋆ array64 certWPtr certWs ⋆ Pcert) mA ∧
            lWs.length = psd0.mCap.toNat * psd0.mCap.toNat ∧
            lNormWs.length = psd0.mCap.toNat ∧
            aBV.toNat ≤ mN ∧
            posBV.toNat = st0.curPos.toNat + mN + aBV.toNat * (aBV.toNat + 1) / 2 ∧
            (∀ i : Fin mN, i.val < aBV.toNat →
              (∀ j : Fin mN,
                f64IsFinite (lWs.getD (i.val * mN + j.val) 0#64) = true ∧
                (i.val < j.val → f64ValRat (lWs.getD (i.val * mN + j.val) 0#64) = 0)) ∧
              f64IsFinite (lNormWs.getD i.val 0#64) = true ∧
              0 ≤ f64ValRat (lNormWs.getD i.val 0#64) ∧
              normSq (fun k : Fin (i.val + 1) =>
                f64ValRat (lWs.getD (i.val * mN + k.val) 0#64)) ≤
                ratSq (f64ValRat (lNormWs.getD i.val 0#64))))
        (fun (_, aBV, ()) _ => mN - aBV.toNat)
        (fun Ja hJa => by
          sym => fsteps; tactic =>
            exact ⟨tlo0, thi0, psdb0.lWs, psdb0.lNormHiWs, hmStart, hLL0, hLNL0,
              Nat.zero_le _, by rw [hPos0Add]; simp, fun _ h => absurd h (Nat.not_lt_zero _)⟩)
        (fun Ja (posBV, aBV, ()) mA
          ⟨tloA, thiA, lWs, lNormWs, hmA, hLL, hLNL, haLe, hPosEqA, hDoneA⟩ ihA => ?_)
      by_cases haDone : mN ≤ aBV.toNat
      · have haEq : aBV.toNat = mN := Nat.le_antisymm haLe haDone
        rw [haEq] at hPosEqA
        have hmFin : (L0C1ProbMem probPtr ps pb ⋆
            L0C1StateMem stPtr { st0 with cert := { st0.cert with tmp_lo := tloA, tmp_hi := thiA } }
              { sb0 with colNormHiWs := cnHiWs, colNormOkBs := cnOkBs } ⋆
            L0C1PsdMem psdPtr { psd0 with y2Ok := y2Ok1, y2Lo := y2Lo1 }
              ⟨colsUs, psdb0.colsPadBs, lWs, lNormWs, rhoEffWs, rowErrWs, xtyLoWs, xtyHiWs,
                psdb0.etaBufWs⟩ ⋆
            R) mA := hRejoin st0.cert.err_code tloA thiA lWs lNormWs mA hmA
        sym =>
          fsteps_nogrp
          tactic =>
            have hLTri : ∀ a b : Fin mN,
                f64IsFinite (lWs.getD (a.val * mN + b.val) 0#64) = true ∧
                (a.val < b.val → f64ValRat (lWs.getD (a.val * mN + b.val) 0#64) = 0) :=
              fun a b => (hDoneA a (Nat.lt_of_lt_of_eq a.isLt haEq.symm)).1 b
            have hLNorm : ∀ a : Fin mN,
                f64IsFinite (lNormWs.getD a.val 0#64) = true ∧
                0 ≤ f64ValRat (lNormWs.getD a.val 0#64) ∧
                normSq (fun k : Fin (a.val + 1) =>
                  f64ValRat (lWs.getD (a.val * mN + k.val) 0#64)) ≤
                  ratSq (f64ValRat (lNormWs.getD a.val 0#64)) :=
              fun a => (hDoneA a (Nat.lt_of_lt_of_eq a.isLt haEq.symm)).2
            have hPosLeEnd : st0.curPos.toNat ≤ posBV.toNat := by omega
            have hPosClenEnd : posBV.toNat ≤ clenW.toNat := by
              dsimp only [mN] at hPosEqA; omega
            fsplit_wp (step_psd_finish_wp hSubLo hMulHi hDivHi hCheckSdd hVal hsbWf
              hFlag hPsdNe hSpPos hTc0 hCsN hmCapLe hm2 hmLeCap hmLeN hmLeP hm512
              hPosLeEnd hPosClenEnd hPosEqA hCnHiL hCnOkL hCn hColsL hPadL
              hLL hLNL hRhoL hRowL hXLoL hXHiL hEtaL hy2OkNe hy2Bd hColsLt hSorted hCnOk
              hXty hInitArr hLTri hLNorm hmFin hQ)
      · have haLt : aBV.toNat < mN := Nat.lt_of_not_ge haDone
        have haCap : aBV.toNat < psd0.mCap.toNat := Nat.lt_of_lt_of_le haLt hmLeCap
        have ha1 := bv64_add1_toNat aBV (by omega)
        have hRowSplit := array64_row_split_sub (base := psd0.pL) hLL hmLeCap haLt rfl hmCap512
        let rowA0 := (lWs.drop (aBV.toNat * mN)).take mN
        have hRowA0L : rowA0.length = mN := by
          dsimp only [rowA0]; rw [List.length_take, List.length_drop, hLL]
          have h1 : (aBV.toNat + 1) * mN ≤ mN * mN := Nat.mul_le_mul_right mN haLt
          have h2 : mN * mN ≤ psd0.mCap.toNat * psd0.mCap.toNat := Nat.mul_le_mul hmLeCap hmLeCap
          rw [Nat.succ_mul] at h1; omega
        let RlRest : Mem 64 → Prop :=
          Shield (array64 psd0.pL (lWs.take (aBV.toNat * mN)) ⋆
            array64 (psd0.pL + BitVec.ofNat 64 (8 * (aBV.toNat * mN + mN)))
              (lWs.drop (aBV.toNat * mN + mN)))
        let RrowRest : Mem 64 → Prop := RlRest ⋆ Rframe
        have hmRow' : (stepStCells stPtr st0 st0.cert.err_code tloA thiA st0.curPos ⋆
            stepPsdCells psdPtr psd0 psd0.active psd0.ownerSp psd0.m y2Ok1 y2Lo1 ⋆
            array64 (psd0.pL + aBV * mBV * 8#64) rowA0 ⋆ array64 psd0.pLNormHi lNormWs ⋆
            RrowRest ⋆ array64 certWPtr certWs ⋆ Pcert) mA := by
          rw [hRowSplit] at hmA; dsimp only [rowA0, RrowRest, RlRest]; unfold Shield; fperm hmA
        clear hmA
        have hFailRow' : ∀ (errC tlo thi : BitVec 64)
            (rowCur lNormCur : List (BitVec 64)) (m' : Mem 64),
            rowCur.length = mBV.toNat → lNormCur.length = psd0.mCap.toNat →
            (stepStCells stPtr st0 errC tlo thi st0.curPos ⋆
              stepPsdCells psdPtr psd0 psd0.active psd0.ownerSp psd0.m y2Ok1 y2Lo1 ⋆
              array64 (psd0.pL + aBV * mBV * 8#64) rowCur ⋆ array64 psd0.pLNormHi lNormCur ⋆
              RrowRest ⋆ array64 certWPtr certWs ⋆ Pcert) m' →
            Q (false, ()) m' := by
          intro errC tlo thi rowCur lNormCur m' hrcL hlnL hm'
          obtain ⟨hlL', _, hRejRow⟩ := array64_row_rejoin_sub (base := psd0.pL) hLL hrcL hmLeCap
            haLt rfl hmCap512
          refine hFailL errC tlo thi _ lNormCur m' hlL' hlnL ?_
          rw [← hRejRow]; dsimp only [RrowRest, RlRest] at hm'; unfold Shield at hm'; fperm hm'
        have hTriNext : st0.curPos.toNat + mN + aBV.toNat * (aBV.toNat + 1) / 2 + (aBV.toNat + 1) =
            st0.curPos.toNat + mN + (aBV.toNat + 1) * (aBV.toNat + 2) / 2 := by
          rw [Nat.add_assoc, tri_succ]
        have hTriLe : (aBV.toNat + 1) * (aBV.toNat + 2) / 2 ≤ mN * (mN + 1) / 2 :=
          tri_mono haLt
        have hPosFitRow : posBV.toNat + (aBV.toNat + 1) ≤ certWs.length := by
          rw [hPosEqA, hTriNext]
          exact Nat.le_trans (Nat.add_le_add_left hTriLe _) hPosFit
        have hNextRow : ∀ (pEnd ln2Lo ln2Hi lnHi : BitVec 64)
            (rowCur2 : List (BitVec 64)) (m' : Mem 64),
            pEnd.toNat = posBV.toNat + (aBV.toNat + 1) →
            rowCur2.length = mBV.toNat →
            f64IsFinite lnHi = true → 0 ≤ f64ValRat lnHi →
            (∀ k : Nat, k < mBV.toNat →
              f64IsFinite (rowCur2.getD k 0#64) = true ∧
              (aBV.toNat < k → f64ValRat (rowCur2.getD k 0#64) = 0)) →
            normSq (fun k : Fin (aBV.toNat + 1) => f64ValRat (rowCur2.getD k.val 0#64)) ≤
              ratSq (f64ValRat lnHi) →
            (stepStCells stPtr st0 st0.cert.err_code ln2Lo ln2Hi st0.curPos ⋆
              stepPsdCells psdPtr psd0 psd0.active psd0.ownerSp psd0.m y2Ok1 y2Lo1 ⋆
              array64 (psd0.pL + aBV * mBV * 8#64) rowCur2 ⋆
              array64 psd0.pLNormHi (lNormWs.set aBV.toNat lnHi) ⋆
              RrowRest ⋆ array64 certWPtr certWs ⋆ Pcert) m' →
            Ja (pEnd, aBV + 1, ()) m' := by
          intro pEnd ln2Lo ln2Hi lnHi rowCur2 m' hpEnd hrc2L hlnF hlnNN hFin2 hRowNormBd hm'
          obtain ⟨hLL', hGet', hRejRow⟩ := array64_row_rejoin_sub (base := psd0.pL)
            hLL hrc2L hmLeCap haLt rfl hmCap512
          have hmNext : (stepStCells stPtr st0 st0.cert.err_code ln2Lo ln2Hi st0.curPos ⋆
              stepPsdCells psdPtr psd0 psd0.active psd0.ownerSp psd0.m y2Ok1 y2Lo1 ⋆
              array64 psd0.pL
                (lWs.take (aBV.toNat * mN) ++ rowCur2 ++ lWs.drop (aBV.toNat * mN + mN)) ⋆
              array64 psd0.pLNormHi (lNormWs.set aBV.toNat lnHi) ⋆
              Rframe ⋆ array64 certWPtr certWs ⋆ Pcert) m' := by
            rw [← hRejRow]; dsimp only [RrowRest, RlRest] at hm'; unfold Shield at hm'; fperm hm'
          refine ihA (pEnd, aBV + 1, ()) m'
            (by change mN - (aBV + 1).toNat < mN - aBV.toNat; rw [ha1]; exact n_sub_succ_lt haLt)
            ⟨ln2Lo, ln2Hi, _, lNormWs.set aBV.toNat lnHi, hmNext,
              hLL', by simp only [List.length_set, hLNL], ha1 ▸ haLt,
              by rw [ha1, hpEnd, hPosEqA, hTriNext], ?_⟩
          intro i hi
          rw [ha1] at hi
          by_cases hia : i.val = aBV.toNat
          · have hIt : (lNormWs.set aBV.toNat lnHi).getD i.val 0#64 = lnHi := by
              rw [list_set_getD_eq _ _ _ _ _ (hLNL ▸ haCap), ite_eq_left hia]
            rw [hIt]
            refine ⟨fun j => ?_, hlnF, hlnNN, ?_⟩
            · rw [hGet' i.val i.isLt j.val j.isLt, ite_eq_left hia, hia]
              exact hFin2 j.val j.isLt
            · have hEqN : normSq (fun k : Fin (i.val + 1) =>
                  f64ValRat ((lWs.take (aBV.toNat * mN) ++ rowCur2 ++
                    lWs.drop (aBV.toNat * mN + mN)).getD (i.val * mN + k.val) 0#64)) =
                  normSq (fun k : Fin (aBV.toNat + 1) => f64ValRat (rowCur2.getD k.val 0#64)) := by
                have hfn : ∀ (idx : Nat) (hIdx : idx = aBV.toNat) (hLtI : idx < mN),
                    normSq (fun k : Fin (idx + 1) =>
                      f64ValRat ((lWs.take (aBV.toNat * mN) ++ rowCur2 ++
                        lWs.drop (aBV.toNat * mN + mN)).getD (idx * mN + k.val) 0#64)) =
                    normSq (fun k : Fin (aBV.toNat + 1) =>
                      f64ValRat (rowCur2.getD k.val 0#64)) := by
                  intro idx hIdx hLtI; subst hIdx; unfold normSq
                  refine finSum_congr fun k => ?_
                  dsimp only
                  rw [hGet' aBV.toNat hLtI k.val (Nat.lt_of_lt_of_le k.isLt hLtI), ite_eq_left rfl]
                exact hfn i.val hia i.isLt
              rwa [hEqN]
          · have hIt : (lNormWs.set aBV.toNat lnHi).getD i.val 0#64 = lNormWs.getD i.val 0#64 := by
              rw [list_set_getD_eq _ _ _ _ _ (hLNL ▸ haCap), ite_eq_right hia]
            rw [hIt]
            have hPrev := hDoneA i (n_lt_succ_ne hi hia)
            refine ⟨fun j => ?_, hPrev.2.1, hPrev.2.2.1, ?_⟩
            · rw [hGet' i.val i.isLt j.val j.isLt, ite_eq_right hia]; exact hPrev.1 j
            · have hEqN : normSq (fun k : Fin (i.val + 1) =>
                  f64ValRat ((lWs.take (aBV.toNat * mN) ++ rowCur2 ++
                    lWs.drop (aBV.toNat * mN + mN)).getD (i.val * mN + k.val) 0#64)) =
                  normSq (fun k : Fin (i.val + 1) =>
                    f64ValRat (lWs.getD (i.val * mN + k.val) 0#64)) := by
                unfold normSq; refine finSum_congr fun k => ?_
                dsimp only
                rw [hGet' i.val i.isLt k.val (Nat.lt_of_lt_of_le k.isLt i.isLt), ite_eq_right hia]
              rw [hEqN]; exact hPrev.2.2.2
        sym =>
          fsteps_nogrp
          tactic =>
            fsplit_wp (step_psd_parse_L_row_wp hSqrtHi hNorm hclen58 hmLeCap hm512 hLNL haLt
              hPosFitRow hRowA0L hmRow' hFailRow' hNextRow)

#assert_std3 n_le_align8
#assert_std3 trunc32_toNat_of_lt
#assert_std3 step_psd_mk_sb_wf
#assert_std3 probMem_split_step
#assert_std3 stepStCells_split_tmp
#assert_std3 stMem_split_step
#assert_std3 stMem_join_step
#assert_std3 psdMem_split_step
#assert_std3 psdMem_join_step
#assert_std3 step_psd_parse_L_wp

end LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.DepthPsdStepHelpers
