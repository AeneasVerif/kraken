/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.Specs
public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.FrameHelpers
public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.MathHelpers
public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardSpecs
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.StepHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.TileColStepHelpers
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.L0CardChecker.ScreenTopHelpers`: Pure Helpers for `l0c1_screen_top` (`<= std3`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.ScreenTopHelpers

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.FrameHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.MathHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.StepHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.TileColStepHelpers
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC

public section

/-- Column-scan invariant for `l0c1_screen_top` (`jLim ≤ P.p`), using backward-finiteness
conditions on `fixLam0` and `conjHi` (checked via `iv_is_finite(d_lo)` at line 885). -/
@[expose] def ScreenScanInv (P : UnifiedProb) (lam0 : RVec P.p) (flags : BitVec 64)
    (nComps : Nat) (compId : Fin P.p → Nat) (nd : L0C1Node P.p) (θ : RVec P.n) (mu : Rat)
    (jLim : Nat) (k1 : BitVec 64) (fixLam0 conjHi : BitVec 64)
    (clg mmax mcnt cjWs : List (BitVec 64)) : Prop :=
  k1.toNat = finCount (fun k : Fin P.p => decide (k.val < jLim) && (nd.raw k == 2#8)) ∧
  (∀ k : Fin P.p, k.val < jLim → nd.raw k ≠ 1#8 →
    f64IsFinite (cjWs.getD k.val 0#64) = true ∧
    ∀ z : Rat, loSat (P.lo k) z → hiSat (P.hi k) z →
      P.xtVec θ k * z ≤ P.penCoord k z + f64ValRat (cjWs.getD k.val 0#64)) ∧
  (f64IsFinite fixLam0 = true →
    f64ValRat fixLam0 ≤ rangeSum 0 jLim (fun k => if nd.raw k = 2#8 then lam0 k else 0)) ∧
  (if l0c1HasCompDist flags then
     (f64IsFinite conjHi = true →
       rangeSum 0 jLim (fun k => if nd.raw k = 2#8 then f64ValRat (cjWs.getD k.val 0#64) else 0) ≤
         f64ValRat conjHi) ∧
     ∀ c : Nat, c < nComps →
       f64IsFinite (clg.getD c 0#64) = true ∧ 0 ≤ f64ValRat (clg.getD c 0#64) ∧
       ∀ k : Fin P.p, k.val < jLim → compId k = c → nd.raw k = 0#8 →
         f64ValRat (cjWs.getD k.val 0#64) - lam0 k - mu ≤ f64ValRat (clg.getD c 0#64)
   else
     f64IsFinite conjHi = true →
       rangeSum 0 jLim (fun k =>
         if nd.raw k = 1#8 then 0
         else if nd.raw k = 2#8 then f64ValRat (cjWs.getD k.val 0#64)
         else max 0 (f64ValRat (cjWs.getD k.val 0#64) - lam0 k - mu)) ≤ f64ValRat conjHi) ∧
  (nd.mm ≠ 0#64 → ∀ g : Fin 64,
    (mcnt.getD g.val 0#64).toNat =
      finCount (fun k : Fin P.p => decide (k.val < jLim) && (nd.raw k == BitVec.ofNat 8 (3 +
        g.val))) ∧
    (0 < (mcnt.getD g.val 0#64).toNat →
      f64IsFinite (mmax.getD g.val 0#64) = true ∧
      ∀ k : Fin P.p, k.val < jLim → nd.raw k = BitVec.ofNat 8 (3 + g.val) →
        f64ValRat (cjWs.getD k.val 0#64) - lam0 k ≤ f64ValRat (mmax.getD g.val 0#64)))

theorem screenScanInv_init {P : UnifiedProb} {lam0 : RVec P.p} {flags : BitVec 64}
    {nComps : Nat} {compId : Fin P.p → Nat} {nd : L0C1Node P.p} {θ : RVec P.n} {mu : Rat}
    {clg mmax mcnt cjWs : List (BitVec 64)}
    (hcl0 : l0c1HasCompDist flags = true → ∀ c < nComps,
      f64IsFinite (clg.getD c 0#64) = true ∧ f64ValRat (clg.getD c 0#64) = 0)
    (hmp0 : nd.mm ≠ 0#64 → ∀ g : Fin 64, (mcnt.getD g.val 0#64).toNat = 0) :
    ScreenScanInv P lam0 flags nComps compId nd θ mu 0 0#64 0#64 0#64 clg mmax mcnt cjWs := by
  have hfc0 : ∀ q : Fin P.p → Bool, finCount (fun k : Fin P.p =>
    decide (k.val < 0) && q k) = 0 := by
    intro q
    have h : (finCount (fun k : Fin P.p => decide (k.val < 0) && q k) : Rat) = 0 := by
      rw [finCount_cast_rat]
      have hz : (fun k : Fin P.p => if (decide (k.val < 0) && q k) = true then (1 : Rat) else 0) =
        fun _ => 0 :=
        funext fun _ => by simp
      rw [hz]; exact finSum_zero
    exact Rat.natCast_inj.mp h
  have hrs0 : ∀ f : Fin P.p → Rat, rangeSum 0 0 f = 0 := by
    intro f; unfold rangeSum
    have hz : (fun k : Fin P.p => if (0 ≤ k.val ∧ k.val < 0) then f k else 0) = fun _ => 0 :=
      funext fun _ => by simp
    rw [hz]; exact finSum_zero
  refine ⟨by rw [hfc0]; rfl, fun _ h => by omega, fun _ =>
    by rw [hrs0, f64ValRat_zero]; exact Rat.le_refl, ?_, ?_⟩
  · by_cases hcd : l0c1HasCompDist flags = true
    · rw [ite_eq_left hcd]
      refine ⟨fun _ => by rw [hrs0, f64ValRat_zero]; exact Rat.le_refl, fun c hc => ?_⟩
      obtain ⟨hF, h0⟩ := hcl0 hcd c hc
      exact ⟨hF, by rw [h0]; exact Rat.le_refl, fun _ h => by omega⟩
    · rw [ite_eq_right hcd]
      intro _; rw [hrs0, f64ValRat_zero]; exact Rat.le_refl
  · intro hmm g; rw [hmp0 hmm g, hfc0]; exact ⟨rfl, fun h => by omega⟩

theorem screenScanInv_skip_fixed0 {P : UnifiedProb} {lam0 : RVec P.p} {flags : BitVec 64}
    {nComps : Nat} {compId : Fin P.p → Nat} {nd : L0C1Node P.p} {θ : RVec P.n} {mu : Rat}
    {j : Nat} {k1 fixLam0 conjHi : BitVec 64} {clg mmax mcnt cjWs : List (BitVec 64)}
    (hj : j < P.p) (hcjL : cjWs.length = P.p) (hf0 : nd.raw ⟨j, hj⟩ = 1#8)
    (h : ScreenScanInv P lam0 flags nComps compId nd θ mu j k1 fixLam0 conjHi clg mmax mcnt cjWs) :
    ScreenScanInv P lam0 flags nComps compId nd θ mu (j + 1) k1 fixLam0 conjHi clg mmax mcnt
      (cjWs.set j 0#64) := by
  rcases h with ⟨hk1, hC, hfl, hmode, hmp⟩
  have hne2 : nd.raw ⟨j, hj⟩ ≠ 2#8 := by rw [hf0]; decide
  have hsetNe : ∀ k : Fin P.p, k.val < j → (cjWs.set j 0#64).getD k.val 0#64 =
    cjWs.getD k.val 0#64 := by
    intro k hk; rw [list_set_getD_eq _ _ _ _ _ (by omega)]; simp [show k.val ≠ j by omega]
  refine ⟨by rw [finCount_lt_step_eq hj]; simp [hf0]; exact hk1, ?_, ?_, ?_, ?_⟩
  · intro k hk hne
    by_cases hkj : k.val = j
    · have hkf : k = ⟨j, hj⟩ := Fin.ext hkj; subst hkf; exact absurd hf0 hne
    · rw [hsetNe k (by omega)]; exact hC k (by omega) hne
  · intro hF; rw [rangeSum_step (Nat.zero_le j) hj];
    simp only [hf0, show (1#8 : BitVec 8) ≠ 2#8 by decide, ↓reduceIte, Rat.add_zero]
    exact hfl hF
  · by_cases hcd : l0c1HasCompDist flags = true
    · rw [ite_eq_left hcd] at hmode ⊢
      refine ⟨fun hF => ?_, fun c hc => ?_⟩
      · rw [rangeSum_step (Nat.zero_le j) hj]
        rw [rangeSum_congr_lt (g := fun k => if nd.raw k =
          2#8 then f64ValRat (cjWs.getD k.val 0#64) else 0)
            (fun k hk => by rw [hsetNe k hk])]
        simp only [hf0, show (1#8 : BitVec 8) ≠ 2#8 by decide, ↓reduceIte, Rat.add_zero]
        exact hmode.1 hF
      · obtain ⟨hcF, hc0, hcLe⟩ := hmode.2 c hc
        refine ⟨hcF, hc0, fun k hk hck h0 => ?_⟩
        by_cases hkj : k.val = j
        · have hkf : k = ⟨j, hj⟩ := Fin.ext hkj; subst hkf; rw [hf0] at h0;
          exact absurd h0 (by decide)
        · rw [hsetNe k (by omega)]; exact hcLe k (by omega) hck h0
    · rw [ite_eq_right hcd] at hmode ⊢
      intro hF; rw [rangeSum_step (Nat.zero_le j) hj]
      rw [rangeSum_congr_lt (g := fun k => if nd.raw k = 1#8 then 0 else if nd.raw k = 2#8 then
          f64ValRat (cjWs.getD k.val 0#64) else max 0 (f64ValRat (cjWs.getD k.val 0#64) - lam0 k -
            mu))
          (fun k hk => by rw [hsetNe k hk])]
      simp only [hf0, ↓reduceIte, Rat.add_zero]; exact hmode hF
  · intro hmm g
    obtain ⟨hcnt, hmax⟩ := hmp hmm g
    have hneG : nd.raw ⟨j, hj⟩ ≠ BitVec.ofNat 8 (3 + g.val) := by
      rw [hf0]; exact (bv8_3_add_ne g).2.1.symm
    refine ⟨by rw [finCount_lt_step_eq hj]; simp [hneG]; exact hcnt, fun hpos => ?_⟩
    obtain ⟨hmF, hmLe⟩ := hmax hpos
    refine ⟨hmF, fun k hk hkg => ?_⟩
    by_cases hkj : k.val = j
    · have hkf : k = ⟨j, hj⟩ := Fin.ext hkj; subst hkf; exact absurd hkg hneG
    · rw [hsetNe k (by omega)]; exact hmLe k (by omega) hkg

/-- Connects `ScreenScanInv` + finalized `d_lo`, `gap_hi` + per-index screening inequality
`cj_buf[idx] + gap_hi < lam0[idx] + mu` directly to `l0c1_poolInv_screen_fix0`! -/
theorem scr_finalize_sound {P : UnifiedProb} {lam0 : RVec P.p} {flags : BitVec 64}
    {nComps K M : Nat} {dmin tol : Rat} {compId : Fin P.p → Nat}
    {pool : TopMPool P.p} {nd : L0C1Node P.p} {θ : RVec P.n} {cjWs clg mmax : List (BitVec 64)}
    {muBit dualFit fixLam0 bonusLo conjHi dLo gapHi : BitVec 64} {S : Fin P.p → Bool}
    (hValid : L0C1ValidProb P lam0 flags nComps compId)
    (hwf : L0C1NodeWf flags compId nd)
    (_hFull : pool.len = M) (_hM : 0 < M) (htolNN : 0 ≤ tol)
    (hmu0 : 0 ≤ f64ValRat muBit) (hk1Le : finCount (fun j : Fin P.p => nd.raw j == 2#8) ≤ K)
    (hC : ∀ j : Fin P.p, nd.raw j ≠ 1#8 →
      ∀ z : Rat, loSat (P.lo j) z → hiSat (P.hi j) z →
        P.xtVec θ j * z ≤ P.penCoord j z + f64ValRat (cjWs.getD j.val 0#64))
    (hdfLe : f64ValRat dualFit ≤ dot P.y θ - (1 / 2) * normSq θ)
    (hflLe : f64ValRat fixLam0 ≤ finSum (fun j : Fin P.p => if nd.raw j = 2#8 then lam0 j else 0))
    (hmp : ∀ g : Fin 64, bit64Test nd.mm g.val = true →
      ∀ j : Fin P.p, nd.raw j = BitVec.ofNat 8 (3 + g.val) →
        f64ValRat (cjWs.getD j.val 0#64) - lam0 j ≤ f64ValRat (mmax.getD g.val 0#64))
    (hcl : l0c1HasCompDist flags = true → ∀ c : Nat, c < nComps →
      0 ≤ f64ValRat (clg.getD c 0#64) ∧
      ∀ j : Fin P.p, compId j = c → nd.raw j = 0#8 →
        f64ValRat (cjWs.getD j.val 0#64) - lam0 j - f64ValRat muBit ≤ f64ValRat (clg.getD c 0#64))
    (hbnLe : f64ValRat bonusLo ≤
      finSum (fun g : Fin 64 => if bit64Test nd.mm g.val then
        max 0 (f64ValRat muBit - f64ValRat (mmax.getD g.val 0#64)) else 0))
    (hchGe :
      ((K - finCount (fun j : Fin P.p => nd.raw j == 2#8) : Nat) : Rat) * f64ValRat muBit +
      (if l0c1HasCompDist flags then
        finSum (fun j : Fin P.p => if nd.raw j = 2#8 then f64ValRat (cjWs.getD j.val 0#64) else 0) +
        finSum (fun c : Fin nComps => f64ValRat (clg.getD c.val 0#64)) +
        finSum (fun g : Fin 64 => if bit64Test nd.mm g.val then
          max 0 (f64ValRat (mmax.getD g.val 0#64) - f64ValRat muBit) else 0)
      else
        finSum (fun j : Fin P.p =>
          if nd.raw j = 1#8 then 0
          else if nd.raw j = 2#8 then f64ValRat (cjWs.getD j.val 0#64)
          else max 0 (f64ValRat (cjWs.getD j.val 0#64) - lam0 j - f64ValRat muBit))) ≤
            f64ValRat conjHi)
    (hdLoLe : f64ValRat dLo ≤ (f64ValRat dualFit + (f64ValRat fixLam0 + f64ValRat bonusLo)) -
      f64ValRat conjHi)
    (hGGe : pool.pHi (M - 1) - f64ValRat dLo ≤ f64ValRat gapHi)
    (hScrOk : ∀ j : Fin P.p, S j = true →
      nd.raw j = 0#8 ∧ f64ValRat (cjWs.getD j.val 0#64) + f64ValRat gapHi < lam0 j +
        f64ValRat muBit) :
    ∀ β : RVec P.p, L0C1Feas P flags K dmin compId β → L0C1NodeConsistent nd β →
      (∃ j : Fin P.p, S j = true ∧ β j ≠ 0) →
      pool.pHi (M - 1) - unifiedL0Obj P lam0 β ≤ tol := by
  intro β hβ hcons ⟨j₀, hjS, hjNz⟩
  refine Classical.byContradiction fun hgt => ?_
  have hU : unifiedL0Obj P lam0 β ≤ pool.pHi (M - 1) := by grind
  have hD : f64ValRat dLo ≤ dot P.y θ - (1 / 2) * normSq θ -
      ((K - finCount (fun j : Fin P.p => nd.raw j == 2#8) : Nat) : Rat) * f64ValRat muBit +
      finSum (fun j : Fin P.p => if nd.raw j = 2#8 then lam0 j else 0) +
      finSum (fun g : Fin 64 => if bit64Test nd.mm g.val then
        max 0 (f64ValRat muBit - f64ValRat (mmax.getD g.val 0#64)) else 0) -
      (if l0c1HasCompDist flags then
        finSum (fun j : Fin P.p => if nd.raw j = 2#8 then f64ValRat (cjWs.getD j.val 0#64) else 0) +
        finSum (fun c : Fin nComps => f64ValRat (clg.getD c.val 0#64)) +
        finSum (fun g : Fin 64 => if bit64Test nd.mm g.val then
          max 0 (f64ValRat (mmax.getD g.val 0#64) - f64ValRat muBit) else 0)
      else
        finSum (fun j : Fin P.p =>
          if nd.raw j = 1#8 then 0
          else if nd.raw j = 2#8 then f64ValRat (cjWs.getD j.val 0#64)
          else max 0 (f64ValRat (cjWs.getD j.val 0#64) - lam0 j - f64ValRat muBit))) := by
    grind
  obtain ⟨hu0, hscr0⟩ := hScrOk j₀ hjS
  exact hjNz (l0c1_screen_fix0_sound hValid hwf hβ hcons hC hmu0 hk1Le hmp hcl hD hGGe hU j₀ hu0
    hscr0)

/-- Compact state split for `l0c1_screen_top` (22 cells + 17 shielded words). -/
@[expose] def scrStShield (stPtr : BitVec 64) (st : BwenL0C1StateStruct) : Mem 64 → Prop :=
  Shield (array64 stPtr [st.cert.certified, st.cert.D_lo, st.cert.P_hi, st.cert.gap_hi] ⋆
    array64 (stPtr + 64#64) [st.pPoolBeta, st.pWork2n] ⋆
    array64 (stPtr + 112#64) [st.pTileAssign, st.pTileTheta, st.pTileF64, st.pTileU64] ⋆
    cell64 (stPtr + 176#64) st.pTmpBeta ⋆
    cell64 (stPtr + 208#64) st.maxDepth ⋆
    cell64 (stPtr + 224#64) st.nEvents ⋆
    cell64 (stPtr + 256#64) st.tileCnt ⋆
    array64 (stPtr + 272#64) [st.leavesChecked, st.deltaMin] ⋆
    cell64 (stPtr + 304#64) st.minDLo)

abbrev scrStCells (stPtr : BitVec 64) (st : BwenL0C1StateStruct)
    (errC tlo thi curP : BitVec 64) : Mem 64 → Prop :=
  cell64 (stPtr + 32#64) errC ⋆ cell64 (stPtr + 40#64) tlo ⋆ cell64 (stPtr + 48#64) thi ⋆
  cell64 (stPtr + 56#64) st.pPoolPHi ⋆
  cell64 (stPtr + 80#64) st.pColNormHi ⋆ cell64 (stPtr + 88#64) st.pColNormOk ⋆
  cell64 (stPtr + 96#64) st.pStackAssign ⋆ cell64 (stPtr + 104#64) st.pStackMm ⋆
  cell64 (stPtr + 144#64) st.pTileClG ⋆ cell64 (stPtr + 152#64) st.pTileMpMax ⋆
  cell64 (stPtr + 160#64) st.pTileMpCnt ⋆ cell64 (stPtr + 168#64) st.pCjBuf ⋆
  cell64 (stPtr + 184#64) st.flags ⋆ cell64 (stPtr + 192#64) st.cardK ⋆
  cell64 (stPtr + 200#64) st.poolM ⋆ cell64 (stPtr + 216#64) st.nComps ⋆
  cell64 (stPtr + 232#64) st.stride ⋆ cell64 (stPtr + 240#64) st.poolLen ⋆
  cell64 (stPtr + 248#64) st.sp ⋆ cell64 (stPtr + 264#64) curP ⋆
  cell64 (stPtr + 288#64) st.nCoeffHi ⋆ cell64 (stPtr + 296#64) st.etaN ⋆
  scrStShield stPtr st

theorem l0c1StMem_split_scr (stPtr : BitVec 64) (st : BwenL0C1StateStruct) :
    BwenL0C1StateMem stPtr st =
      scrStCells stPtr st st.cert.err_code st.cert.tmp_lo st.cert.tmp_hi st.curPos := by
  unfold BwenL0C1StateMem scrStCells scrStShield Shield
  rw [l0c1StList_eq]; unfold l0c1StList
  let pL := [st.cert.certified, st.cert.D_lo, st.cert.P_hi, st.cert.gap_hi] ++
    [st.cert.err_code, st.cert.tmp_lo, st.cert.tmp_hi, st.pPoolPHi] ++
    [st.pPoolBeta, st.pWork2n] ++
    [st.pColNormHi, st.pColNormOk, st.pStackAssign, st.pStackMm] ++
    [st.pTileAssign, st.pTileTheta, st.pTileF64, st.pTileU64] ++
    [st.pTileClG, st.pTileMpMax, st.pTileMpCnt, st.pCjBuf]
  let pR := [st.pTmpBeta] ++ [st.flags, st.cardK, st.poolM] ++ [st.maxDepth] ++
    [st.nComps] ++ [st.nEvents] ++ [st.stride, st.poolLen, st.sp] ++ [st.tileCnt] ++
    [st.curPos] ++ [st.leavesChecked, st.deltaMin] ++ [st.nCoeffHi, st.etaN] ++ [st.minDLo]
  have hpL : pL.length = 22 := rfl
  change array64 stPtr (pL ++ pR) = _
  rw [array64_append, hpL]
  have hLeft : array64 stPtr pL =
      (array64 stPtr [st.cert.certified, st.cert.D_lo, st.cert.P_hi, st.cert.gap_hi] ⋆
       cell64 (stPtr + 32#64) st.cert.err_code ⋆ cell64 (stPtr + 40#64) st.cert.tmp_lo ⋆
       cell64 (stPtr + 48#64) st.cert.tmp_hi ⋆ cell64 (stPtr + 56#64) st.pPoolPHi ⋆
       array64 (stPtr + 64#64) [st.pPoolBeta, st.pWork2n] ⋆
       cell64 (stPtr + 80#64) st.pColNormHi ⋆ cell64 (stPtr + 88#64) st.pColNormOk ⋆
       cell64 (stPtr + 96#64) st.pStackAssign ⋆ cell64 (stPtr + 104#64) st.pStackMm ⋆
       array64 (stPtr + 112#64) [st.pTileAssign, st.pTileTheta, st.pTileF64, st.pTileU64] ⋆
       cell64 (stPtr + 144#64) st.pTileClG ⋆ cell64 (stPtr + 152#64) st.pTileMpMax ⋆
       cell64 (stPtr + 160#64) st.pTileMpCnt ⋆ cell64 (stPtr + 168#64) st.pCjBuf) := by
    dsimp only [pL]; repeat rw [array64_append]
    have h4 : ∀ (a x0 x1 x2 x3 : BitVec 64),
        array64 a [x0, x1, x2, x3] =
          (cell64 a x0 ⋆ cell64 (a + 8#64) x1 ⋆ cell64 (a + 16#64) x2 ⋆ cell64 (a + 24#64) x3) := by
      intro a x0 x1 x2 x3
      change (cell64 a x0 ⋆ (cell64 (a + 8#64) x1 ⋆ (cell64 (a + 8#64 + 8#64) x2 ⋆
        (cell64 (a + 8#64 + 8#64 + 8#64) x3 ⋆ emp)))) = _
      rw [sep_emp, show a + 8#64 + 8#64 = a + 16#64 by rw [BitVec.add_assoc]; rfl,
        show a + 16#64 + 8#64 = a + 24#64 by rw [BitVec.add_assoc]; rfl]; ac_rfl
    simp only [List.length_append, List.length_cons, List.length_nil]
    rw [h4 (stPtr + BitVec.ofNat 64 (8 * 4)),
      h4 (stPtr + BitVec.ofNat 64 (8 * (4 + 4 + 2))),
      h4 (stPtr + BitVec.ofNat 64 (8 * (4 + 4 + 2 + 4 + 4)))]
    rw [show stPtr + BitVec.ofNat 64 (8 * 4) = stPtr + 32#64 from rfl,
      show stPtr + 32#64 + 8#64 = stPtr + 40#64 by rw [BitVec.add_assoc]; rfl,
      show stPtr + 32#64 + 16#64 = stPtr + 48#64 by rw [BitVec.add_assoc]; rfl,
      show stPtr + 32#64 + 24#64 = stPtr + 56#64 by rw [BitVec.add_assoc]; rfl,
      show stPtr + BitVec.ofNat 64 (8 * (4 + 4)) = stPtr + 64#64 from rfl,
      show stPtr + BitVec.ofNat 64 (8 * (4 + 4 + 2)) = stPtr + 80#64 from rfl,
      show stPtr + 80#64 + 8#64 = stPtr + 88#64 by rw [BitVec.add_assoc]; rfl,
      show stPtr + 80#64 + 16#64 = stPtr + 96#64 by rw [BitVec.add_assoc]; rfl,
      show stPtr + 80#64 + 24#64 = stPtr + 104#64 by rw [BitVec.add_assoc]; rfl,
      show stPtr + BitVec.ofNat 64 (8 * (4 + 4 + 2 + 4)) = stPtr + 112#64 from rfl,
      show stPtr + BitVec.ofNat 64 (8 * (4 + 4 + 2 + 4 + 4)) = stPtr + 144#64 from rfl,
      show stPtr + 144#64 + 8#64 = stPtr + 152#64 by rw [BitVec.add_assoc]; rfl,
      show stPtr + 144#64 + 16#64 = stPtr + 160#64 by rw [BitVec.add_assoc]; rfl,
      show stPtr + 144#64 + 24#64 = stPtr + 168#64 by rw [BitVec.add_assoc]; rfl]
    ac_rfl
  have hRight : array64 (stPtr + BitVec.ofNat 64 (8 * 22)) pR =
      (cell64 (stPtr + 176#64) st.pTmpBeta ⋆
       cell64 (stPtr + 184#64) st.flags ⋆ cell64 (stPtr + 192#64) st.cardK ⋆
       cell64 (stPtr + 200#64) st.poolM ⋆ cell64 (stPtr + 208#64) st.maxDepth ⋆
       cell64 (stPtr + 216#64) st.nComps ⋆ cell64 (stPtr + 224#64) st.nEvents ⋆
       cell64 (stPtr + 232#64) st.stride ⋆ cell64 (stPtr + 240#64) st.poolLen ⋆
       cell64 (stPtr + 248#64) st.sp ⋆ cell64 (stPtr + 256#64) st.tileCnt ⋆
       cell64 (stPtr + 264#64) st.curPos ⋆ array64 (stPtr + 272#64) [st.leavesChecked,
         st.deltaMin] ⋆
       cell64 (stPtr + 288#64) st.nCoeffHi ⋆ cell64 (stPtr + 296#64) st.etaN ⋆
       cell64 (stPtr + 304#64) st.minDLo) := by
    dsimp only [pR]; repeat rw [array64_append]
    simp only [List.length_append, List.length_cons, List.length_nil]
    have h1 : ∀ a x, array64 a [x] = cell64 a x := fun a x =>
      by change (cell64 a x ⋆ emp) = _; rw [sep_emp]
    have h2 : ∀ a x y, array64 a [x, y] = (cell64 a x ⋆ cell64 (a + 8#64) y) := fun a x y => by
      change (cell64 a x ⋆ (cell64 (a + 8#64) y ⋆ emp)) = _; rw [sep_emp]
    have h3 : ∀ a x y z, array64 a [x, y, z] = (cell64 a x ⋆ cell64 (a + 8#64) y ⋆
      cell64 (a + 16#64) z) := fun a x y z => by
      change (cell64 a x ⋆ (cell64 (a + 8#64) y ⋆ (cell64 (a + 8#64 + 8#64) z ⋆ emp))) = _
      rw [sep_emp, show a + 8#64 + 8#64 = a + 16#64 by rw [BitVec.add_assoc]; rfl]; ac_rfl
    have hb : stPtr + BitVec.ofNat 64 (8 * 22) = stPtr + 176#64 := rfl
    rw [hb, h1 (stPtr + 176#64),
      show stPtr + 176#64 + BitVec.ofNat 64 (8 * 1) = stPtr + 184#64 by
        rw [BitVec.add_assoc]; rfl, h3 (stPtr + 184#64),
      show stPtr + 184#64 + 8#64 = stPtr + 192#64 by rw [BitVec.add_assoc]; rfl,
      show stPtr + 184#64 + 16#64 = stPtr + 200#64 by rw [BitVec.add_assoc]; rfl,
      show stPtr + 176#64 + BitVec.ofNat 64 (8 * (1 + 3)) = stPtr + 208#64 by
        rw [BitVec.add_assoc]; rfl, h1 (stPtr + 208#64),
      show stPtr + 176#64 + BitVec.ofNat 64 (8 * (1 + 3 + 1)) = stPtr + 216#64 by
        rw [BitVec.add_assoc]; rfl, h1 (stPtr + 216#64),
      show stPtr + 176#64 + BitVec.ofNat 64 (8 * (1 + 3 + 1 + 1)) = stPtr + 224#64 by
        rw [BitVec.add_assoc]; rfl, h1 (stPtr + 224#64),
      show stPtr + 176#64 + BitVec.ofNat 64 (8 * (1 + 3 + 1 + 1 + 1)) = stPtr + 232#64 by
        rw [BitVec.add_assoc]; rfl, h3 (stPtr + 232#64),
      show stPtr + 232#64 + 8#64 = stPtr + 240#64 by rw [BitVec.add_assoc]; rfl,
      show stPtr + 232#64 + 16#64 = stPtr + 248#64 by rw [BitVec.add_assoc]; rfl,
      show stPtr + 176#64 + BitVec.ofNat 64 (8 * (1 + 3 + 1 + 1 + 1 + 3)) = stPtr + 256#64 by
        rw [BitVec.add_assoc]; rfl, h1 (stPtr + 256#64),
      show stPtr + 176#64 + BitVec.ofNat 64 (8 * (1 + 3 + 1 + 1 + 1 + 3 + 1)) = stPtr + 264#64 by
        rw [BitVec.add_assoc]; rfl, h1 (stPtr + 264#64),
      show stPtr + 176#64 + BitVec.ofNat 64 (8 * (1 + 3 + 1 + 1 + 1 + 3 + 1 + 1)) = stPtr +
        272#64 by rw [BitVec.add_assoc]; rfl,
      show stPtr + 176#64 + BitVec.ofNat 64 (8 * (1 + 3 + 1 + 1 + 1 + 3 + 1 + 1 + 2)) = stPtr +
        288#64 by rw [BitVec.add_assoc]; rfl, h2 (stPtr + 288#64),
      show stPtr + 288#64 + 8#64 = stPtr + 296#64 by rw [BitVec.add_assoc]; rfl,
      show stPtr + 176#64 + BitVec.ofNat 64 (8 * (1 + 3 + 1 + 1 + 1 + 3 + 1 + 1 + 2 + 2)) = stPtr +
        304#64 by rw [BitVec.add_assoc]; rfl, h1 (stPtr + 304#64)]
    ac_rfl
  rw [hLeft, hRight]; ac_rfl

theorem l0c1StMem_join_scr (stPtr : BitVec 64) (st : BwenL0C1StateStruct)
    (errC tlo thi curP : BitVec 64) :
    scrStCells stPtr st errC tlo thi curP =
      BwenL0C1StateMem stPtr
        { st with cert :=
          { st.cert with err_code := errC, tmp_lo := tlo, tmp_hi := thi }, curPos := curP } :=
  (l0c1StMem_split_scr stPtr
    { st with cert :=
      { st.cert with err_code := errC, tmp_lo := tlo, tmp_hi := thi }, curPos := curP }).symm

theorem screenScanInv_step_active {P : UnifiedProb} {lam0 : RVec P.p} {flags : BitVec 64}
    {nComps : Nat} {compId : Fin P.p → Nat} {nd : L0C1Node P.p} {θ : RVec P.n} {mu : Rat}
    {j : Nat} {k1 k1N fixLam0 fixLam0N conjHi conjHiN cjBit : BitVec 64}
    {clg clgN mmax mmaxN mcnt mcntN cjWs : List (BitVec 64)}
    (hj : j < P.p) (hcjL : cjWs.length = P.p)
    (hcjF : f64IsFinite cjBit = true)
    (hCjBd : ∀ z : Rat, loSat (P.lo ⟨j, hj⟩) z → hiSat (P.hi ⟨j, hj⟩) z →
      P.xtVec θ ⟨j, hj⟩ * z ≤ P.penCoord ⟨j, hj⟩ z + f64ValRat cjBit)
    (hprev : ScreenScanInv P lam0 flags nComps compId nd θ mu j k1 fixLam0 conjHi clg mmax mcnt
      cjWs)
    (hk1Step : k1N.toNat = k1.toNat + (if nd.raw ⟨j, hj⟩ == 2#8 then 1 else 0))
    (hflStep : f64IsFinite fixLam0N = true →
      f64IsFinite fixLam0 = true ∧
      f64ValRat fixLam0N ≤ f64ValRat fixLam0 + (if nd.raw ⟨j, hj⟩ = 2#8 then lam0 ⟨j, hj⟩ else 0))
    (hmodeStep :
      if l0c1HasCompDist flags then
        (f64IsFinite conjHiN = true →
          f64IsFinite conjHi = true ∧
          f64ValRat conjHi + (if nd.raw ⟨j, hj⟩ = 2#8 then f64ValRat cjBit else 0) ≤
            f64ValRat conjHiN) ∧
        ∀ c < nComps,
          f64IsFinite (clgN.getD c 0#64) = true ∧
          f64ValRat (clg.getD c 0#64) ≤ f64ValRat (clgN.getD c 0#64) ∧
          (compId ⟨j, hj⟩ = c → nd.raw ⟨j, hj⟩ = 0#8 →
            f64ValRat cjBit - lam0 ⟨j, hj⟩ - mu ≤ f64ValRat (clgN.getD c 0#64))
      else
        f64IsFinite conjHiN = true →
          f64IsFinite conjHi = true ∧
          f64ValRat conjHi +
            (if nd.raw ⟨j, hj⟩ = 1#8 then 0
             else if nd.raw ⟨j, hj⟩ = 2#8 then f64ValRat cjBit
             else max 0 (f64ValRat cjBit - lam0 ⟨j, hj⟩ - mu)) ≤ f64ValRat conjHiN)
    (hmpStep :
      nd.mm ≠ 0#64 → ∀ g : Fin 64,
        (mcntN.getD g.val 0#64).toNat =
          (mcnt.getD g.val 0#64).toNat + (if nd.raw ⟨j,
            hj⟩ == BitVec.ofNat 8 (3 + g.val) then 1 else 0) ∧
        (nd.raw ⟨j, hj⟩ = BitVec.ofNat 8 (3 + g.val) →
          f64IsFinite (mmaxN.getD g.val 0#64) = true ∧
          f64ValRat cjBit - lam0 ⟨j, hj⟩ ≤ f64ValRat (mmaxN.getD g.val 0#64) ∧
          (0 < (mcnt.getD g.val 0#64).toNat →
            f64ValRat (mmax.getD g.val 0#64) ≤ f64ValRat (mmaxN.getD g.val 0#64))) ∧
        (nd.raw ⟨j, hj⟩ ≠ BitVec.ofNat 8 (3 + g.val) →
          mmaxN.getD g.val 0#64 = mmax.getD g.val 0#64)) :
    ScreenScanInv P lam0 flags nComps compId nd θ mu (j + 1) k1N fixLam0N conjHiN
      clgN mmaxN mcntN (cjWs.set j cjBit) := by
  rcases hprev with ⟨hk1, hC, hfl, hmode, hmp⟩
  have hsetEq : (cjWs.set j cjBit).getD j 0#64 = cjBit := by
    rw [list_set_getD_eq _ _ _ _ _ (by omega)]; simp
  have hsetNe : ∀ k : Fin P.p, k.val < j → (cjWs.set j cjBit).getD k.val 0#64 =
    cjWs.getD k.val 0#64 := by
    intro k hk; rw [list_set_getD_eq _ _ _ _ _ (by omega)]; simp [show k.val ≠ j by omega]
  refine ⟨by rw [hk1Step, hk1, finCount_lt_step_eq hj], ?_, ?_, ?_, ?_⟩
  · intro k hk hne
    by_cases hkj : k.val = j
    · have hkf : k = ⟨j, hj⟩ := Fin.ext hkj; subst hkf; rw [hsetEq]; exact ⟨hcjF, hCjBd⟩
    · rw [hsetNe k (by omega)]; exact hC k (by omega) hne
  · intro hF; obtain ⟨hF0, hle⟩ := hflStep hF
    rw [rangeSum_step (Nat.zero_le j) hj]; have hp := hfl hF0; grind
  · by_cases hcd : l0c1HasCompDist flags = true
    · rw [ite_eq_left hcd] at hmode hmodeStep ⊢
      refine ⟨fun hF => ?_, fun c hc => ?_⟩
      · obtain ⟨hF0, hle⟩ := hmodeStep.1 hF
        rw [rangeSum_step (Nat.zero_le j) hj]
        rw [rangeSum_congr_lt (g := fun k => if nd.raw k =
          2#8 then f64ValRat (cjWs.getD k.val 0#64) else 0)
            (fun k hk => by rw [hsetNe k hk]), hsetEq]
        have hp := hmode.1 hF0; grind
      · obtain ⟨hcF1, hc01, hcLe1⟩ := hmode.2 c hc
        obtain ⟨hcF2, hcMono, hcCur⟩ := hmodeStep.2 c hc
        refine ⟨hcF2, Rat.le_trans hc01 hcMono, fun k hk hck h0 => ?_⟩
        by_cases hkj : k.val = j
        · have hkf : k = ⟨j, hj⟩ := Fin.ext hkj; subst hkf; rw [hsetEq]; exact hcCur hck h0
        · rw [hsetNe k (by omega)]; exact Rat.le_trans (hcLe1 k (by omega) hck h0) hcMono
    · rw [ite_eq_right hcd] at hmode hmodeStep ⊢
      intro hF; obtain ⟨hF0, hle⟩ := hmodeStep hF
      rw [rangeSum_step (Nat.zero_le j) hj]
      rw [rangeSum_congr_lt (g := fun k => if nd.raw k = 1#8 then 0 else if nd.raw k = 2#8 then
          f64ValRat (cjWs.getD k.val 0#64) else max 0 (f64ValRat (cjWs.getD k.val 0#64) - lam0 k -
            mu))
          (fun k hk => by rw [hsetNe k hk]), hsetEq]
      have hp := hmode hF0; grind
  · intro hmm g
    obtain ⟨hcnt1, hmax1⟩ := hmp hmm g
    obtain ⟨hcnt2, heqG, hneG⟩ := hmpStep hmm g
    refine ⟨by rw [hcnt2, hcnt1, finCount_lt_step_eq hj], fun hpos => ?_⟩
    by_cases hmatch : nd.raw ⟨j, hj⟩ = BitVec.ofNat 8 (3 + g.val)
    · obtain ⟨hmF2, hCur, hMono⟩ := heqG hmatch
      refine ⟨hmF2, fun k hk hkg => ?_⟩
      by_cases hkj : k.val = j
      · have hkf : k = ⟨j, hj⟩ := Fin.ext hkj; subst hkf; rw [hsetEq]; exact hCur
      · rw [hsetNe k (by omega)]
        have hpos1 : 0 < (mcnt.getD g.val 0#64).toNat := by
          rw [hcnt1]; refine Classical.byContradiction fun h0 => ?_
          have hz : finCount (fun k' : Fin P.p =>
            decide (k'.val < j) && (nd.raw k' == BitVec.ofNat 8 (3 + g.val))) = 0 := by omega
          have hrat : (0 : Rat) = finSum (fun k' : Fin P.p =>
              if (decide (k'.val < j) && (nd.raw k' == BitVec.ofNat 8 (3 + g.val))) =
                true then (1 : Rat) else 0) := by
            rw [← finCount_cast_rat, hz]; rfl
          have hge1 : (1 : Rat) ≤ finSum (fun k' : Fin P.p =>
              if (decide (k'.val < j) && (nd.raw k' == BitVec.ofNat 8 (3 + g.val))) =
                true then (1 : Rat) else 0) :=
            calc (1 : Rat) = finSum (fun k' : Fin P.p =>
              if k' = k then (1 : Rat) else 0) := (finSum_ite_eq k (1 : Rat)).symm
              _ ≤ _ := finSum_le fun k' => by
                by_cases hkk : k' = k
                · subst hkk; simp [show k'.val < j by omega, hkg]
                · simp [hkk]; split <;> decide
          grind
        exact Rat.le_trans ((hmax1 hpos1).2 k (by omega) hkg) (hMono hpos1)
    · have hbeqF : (nd.raw ⟨j, hj⟩ == BitVec.ofNat 8 (3 + g.val)) = false := beq_false_of_ne hmatch
      rw [hbeqF] at hcnt2; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hcnt2
      have hpos1 : 0 < (mcnt.getD g.val 0#64).toNat := by rw [hcnt2] at hpos; exact hpos
      rw [hneG hmatch]; obtain ⟨hmF1, hmLe1⟩ := hmax1 hpos1
      refine ⟨hmF1, fun k hk hkg => ?_⟩
      by_cases hkj : k.val = j
      · have hkf : k = ⟨j, hj⟩ := Fin.ext hkj; subst hkf; exact absurd hkg hmatch
      · rw [hsetNe k (by omega)]; exact hmLe1 k (by omega) hkg

end

end LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.ScreenTopHelpers
