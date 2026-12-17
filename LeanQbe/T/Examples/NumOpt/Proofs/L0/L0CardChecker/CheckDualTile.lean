/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.Specs
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.FrameHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.MathHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.TileColStepHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.MathHelpers

/-!
# `NumOpt.Proofs.L0CardChecker.CheckDualTile`: WP Proof for `l0c1_check_dual_tile` (`<= std3`)

Verifies `l0c1_check_dual_tile` (`bwen_l0_card_checker.h:674-749`), proving:
1. `FIXED0`-skip soundness (`tileColScanInv_skip_fixed0`): when `act_mask == 0`, ALL `B_tile` leaves
   have `tile_assign[t*stride+j] == FIXED0`, so skipping column `j` preserves `TileColScanInv`.
2. Per-leaf `COMP_DISTINCT` cluster-max & SOS1 `MUST_PICK` bonus/excess assembly + backward
   finiteness propagation from `iv_is_finite(d_lo)` connected directly to `l0c1_node_weak_duality`!
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true
set_option framecalc.normIdx true

namespace LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.CheckDualTile

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.L0CardChecker
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.FrameHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.MathHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.TileColStepHelpers
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.MathHelpers.Kit (r_add r_le_add_r)
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.FrameHelpers.Kit (bv8_eq_of_setWidth32_eq
  bv8_ne_of_setWidth32_ne bv_pos_of_ne0 finSum_lt_full_eq finSum_lt_zero_eq n_add_lt128
  n_align8_le_16392 n_le_align8 n_lt_succ_iff_ne n_lt_succ_ne n_mul_add_lt n_sub_lt
  wp_join_same_eb)

/-! ## 1. Pure `FIXED0`-Skip & Dual-Tile Finalization Helpers -/

private theorem bv_inc (x : BitVec 64) {b B : Nat} (hlt : x.toNat < b) (hb : b ≤ B)
    (hB : decide (B < 2 ^ 64) = true) : (x + 1).toNat = x.toNat + 1 :=
  bv64_add1_toNat x (Nat.lt_of_le_of_lt hlt (Nat.lt_of_le_of_lt hb (of_decide_eq_true hB)))

private theorem n_tadd_lt128 {t c : Nat} (ht : t < 16) (hc : decide (c + 16 ≤ 128) = true) :
    t + c < 128 := Nat.add_comm c t ▸ n_add_lt128 ht hc

private theorem rat_sub_nonneg {a b : Rat} (h : b ≤ a) : (0 : Rat) ≤ a - b := by
  have := Rat.add_le_add_right (c := -b).mpr h
  rwa [Rat.add_neg_cancel, ← Rat.sub_eq_add_neg] at this

private theorem rat_sub_nonpos {a b : Rat} (h : a ≤ b) : a - b ≤ (0 : Rat) := by
  have := Rat.add_le_add_right (c := -b).mpr h
  rwa [Rat.add_neg_cancel, ← Rat.sub_eq_add_neg] at this

private theorem rat_max_eq_left {a b : Rat} (h : b ≤ a) : max a b = a := by
  show (if a ≤ b then b else a) = a
  by_cases hab : a ≤ b
  · rw [ite_eq_left (by simp [hab])]; exact Rat.le_antisymm h hab
  · rw [ite_eq_right (by simp [hab])]

private theorem rat_max_eq_right {a b : Rat} (h : a ≤ b) : max a b = b := by
  show (if a ≤ b then b else a) = b
  rw [ite_eq_left (by simp [h])]

private theorem rat_le_max_left (a b : Rat) : a ≤ max a b := by
  show a ≤ if a ≤ b then b else a
  by_cases hab : a ≤ b
  · rw [ite_eq_left (by simp [hab])]; exact hab
  · rw [ite_eq_right (by simp [hab])]; exact Rat.le_refl

private theorem rangeSum_step_zero {p : Nat} {j : Nat} (hj : j < p) {f : Fin p → Rat}
    (hz : f ⟨j, hj⟩ = 0) : rangeSum 0 (j + 1) f = rangeSum 0 j f := by
  rw [rangeSum_step (Nat.zero_le j) hj, hz, Rat.add_zero]

private theorem finCount_lt_step_false {p : Nat} {j : Nat} (hj : j < p) {q : Fin p → Bool}
    (hf : q ⟨j, hj⟩ = false) :
    finCount (fun k : Fin p => decide (k.val < j + 1) && q k) =
      finCount (fun k : Fin p => decide (k.val < j) && q k) := by
  have hrat : (finCount (fun k : Fin p => decide (k.val < j + 1) && q k) : Rat) =
      (finCount (fun k : Fin p => decide (k.val < j) && q k) : Rat) := by
    rw [finCount_cast_rat, finCount_cast_rat]
    refine finSum_congr fun k => ?_
    by_cases hk : k.val = j
    · have hkf : k = ⟨j, hj⟩ := Fin.ext hk; subst hkf; simp [hf]
    · simp [n_lt_succ_iff_ne hk]
  exact Rat.natCast_inj.mp hrat

/-- **`FIXED0`-Skip Soundness (`act_mask == 0`):** If every leaf `t < cnt` has `raw j == 1#8`
(`FIXED0`), advancing `jLim → jLim + 1` without touching `X_j` preserves `TileColScanInv`! -/
private theorem tileColScanInv_skip_fixed0 {P : UnifiedProb} {lam0 : RVec P.p}
    {flags : BitVec 64} {nComps : Nat} {compId : Fin P.p → Nat} {K cnt j : Nat}
    {sb : L0C1Bufs}
    (hj : j < P.p)
    (hInv : TileColScanInv P lam0 flags nComps compId K cnt j sb)
    (hAllF0 : ∀ t < cnt, sb.tileAssignBs.getD (t * bwenAlign8 P.p + j) 0#8 = 1#8) :
    TileColScanInv P lam0 flags nComps compId K cnt (j + 1) sb := by
  intro t ht
  rcases hInv t ht with ⟨hthF, hmuF, hmu0, hk1, hdfF, hdfLe, hctF, hct0, hflF, hchF, hbn0,
    C, hC, hflLe, hmode, hmp⟩
  have hf0 : (decodeL0C1Node P.p (bwenAlign8 P.p) sb.tileAssignBs (sb.tileU64Ws.drop 16) t).raw
      ⟨j, hj⟩ = 1#8 := hAllF0 t ht
  refine ⟨hthF, hmuF, hmu0, hk1, hdfF, hdfLe, hctF, hct0, hflF, hchF, hbn0, C, ?_, ?_, ?_, ?_⟩
  · intro k hk hne
    by_cases hkj : k.val = j
    · have hkf : k = ⟨j, hj⟩ := Fin.ext hkj; subst hkf; exact absurd hf0 hne
    · exact hC k (n_lt_succ_ne hk hkj) hne
  · rw [rangeSum_step_zero hj (by simp [hf0])]; exact hflLe
  · by_cases hcd : l0c1HasCompDist flags = true
    · rw [ite_eq_left hcd] at hmode ⊢
      refine ⟨?_, fun c hc => ?_⟩
      · rw [rangeSum_step_zero hj (by simp [hf0])]; exact hmode.1
      · obtain ⟨hcF, hc0, hcLe⟩ := hmode.2 c hc
        refine ⟨hcF, hc0, fun k hk hck h0 => ?_⟩
        by_cases hkj : k.val = j
        · have hkf : k = ⟨j, hj⟩ := Fin.ext hkj; subst hkf; rw [hf0] at h0
          exact absurd h0 (by decide)
        · exact hcLe k (n_lt_succ_ne hk hkj) hck h0
    · rw [ite_eq_right hcd] at hmode ⊢
      rw [rangeSum_step_zero hj (by simp [hf0])]; exact hmode
  · intro hmm g
    obtain ⟨hcnt, hmax⟩ := hmp hmm g
    have hneG : (decodeL0C1Node P.p (bwenAlign8 P.p) sb.tileAssignBs (sb.tileU64Ws.drop 16) t).raw
        ⟨j, hj⟩ ≠ BitVec.ofNat 8 (3 + g.val) := by
      rw [hf0]; exact (bv8_3_add_ne g).2.1.symm
    refine ⟨?_, fun hpos => ?_⟩
    · rw [finCount_lt_step_false hj (by simp [hneG])]; exact hcnt
    · obtain ⟨hmF, hmLe⟩ := hmax hpos
      refine ⟨hmF, fun k hk hkg => ?_⟩
      by_cases hkj : k.val = j
      · have hkf : k = ⟨j, hj⟩ := Fin.ext hkj; subst hkf; exact absurd hkg hneG
      · exact hmLe k (n_lt_succ_ne hk hkj) hkg

private theorem actMask_or_bit {mask : BitVec 64} {t k : Nat} (ht : t < 64) (hk : k < 64) :
    (((mask ||| (1#64 <<< t)) >>> k) &&& 1#64) = 1#64 ↔
      (((mask >>> k) &&& 1#64) = 1#64 ∨ k = t) := by
  constructor
  · intro h
    by_cases he : k = t
    · exact Or.inr he
    · left
      have h0 := congrArg (fun bv => bv.getLsbD 0) h
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or,
        BitVec.getLsbD_shiftLeft, BitVec.getLsbD_one, Nat.add_zero] at h0
      apply BitVec.eq_of_getLsbD_eq; intro b
      cases b with
      | zero =>
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_one, Nat.add_zero]
        by_cases hlt : k < t
        · simp [hlt, hk] at h0 ⊢; exact h0
        · have hsub : k - t ≠ 0 := Nat.ne_of_gt
            (Nat.sub_pos_of_lt (Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Ne.symm he)))
          simp [hlt, hsub, hk] at h0 ⊢; exact h0
      | succ b' => simp [BitVec.getLsbD_and, BitVec.getLsbD_one]
  · intro h
    apply BitVec.eq_of_getLsbD_eq; intro b
    cases b with
    | zero =>
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or,
        BitVec.getLsbD_shiftLeft, BitVec.getLsbD_one, Nat.add_zero]
      rcases h with h1 | rfl
      · have h1' := congrArg (fun bv => bv.getLsbD 0) h1
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_one,
          Nat.add_zero] at h1'
        have hmT : mask.getLsbD k = true := by simpa [hk] using h1'
        simp [hmT, hk]
      · simp [ht]
    | succ b' => simp [BitVec.getLsbD_and, BitVec.getLsbD_one]

private theorem rangeSum_eq_finSum {p : Nat} (f : Fin p → Rat) :
    rangeSum 0 p f = finSum f := rangeSum_full f

private theorem finSum_fin64_step {g : Nat} (hg : g < 64) (f : Fin 64 → Rat) :
    finSum (fun k : Fin 64 => if k.val < g + 1 then f k else 0) =
      finSum (fun k : Fin 64 => if k.val < g then f k else 0) + f ⟨g, hg⟩ := by
  rw [show f ⟨g, hg⟩ = finSum (fun k : Fin 64 => if k = ⟨g, hg⟩ then f ⟨g, hg⟩ else 0) from
      (finSum_ite_eq ⟨g, hg⟩ _).symm, ← finSum_add]
  refine finSum_congr fun k => ?_
  by_cases hkg : k.val = g
  · have hkf : k = ⟨g, hg⟩ := Fin.ext hkg; subst hkf; simp; exact (Rat.zero_add _).symm
  · have hne : k ≠ ⟨g, hg⟩ := fun h => hkg (congrArg Fin.val h)
    simp [hne, n_lt_succ_iff_ne hkg]; exact (Rat.add_zero _).symm

/-- Connects finished per-leaf accumulators (`conj_hi`, `bonus_lo`, `d_lo`, `gap_hi ≤ tol`)
to `lf.cut - unifiedL0Obj P lam0 β ≤ f64ValRat tolBit` via `l0c1_node_weak_duality`! -/
private theorem check_dual_leaf_sound {P : UnifiedProb} {lam0 : RVec P.p} {flags : BitVec 64}
    {nComps K : Nat} {dmin : Rat} {compId : Fin P.p → Nat}
    {lf : L0C1TileLeaf P.p} {θ : RVec P.n} {C : Fin P.p → Rat}
    {clG : Nat → Rat} {mpMax : Fin 64 → Rat}
    {dualFit fixLam0 bonusLo conjHi dLo cutBit gapHi tolBit : BitVec 64}
    (hValid : L0C1ValidProb P lam0 flags nComps compId)
    (hwf : L0C1NodeWf flags compId lf.nd)
    (hmu0 : 0 ≤ lf.mu) (hk1Eq : lf.k1 = finCount (fun j : Fin P.p => lf.nd.raw j == 2#8))
    (hk1Le : lf.k1 ≤ K) (hcutEq : lf.cut = f64ValRat cutBit)
    (hC : ∀ j : Fin P.p, lf.nd.raw j ≠ 1#8 →
      ∀ z : Rat, loSat (P.lo j) z → hiSat (P.hi j) z → P.xtVec θ j * z ≤ P.penCoord j z + C j)
    (hdfLe : f64ValRat dualFit ≤ dot P.y θ - (1 / 2) * normSq θ)
    (hflLe : f64ValRat fixLam0 ≤ finSum (fun j : Fin P.p =>
      if lf.nd.raw j = 2#8 then lam0 j else 0))
    (hmp : ∀ g : Fin 64, bit64Test lf.nd.mm g.val = true →
      ∀ j : Fin P.p, lf.nd.raw j = BitVec.ofNat 8 (3 + g.val) → C j - lam0 j ≤ mpMax g)
    (hcl : l0c1HasCompDist flags = true → ∀ c : Nat, c < nComps →
      0 ≤ clG c ∧ ∀ j : Fin P.p, compId j = c → lf.nd.raw j = 0#8 → C j - lam0 j - lf.mu ≤ clG c)
    (hbnLe : f64ValRat bonusLo ≤
      finSum (fun g : Fin 64 => if bit64Test lf.nd.mm g.val then max 0 (lf.mu - mpMax g) else 0))
    (hchGe :
      ((K - lf.k1 : Nat) : Rat) * lf.mu +
      (if l0c1HasCompDist flags then
        finSum (fun j : Fin P.p => if lf.nd.raw j = 2#8 then C j else 0) +
        finSum (fun c : Fin nComps => clG c.val) +
        finSum (fun g : Fin 64 => if bit64Test lf.nd.mm g.val then max 0 (mpMax g - lf.mu) else 0)
      else
        finSum (fun j : Fin P.p =>
          if lf.nd.raw j = 1#8 then 0
          else if lf.nd.raw j = 2#8 then C j
          else max 0 (C j - lam0 j - lf.mu))) ≤ f64ValRat conjHi)
    (hdLoLe : f64ValRat dLo ≤ (f64ValRat dualFit + (f64ValRat fixLam0 + f64ValRat bonusLo)) -
      f64ValRat conjHi)
    (hgapGe : f64ValRat cutBit - f64ValRat dLo ≤ f64ValRat gapHi)
    (hgapLe : f64ValRat gapHi ≤ f64ValRat tolBit) :
    ∀ β : RVec P.p, L0C1Feas P flags K dmin compId β → L0C1NodeConsistent lf.nd β →
      lf.cut - unifiedL0Obj P lam0 β ≤ f64ValRat tolBit := by
  intro β hβ hcons
  have hD : f64ValRat dLo ≤ dot P.y θ - (1 / 2) * normSq θ -
      ((K - finCount (fun j : Fin P.p => lf.nd.raw j == 2#8) : Nat) : Rat) * lf.mu +
      finSum (fun j : Fin P.p => if lf.nd.raw j = 2#8 then lam0 j else 0) +
      finSum (fun g : Fin 64 => if bit64Test lf.nd.mm g.val then max 0 (lf.mu - mpMax g) else 0) -
      (if l0c1HasCompDist flags then
        finSum (fun j : Fin P.p => if lf.nd.raw j = 2#8 then C j else 0) +
        finSum (fun c : Fin nComps => clG c.val) +
        finSum (fun g : Fin 64 => if bit64Test lf.nd.mm g.val then max 0 (mpMax g - lf.mu) else 0)
      else
        finSum (fun j : Fin P.p =>
          if lf.nd.raw j = 1#8 then 0
          else if lf.nd.raw j = 2#8 then C j
          else max 0 (C j - lam0 j - lf.mu))) := by
    rw [← hk1Eq]; grind
  have hwd := l0c1_node_weak_duality hValid hwf hβ hcons hC hmu0 (hk1Eq ▸ hk1Le) hmp hcl hD
  rw [hcutEq]; grind

/-! ## 2. Compact 13-Cell State Split & `l0c1_check_dual_tile_wp` -/

private def cdtStShield (stPtr : BitVec 64) (st : BwenL0C1StateStruct) : Mem 64 → Prop :=
  Shield (array64 stPtr [st.cert.certified, st.cert.D_lo, st.cert.P_hi, st.cert.gap_hi] ⋆
    array64 (stPtr + 40#64) [st.cert.tmp_lo, st.cert.tmp_hi, st.pPoolPHi, st.pPoolBeta,
      st.pWork2n, st.pColNormHi, st.pColNormOk, st.pStackAssign, st.pStackMm] ⋆
    cell64 (stPtr + 120#64) st.pTileTheta ⋆
    array64 (stPtr + 168#64) [st.pCjBuf, st.pTmpBeta] ⋆
    array64 (stPtr + 192#64) [st.cardK, st.poolM, st.maxDepth] ⋆
    cell64 (stPtr + 224#64) st.nEvents ⋆
    array64 (stPtr + 240#64) [st.poolLen, st.sp] ⋆
    cell64 (stPtr + 264#64) st.curPos ⋆
    array64 (stPtr + 280#64) [st.deltaMin, st.nCoeffHi, st.etaN])

private abbrev cdtStCells (stPtr : BitVec 64) (st : BwenL0C1StateStruct)
    (errC tileCnt' lc' md' : BitVec 64) : Mem 64 → Prop :=
  cell64 (stPtr + 32#64) errC ⋆ cell64 (stPtr + 112#64) st.pTileAssign ⋆
  cell64 (stPtr + 128#64) st.pTileF64 ⋆ cell64 (stPtr + 136#64) st.pTileU64 ⋆
  cell64 (stPtr + 144#64) st.pTileClG ⋆ cell64 (stPtr + 152#64) st.pTileMpMax ⋆
  cell64 (stPtr + 160#64) st.pTileMpCnt ⋆ cell64 (stPtr + 184#64) st.flags ⋆
  cell64 (stPtr + 216#64) st.nComps ⋆ cell64 (stPtr + 232#64) st.stride ⋆
  cell64 (stPtr + 256#64) tileCnt' ⋆ cell64 (stPtr + 272#64) lc' ⋆
  cell64 (stPtr + 304#64) md' ⋆ cdtStShield stPtr st

fc_unfold cdtStCells

private theorem l0c1StMem_split_cdt (stPtr : BitVec 64) (st : BwenL0C1StateStruct) :
    BwenL0C1StateMem stPtr st =
      cdtStCells stPtr st st.cert.err_code st.tileCnt st.leavesChecked st.minDLo := by
  unfold BwenL0C1StateMem cdtStCells cdtStShield Shield
  rw [l0c1StList_eq]; unfold l0c1StList
  let a0 := [st.cert.certified, st.cert.D_lo, st.cert.P_hi, st.cert.gap_hi]
  let a1 := [st.cert.err_code]
  let a2 := [st.cert.tmp_lo, st.cert.tmp_hi, st.pPoolPHi, st.pPoolBeta, st.pWork2n, st.pColNormHi,
    st.pColNormOk, st.pStackAssign, st.pStackMm]
  let a3 := [st.pTileAssign]
  let a4 := [st.pTileTheta]
  let a5 := [st.pTileF64, st.pTileU64, st.pTileClG, st.pTileMpMax, st.pTileMpCnt]
  let a6 := [st.pCjBuf, st.pTmpBeta]
  let a7 := [st.flags]
  let a8 := [st.cardK, st.poolM, st.maxDepth]
  let a9 := [st.nComps]
  let a10 := [st.nEvents]
  let a11 := [st.stride]
  let a12 := [st.poolLen, st.sp]
  let a13 := [st.tileCnt]
  let a14 := [st.curPos]
  let a15 := [st.leavesChecked]
  let a16 := [st.deltaMin, st.nCoeffHi, st.etaN]
  let a17 := [st.minDLo]
  let pL := a0 ++ a1 ++ a2 ++ a3 ++ a4 ++ a5 ++ a6
  let pR := a7 ++ a8 ++ a9 ++ a10 ++ a11 ++ a12 ++ a13 ++ a14 ++ a15 ++ a16 ++ a17
  have hpL : pL.length = 23 := rfl
  change array64 stPtr (pL ++ pR) = _
  rw [array64_append, hpL]
  have h1 : ∀ a x, array64 a [x] = cell64 a x := fun a x =>
    by change (cell64 a x ⋆ emp) = _; rw [sep_emp]
  have hLeft : array64 stPtr pL =
      (array64 stPtr a0 ⋆ cell64 (stPtr + 32#64) st.cert.err_code ⋆ array64 (stPtr + 40#64) a2 ⋆
       cell64 (stPtr + 112#64) st.pTileAssign ⋆ cell64 (stPtr + 120#64) st.pTileTheta ⋆
       cell64 (stPtr + 128#64) st.pTileF64 ⋆ cell64 (stPtr + 136#64) st.pTileU64 ⋆
       cell64 (stPtr + 144#64) st.pTileClG ⋆ cell64 (stPtr + 152#64) st.pTileMpMax ⋆
       cell64 (stPtr + 160#64) st.pTileMpCnt ⋆ array64 (stPtr + 168#64) a6) := by
    dsimp only [pL]; repeat rw [array64_append]
    have hl : a0.length = 4 ∧ a1.length = 1 ∧ a2.length = 9 ∧ a3.length = 1 ∧ a4.length = 1 ∧
        a5.length = 5 := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    simp only [List.length_append, hl]
    have hc5 : array64 (stPtr + BitVec.ofNat 64 (8 * (4 + 1 + 9 + 1 + 1))) a5 =
        (cell64 (stPtr + 128#64) st.pTileF64 ⋆ cell64 (stPtr + 136#64) st.pTileU64 ⋆
          cell64 (stPtr + 144#64) st.pTileClG ⋆ cell64 (stPtr + 152#64) st.pTileMpMax ⋆
          cell64 (stPtr + 160#64) st.pTileMpCnt) := by
      change (cell64 (stPtr + 128#64) st.pTileF64 ⋆ (cell64 (stPtr + 128#64 + 8#64) st.pTileU64 ⋆
        (cell64 (stPtr + 128#64 + 8#64 + 8#64) st.pTileClG ⋆
          (cell64 (stPtr + 128#64 + 8#64 + 8#64 + 8#64) st.pTileMpMax ⋆
            (cell64 (stPtr + 128#64 + 8#64 + 8#64 + 8#64 + 8#64) st.pTileMpCnt ⋆ emp))))) = _
      rw [sep_emp, show stPtr + 128#64 + 8#64 = stPtr + 136#64 by rw [BitVec.add_assoc]; rfl,
        show stPtr + 136#64 + 8#64 = stPtr + 144#64 by rw [BitVec.add_assoc]; rfl,
        show stPtr + 144#64 + 8#64 = stPtr + 152#64 by rw [BitVec.add_assoc]; rfl,
        show stPtr + 152#64 + 8#64 = stPtr + 160#64 by rw [BitVec.add_assoc]; rfl]; ac_rfl
    rw [h1 _ st.cert.err_code, h1 _ st.pTileAssign, h1 _ st.pTileTheta, hc5]
    change (array64 stPtr a0 ⋆ cell64 (stPtr + 32#64) _ ⋆ array64 (stPtr + 40#64) a2 ⋆
      cell64 (stPtr + 112#64) _ ⋆ cell64 (stPtr + 120#64) _ ⋆ _ ⋆ array64 (stPtr + 168#64) a6) = _
    ac_rfl
  have hRight : array64 (stPtr + BitVec.ofNat 64 (8 * 23)) pR =
      (cell64 (stPtr + 184#64) st.flags ⋆ array64 (stPtr + 192#64) a8 ⋆
       cell64 (stPtr + 216#64) st.nComps ⋆ cell64 (stPtr + 224#64) st.nEvents ⋆
       cell64 (stPtr + 232#64) st.stride ⋆ array64 (stPtr + 240#64) a12 ⋆
       cell64 (stPtr + 256#64) st.tileCnt ⋆ cell64 (stPtr + 264#64) st.curPos ⋆
       cell64 (stPtr + 272#64) st.leavesChecked ⋆ array64 (stPtr + 280#64) a16 ⋆
       cell64 (stPtr + 304#64) st.minDLo) := by
    dsimp only [pR]; repeat rw [array64_append]
    have hr : a7.length = 1 ∧ a8.length = 3 ∧ a9.length = 1 ∧ a10.length = 1 ∧ a11.length = 1 ∧
        a12.length = 2 ∧ a13.length = 1 ∧ a14.length = 1 ∧ a15.length = 1 ∧ a16.length = 3 :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    simp only [List.length_append, hr]
    rw [show stPtr + BitVec.ofNat 64 (8 * 23) = stPtr + 184#64 from rfl,
      h1 _ st.flags,
      show stPtr + 184#64 + BitVec.ofNat 64 (8 * 1) = stPtr + 192#64 by rw [BitVec.add_assoc]; rfl,
      show stPtr + 184#64 + BitVec.ofNat 64 (8 * (1 + 3)) = stPtr + 216#64 by
        rw [BitVec.add_assoc]; rfl, h1 _ st.nComps,
      show stPtr + 184#64 + BitVec.ofNat 64 (8 * (1 + 3 + 1)) = stPtr + 224#64 by
        rw [BitVec.add_assoc]; rfl, h1 _ st.nEvents,
      show stPtr + 184#64 + BitVec.ofNat 64 (8 * (1 + 3 + 1 + 1)) = stPtr + 232#64 by
        rw [BitVec.add_assoc]; rfl, h1 _ st.stride,
      show stPtr + 184#64 + BitVec.ofNat 64 (8 * (1 + 3 + 1 + 1 + 1)) = stPtr + 240#64 by
        rw [BitVec.add_assoc]; rfl,
      show stPtr + 184#64 + BitVec.ofNat 64 (8 * (1 + 3 + 1 + 1 + 1 + 2)) = stPtr + 256#64 by
        rw [BitVec.add_assoc]; rfl, h1 _ st.tileCnt,
      show stPtr + 184#64 + BitVec.ofNat 64 (8 * (1 + 3 + 1 + 1 + 1 + 2 + 1)) = stPtr + 264#64 by
        rw [BitVec.add_assoc]; rfl, h1 _ st.curPos,
      show stPtr + 184#64 + BitVec.ofNat 64 (8 * (1 + 3 + 1 + 1 + 1 + 2 + 1 + 1)) = stPtr +
        272#64 by rw [BitVec.add_assoc]; rfl, h1 _ st.leavesChecked,
      show stPtr + 184#64 + BitVec.ofNat 64 (8 * (1 + 3 + 1 + 1 + 1 + 2 + 1 + 1 + 1)) = stPtr +
        280#64 by rw [BitVec.add_assoc]; rfl,
      show stPtr + 184#64 + BitVec.ofNat 64 (8 * (1 + 3 + 1 + 1 + 1 + 2 + 1 + 1 + 1 + 3)) = stPtr +
        304#64 by rw [BitVec.add_assoc]; rfl, h1 _ st.minDLo]
  rw [hLeft, hRight]; ac_rfl

private theorem l0c1StMem_join_cdt (stPtr : BitVec 64) (st : BwenL0C1StateStruct)
    (errC tileCnt' lc' md' : BitVec 64) :
    cdtStCells stPtr st errC tileCnt' lc' md' =
      BwenL0C1StateMem stPtr
        { st with cert := { st.cert with err_code := errC },
                  tileCnt := tileCnt', leavesChecked := lc', minDLo := md' } :=
  (l0c1StMem_split_cdt stPtr
    { st with cert := { st.cert with err_code := errC },
              tileCnt := tileCnt', leavesChecked := lc', minDLo := md' }).symm

private c0_subexpr! cdtFinExitFromJ from l0c1_check_dual_tile_body at
  [to_loop 1, body 0, to_jnz 1, jnzF]

private c0_subexpr! cdtFinTailSub from cdtFinExitFromJ at
  [to_loop 1, body 0, to_jnz 1, jnzT, to_group 1, body 0]

private c0_subexpr! cdtFinDLoSub from cdtFinTailSub at [to_group 1, body 0]

private c0_subexpr! cdtFinMmSub from cdtFinTailSub at [to_group 1, entry, to_jnz 1, jnzT]

private abbrev cdtFinMem (stPtr : BitVec 64) (stJ : BwenL0C1StateStruct) (sbJ : L0C1Bufs)
    (ec lc md : BitVec 64) (RfinSh : Mem 64 → Prop) : Mem 64 → Prop :=
  cdtStCells stPtr stJ ec stJ.tileCnt lc md ⋆
  array64 stJ.pTileF64 sbJ.tileF64Ws ⋆ array64 stJ.pTileU64 sbJ.tileU64Ws ⋆
  array64 stJ.pTileClG sbJ.tileClGWs ⋆ array64 stJ.pTileMpMax sbJ.tileMpMaxWs ⋆
  array64 stJ.pTileMpCnt sbJ.tileMpCntWs ⋆ RfinSh

private theorem cdt_fin_dlo_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hAddLo : Γ.Has "f64_add_lo" f64AddLoSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    {stPtr tolBit tBV conj2 bonus2 lc md : BitVec 64}
    {P : UnifiedProb} {lam0 : RVec P.p} {compId : Fin P.p → Nat}
    {st0 stJ : BwenL0C1StateStruct} {sb0 sbJ : L0C1Bufs}
    {tileLeaves : List (L0C1TileLeaf P.p)} {RfinSh : Mem 64 → Prop} {mT : Mem 64}
    {Jt : Cont [i64]} {C : RVec P.p}
    (hValid : L0C1ValidProb P lam0 st0.flags st0.nComps.toNat compId)
    (hStrEq : st0.stride.toNat = bwenAlign8 P.p)
    (htolF : f64IsFinite tolBit = true)
    (hTileM : TileBufMatches P.n P.p st0.stride.toNat sb0 st0.tileCnt.toNat tileLeaves)
    (hLeafOk : let pool := decodePool P.p sb0.poolPHiWs sb0.poolBetaWs st0.poolLen.toNat
      ∀ lf ∈ tileLeaves,
        L0C1NodeWf st0.flags compId lf.nd ∧ L0C1TileLeafValid st0.poolM.toNat st0.cardK.toNat pool
          lf)
    (_hPtJ : L0C1PtEq stJ st0) (_htcJ : stJ.tileCnt = st0.tileCnt)
    (hTaJ : sbJ.tileAssignBs = sb0.tileAssignBs) (hTuJ : sbJ.tileU64Ws = sb0.tileU64Ws)
    (hTfKeep0 : ∀ t < st0.tileCnt.toNat,
      sbJ.tileF64Ws.getD t 0#64 = sb0.tileF64Ws.getD t 0#64 ∧
      sbJ.tileF64Ws.getD (16 + t) 0#64 = sb0.tileF64Ws.getD (16 + t) 0#64)
    (hWfJ : L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sbJ)
    (hmT : cdtFinMem stPtr stJ sbJ stJ.cert.err_code lc md RfinSh mT)
    (htLt : tBV.toNat < st0.tileCnt.toNat) (ht16 : tBV.toNat < l0c1TileB)
    (ht1 : (tBV + 1#64).toNat = tBV.toNat + 1)
    (hlcEq : lc.toNat = st0.leavesChecked.toNat + tBV.toNat)
    (hlcInc : (lc + 1#64).toNat = lc.toNat + 1)
    (hDoneOk : ∀ (k : Nat) (hk : k < tileLeaves.length), k < tBV.toNat →
      let lf := tileLeaves[k]'hk
      ∀ β : RVec P.p, L0C1Feas P st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) compId β →
        L0C1NodeConsistent lf.nd β →
        lf.cut - unifiedL0Obj P lam0 β ≤ f64ValRat tolBit)
    (hdfLe : f64ValRat (sbJ.tileF64Ws.getD (32 + tBV.toNat) 0#64) ≤
      dot P.y (fun i : Fin P.n => f64ValRat (sbJ.tileThetaWs.getD (tBV.toNat * P.n + i.val) 0#64)) -
        (1 / 2) * normSq (fun i : Fin P.n => f64ValRat (sbJ.tileThetaWs.getD (tBV.toNat * P.n +
          i.val) 0#64)))
    (hflLe : f64ValRat (sbJ.tileF64Ws.getD (64 + tBV.toNat) 0#64) ≤
      rangeSum 0 P.p (fun k => if (decodeL0C1Node P.p (bwenAlign8 P.p) sbJ.tileAssignBs
        (sbJ.tileU64Ws.drop 16) tBV.toNat).raw k = 2#8 then lam0 k else 0))
    (hC : ∀ j : Fin P.p, j.val < P.p →
      (decodeL0C1Node P.p (bwenAlign8 P.p) sbJ.tileAssignBs (sbJ.tileU64Ws.drop 16) tBV.toNat).raw j
        ≠ 1#8 →
      ∀ z : Rat, loSat (P.lo j) z → hiSat (P.hi j) z →
        P.xtVec (fun i => f64ValRat (sbJ.tileThetaWs.getD (tBV.toNat * P.n + i.val) 0#64)) j * z ≤
          P.penCoord j z + C j)
    (hmode :
      let nd := decodeL0C1Node P.p (bwenAlign8 P.p) sbJ.tileAssignBs
        (sbJ.tileU64Ws.drop 16) tBV.toNat
      let mu := f64ValRat (sbJ.tileF64Ws.getD tBV.toNat 0#64)
      let k1 := (sbJ.tileU64Ws.getD tBV.toNat 0#64).toNat
      if l0c1HasCompDist st0.flags then
        ((st0.cardK.toNat - k1 : Nat) : Rat) * mu +
          rangeSum 0 P.p (fun k => if nd.raw k = 2#8 then C k else 0) ≤
          f64ValRat (sbJ.tileF64Ws.getD (80 + tBV.toNat) 0#64) ∧
        ∀ c, c < st0.nComps.toNat →
          f64IsFinite (sbJ.tileClGWs.getD (tBV.toNat * P.p + c) 0#64) = true ∧
          0 ≤ f64ValRat (sbJ.tileClGWs.getD (tBV.toNat * P.p + c) 0#64) ∧
          ∀ k : Fin P.p, k.val < P.p → compId k = c → nd.raw k = 0#8 →
            C k - lam0 k - mu ≤ f64ValRat (sbJ.tileClGWs.getD (tBV.toNat * P.p + c) 0#64)
      else
        ((st0.cardK.toNat - k1 : Nat) : Rat) * mu +
          rangeSum 0 P.p (fun k =>
            if nd.raw k = 1#8 then 0
            else if nd.raw k = 2#8 then C k
            else max 0 (C k - lam0 k - mu)) ≤
          f64ValRat (sbJ.tileF64Ws.getD (80 + tBV.toNat) 0#64))
    (hMpFinal : let htLen : tBV.toNat < tileLeaves.length := by rw [hTileM.2.1]; exact htLt
      let lf := tileLeaves[tBV.toNat]'htLen
      let mpMaxFn : Fin 64 → Rat := fun g => f64ValRat (sbJ.tileMpMaxWs.getD (tBV.toNat * 64 +
        g.val) 0#64)
      ∀ g : Fin 64, bit64Test lf.nd.mm g.val = true →
        ∀ j : Fin P.p, lf.nd.raw j = BitVec.ofNat 8 (3 + g.val) → C j - lam0 j ≤ mpMaxFn g)
    (hBn2 : let htLen : tBV.toNat < tileLeaves.length := by rw [hTileM.2.1]; exact htLt
      let lf := tileLeaves[tBV.toNat]'htLen
      let mpMaxFn : Fin 64 → Rat := fun g => f64ValRat (sbJ.tileMpMaxWs.getD (tBV.toNat * 64 +
        g.val) 0#64)
      f64IsFinite bonus2 = true → f64ValRat bonus2 ≤
        finSum (fun g : Fin 64 => if bit64Test lf.nd.mm g.val then max 0 (lf.mu -
          mpMaxFn g) else 0))
    (hCh2 : let htLen : tBV.toNat < tileLeaves.length := by rw [hTileM.2.1]; exact htLt
      let lf := tileLeaves[tBV.toNat]'htLen
      let clGFn : Nat → Rat := fun c => f64ValRat (sbJ.tileClGWs.getD (tBV.toNat * P.p + c) 0#64)
      let mpMaxFn : Fin 64 → Rat := fun g => f64ValRat (sbJ.tileMpMaxWs.getD (tBV.toNat * 64 +
        g.val) 0#64)
      let baseConj : Rat :=
        ((st0.cardK.toNat - lf.k1 : Nat) : Rat) * lf.mu +
        if l0c1HasCompDist st0.flags then
          finSum (fun k : Fin P.p => if lf.nd.raw k = 2#8 then C k else 0) +
          finSum (fun c : Fin st0.nComps.toNat => clGFn c.val)
        else
          finSum (fun k : Fin P.p =>
            if lf.nd.raw k = 1#8 then 0
            else if lf.nd.raw k = 2#8 then C k
            else max 0 (C k - lam0 k - lf.mu))
      f64IsFinite conj2 = true →
        baseConj + (if l0c1HasCompDist st0.flags then
          finSum (fun g : Fin 64 => if bit64Test lf.nd.mm g.val then max 0 (mpMaxFn g -
            lf.mu) else 0)
        else 0) ≤ f64ValRat conj2)
    (hErrFin : ∀ (ec lc' md' : BitVec 64) (m' : Mem 64),
      (cdtStCells stPtr stJ ec stJ.tileCnt lc' md' ⋆
        array64 stJ.pTileF64 sbJ.tileF64Ws ⋆ array64 stJ.pTileU64 sbJ.tileU64Ws ⋆
        array64 stJ.pTileClG sbJ.tileClGWs ⋆ array64 stJ.pTileMpMax sbJ.tileMpMaxWs ⋆
        array64 stJ.pTileMpCnt sbJ.tileMpCntWs ⋆ RfinSh) m' →
      Q (false, ()) m')
    (iht : ∀ (ys : BitVec 64 × PUnit) (m' : Mem 64),
      st0.tileCnt.toNat - ys.1.toNat < st0.tileCnt.toNat - tBV.toNat →
      (∃ (lc' md' : BitVec 64),
        (cdtStCells stPtr stJ stJ.cert.err_code stJ.tileCnt lc' md' ⋆
          array64 stJ.pTileF64 sbJ.tileF64Ws ⋆ array64 stJ.pTileU64 sbJ.tileU64Ws ⋆
          array64 stJ.pTileClG sbJ.tileClGWs ⋆ array64 stJ.pTileMpMax sbJ.tileMpMaxWs ⋆
          array64 stJ.pTileMpCnt sbJ.tileMpCntWs ⋆ RfinSh) m' ∧
        ys.1.toNat ≤ st0.tileCnt.toNat ∧
        lc'.toNat = st0.leavesChecked.toNat + ys.1.toNat ∧
        ∀ (k : Nat) (hk : k < tileLeaves.length), k < ys.1.toNat →
          let lf := tileLeaves[k]'hk
          ∀ β : RVec P.p, L0C1Feas P st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) compId β →
            L0C1NodeConsistent lf.nd β →
            lf.cut - unifiedL0Obj P lam0 β ≤ f64ValRat tolBit) →
      Jt ys m') :
    wp Γ Q X (cdtFinDLoSub stPtr tolBit stJ.pTileF64 (Jt, ()) tBV conj2 bonus2) mT := by
  unfold cdtFinDLoSub
  have ht16' : tBV.toNat < 16 := ht16
  have htLen : tBV.toNat < tileLeaves.length := by rw [hTileM.2.1]; exact htLt
  let lf := tileLeaves[tBV.toNat]'htLen
  have hlfMatch := hTileM.2.2 tBV.toNat htLen
  have hlfOk := hLeafOk lf (List.getElem_mem htLen)
  have hndEq : lf.nd = decodeL0C1Node P.p (bwenAlign8 P.p) sbJ.tileAssignBs (sbJ.tileU64Ws.drop 16)
    tBV.toNat := by
    rw [hTaJ, hTuJ, ← hStrEq]; exact hlfMatch.1
  have hmuEq : lf.mu = f64ValRat (sbJ.tileF64Ws.getD tBV.toNat 0#64) := by
    rw [(hTfKeep0 tBV.toNat htLt).1]; exact hlfMatch.2.2.1
  have hcutEq : lf.cut = f64ValRat (sbJ.tileF64Ws.getD (16 + tBV.toNat) 0#64) := by
    rw [(hTfKeep0 tBV.toNat htLt).2]; exact hlfMatch.2.2.2.2.1
  have htfL : sbJ.tileF64Ws.length = 128 := hWfJ.2.2.2.2.2.2.2.2.2.1
  let clGFn : Nat → Rat := fun c => f64ValRat (sbJ.tileClGWs.getD (tBV.toNat * P.p + c) 0#64)
  let mpMaxFn : Fin 64 → Rat := fun g => f64ValRat (sbJ.tileMpMaxWs.getD (tBV.toNat * 64 +
    g.val) 0#64)
  let baseConj : Rat :=
    ((st0.cardK.toNat - lf.k1 : Nat) : Rat) * lf.mu +
    if l0c1HasCompDist st0.flags then
      finSum (fun k : Fin P.p => if lf.nd.raw k = 2#8 then C k else 0) +
      finSum (fun c : Fin st0.nComps.toNat => clGFn c.val)
    else
      finSum (fun k : Fin P.p =>
        if lf.nd.raw k = 1#8 then 0
        else if lf.nd.raw k = 2#8 then C k
        else max 0 (C k - lam0 k - lf.mu))
  sym =>
    fsteps_nogrp
    fcall hAddLo; rename_i flBn hFlBn
    fcall hAddLo; rename_i dfFlBn hDfFlBn
    fcall hSubLo; rename_i dLo hDLo
    fsteps_nogrp
    fcall hSubHi; rename_i gapHi hGapHi
    fsteps_nogrp; fstep; ftactic =>
      have hJe : J () mT := by
        apply hJ () mT; sym => fsteps_nogrp; tactic => exact hErrFin 6#64 lc md _ (by framecalc)
      clear hJ
      sym => fsteps_nogrp; ftactic =>
        have hdLoF : f64IsFinite dLo = true := (f64IsFinite_iff_expMask dLo).mpr (by assumption)
        have hgapF : f64IsFinite gapHi = true := (f64IsFinite_iff_expMask gapHi).mpr (by assumption)
        have hgapLeTol : f64ValRat gapHi ≤ f64ValRat tolBit :=
          (fcmpLeaf_eq_rat_le hgapF htolF).mp (by assumption)
        obtain ⟨hDfFlBnF, hCh2F, hdLoLe⟩ := hDLo hdLoF
        obtain ⟨_, hFlBnF, hDfLe⟩ := hDfFlBn hDfFlBnF
        obtain ⟨_, hBn2F, hFlBnLe⟩ := hFlBn hFlBnF
        obtain ⟨_, _, hGapGe⟩ := hGapHi hgapF
        have h32Lt : tBV.toNat + 32 < sbJ.tileF64Ws.length := htfL ▸ n_tadd_lt128 ht16' rfl
        have h64Lt : tBV.toNat + 64 < sbJ.tileF64Ws.length := htfL ▸ n_tadd_lt128 ht16' rfl
        have h16Lt : tBV.toNat + 16 < sbJ.tileF64Ws.length := htfL ▸ n_tadd_lt128 ht16' rfl
        have h32 := getElem_eq_getD sbJ.tileF64Ws 0#64 h32Lt (Nat.add_comm _ 32)
        have h64 := getElem_eq_getD sbJ.tileF64Ws 0#64 h64Lt (Nat.add_comm _ 64)
        have h16 := getElem_eq_getD sbJ.tileF64Ws 0#64 h16Lt (Nat.add_comm _ 16)
        rw [h32] at hDfLe; rw [h64] at hFlBnLe; rw [h16] at hGapGe
        have hLeafSound : ∀ β : RVec P.p,
            L0C1Feas P st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) compId β →
            L0C1NodeConsistent lf.nd β →
            lf.cut - unifiedL0Obj P lam0 β ≤ f64ValRat tolBit := by
          refine check_dual_leaf_sound (θ := fun i =>
            f64ValRat (sbJ.tileThetaWs.getD (tBV.toNat * P.n + i.val) 0#64))
            (C := C) (clG := clGFn) (mpMax := mpMaxFn)
            hValid hlfOk.1 hlfOk.2.1 hlfOk.2.2.1 hlfOk.2.2.2.1 hcutEq
            (fun j hne => hC j j.isLt (by rw [← hndEq]; exact hne))
            hdfLe (by rw [rangeSum_eq_finSum, ← hndEq] at hflLe; exact hflLe)
            hMpFinal
            (fun hcd c hc => by
              rw [ite_eq_left hcd] at hmode
              exact ⟨(hmode.2 c hc).2.1, fun j hcj hr0 =>
                by rw [hmuEq]; exact (hmode.2 c hc).2.2 j j.isLt hcj (by rw [← hndEq]; exact hr0)⟩)
            (hBn2 hBn2F)
            (by
              have h := hCh2 hCh2F; dsimp only [baseConj] at h
              by_cases hcd : l0c1HasCompDist st0.flags = true
              · simp only [hcd, ↓reduceIte] at h ⊢; rwa [Rat.add_assoc] at h
              · simp only [hcd, Bool.false_eq_true, ↓reduceIte, Rat.add_zero] at h ⊢; exact h)
            (Rat.le_trans hdLoLe (by
              have h1 : f64ValRat dfFlBn ≤ f64ValRat (sbJ.tileF64Ws.getD (32 + tBV.toNat) 0#64) +
                  (f64ValRat (sbJ.tileF64Ws.getD (64 + tBV.toNat) 0#64) + f64ValRat bonus2) :=
                Rat.le_trans hDfLe (Rat.add_le_add_left.mpr hFlBnLe)
              rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]
              exact Rat.add_le_add_right.mpr h1))
            hGapGe hgapLeTol
        have ht1' : (tBV + 1).toNat = tBV.toNat + 1 := ht1
        sym =>
          fsteps_nogrp; fstep
          ftactic =>
            have hJnext : ∀ (md' : BitVec 64) (m' : Mem 64),
                (cdtStCells stPtr stJ stJ.cert.err_code stJ.tileCnt lc md' ⋆
                  array64 stJ.pTileF64 sbJ.tileF64Ws ⋆ array64 stJ.pTileU64 sbJ.tileU64Ws ⋆
                  array64 stJ.pTileClG sbJ.tileClGWs ⋆ array64 stJ.pTileMpMax sbJ.tileMpMaxWs ⋆
                  array64 stJ.pTileMpCnt sbJ.tileMpCntWs ⋆ RfinSh) m' →
                J () m' := by
              intro md' m' hm'
              apply hJ () m'
              sym =>
                fsteps_nogrp
                · tactic => rw [ht1']; exact n_sub_lt htLt
                · tactic =>
                    exact ⟨lc + 1#64, md', by framecalc, ht1'.symm ▸ htLt,
                     by rw [hlcInc, ht1', hlcEq, Nat.add_assoc],
                     fun k hk hktLt => by
                       rw [ht1'] at hktLt
                       by_cases hkt : k = tBV.toNat
                       · subst hkt; exact hLeafSound
                       · exact hDoneOk k hk (n_lt_succ_ne hktLt hkt)⟩
            clear hJ
            sym =>
              fsteps_nogrp; fstep
              ftactic =>
                have hJset : J () mT := by
                  apply hJ () mT; sym => fsteps_nogrp; tactic =>
                    exact hJnext dLo _ (by framecalc)
                clear hJ
                sym =>
                  fsteps_nogrp
                  tactic => exact hJnext md mT hmT

private theorem cdt_mm_step_bn_lt {gN : Nat} {mm : BitVec 64} {mu : Rat}
    {mpMaxFn : Fin 64 → Rat} {bnG bg bnN : BitVec 64}
    (hgLt : gN < 64) (hbtT : bit64Test mm gN = true)
    (hmgLt : mpMaxFn ⟨gN, hgLt⟩ < mu) (hbgLe : f64ValRat bg ≤ mu - mpMaxFn ⟨gN, hgLt⟩)
    (hBnG : f64IsFinite bnG = true → f64ValRat bnG ≤
      finSum (fun g : Fin 64 => if g.val < gN then
        (if bit64Test mm g.val then max 0 (mu - mpMaxFn g) else 0) else 0))
    (hBnN : f64IsFinite bnN = true → f64IsFinite bnG = true ∧
      f64IsFinite bg = true ∧ f64ValRat bnN ≤ f64ValRat bnG + f64ValRat bg)
    (hN : f64IsFinite bnN = true) :
    f64ValRat bnN ≤ finSum (fun g : Fin 64 => if g.val < gN + 1 then
      (if bit64Test mm g.val then max 0 (mu - mpMaxFn g) else 0) else 0) := by
  have hmaxLt : max (0 : Rat) (mu - mpMaxFn ⟨gN, hgLt⟩) = mu - mpMaxFn ⟨gN, hgLt⟩ :=
    rat_max_eq_right (rat_sub_nonneg (Rat.le_of_lt hmgLt))
  obtain ⟨hBF, _, hAdd⟩ := hBnN hN
  rw [finSum_fin64_step hgLt]; simp only [hbtT, ↓reduceIte, hmaxLt]
  exact Rat.le_trans hAdd (r_add (hBnG hBF) hbgLe)

private theorem cdt_mm_step_bn_zero {gN : Nat} {mm : BitVec 64} {mu : Rat}
    {mpMaxFn : Fin 64 → Rat} {bnG : BitVec 64}
    (hgLt : gN < 64) (hbtT : bit64Test mm gN = true)
    (hmgGe : mu ≤ mpMaxFn ⟨gN, hgLt⟩)
    (hBnG : f64IsFinite bnG = true → f64ValRat bnG ≤
      finSum (fun g : Fin 64 => if g.val < gN then
        (if bit64Test mm g.val then max 0 (mu - mpMaxFn g) else 0) else 0))
    (hBF : f64IsFinite bnG = true) :
    f64ValRat bnG ≤ finSum (fun g : Fin 64 => if g.val < gN + 1 then
      (if bit64Test mm g.val then max 0 (mu - mpMaxFn g) else 0) else 0) := by
  have hmax0 : max (0 : Rat) (mu - mpMaxFn ⟨gN, hgLt⟩) = 0 :=
    rat_max_eq_left (rat_sub_nonpos hmgGe)
  rw [finSum_fin64_step hgLt]; simp only [hbtT, ↓reduceIte, hmax0, Rat.add_zero]
  exact hBnG hBF

private theorem cdt_mm_step_ch_zero {gN : Nat} {mm flags : BitVec 64} {bc mu : Rat}
    {mpMaxFn : Fin 64 → Rat} {chG : BitVec 64}
    (hgLt : gN < 64) (hbtT : bit64Test mm gN = true)
    (hmgLe : l0c1HasCompDist flags = true → mpMaxFn ⟨gN, hgLt⟩ ≤ mu)
    (hChG : f64IsFinite chG = true → bc + (if l0c1HasCompDist flags then
      finSum (fun g : Fin 64 => if g.val < gN then
        (if bit64Test mm g.val then max 0 (mpMaxFn g - mu) else 0) else 0) else 0) ≤
      f64ValRat chG)
    (hCF : f64IsFinite chG = true) :
    bc + (if l0c1HasCompDist flags then
      finSum (fun g : Fin 64 => if g.val < gN + 1 then
        (if bit64Test mm g.val then max 0 (mpMaxFn g - mu) else 0) else 0) else 0) ≤
      f64ValRat chG := by
  have hp := hChG hCF
  by_cases hcd : l0c1HasCompDist flags = true
  · have hmax0 : max (0 : Rat) (mpMaxFn ⟨gN, hgLt⟩ - mu) = 0 :=
      rat_max_eq_left (rat_sub_nonpos (hmgLe hcd))
    simp only [hcd, ↓reduceIte] at hp ⊢
    rw [finSum_fin64_step hgLt]; simp only [hbtT, ↓reduceIte, hmax0, Rat.add_zero]; exact hp
  · simp only [Bool.eq_false_iff.mpr hcd, Bool.false_eq_true, ↓reduceIte] at hp ⊢; exact hp

private theorem cdt_mm_step_ch_gt {gN : Nat} {mm flags : BitVec 64} {bc mu : Rat}
    {mpMaxFn : Fin 64 → Rat} {chG eg chN : BitVec 64}
    (hgLt : gN < 64) (hbtT : bit64Test mm gN = true)
    (hmgGt : mu < mpMaxFn ⟨gN, hgLt⟩) (hegGe : mpMaxFn ⟨gN, hgLt⟩ - mu ≤ f64ValRat eg)
    (hChG : f64IsFinite chG = true → bc + (if l0c1HasCompDist flags then
      finSum (fun g : Fin 64 => if g.val < gN then
        (if bit64Test mm g.val then max 0 (mpMaxFn g - mu) else 0) else 0) else 0) ≤
      f64ValRat chG)
    (hChN : f64IsFinite chN = true → f64IsFinite chG = true ∧
      f64IsFinite eg = true ∧ f64ValRat chG + f64ValRat eg ≤ f64ValRat chN)
    (hN : f64IsFinite chN = true) :
    bc + (if l0c1HasCompDist flags then
      finSum (fun g : Fin 64 => if g.val < gN + 1 then
        (if bit64Test mm g.val then max 0 (mpMaxFn g - mu) else 0) else 0) else 0) ≤
      f64ValRat chN := by
  have hmaxGt : max (0 : Rat) (mpMaxFn ⟨gN, hgLt⟩ - mu) = mpMaxFn ⟨gN, hgLt⟩ - mu :=
    rat_max_eq_right (rat_sub_nonneg (Rat.le_of_lt hmgGt))
  obtain ⟨hCF, _, hAdd⟩ := hChN hN
  have hp := hChG hCF
  by_cases hcd : l0c1HasCompDist flags = true
  · simp only [hcd, ↓reduceIte] at hp ⊢
    rw [finSum_fin64_step hgLt]; simp only [hbtT, ↓reduceIte, hmaxGt]
    rw [← Rat.add_assoc]; exact Rat.le_trans (r_add hp hegGe) hAdd
  · simp only [Bool.eq_false_iff.mpr hcd, Bool.false_eq_true, ↓reduceIte, Rat.add_zero] at hp ⊢
    have hegPos : 0 ≤ f64ValRat eg := Rat.le_trans (rat_sub_nonneg (Rat.le_of_lt hmgGt)) hegGe
    exact Rat.le_trans hp (Rat.le_trans (r_le_add_r hegPos) hAdd)

private theorem cdt_mm_zero_inv {p : Nat} {nd : L0C1Node p} {flags : BitVec 64}
    {C lam0 : RVec p} {bc mu : Rat} {mpMaxFn : Fin 64 → Rat} {bn0 conj1 : BitVec 64}
    (hmm0 : nd.mm = 0#64) (hbn0 : f64ValRat bn0 = 0)
    (hConj1 : f64IsFinite conj1 = true → bc ≤ f64ValRat conj1) :
    (∀ g : Fin 64, bit64Test nd.mm g.val = true →
      ∀ j : Fin p, nd.raw j = BitVec.ofNat 8 (3 + g.val) → C j - lam0 j ≤ mpMaxFn g) ∧
    (f64IsFinite bn0 = true → f64ValRat bn0 ≤
      finSum (fun g : Fin 64 => if bit64Test nd.mm g.val then max 0 (mu - mpMaxFn g) else 0)) ∧
    (f64IsFinite conj1 = true → bc + (if l0c1HasCompDist flags then
      finSum (fun g : Fin 64 => if bit64Test nd.mm g.val then max 0 (mpMaxFn g - mu) else 0)
      else 0) ≤ f64ValRat conj1) := by
  have hbtAllF : ∀ g : Fin 64, bit64Test nd.mm g.val = false := fun g =>
    Bool.eq_false_iff.mpr fun h => by rw [bit64Test_eq_true, hmm0] at h; simp at h
  have hz1 : finSum (fun g : Fin 64 =>
      if bit64Test nd.mm g.val then max 0 (mu - mpMaxFn g) else 0) = 0 := by
    have h : (fun g : Fin 64 =>
        if bit64Test nd.mm g.val then max 0 (mu - mpMaxFn g) else 0) = fun _ => 0 :=
      funext fun g => by simp [hbtAllF g]
    rw [h]; exact finSum_zero
  have hz2 : finSum (fun g : Fin 64 =>
      if bit64Test nd.mm g.val then max 0 (mpMaxFn g - mu) else 0) = 0 := by
    have h : (fun g : Fin 64 =>
        if bit64Test nd.mm g.val then max 0 (mpMaxFn g - mu) else 0) = fun _ => 0 :=
      funext fun g => by simp [hbtAllF g]
    rw [h]; exact finSum_zero
  exact ⟨(fun g hbt => by rw [hbtAllF g] at hbt; cases hbt),
    (fun _ => by rw [hz1, hbn0]; exact Rat.le_refl),
    (fun hF => by rw [hz2]; split <;> (rw [Rat.add_zero]; exact hConj1 hF))⟩

private theorem cdt_mm_lt_of_cmp {mpm mu : BitVec 64} {muR : Rat}
    (hmgF : f64IsFinite mpm = true) (hmuF : f64IsFinite mu = true) (hmuEq : muR = f64ValRat mu)
    (hlt : fcmpLeaf .lt .d mpm mu = true) : f64ValRat mpm < muR := by
  rw [hmuEq]; exact (fcmpLeaf_eq_rat_lt hmgF hmuF).mp hlt

private theorem cdt_mm_gt_of_cmp {mpm mu : BitVec 64} {muR : Rat}
    (hmgF : f64IsFinite mpm = true) (hmuF : f64IsFinite mu = true) (hmuEq : muR = f64ValRat mu)
    (hgt : fcmpLeaf .gt .d mpm mu = true) : muR < f64ValRat mpm := by
  rw [hmuEq]; exact (fcmpLeaf_eq_rat_gt hmgF hmuF).mp hgt

private theorem cdt_mm_ge_of_cmp_false {mpm mu : BitVec 64} {muR : Rat}
    (hmgF : f64IsFinite mpm = true) (hmuF : f64IsFinite mu = true) (hmuEq : muR = f64ValRat mu)
    (hf : fcmpLeaf .lt .d mpm mu = false) : muR ≤ f64ValRat mpm := by
  rw [hmuEq]; refine Classical.byContradiction fun h => ?_
  rw [(fcmpLeaf_eq_rat_lt hmgF hmuF).mpr (Rat.not_le.mp h)] at hf; cases hf

private theorem cdt_mm_le_of_cmp_false {mpm mu : BitVec 64} {muR : Rat}
    (hmgF : f64IsFinite mpm = true) (hmuF : f64IsFinite mu = true) (hmuEq : muR = f64ValRat mu)
    (hf : fcmpLeaf .gt .d mpm mu = false) : f64ValRat mpm ≤ muR := by
  rw [hmuEq]; refine Classical.byContradiction fun h => ?_
  rw [(fcmpLeaf_eq_rat_gt hmgF hmuF).mpr (Rat.not_le.mp h)] at hf; cases hf

private theorem cdt_fin_mm_loop_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hAddLo : Γ.Has "f64_add_lo" f64AddLoSpec)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hSubHiPos : Γ.Has "f64_sub_hi" f64SubHiPosSpec)
    {stPtr tBV conj1 lc md : BitVec 64} {compDB : Bool}
    {P : UnifiedProb} {lam0 : RVec P.p} {C : RVec P.p} {bc : Rat}
    {st0 stJ : BwenL0C1StateStruct} {sbJ : L0C1Bufs}
    {lf : L0C1TileLeaf P.p} {RfinSh : Mem 64 → Prop} {mT : Mem 64}
    {Jm : Cont [f64, f64]}
    (hCompD : compDB = l0c1HasCompDist st0.flags)
    (htfL : sbJ.tileF64Ws.length = 128) (htuL : sbJ.tileU64Ws.length = 32)
    (hmmaxL' : sbJ.tileMpMaxWs.length = 1024) (hmcntL' : sbJ.tileMpCntWs.length = 1024)
    (ht16 : tBV.toNat < l0c1TileB) (ht16' : tBV.toNat < 16)
    (hndEq : lf.nd = decodeL0C1Node P.p (bwenAlign8 P.p) sbJ.tileAssignBs
      (sbJ.tileU64Ws.drop 16) tBV.toNat)
    (hmuEq : lf.mu = f64ValRat (sbJ.tileF64Ws.getD tBV.toNat 0#64))
    (hmuF : f64IsFinite (sbJ.tileF64Ws.getD tBV.toNat 0#64) = true)
    (hmmEq : sbJ.tileU64Ws.getD (16 + tBV.toNat) 0#64 = lf.nd.mm)
    (hbn0 : f64ValRat (sbJ.tileF64Ws.getD (96 + tBV.toNat) 0#64) = 0)
    (hConj1' : f64IsFinite conj1 = true → bc ≤ f64ValRat conj1)
    (hmp' :
      let nd := decodeL0C1Node P.p (bwenAlign8 P.p) sbJ.tileAssignBs
        (sbJ.tileU64Ws.drop 16) tBV.toNat
      ∀ g : Fin 64,
        let slot := tBV.toNat * 64 + g.val
        let cntG := (sbJ.tileMpCntWs.getD slot 0#64).toNat
        cntG = finCount (fun k : Fin P.p =>
          decide (k.val < P.p) && (nd.raw k == BitVec.ofNat 8 (3 + g.val))) ∧
        (0 < cntG →
          f64IsFinite (sbJ.tileMpMaxWs.getD slot 0#64) = true ∧
          ∀ k : Fin P.p, k.val < P.p → nd.raw k = BitVec.ofNat 8 (3 + g.val) →
            C k - lam0 k ≤ f64ValRat (sbJ.tileMpMaxWs.getD slot 0#64)))
    (hmT : (cdtStCells stPtr stJ stJ.cert.err_code stJ.tileCnt lc md ⋆
      array64 stJ.pTileF64 sbJ.tileF64Ws ⋆ array64 stJ.pTileU64 sbJ.tileU64Ws ⋆
      array64 stJ.pTileClG sbJ.tileClGWs ⋆ array64 stJ.pTileMpMax sbJ.tileMpMaxWs ⋆
      array64 stJ.pTileMpCnt sbJ.tileMpCntWs ⋆ RfinSh) mT)
    (hErrFin : ∀ (ec lc' md' : BitVec 64) (m' : Mem 64),
      (cdtStCells stPtr stJ ec stJ.tileCnt lc' md' ⋆
        array64 stJ.pTileF64 sbJ.tileF64Ws ⋆ array64 stJ.pTileU64 sbJ.tileU64Ws ⋆
        array64 stJ.pTileClG sbJ.tileClGWs ⋆ array64 stJ.pTileMpMax sbJ.tileMpMaxWs ⋆
        array64 stJ.pTileMpCnt sbJ.tileMpCntWs ⋆ RfinSh) m' → Q (false, ()) m')
    (hJm : ∀ ys : BitVec 64 × BitVec 64 × PUnit,
      let mpMaxFn : Fin 64 → Rat := fun g =>
        f64ValRat (sbJ.tileMpMaxWs.getD (tBV.toNat * 64 + g.val) 0#64)
      ((∀ g : Fin 64, bit64Test lf.nd.mm g.val = true →
          ∀ j : Fin P.p, lf.nd.raw j = BitVec.ofNat 8 (3 + g.val) →
            C j - lam0 j ≤ mpMaxFn g) ∧
        (f64IsFinite ys.2.1 = true → f64ValRat ys.2.1 ≤
          finSum (fun g : Fin 64 => if bit64Test lf.nd.mm g.val then
            max 0 (lf.mu - mpMaxFn g) else 0)) ∧
        (f64IsFinite ys.1 = true → bc + (if l0c1HasCompDist st0.flags then
          finSum (fun g : Fin 64 => if bit64Test lf.nd.mm g.val then
            max 0 (mpMaxFn g - lf.mu) else 0) else 0) ≤ f64ValRat ys.1)) →
      Jm ys mT) :
    wp Γ Q X (cdtFinMmSub stPtr compDB tBV
      (sbJ.tileF64Ws[96 + tBV.toNat]'(htfL ▸ n_add_lt128 ht16' rfl))
      (sbJ.tileF64Ws[tBV.toNat]'(htfL ▸ Nat.lt_trans ht16' (by decide)))
      conj1 (sbJ.tileU64Ws[tBV.toNat + 16]'(htuL ▸
        Nat.lt_of_lt_of_le (Nat.add_lt_add_right ht16' 16) (by decide))) (Jm, ())) mT := by
  unfold cdtFinMmSub
  have h0BV : ((0 : BitVec 64)).toNat = 0 := rfl
  have h96Lt : 96 + tBV.toNat < sbJ.tileF64Ws.length := htfL ▸ n_add_lt128 ht16' rfl
  have ht0Lt : tBV.toNat < sbJ.tileF64Ws.length := htfL ▸ Nat.lt_trans ht16' (by decide)
  have hu16Lt : tBV.toNat + 16 < sbJ.tileU64Ws.length :=
    htuL ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_right ht16' 16) (by decide)
  let mpMaxFn : Fin 64 → Rat := fun g =>
    f64ValRat (sbJ.tileMpMaxWs.getD (tBV.toNat * 64 + g.val) 0#64)
  refine wp_loop_inv_same (ts := [f64, f64, i64])
    (fun (chG, bnG, gBV, ()) => gBV.toNat ≤ 64 ∧
      (∀ g : Fin 64, g.val < gBV.toNat → bit64Test lf.nd.mm g.val = true →
        ∀ j : Fin P.p, lf.nd.raw j = BitVec.ofNat 8 (3 + g.val) →
          C j - lam0 j ≤ mpMaxFn g) ∧
      (f64IsFinite bnG = true → f64ValRat bnG ≤
        finSum (fun g : Fin 64 => if g.val < gBV.toNat then
          (if bit64Test lf.nd.mm g.val then max 0 (lf.mu - mpMaxFn g) else 0) else 0)) ∧
      (f64IsFinite chG = true → bc + (if l0c1HasCompDist st0.flags then
        finSum (fun g : Fin 64 => if g.val < gBV.toNat then
          (if bit64Test lf.nd.mm g.val then max 0 (mpMaxFn g -
            lf.mu) else 0) else 0) else 0) ≤
        f64ValRat chG))
    (fun (_, _, gBV, ()) => 64 - gBV.toNat)
    (fun Jg hJg => by
      sym =>
        fsteps_nogrp
        tactic =>
          have hbnGet := getElem_eq_getD sbJ.tileF64Ws 0#64 h96Lt rfl
          exact ⟨fun _ hg => by simp at hg, fun _ => by
            rw [h0BV, finSum_lt_zero_eq, hbnGet, hbn0]
            exact Rat.le_refl,
            fun hF => by
              rw [h0BV, finSum_lt_zero_eq]
              split <;> (rw [Rat.add_zero]; exact hConj1' hF)⟩)
    (fun Jg (chG, bnG, gBV, ()) ⟨hgLe, hMpSo, hBnG, hChG⟩ ihg => ?_)
  clear hConj1' hbn0
  by_cases hgDone : 64 ≤ gBV.toNat
  · sym => fsteps; tactic =>
      have hgEq : gBV.toNat = 64 := Nat.le_antisymm hgLe hgDone
      refine ⟨fun g hbt => hMpSo g (hgEq.symm ▸ g.isLt) hbt,
        fun hF => by have h := hBnG hF; rwa [hgEq, finSum_lt_full_eq] at h,
        fun hF => by have h := hChG hF; rwa [hgEq, finSum_lt_full_eq] at h⟩
  · have hgLt : gBV.toNat < 64 := Nat.lt_of_not_ge hgDone
    have hg1 := bv_inc gBV hgLt (Nat.le_refl 64) rfl
    let gF : Fin 64 := ⟨gBV.toNat, hgLt⟩
    have hSlotLt : tBV.toNat * 64 + gBV.toNat < l0c1TileB * 64 := n_mul_add_lt ht16 hgLt
    have hSlotComm : 64 * tBV.toNat + gBV.toNat = tBV.toNat * 64 + gBV.toNat := by
      rw [Nat.mul_comm]
    have hSlotLt' : 64 * tBV.toNat + gBV.toNat < sbJ.tileMpCntWs.length :=
      hmcntL' ▸ hSlotComm.symm ▸ hSlotLt
    have hSlotLtM : 64 * tBV.toNat + gBV.toNat < sbJ.tileMpMaxWs.length :=
      hmmaxL' ▸ hSlotComm.symm ▸ hSlotLt
    sym =>
      fsteps_nogrp; fstep
      ftactic =>
        have hJgNext : ∀ (chN bnN : BitVec 64),
            (∀ g : Fin 64, g.val < gBV.toNat + 1 → bit64Test lf.nd.mm g.val = true →
              ∀ j : Fin P.p, lf.nd.raw j = BitVec.ofNat 8 (3 + g.val) →
                C j - lam0 j ≤ mpMaxFn g) →
            (f64IsFinite bnN = true → f64ValRat bnN ≤
              finSum (fun g : Fin 64 => if g.val < gBV.toNat + 1 then
                (if bit64Test lf.nd.mm g.val then max 0 (lf.mu -
                  mpMaxFn g) else 0) else 0)) →
            (f64IsFinite chN = true → bc + (if l0c1HasCompDist st0.flags then
              finSum (fun g : Fin 64 => if g.val < gBV.toNat + 1 then
                (if bit64Test lf.nd.mm g.val then max 0 (mpMaxFn g -
                  lf.mu) else 0) else 0) else 0) ≤
              f64ValRat chN) →
            J (chN, bnN, ()) mT := by
          intro chN bnN hMp' hBn' hCh'
          apply hJ (chN, bnN, ()) mT
          sym =>
            fsteps_nogrp
            · tactic => rw [hg1]; exact n_sub_lt hgLt
            · tactic =>
                exact ⟨hg1.symm ▸ hgLt, fun g hg => hMp' g (by rwa [hg1] at hg),
                  fun hF => by rw [hg1]; exact hBn' hF,
                  fun hF => by rw [hg1]; exact hCh' hF⟩
        clear hJ ihg hJm
        have hu16Eq := getElem_eq_getD sbJ.tileU64Ws 0#64 hu16Lt (Nat.add_comm _ 16)
        by_cases hbit0 : ((sbJ.tileU64Ws[tBV.toNat + 16]'hu16Lt >>> gBV.toNat) &&& 1#64) = 0#64
        · have hbtF : bit64Test lf.nd.mm gF.val = false := by
            refine Bool.eq_false_iff.mpr fun h => ?_
            rw [bit64Test_eq_true, ← hmmEq, ← hu16Eq] at h
            rw [hbit0] at h; cases h
          sym =>
            fsteps_nogrp
            · tactic =>
                intro g hg hbt
                by_cases hgg : g.val = gBV.toNat
                · have hgf : g = gF := Fin.ext hgg; subst hgf; rw [hbtF] at hbt; cases hbt
                · exact hMpSo g (n_lt_succ_ne hg hgg) hbt
            · tactic =>
                intro hBF; have hp := hBnG hBF
                rw [finSum_fin64_step hgLt]; simp [gF, hbtF, Rat.add_zero]; exact hp
            · tactic =>
                intro hCF; have hp := hChG hCF
                by_cases hcd : l0c1HasCompDist st0.flags = true
                · rw [ite_eq_left hcd] at hp ⊢
                  rw [finSum_fin64_step hgLt]; simp [gF, hbtF, Rat.add_zero]; exact hp
                · rw [ite_eq_right hcd] at hp ⊢; exact hp
        · have hbtT : bit64Test lf.nd.mm gF.val = true := by
            rw [bit64Test_eq_true, ← hmmEq, ← hu16Eq]
            exact bit_test_ne_zero_iff.mp hbit0
          clear hu16Eq
          sym =>
            fsteps_nogrp
            · tactic => exact hErrFin 8#64 lc md _ (by framecalc)
            · ftactic =>
                have hcntPos : 0 < (sbJ.tileMpCntWs.getD (tBV.toNat * 64 +
                  gF.val) 0#64).toNat := by
                  have hEq : sbJ.tileMpCntWs[64 * tBV.toNat + gBV.toNat]'hSlotLt' =
                      sbJ.tileMpCntWs.getD (tBV.toNat * 64 + gF.val) 0#64 :=
                    getElem_eq_getD sbJ.tileMpCntWs 0#64 hSlotLt' hSlotComm
                  rw [← hEq]; exact bv_pos_of_ne0 (by assumption)
                have hMpG : ∀ j : Fin P.p, lf.nd.raw j = BitVec.ofNat 8 (3 + gF.val) →
                  C j - lam0 j ≤ mpMaxFn gF := fun j hjr =>
                  ((hmp' gF).2 hcntPos).2 j j.isLt (by rw [← hndEq]; exact hjr)
                have hmgF : f64IsFinite (sbJ.tileMpMaxWs.getD (tBV.toNat * 64 +
                  gF.val) 0#64) = true := ((hmp' gF).2 hcntPos).1
                have hStepMp : ∀ g : Fin 64,
                  g.val < gBV.toNat + 1 → bit64Test lf.nd.mm g.val = true →
                    ∀ j : Fin P.p, lf.nd.raw j = BitVec.ofNat 8 (3 + g.val) →
                      C j - lam0 j ≤ mpMaxFn g := by
                  intro g hg hbt
                  by_cases hgg : g.val = gBV.toNat
                  · have hgf : g = gF := Fin.ext hgg; subst hgf; exact hMpG
                  · exact hMpSo g (n_lt_succ_ne hg hgg) hbt
                have hmpG := getElem_eq_getD sbJ.tileMpMaxWs 0#64 hSlotLtM hSlotComm
                have hmuG := getElem_eq_getD sbJ.tileF64Ws 0#64 ht0Lt rfl
                clear hmp' hMpSo hMpG hcntPos hndEq
                sym =>
                  fsteps
                  all_goals ftactic => try exact hErrFin _ lc md _ (by framecalc)
                  · fcall hSubLo; rename_i bg hBg
                    fsteps
                    · fcall hAddLo; rename_i bnN hBnN
                      fsteps
                      · tactic => exact hStepMp
                      · tactic =>
                          intro hN
                          have hmgLt : mpMaxFn gF < lf.mu :=
                            cdt_mm_lt_of_cmp hmgF hmuF hmuEq (by rw [← hmpG, ← hmuG]; assumption)
                          have hbgF : f64IsFinite bg = true :=
                            (f64IsFinite_iff_expMask bg).mpr (by assumption)
                          have hbgLe : f64ValRat bg ≤ lf.mu - mpMaxFn gF := by
                            have h := (hBg hbgF).2.2; rw [hmuG, hmpG, ← hmuEq] at h; exact h
                          exact cdt_mm_step_bn_lt (mpMaxFn := mpMaxFn)
                            hgLt hbtT hmgLt hbgLe hBnG hBnN hN
                      · tactic =>
                          exact cdt_mm_step_ch_zero (mpMaxFn := mpMaxFn) hgLt hbtT
                            (fun _ => Rat.le_of_lt (cdt_mm_lt_of_cmp hmgF hmuF hmuEq
                              (by rw [← hmpG, ← hmuG]; assumption))) hChG
                    · tactic => exact hStepMp
                    · tactic =>
                        intro hBF
                        rw [finSum_fin64_step hgLt]; simp only [gF, hbtT, ↓reduceIte]
                        exact Rat.le_trans (hBnG hBF) (r_le_add_r (rat_le_max_left 0 _))
                    · tactic =>
                        exact cdt_mm_step_ch_zero (mpMaxFn := mpMaxFn) hgLt hbtT
                          (fun _ => Rat.le_of_lt (cdt_mm_lt_of_cmp hmgF hmuF hmuEq
                            (by rw [← hmpG, ← hmuG]; assumption))) hChG
                    · tactic => exact hErrFin 5#64 lc md _ (by framecalc)
                  · fcall hSubHiPos; rename_i eg hEg1 hEg2
                    fsteps
                    · fcall hAddHi; rename_i chN hChN
                      fsteps
                      · tactic => exact hStepMp
                      · tactic =>
                          exact cdt_mm_step_bn_zero (mpMaxFn := mpMaxFn) hgLt hbtT
                            (Rat.le_of_lt (cdt_mm_gt_of_cmp hmgF hmuF hmuEq
                              (by rw [← hmpG, ← hmuG]; assumption))) hBnG
                      · tactic =>
                          intro hN
                          have hmgGt : lf.mu < mpMaxFn gF :=
                            cdt_mm_gt_of_cmp hmgF hmuF hmuEq (by rw [← hmpG, ← hmuG]; assumption)
                          have hegF : f64IsFinite eg = true :=
                            (f64IsFinite_iff_expMask eg).mpr (by assumption)
                          have hegGe : mpMaxFn gF - lf.mu ≤ f64ValRat eg := by
                            have h := (hEg1 hegF).2.2; rw [hmuG, hmpG, ← hmuEq] at h; exact h
                          exact cdt_mm_step_ch_gt (mpMaxFn := mpMaxFn)
                            hgLt hbtT hmgGt hegGe hChG hChN hN
                    all_goals tactic =>
                      first
                      | exact hErrFin 5#64 lc md _ (by framecalc)
                      | (have hmgGt : lf.mu < mpMaxFn gF :=
                           cdt_mm_gt_of_cmp hmgF hmuF hmuEq (by rw [← hmpG, ← hmuG]; assumption)
                         have hgt0 : fcmpLeaf .gt .d eg 0#64 = true :=
                           hEg2 (by rwa [hmpG]) (by rwa [hmuG])
                             (by rw [hmuG, hmpG, ← hmuEq]; exact hmgGt)
                         have hf : fcmpLeaf .gt .d eg 0#64 = false := by assumption
                         rw [hgt0] at hf; cases hf)
                  all_goals tactic =>
                    have hmgGe : lf.mu ≤ mpMaxFn gF :=
                      cdt_mm_ge_of_cmp_false hmgF hmuF hmuEq (by rw [← hmpG, ← hmuG]; assumption)
                    first
                    | exact hStepMp
                    | (intro (hBF : f64IsFinite bnG = true)
                       exact cdt_mm_step_bn_zero (mpMaxFn := mpMaxFn) hgLt hbtT hmgGe hBnG hBF)
                    | (intro (hCF : f64IsFinite chG = true)
                       refine cdt_mm_step_ch_zero (mpMaxFn := mpMaxFn)
                         hgLt hbtT (fun hcd => ?_) hChG hCF
                       exact cdt_mm_le_of_cmp_false hmgF hmuF hmuEq (by
                         rw [← hmpG, ← hmuG]
                         first
                         | assumption
                         | (have h0 : compDB = false := by assumption
                            exfalso; rw [← hCompD, h0] at hcd; cases hcd)))
            all_goals tactic =>
              first
              | exact hErrFin _ lc md _ (by framecalc)
              | exact absurd (by assumption) hbit0

private theorem cdt_fin_tail_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hAddLo : Γ.Has "f64_add_lo" f64AddLoSpec)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hSubHiPos : Γ.Has "f64_sub_hi" f64SubHiPosSpec)
    {stPtr tolBit tBV bonus0 mu0 conj1 lc md : BitVec 64} {compDB : Bool}
    {P : UnifiedProb} {lam0 : RVec P.p} {compId : Fin P.p → Nat}
    {st0 stJ : BwenL0C1StateStruct} {sb0 sbJ : L0C1Bufs}
    {tileLeaves : List (L0C1TileLeaf P.p)} {RfinSh : Mem 64 → Prop} {mT : Mem 64}
    {Jt : Cont [i64]}
    {C : RVec P.p}
    (hValid : L0C1ValidProb P lam0 st0.flags st0.nComps.toNat compId)
    (hStrEq : st0.stride.toNat = bwenAlign8 P.p)
    (htolF : f64IsFinite tolBit = true)
    (hCompD : compDB = l0c1HasCompDist st0.flags)
    (hTileM : TileBufMatches P.n P.p st0.stride.toNat sb0 st0.tileCnt.toNat tileLeaves)
    (hLeafOk : let pool := decodePool P.p sb0.poolPHiWs sb0.poolBetaWs st0.poolLen.toNat
      ∀ lf ∈ tileLeaves,
        L0C1NodeWf st0.flags compId lf.nd ∧ L0C1TileLeafValid st0.poolM.toNat st0.cardK.toNat pool
          lf)
    (_hPtJ : L0C1PtEq stJ st0) (_htcJ : stJ.tileCnt = st0.tileCnt)
    (hTaJ : sbJ.tileAssignBs = sb0.tileAssignBs) (hTuJ : sbJ.tileU64Ws = sb0.tileU64Ws)
    (hTfKeep0 : ∀ t < st0.tileCnt.toNat,
      sbJ.tileF64Ws.getD t 0#64 = sb0.tileF64Ws.getD t 0#64 ∧
      sbJ.tileF64Ws.getD (16 + t) 0#64 = sb0.tileF64Ws.getD (16 + t) 0#64)
    (hWfJ : L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sbJ)
    (hmT : cdtFinMem stPtr stJ sbJ stJ.cert.err_code lc md RfinSh mT)
    (htLt : tBV.toNat < st0.tileCnt.toNat) (ht16 : tBV.toNat < l0c1TileB)
    (ht1 : (tBV + 1#64).toNat = tBV.toNat + 1)
    (hlcEq : lc.toNat = st0.leavesChecked.toNat + tBV.toNat)
    (hlcInc : (lc + 1#64).toNat = lc.toNat + 1)
    (hDoneOk : ∀ (k : Nat) (hk : k < tileLeaves.length), k < tBV.toNat →
      let lf := tileLeaves[k]'hk
      ∀ β : RVec P.p, L0C1Feas P st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) compId β →
        L0C1NodeConsistent lf.nd β →
        lf.cut - unifiedL0Obj P lam0 β ≤ f64ValRat tolBit)
    (hdfLe : f64ValRat (sbJ.tileF64Ws.getD (32 + tBV.toNat) 0#64) ≤
      dot P.y (fun i : Fin P.n => f64ValRat (sbJ.tileThetaWs.getD (tBV.toNat * P.n + i.val) 0#64)) -
        (1 / 2) * normSq (fun i : Fin P.n => f64ValRat (sbJ.tileThetaWs.getD (tBV.toNat * P.n +
          i.val) 0#64)))
    (hflLe : f64ValRat (sbJ.tileF64Ws.getD (64 + tBV.toNat) 0#64) ≤
      rangeSum 0 P.p (fun k => if (decodeL0C1Node P.p (bwenAlign8 P.p) sbJ.tileAssignBs
        (sbJ.tileU64Ws.drop 16) tBV.toNat).raw k = 2#8 then lam0 k else 0))
    (hbn0 : f64ValRat (sbJ.tileF64Ws.getD (96 + tBV.toNat) 0#64) = 0)
    (hC : ∀ j : Fin P.p, j.val < P.p →
      (decodeL0C1Node P.p (bwenAlign8 P.p) sbJ.tileAssignBs (sbJ.tileU64Ws.drop 16) tBV.toNat).raw j
        ≠ 1#8 →
      ∀ z : Rat, loSat (P.lo j) z → hiSat (P.hi j) z →
        P.xtVec (fun i => f64ValRat (sbJ.tileThetaWs.getD (tBV.toNat * P.n + i.val) 0#64)) j * z ≤
          P.penCoord j z + C j)
    (hmode :
      let nd := decodeL0C1Node P.p (bwenAlign8 P.p) sbJ.tileAssignBs
        (sbJ.tileU64Ws.drop 16) tBV.toNat
      let mu := f64ValRat (sbJ.tileF64Ws.getD tBV.toNat 0#64)
      let k1 := (sbJ.tileU64Ws.getD tBV.toNat 0#64).toNat
      if l0c1HasCompDist st0.flags then
        ((st0.cardK.toNat - k1 : Nat) : Rat) * mu +
          rangeSum 0 P.p (fun k => if nd.raw k = 2#8 then C k else 0) ≤
          f64ValRat (sbJ.tileF64Ws.getD (80 + tBV.toNat) 0#64) ∧
        ∀ c, c < st0.nComps.toNat →
          f64IsFinite (sbJ.tileClGWs.getD (tBV.toNat * P.p + c) 0#64) = true ∧
          0 ≤ f64ValRat (sbJ.tileClGWs.getD (tBV.toNat * P.p + c) 0#64) ∧
          ∀ k : Fin P.p, k.val < P.p → compId k = c → nd.raw k = 0#8 →
            C k - lam0 k - mu ≤ f64ValRat (sbJ.tileClGWs.getD (tBV.toNat * P.p + c) 0#64)
      else
        ((st0.cardK.toNat - k1 : Nat) : Rat) * mu +
          rangeSum 0 P.p (fun k =>
            if nd.raw k = 1#8 then 0
            else if nd.raw k = 2#8 then C k
            else max 0 (C k - lam0 k - mu)) ≤
          f64ValRat (sbJ.tileF64Ws.getD (80 + tBV.toNat) 0#64))
    (hmp :
      let nd := decodeL0C1Node P.p (bwenAlign8 P.p) sbJ.tileAssignBs
        (sbJ.tileU64Ws.drop 16) tBV.toNat
      nd.mm ≠ 0#64 →
      ∀ g : Fin 64,
        let slot := tBV.toNat * 64 + g.val
        let cntG := (sbJ.tileMpCntWs.getD slot 0#64).toNat
        cntG = finCount (fun k : Fin P.p => decide (k.val < P.p) && (nd.raw k == BitVec.ofNat 8 (3 +
          g.val))) ∧
        (0 < cntG →
          f64IsFinite (sbJ.tileMpMaxWs.getD slot 0#64) = true ∧
          ∀ k : Fin P.p, k.val < P.p → nd.raw k = BitVec.ofNat 8 (3 + g.val) →
            C k - lam0 k ≤ f64ValRat (sbJ.tileMpMaxWs.getD slot 0#64)))
    (hmu0Eq : mu0 = sbJ.tileF64Ws[tBV.toNat]'(hWfJ.2.2.2.2.2.2.2.2.2.1 ▸
      Nat.lt_trans ht16 (by decide)))
    (hbn0Eq : bonus0 = sbJ.tileF64Ws[96 + tBV.toNat]'(hWfJ.2.2.2.2.2.2.2.2.2.1 ▸
      n_add_lt128 ht16 rfl))
    (hConj1 : let htLen : tBV.toNat < tileLeaves.length := by rw [hTileM.2.1]; exact htLt
      let lf := tileLeaves[tBV.toNat]'htLen
      let clGFn : Nat → Rat := fun c => f64ValRat (sbJ.tileClGWs.getD (tBV.toNat * P.p + c) 0#64)
      let baseConj : Rat :=
        ((st0.cardK.toNat - lf.k1 : Nat) : Rat) * lf.mu +
        if l0c1HasCompDist st0.flags then
          finSum (fun k : Fin P.p => if lf.nd.raw k = 2#8 then C k else 0) +
          finSum (fun c : Fin st0.nComps.toNat => clGFn c.val)
        else
          finSum (fun k : Fin P.p =>
            if lf.nd.raw k = 1#8 then 0
            else if lf.nd.raw k = 2#8 then C k
            else max 0 (C k - lam0 k - lf.mu))
      f64IsFinite conj1 = true → baseConj ≤ f64ValRat conj1)
    (hErrFin : ∀ (ec lc' md' : BitVec 64) (m' : Mem 64),
      cdtFinMem stPtr stJ sbJ ec lc' md' RfinSh m' → Q (false, ()) m')
    (iht : ∀ (ys : BitVec 64 × PUnit) (m' : Mem 64),
      st0.tileCnt.toNat - ys.1.toNat < st0.tileCnt.toNat - tBV.toNat →
      (∃ (lc' md' : BitVec 64), cdtFinMem stPtr stJ sbJ stJ.cert.err_code lc' md' RfinSh m' ∧
        ys.1.toNat ≤ st0.tileCnt.toNat ∧
        lc'.toNat = st0.leavesChecked.toNat + ys.1.toNat ∧
        ∀ (k : Nat) (hk : k < tileLeaves.length), k < ys.1.toNat →
          let lf := tileLeaves[k]'hk
          ∀ β : RVec P.p, L0C1Feas P st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) compId β →
            L0C1NodeConsistent lf.nd β → lf.cut - unifiedL0Obj P lam0 β ≤ f64ValRat tolBit) →
      Jt ys m') :
    wp Γ Q X (cdtFinTailSub stPtr tolBit compDB stJ.pTileF64 stJ.pTileU64 (Jt,
      ()) tBV bonus0 mu0 conj1) mT := by
  unfold cdtFinTailSub
  have ht16' : tBV.toNat < 16 := ht16
  have htLen : tBV.toNat < tileLeaves.length := by rw [hTileM.2.1]; exact htLt
  let lf := tileLeaves[tBV.toNat]'htLen
  have hlfMatch := hTileM.2.2 tBV.toNat htLen; have hlfOk := hLeafOk lf (List.getElem_mem htLen)
  have hndEq : lf.nd = decodeL0C1Node P.p (bwenAlign8 P.p) sbJ.tileAssignBs (sbJ.tileU64Ws.drop 16)
    tBV.toNat := by
    rw [hTaJ, hTuJ, ← hStrEq]; exact hlfMatch.1
  have hmuEq : lf.mu = f64ValRat (sbJ.tileF64Ws.getD tBV.toNat 0#64) := by
    rw [(hTfKeep0 tBV.toNat htLt).1]; exact hlfMatch.2.2.1
  have hmuF : f64IsFinite (sbJ.tileF64Ws.getD tBV.toNat 0#64) = true := by
    rw [(hTfKeep0 tBV.toNat htLt).1]; exact hlfMatch.2.1
  have hcutEq : lf.cut = f64ValRat (sbJ.tileF64Ws.getD (16 + tBV.toNat) 0#64) := by
    rw [(hTfKeep0 tBV.toNat htLt).2]; exact hlfMatch.2.2.2.2.1
  have hk1Eq : lf.k1 = (sbJ.tileU64Ws.getD tBV.toNat 0#64).toNat := by
    rw [hTuJ]; exact hlfMatch.2.2.2.2.2.1
  have hmmEq : sbJ.tileU64Ws.getD (16 + tBV.toNat) 0#64 = lf.nd.mm := by
    rw [hTuJ]; exact hlfMatch.2.2.2.2.2.2.1
  have htfL : sbJ.tileF64Ws.length = 128 := hWfJ.2.2.2.2.2.2.2.2.2.1
  have htuL : sbJ.tileU64Ws.length = 32 := hWfJ.2.2.2.2.2.2.2.2.2.2.1
  have hmmaxL' : sbJ.tileMpMaxWs.length = 1024 := hWfJ.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hmcntL' : sbJ.tileMpCntWs.length = 1024 := hWfJ.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let clGFn : Nat → Rat := fun c => f64ValRat (sbJ.tileClGWs.getD (tBV.toNat * P.p + c) 0#64)
  let mpMaxFn : Fin 64 → Rat := fun g => f64ValRat (sbJ.tileMpMaxWs.getD (tBV.toNat * 64 +
    g.val) 0#64)
  let baseConj : Rat :=
    ((st0.cardK.toNat - lf.k1 : Nat) : Rat) * lf.mu +
    if l0c1HasCompDist st0.flags then
      finSum (fun k : Fin P.p => if lf.nd.raw k = 2#8 then C k else 0) +
      finSum (fun c : Fin st0.nComps.toNat => clGFn c.val)
    else
      finSum (fun k : Fin P.p =>
        if lf.nd.raw k = 1#8 then 0
        else if lf.nd.raw k = 2#8 then C k
        else max 0 (C k - lam0 k - lf.mu))
  rw [hmu0Eq, hbn0Eq]; unfold cdtFinMem at hmT hErrFin iht
  have hu16Lt : tBV.toNat + 16 < sbJ.tileU64Ws.length :=
    htuL ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_right ht16' 16) (by decide)
  have h96Lt : 96 + tBV.toNat < sbJ.tileF64Ws.length := htfL ▸ n_add_lt128 ht16' rfl
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join_same_eb (ts := [f64, f64])
        (fun (conj2, bonus2, ()) =>
          (∀ g : Fin 64, bit64Test lf.nd.mm g.val = true →
            ∀ j : Fin P.p, lf.nd.raw j = BitVec.ofNat 8 (3 + g.val) → C j - lam0 j ≤ mpMaxFn g) ∧
          (f64IsFinite bonus2 = true → f64ValRat bonus2 ≤
            finSum (fun g : Fin 64 => if bit64Test lf.nd.mm g.val then max 0 (lf.mu -
              mpMaxFn g) else 0)) ∧
          (f64IsFinite conj2 = true →
            baseConj + (if l0c1HasCompDist st0.flags then
              finSum (fun g : Fin 64 => if bit64Test lf.nd.mm g.val then max 0 (mpMaxFn g -
                lf.mu) else 0)
            else 0) ≤ f64ValRat conj2))
        (fun Jm hJm => ?_)
        (fun _ (conj2, bonus2, ()) ⟨hMpFinal, hBn2, hCh2⟩ => ?_)
      · have hConj1' : f64IsFinite conj1 = true → baseConj ≤ f64ValRat conj1 := hConj1
        clear hConj1 hmu0Eq hbn0Eq hValid hStrEq htolF hLeafOk _hPtJ _htcJ hTaJ hTuJ hTfKeep0
          hDoneOk hdfLe hflLe hC hmode hlfMatch hlfOk hcutEq hk1Eq
        generalize hBaseConjEq : baseConj = bc at hConj1' hJm ⊢
        clear hBaseConjEq
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hu16Eq0 := getElem_eq_getD sbJ.tileU64Ws 0#64 hu16Lt (Nat.add_comm _ 16)
              have hmmNe : lf.nd.mm ≠ 0#64 := by rw [← hmmEq, ← hu16Eq0]; assumption
              have hmp' := hmp (by rw [← hndEq]; exact hmmNe)
              clear hmp hu16Eq0 hmmNe
              fsplit_wp (cdt_fin_mm_loop_wp hAddLo hAddHi hSubLo hSubHiPos hCompD htfL htuL
                hmmaxL' hmcntL' ht16 ht16' hndEq hmuEq hmuF hmmEq hbn0 hConj1' hmp' hmT hErrFin
                hJm)
          · tactic =>
              have hu16Eq0 := getElem_eq_getD sbJ.tileU64Ws 0#64 hu16Lt (Nat.add_comm _ 16)
              have hmm0 : lf.nd.mm = 0#64 := by rw [← hmmEq, ← hu16Eq0]; assumption
              have hbnGet0 := getElem_eq_getD sbJ.tileF64Ws 0#64 h96Lt rfl
              exact cdt_mm_zero_inv hmm0 (by rw [hbnGet0]; exact hbn0) hConj1'
      fsplit_wp (cdt_fin_dlo_wp hAddLo hSubLo (has_f64SubHi_of_pos hSubHiPos) hValid hStrEq htolF
        hTileM hLeafOk
        _hPtJ _htcJ hTaJ hTuJ hTfKeep0 hWfJ hmT htLt ht16 ht1 hlcEq hlcInc hDoneOk
        hdfLe hflLe hC hmode hMpFinal hBn2 hCh2 hErrFin iht)

private theorem cdt_fin_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hAddLo : Γ.Has "f64_add_lo" f64AddLoSpec)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hSubHiPos : Γ.Has "f64_sub_hi" f64SubHiPosSpec)
    {probPtr stPtr tolBit : BitVec 64} {compDB : Bool}
    {ps : BwenL0C1ProbStruct} {pb : L0C1ProbBufs} {P : UnifiedProb}
    {lam0 : RVec P.p} {compId : Fin P.p → Nat}
    {st0 stJ : BwenL0C1StateStruct} {sb0 sbJ : L0C1Bufs}
    {tileLeaves : List (L0C1TileLeaf P.p)} {R : Mem 64 → Prop} {mJ : Mem 64}
    (hPp : ps.p.toNat = P.p) (hpM : P.p ≤ l0c1MaxP) (_hp16k : P.p ≤ 16384)
    (h0BV : ((0 : BitVec 64)).toNat = 0)
    (_hbPos : 0 < st0.tileCnt.toNat) (hbLe16 : st0.tileCnt.toNat ≤ l0c1TileB)
    (_hbLe16' : st0.tileCnt.toNat ≤ 16)
    (hStrEq : st0.stride.toNat = bwenAlign8 P.p)
    (htolF : f64IsFinite tolBit = true) (_htolNN : 0 ≤ f64ValRat tolBit)
    (hLcWrap : st0.leavesChecked.toNat + st0.tileCnt.toNat < 2 ^ 60)
    (hTileM : TileBufMatches P.n P.p st0.stride.toNat sb0 st0.tileCnt.toNat tileLeaves)
    (hValid : L0C1ValidProb P lam0 st0.flags st0.nComps.toNat compId)
    (hLeafOk : let pool := decodePool P.p sb0.poolPHiWs sb0.poolBetaWs st0.poolLen.toNat
      ∀ lf ∈ tileLeaves,
        L0C1NodeWf st0.flags compId lf.nd ∧ L0C1TileLeafValid st0.poolM.toNat st0.cardK.toNat pool
          lf)
    (hCompD : compDB = l0c1HasCompDist st0.flags)
    (hPtJ : L0C1PtEq stJ st0) (hplJ : stJ.poolLen = st0.poolLen)
    (hspJ : stJ.sp = st0.sp) (htcJ : stJ.tileCnt = st0.tileCnt)
    (hcurJ : stJ.curPos = st0.curPos) (hlcJ : stJ.leavesChecked = st0.leavesChecked)
    (_hmdJ : stJ.minDLo = st0.minDLo)
    (hPhiJ : sbJ.poolPHiWs = sb0.poolPHiWs) (hBetaJ : sbJ.poolBetaWs = sb0.poolBetaWs)
    (hSaJ : sbJ.stackAssignBs = sb0.stackAssignBs) (hSmJ : sbJ.stackMmWs = sb0.stackMmWs)
    (hTaJ : sbJ.tileAssignBs = sb0.tileAssignBs) (hTuJ : sbJ.tileU64Ws = sb0.tileU64Ws)
    (hTfKeep0 : ∀ t < st0.tileCnt.toNat,
      sbJ.tileF64Ws.getD t 0#64 = sb0.tileF64Ws.getD t 0#64 ∧
      sbJ.tileF64Ws.getD (16 + t) 0#64 = sb0.tileF64Ws.getD (16 + t) 0#64)
    (hWfJ : L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sbJ)
    (hmJ : (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr stJ sbJ ⋆ R) mJ)
    (hCnJ : ColNormCacheOk P pb sbJ.colNormHiWs sbJ.colNormOkBs)
    (hScanJ : TileColScanInv P lam0 st0.flags st0.nComps.toNat compId st0.cardK.toNat
      st0.tileCnt.toNat P.p sbJ)
    (hQ : ∀ (ok : Bool) (st' : BwenL0C1StateStruct) (sb' : L0C1Bufs) (m' : Mem 64),
      L0C1PtEq st' st0 → st'.poolLen = st0.poolLen → st'.sp = st0.sp → st'.curPos = st0.curPos →
      sb'.poolPHiWs = sb0.poolPHiWs → sb'.poolBetaWs = sb0.poolBetaWs →
      sb'.stackAssignBs = sb0.stackAssignBs → sb'.stackMmWs = sb0.stackMmWs →
      L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb' →
      (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr st' sb' ⋆ R) m' →
      (ok = true → st'.tileCnt = 0#64 ∧
        st'.leavesChecked.toNat = st0.leavesChecked.toNat + st0.tileCnt.toNat ∧
        ColNormCacheOk P pb sb'.colNormHiWs sb'.colNormOkBs ∧
        ∀ lf ∈ tileLeaves, ∀ β : RVec P.p,
          L0C1Feas P st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) compId β →
          L0C1NodeConsistent lf.nd β → lf.cut - unifiedL0Obj P lam0 β ≤ f64ValRat tolBit) →
      Q (ok, ()) m') :
    wp Γ Q X (cdtFinExitFromJ stPtr tolBit st0.tileCnt ps.p compDB) mJ := by
  unfold cdtFinExitFromJ
  let RfinSh : Mem 64 → Prop :=
    Shield (L0C1ProbMem probPtr ps pb ⋆ array64 stJ.pPoolPHi sbJ.poolPHiWs ⋆
      array64 stJ.pPoolBeta sbJ.poolBetaWs ⋆ array64 stJ.pWork2n sbJ.w2nWs ⋆
      array64 stJ.pColNormHi sbJ.colNormHiWs ⋆ array (t := i8) stJ.pColNormOk sbJ.colNormOkBs ⋆
      array (t := i8) stJ.pStackAssign sbJ.stackAssignBs ⋆ array64 stJ.pStackMm sbJ.stackMmWs ⋆
      array (t := i8) stJ.pTileAssign sbJ.tileAssignBs ⋆ array64 stJ.pTileTheta sbJ.tileThetaWs ⋆
      array64 stJ.pCjBuf sbJ.cjWs ⋆ array64 stJ.pTmpBeta sbJ.tmpBetaWs ⋆ R)
  have hPackFin : ∀ (errC tc' lc' md' : BitVec 64) (m' : Mem 64),
      (cdtStCells stPtr stJ errC tc' lc' md' ⋆
        array64 stJ.pTileF64 sbJ.tileF64Ws ⋆ array64 stJ.pTileU64 sbJ.tileU64Ws ⋆
        array64 stJ.pTileClG sbJ.tileClGWs ⋆ array64 stJ.pTileMpMax sbJ.tileMpMaxWs ⋆
        array64 stJ.pTileMpCnt sbJ.tileMpCntWs ⋆ RfinSh) m' →
      (L0C1ProbMem probPtr ps pb ⋆
        L0C1StateMem stPtr
          { stJ with cert := { stJ.cert with err_code := errC },
                     tileCnt := tc', leavesChecked := lc', minDLo := md' } sbJ ⋆ R) m' := by
    intro errC tc' lc' md' m' hm'
    unfold L0C1StateMem; rw [← l0c1StMem_join_cdt stPtr stJ errC tc' lc' md']
    dsimp only [RfinSh] at hm'; unfold Shield at hm'; fperm hm'
  have hmJFin : (cdtStCells stPtr stJ stJ.cert.err_code stJ.tileCnt stJ.leavesChecked stJ.minDLo ⋆
      array64 stJ.pTileF64 sbJ.tileF64Ws ⋆ array64 stJ.pTileU64 sbJ.tileU64Ws ⋆
      array64 stJ.pTileClG sbJ.tileClGWs ⋆ array64 stJ.pTileMpMax sbJ.tileMpMaxWs ⋆
      array64 stJ.pTileMpCnt sbJ.tileMpCntWs ⋆ RfinSh) mJ := by
    unfold L0C1StateMem at hmJ; rw [l0c1StMem_split_cdt] at hmJ
    dsimp only [RfinSh]; unfold Shield; fperm hmJ
  have hFlagsJ : stJ.flags = st0.flags := hPtJ.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hNCompsJ : stJ.nComps = st0.nComps := hPtJ.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hErrFin : ∀ (errC lc md : BitVec 64) (m' : Mem 64),
      (cdtStCells stPtr stJ errC stJ.tileCnt lc md ⋆
        array64 stJ.pTileF64 sbJ.tileF64Ws ⋆ array64 stJ.pTileU64 sbJ.tileU64Ws ⋆
        array64 stJ.pTileClG sbJ.tileClGWs ⋆ array64 stJ.pTileMpMax sbJ.tileMpMaxWs ⋆
        array64 stJ.pTileMpCnt sbJ.tileMpCntWs ⋆ RfinSh) m' →
      Q (false, ()) m' := fun errC lc md m' hm' =>
    hQ false { stJ with cert :=
      { stJ.cert with err_code := errC }, leavesChecked := lc, minDLo := md }
      sbJ m' hPtJ hplJ hspJ hcurJ hPhiJ hBetaJ hSaJ hSmJ hWfJ
      (hPackFin errC stJ.tileCnt lc md m' hm') (fun h => nomatch h)
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv (ts := [i64])
        (fun (tBV, ()) mT =>
          ∃ (lc md : BitVec 64),
            (cdtStCells stPtr stJ stJ.cert.err_code stJ.tileCnt lc md ⋆
              array64 stJ.pTileF64 sbJ.tileF64Ws ⋆ array64 stJ.pTileU64 sbJ.tileU64Ws ⋆
              array64 stJ.pTileClG sbJ.tileClGWs ⋆ array64 stJ.pTileMpMax sbJ.tileMpMaxWs ⋆
              array64 stJ.pTileMpCnt sbJ.tileMpCntWs ⋆ RfinSh) mT ∧
            tBV.toNat ≤ st0.tileCnt.toNat ∧
            lc.toNat = st0.leavesChecked.toNat + tBV.toNat ∧
            ∀ (k : Nat) (hk : k < tileLeaves.length), k < tBV.toNat →
              let lf := tileLeaves[k]'hk
              ∀ β : RVec P.p, L0C1Feas P st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) compId β
                →
                L0C1NodeConsistent lf.nd β →
                lf.cut - unifiedL0Obj P lam0 β ≤ f64ValRat tolBit)
        (fun (tBV, ()) _ => st0.tileCnt.toNat - tBV.toNat)
        (fun Jt hJt => by
          sym => fsteps; tactic =>
            exact ⟨stJ.leavesChecked, stJ.minDLo, hmJFin, Nat.zero_le _,
              by rw [hlcJ, h0BV, Nat.add_zero],
              fun _ _ hk => by simp at hk⟩)
        (fun Jt (tBV, ()) mT ⟨lc, md, hmT, htLe, hlcEq, hDoneOk⟩ iht => ?_)
      by_cases htDone : st0.tileCnt.toNat ≤ tBV.toNat
      · have htEq : tBV.toNat = st0.tileCnt.toNat := Nat.le_antisymm htLe htDone
        sym =>
          fsteps_nogrp
          tactic =>
            let stFin : BwenL0C1StateStruct :=
              { stJ with tileCnt := 0#64, leavesChecked := lc, minDLo := md }
            refine hQ true stFin sbJ _ hPtJ hplJ hspJ hcurJ hPhiJ hBetaJ hSaJ hSmJ hWfJ
              (hPackFin stJ.cert.err_code 0#64 lc md _ (by framecalc))
              fun _ => ⟨rfl, by dsimp only [stFin]; rw [hlcEq, htEq], hCnJ, fun lf hmem => ?_⟩
            rcases List.getElem_of_mem hmem with ⟨k, hk, rfl⟩
            exact hDoneOk k hk (by rw [hTileM.2.1] at hk; rwa [htEq])
      · have htLt : tBV.toNat < st0.tileCnt.toNat := Nat.lt_of_not_ge htDone
        have ht16 : tBV.toNat < l0c1TileB := Nat.lt_of_lt_of_le htLt hbLe16
        have ht16' : tBV.toNat < 16 := ht16
        have htLen : tBV.toNat < tileLeaves.length := by rw [hTileM.2.1]; exact htLt
        have ht1 := bv_inc tBV ht16' (Nat.le_refl 16) rfl
        have hlcInc : (lc + 1#64).toNat = lc.toNat + 1 :=
          bv64_add1_toNat lc (Nat.lt_trans (by
            rw [hlcEq, Nat.add_assoc]
            exact Nat.lt_of_le_of_lt (Nat.add_le_add_left htLt _) hLcWrap) (by decide))
        let lf := tileLeaves[tBV.toNat]'htLen
        have hlfMatch := hTileM.2.2 tBV.toNat htLen
        have hScanT := hScanJ tBV.toNat htLt
        rcases hScanT with ⟨_, _, _, _, _, hdfLe, _, _, _, _, hbn0,
          C, hC, hflLe, hmode, hmp⟩
        have hndEq : lf.nd = decodeL0C1Node P.p (bwenAlign8 P.p) sbJ.tileAssignBs
          (sbJ.tileU64Ws.drop 16) tBV.toNat := by
          rw [hTaJ, hTuJ, ← hStrEq]; exact hlfMatch.1
        have hmuEq : lf.mu = f64ValRat (sbJ.tileF64Ws.getD tBV.toNat 0#64) := by
          rw [(hTfKeep0 tBV.toNat htLt).1]; exact hlfMatch.2.2.1
        have hk1Eq : lf.k1 = (sbJ.tileU64Ws.getD tBV.toNat 0#64).toNat := by
          rw [hTuJ]; exact hlfMatch.2.2.2.2.2.1
        have htfL : sbJ.tileF64Ws.length = 128 := hWfJ.2.2.2.2.2.2.2.2.2.1
        have hclgL : sbJ.tileClGWs.length = l0c1TileB * P.p := hWfJ.2.2.2.2.2.2.2.2.2.2.2.1
        have h80Lt : tBV.toNat + 80 < sbJ.tileF64Ws.length := htfL ▸ n_tadd_lt128 ht16' rfl
        let clGFn : Nat → Rat := fun c => f64ValRat (sbJ.tileClGWs.getD (tBV.toNat * P.p + c) 0#64)
        let baseConj : Rat :=
          ((st0.cardK.toNat - lf.k1 : Nat) : Rat) * lf.mu +
          if l0c1HasCompDist st0.flags then
            finSum (fun k : Fin P.p => if lf.nd.raw k = 2#8 then C k else 0) +
            finSum (fun c : Fin st0.nComps.toNat => clGFn c.val)
          else
            finSum (fun k : Fin P.p =>
              if lf.nd.raw k = 1#8 then 0
              else if lf.nd.raw k = 2#8 then C k
              else max 0 (C k - lam0 k - lf.mu))
        sym =>
          fsteps_nogrp
          ftactic =>
            refine wp_join_same_eb (ts := [f64])
              (fun (conj1, ()) => f64IsFinite conj1 = true → baseConj ≤ f64ValRat conj1)
              (fun Jc hJc => ?_)
              (fun _ (conj1, ()) hConj1 => ?_)
            · sym =>
                fsteps_nogrp
                · ftactic =>
                    have hcdT : l0c1HasCompDist st0.flags = true := by
                      rw [← hCompD]; assumption
                    have hVcd := hValid.2.2.2.2; rw [ite_eq_left hcdT] at hVcd
                    have hncLeP : st0.nComps.toNat ≤ P.p := hVcd.2.1
                    rw [ite_eq_left hcdT] at hmode
                    refine wp_loop_inv_same (ts := [f64, i64])
                      (fun (chC, cBV, ()) => cBV.toNat ≤ st0.nComps.toNat ∧
                        (f64IsFinite chC = true →
                          ((st0.cardK.toNat - lf.k1 : Nat) : Rat) * lf.mu +
                            finSum (fun k : Fin P.p => if lf.nd.raw k = 2#8 then C k else 0) +
                            finSum (fun c : Fin st0.nComps.toNat =>
                              if c.val < cBV.toNat then clGFn c.val else 0) ≤
                            f64ValRat chC))
                      (fun (_, cBV, ()) => st0.nComps.toNat - cBV.toNat)
                      (fun Jcl hJcl => by
                        sym => fsteps; tactic =>
                          refine ⟨Nat.zero_le _, fun _ => ?_⟩
                          rw [h0BV, finSum_lt_zero_eq, Rat.add_zero]
                          rw [getElem_eq_getD sbJ.tileF64Ws 0#64 h80Lt (Nat.add_comm _ 80)]
                          have h1 := hmode.1
                          rwa [rangeSum_eq_finSum, ← hndEq, ← hmuEq, ← hk1Eq] at h1)
                      (fun Jcl (chC, cBV, ()) ⟨hcLe, hchC⟩ ihcl => ?_)
                    by_cases hcDone : st0.nComps.toNat ≤ cBV.toNat
                    · sym => fsteps; tactic =>
                        intro hF; have h := hchC hF
                        rw [Nat.le_antisymm hcLe hcDone, finSum_lt_full_eq] at h
                        dsimp only [baseConj]; rw [ite_eq_left hcdT]; rwa [Rat.add_assoc] at h
                    · have hcLt : cBV.toNat < st0.nComps.toNat := Nat.lt_of_not_ge hcDone
                      have hcLtP : cBV.toNat < P.p := Nat.lt_of_lt_of_le hcLt hncLeP
                      have hc1 := bv_inc cBV hcLtP hpM rfl
                      have hclIdx : tBV.toNat * P.p + cBV.toNat < l0c1TileB * P.p :=
                        n_mul_add_lt ht16 hcLtP
                      have hclComm : cBV.toNat + tBV.toNat * ps.p.toNat =
                          tBV.toNat * P.p + cBV.toNat := by
                        rw [hPp, Nat.add_comm]
                      have hclIdx' : cBV.toNat + tBV.toNat * ps.p.toNat < sbJ.tileClGWs.length :=
                        hclgL ▸ hclComm.symm ▸ hclIdx
                      have hclLt61 : cBV.toNat + tBV.toNat * ps.p.toNat < 2 ^ 61 :=
                        Nat.lt_of_lt_of_le (hclComm.symm ▸ hclIdx)
                          (Nat.le_trans (Nat.mul_le_mul_left l0c1TileB hpM) (by decide))
                      have hcgF := (hmode.2 cBV.toNat hcLt).1
                      have hstepSum :
                          finSum (fun c : Fin st0.nComps.toNat =>
                            if c.val < cBV.toNat + 1 then clGFn c.val else 0) =
                            finSum (fun c : Fin st0.nComps.toNat =>
                              if c.val < cBV.toNat then clGFn c.val else 0) +
                              clGFn cBV.toNat := by
                        let cF : Fin st0.nComps.toNat := ⟨cBV.toNat, hcLt⟩
                        rw [show clGFn cBV.toNat = finSum (fun c : Fin st0.nComps.toNat =>
                          if c = cF then clGFn cF.val else 0) from
                            (finSum_ite_eq cF _).symm, ← finSum_add]
                        refine finSum_congr fun c => ?_
                        by_cases hcc : c.val = cBV.toNat
                        · have hcf : c = cF := Fin.ext hcc; subst hcf; simp [cF]
                          exact (Rat.zero_add _).symm
                        · have hne : c ≠ cF := fun h => hcc (congrArg Fin.val h)
                          simp [hne, n_lt_succ_iff_ne hcc]; exact (Rat.add_zero _).symm
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          refine wp_join_same_eb (ts := [f64])
                            (fun (chN, ()) => f64IsFinite chN = true →
                              ((st0.cardK.toNat - lf.k1 : Nat) : Rat) * lf.mu +
                                finSum (fun k : Fin P.p => if lf.nd.raw k = 2#8 then C k else 0) +
                                finSum (fun c : Fin st0.nComps.toNat =>
                                  if c.val < cBV.toNat + 1 then clGFn c.val else 0) ≤
                                f64ValRat chN)
                            (fun JcStep hJcStep => by
                              sym =>
                                fsteps_nogrp
                                · fcall hAddHi; rename_i chN hChN; fsteps_nogrp; tactic =>
                                    intro hN; obtain ⟨hCF, _, hAddLe⟩ := hChN hN
                                    have hcgEq :=
                                      getElem_eq_getD sbJ.tileClGWs 0#64 hclIdx' hclComm
                                    rw [hcgEq] at hAddLe
                                    have hprev := hchC hCF; rw [hstepSum]; dsimp only [clGFn]
                                    exact Rat.le_trans (by
                                      rw [← Rat.add_assoc]; exact
                                      Rat.add_le_add_right.mpr hprev) hAddLe
                                · tactic =>
                                    intro hCF
                                    have hcgLe0 : clGFn cBV.toNat ≤ 0 := by
                                      refine Classical.byContradiction fun h => ?_
                                      have hgt := (fcmpLeaf_gt_zero_iff hcgF).mpr (by
                                        dsimp only [clGFn] at h; exact Rat.not_le.mp h)
                                      have hf : fcmpLeaf .gt .d (sbJ.tileClGWs[cBV.toNat + tBV.toNat
                                        * ps.p.toNat]'hclIdx') 0#64 = false := by assumption
                                      have hcgEq :=
                                        getElem_eq_getD sbJ.tileClGWs 0#64 hclIdx' hclComm
                                      rw [hcgEq, hgt] at hf; cases hf
                                    have hprev := hchC hCF; rw [hstepSum, ← Rat.add_assoc]
                                    exact Rat.le_trans (Rat.le_trans (Rat.add_le_add_left.mpr
                                      hcgLe0) (by rw [Rat.add_zero]; exact Rat.le_refl)) hprev)
                            (fun _ (chN, ()) hChN => by
                              sym =>
                                fsteps_nogrp
                                · tactic => rw [hc1]; exact n_sub_lt hcLt
                                · tactic =>
                                    exact ⟨hc1.symm ▸ hcLt, fun hF =>
                                      by rw [hc1]; exact hChN hF⟩)
                · tactic =>
                    have hcdF : l0c1HasCompDist st0.flags = false := by
                      rw [← hCompD]; assumption
                    intro _
                    dsimp only [baseConj]; rw [ite_eq_right (by rw [hcdF]; decide)]
                    rw [ite_eq_right (by rw [hcdF]; decide)] at hmode
                    rw [getElem_eq_getD sbJ.tileF64Ws 0#64 h80Lt (Nat.add_comm _ 80)]
                    rw [rangeSum_eq_finSum, ← hndEq, ← hmuEq, ← hk1Eq] at hmode; exact hmode
            have hbnEqT : sbJ.tileF64Ws[tBV.toNat + 96]'(htfL ▸ n_tadd_lt128 ht16' rfl) =
                sbJ.tileF64Ws[96 + tBV.toNat]'(htfL ▸ n_add_lt128 ht16' rfl) := by
              congr 1; exact Nat.add_comm _ 96
            have hTail := cdt_fin_tail_wp (X :=
              X) hAddLo hAddHi hSubLo hSubHiPos hValid hStrEq htolF hCompD hTileM hLeafOk
              hPtJ htcJ hTaJ hTuJ hTfKeep0 hWfJ hmT htLt ht16 ht1 hlcEq hlcInc hDoneOk
              hdfLe hflLe hbn0 hC hmode hmp rfl hbnEqT hConj1 hErrFin iht
            fsplit_wp hTail

private def cdtAllBufsSh (probPtr : BitVec 64) (ps : BwenL0C1ProbStruct) (pb : L0C1ProbBufs)
    (st0 : BwenL0C1StateStruct) (sb0 : L0C1Bufs) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Shield (L0C1ProbMem probPtr ps pb ⋆ array64 st0.pPoolPHi sb0.poolPHiWs ⋆
    array64 st0.pPoolBeta sb0.poolBetaWs ⋆ array64 st0.pWork2n sb0.w2nWs ⋆
    array64 st0.pColNormHi sb0.colNormHiWs ⋆ array (t := i8) st0.pColNormOk sb0.colNormOkBs ⋆
    array (t := i8) st0.pStackAssign sb0.stackAssignBs ⋆ array64 st0.pStackMm sb0.stackMmWs ⋆
    array (t := i8) st0.pTileAssign sb0.tileAssignBs ⋆ array64 st0.pTileTheta sb0.tileThetaWs ⋆
    array64 st0.pTileF64 sb0.tileF64Ws ⋆ array64 st0.pTileU64 sb0.tileU64Ws ⋆
    array64 st0.pTileClG sb0.tileClGWs ⋆ array64 st0.pTileMpMax sb0.tileMpMaxWs ⋆
    array64 st0.pTileMpCnt sb0.tileMpCntWs ⋆ array64 st0.pCjBuf sb0.cjWs ⋆
    array64 st0.pTmpBeta sb0.tmpBetaWs ⋆ R)

private theorem cdt_unpack_all {probPtr stPtr : BitVec 64} {ps : BwenL0C1ProbStruct}
    {pb : L0C1ProbBufs} {st0 : BwenL0C1StateStruct} {sb0 : L0C1Bufs} {R : Mem 64 → Prop}
    {m : Mem 64} (hm : (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr st0 sb0 ⋆ R) m) :
    (cdtStCells stPtr st0 st0.cert.err_code st0.tileCnt st0.leavesChecked st0.minDLo ⋆
      cdtAllBufsSh probPtr ps pb st0 sb0 R) m := by
  unfold L0C1StateMem at hm; rw [l0c1StMem_split_cdt] at hm
  unfold cdtAllBufsSh Shield; fperm hm

public section

theorem l0c1_check_dual_tile_wp (Γ : Env)
    (hAddLo : Γ.Has "f64_add_lo" f64AddLoSpec)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hSubHiPos : Γ.Has "f64_sub_hi" f64SubHiPosSpec)
    (hPrep : Γ.Has "l0c1_tile_prep" l0c1TilePrepSpec)
    (hColStep : Γ.Has "l0c1_tile_col_step" l0c1TileColStepSpec) :
    ∀ xs m Q X, l0c1CheckDualTileSpec xs m Q X →
      Func.wp Γ l0c1_check_dual_tile_body xs m Q X := by
  rintro ⟨probPtr, lam0Ptr, compPtr, stPtr, tolBit, ⟨⟩⟩ mem Q X
    ⟨ps, pb, P, lam0Ws, compWs, st0, sb0, tileLeaves, R, hm, hRo, hVal, hlam0L, hcompL,
     hsbWf, hStrEq, hKLe, hM1, hMM, hplenLe, htolF, htolNN, hCs, hCn0, hLcWrap, hTileM,
     ⟨hValid, hlam0Fin, hLeafOk⟩, hQ⟩
  let lam0 : RVec P.p := fun k => f64ValRat (lam0Ws.getD k.val 0#64)
  let compId : Fin P.p → Nat := fun k =>
    if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0
  have hPn := hVal.hn; have hPp := hVal.hp; have hpM := hVal.hpM
  have hp16k : P.p ≤ 16384 := hpM
  have hPtSelf : L0C1PtEq st0 st0 := l0c1PtEq_refl st0
  have h0BV : ((0 : BitVec 64)).toNat = 0 := rfl
  have h16BV : ((16 : BitVec 64)).toNat = 16 := rfl
  have hmInitCdt := cdt_unpack_all hm
  by_cases hCnt0 : st0.tileCnt = 0#64
  · have htlNil : tileLeaves = [] :=
      List.eq_nil_of_length_eq_zero (by rw [hTileM.2.1, hCnt0]; rfl)
    sym =>
      fsteps_nogrp
      tactic =>
        refine hQ true st0 sb0 mem hPtSelf rfl rfl rfl rfl rfl rfl rfl hsbWf hm fun _ =>
          ⟨hCnt0, by rw [hCnt0]; simp, hCn0,
            fun lf hmem => by rw [htlNil] at hmem; cases hmem⟩
  have hbPos : 0 < st0.tileCnt.toNat := bv_pos_of_ne0 hCnt0
  have hbLe16 : st0.tileCnt.toNat ≤ l0c1TileB := hTileM.1
  have hbLe16' : st0.tileCnt.toNat ≤ 16 := hbLe16
  sym =>
    fsteps_nogrp
    ftactic =>
      refine head_wp_call (vs := (probPtr, stPtr, ())) rfl
        (hPrep (probPtr, stPtr, ()) mem _ X
          ⟨ps, pb, P, lam0, compId, st0, sb0, R, hm, hVal, hValid, hsbWf, hbLe16, hKLe, hCs,
            fun okP st1 sb1 m1 hPt1 hpl1 hsp1 htc1 hcur1 hlc1 hmd1 hPhi1 hBeta1 hCnH1 hCnO1
              hSa1 hSm1 hTa1 hTh1 hTu1 hMu1 hWf1 hm1 hPrepPost => ?_⟩)
      cases okP
      · sym => fsteps; tactic =>
          exact hQ false st1 sb1 m1 hPt1 hpl1 hsp1 hcur1 hPhi1 hBeta1 hSa1 hSm1 hWf1 hm1 (fun h =>
            nomatch h)
      obtain ⟨hScan0, hTau0⟩ := hPrepPost rfl
      have hCn1 : ColNormCacheOk P pb sb1.colNormHiWs sb1.colNormOkBs := by
        rw [hCnH1, hCnO1]; exact hCn0
      have hWfNode : ∀ t < st0.tileCnt.toNat,
          L0C1NodeWf st0.flags compId
            (decodeL0C1Node P.p (bwenAlign8 P.p) sb1.tileAssignBs (sb1.tileU64Ws.drop 16) t) := by
        intro t ht
        have htLen : t < tileLeaves.length := by rw [hTileM.2.1]; exact ht
        have hmLeaf := hTileM.2.2 t htLen
        have hndEq : (tileLeaves[t]'htLen).nd =
            decodeL0C1Node P.p (bwenAlign8 P.p) sb1.tileAssignBs (sb1.tileU64Ws.drop 16) t := by
          rw [hTa1, hTu1, ← hStrEq]; exact hmLeaf.1
        rw [← hndEq]; exact (hLeafOk (tileLeaves[t]'htLen) (List.getElem_mem htLen)).1
      have hm1Unp : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
            ps.pRho, ps.pLo, ps.pHi] ⋆
          cdtStCells stPtr st1 st1.cert.err_code st1.tileCnt st1.leavesChecked st1.minDLo ⋆
          Shield (array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆ array64 ps.pLamPos pb.lpWs ⋆
            array64 ps.pLamNeg pb.lnWs ⋆ array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆
            array64 ps.pHi pb.hiWs ⋆ array64 st1.pPoolPHi sb1.poolPHiWs ⋆
              array64 st1.pPoolBeta sb1.poolBetaWs ⋆
            array64 st1.pWork2n sb1.w2nWs ⋆ array64 st1.pColNormHi sb1.colNormHiWs ⋆
            array (t := i8) st1.pColNormOk sb1.colNormOkBs ⋆
              array (t := i8) st1.pStackAssign sb1.stackAssignBs ⋆
            array64 st1.pStackMm sb1.stackMmWs ⋆ array (t := i8) st1.pTileAssign sb1.tileAssignBs ⋆
            array64 st1.pTileTheta sb1.tileThetaWs ⋆ array64 st1.pTileF64 sb1.tileF64Ws ⋆
            array64 st1.pTileU64 sb1.tileU64Ws ⋆ array64 st1.pTileClG sb1.tileClGWs ⋆
            array64 st1.pTileMpMax sb1.tileMpMaxWs ⋆ array64 st1.pTileMpCnt sb1.tileMpCntWs ⋆
            array64 st1.pCjBuf sb1.cjWs ⋆ array64 st1.pTmpBeta sb1.tmpBetaWs ⋆ R)) m1 := by
        unfold L0C1ProbMem BwenL0C1ProbMem BwenL0C1ProbStruct.toWords L0C1StateMem at hm1
        rw [l0c1StMem_split_cdt] at hm1; unfold Shield; fperm hm1
      sym =>
        fsteps_nogrp
        ftactic =>
          refine wp_loop_inv (ts := [i64])
            (fun (jBV, ()) mJ =>
              ∃ (stJ : BwenL0C1StateStruct) (sbJ : L0C1Bufs),
                L0C1PtEq stJ st0 ∧
                stJ.poolLen = st0.poolLen ∧ stJ.sp = st0.sp ∧ stJ.tileCnt = st0.tileCnt ∧
                stJ.curPos = st0.curPos ∧ stJ.leavesChecked = st0.leavesChecked ∧
                stJ.minDLo = st0.minDLo ∧
                sbJ.poolPHiWs = sb0.poolPHiWs ∧ sbJ.poolBetaWs = sb0.poolBetaWs ∧
                sbJ.stackAssignBs = sb0.stackAssignBs ∧ sbJ.stackMmWs = sb0.stackMmWs ∧
                sbJ.tileAssignBs = sb0.tileAssignBs ∧ sbJ.tileThetaWs = sb0.tileThetaWs ∧
                sbJ.tileU64Ws = sb0.tileU64Ws ∧
                (∀ t < st0.tileCnt.toNat,
                  sbJ.tileF64Ws.getD t 0#64 = sb1.tileF64Ws.getD t 0#64 ∧
                  sbJ.tileF64Ws.getD (16 + t) 0#64 = sb1.tileF64Ws.getD (16 + t) 0#64 ∧
                  sbJ.tileF64Ws.getD (32 + t) 0#64 = sb1.tileF64Ws.getD (32 + t) 0#64 ∧
                  sbJ.tileF64Ws.getD (48 + t) 0#64 = sb1.tileF64Ws.getD (48 + t) 0#64) ∧
                L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sbJ ∧
                (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr stJ sbJ ⋆ R) mJ ∧
                jBV.toNat ≤ P.p ∧
                ColNormCacheOk P pb sbJ.colNormHiWs sbJ.colNormOkBs ∧
                TileColScanInv P lam0 st0.flags st0.nComps.toNat compId st0.cardK.toNat
                  st0.tileCnt.toNat jBV.toNat sbJ)
            (fun (jBV, ()) _ => P.p - jBV.toNat)
            (fun Jj hJj => by
              sym => fsteps; tactic =>
                exact ⟨st1, sb1, hPt1, hpl1, hsp1, htc1, hcur1, hlc1, hmd1,
                  hPhi1, hBeta1, hSa1, hSm1, hTa1, hTh1, hTu1,
                  fun _ _ => ⟨rfl, rfl, rfl, rfl⟩, hWf1, hm1, Nat.zero_le _, hCn1, hScan0⟩)
            (fun Jj (jBV, ()) mJ ⟨stJ, sbJ, hPtJ, hplJ, hspJ, htcJ, hcurJ, hlcJ, hmdJ,
              hPhiJ, hBetaJ, hSaJ, hSmJ, hTaJ, hThJ, hTuJ, hTfKeepJ, hWfJ, hmJ, hjLe, hCnJ,
                hScanJ⟩ ihj => ?_)
          by_cases hjDone : P.p ≤ jBV.toNat
          · have hjEqP : jBV.toNat = P.p := Nat.le_antisymm hjLe hjDone
            rw [hjEqP] at hScanJ
            have hCompDEq : decide ((st1.flags &&& 2#64) != 0#64) = l0c1HasCompDist st0.flags := by
              unfold l0c1HasCompDist l0c1FlagCompDist
              rw [hPt1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
              cases (st0.flags &&& 2#64 != 0#64) <;> rfl
            sym =>
              fstep; fstep
              ftactic =>
                fsplit_wp (cdt_fin_wp hAddLo hAddHi hSubLo hSubHiPos hPp hpM hp16k h0BV
                  hbPos hbLe16 hbLe16' hStrEq htolF htolNN hLcWrap hTileM hValid hLeafOk
                  hCompDEq hPtJ hplJ hspJ htcJ hcurJ hlcJ hmdJ hPhiJ hBetaJ hSaJ hSmJ hTaJ hTuJ
                  (fun t ht => ⟨(hTfKeepJ t ht).1.trans (hMu1 t ht).1,
                    (hTfKeepJ t ht).2.1.trans (hMu1 t ht).2⟩)
                  hWfJ hmJ hCnJ hScanJ hQ)
          · have hjLt : jBV.toNat < P.p := Nat.lt_of_not_ge hjDone
            have hj1 := bv_inc jBV hjLt hpM rfl
            have hmJAct : (cdtStCells stPtr stJ stJ.cert.err_code stJ.tileCnt stJ.leavesChecked
              stJ.minDLo ⋆
                array (t := i8) stJ.pTileAssign sbJ.tileAssignBs ⋆
                Shield (L0C1ProbMem probPtr ps pb ⋆ array64 stJ.pPoolPHi sbJ.poolPHiWs ⋆
                  array64 stJ.pPoolBeta sbJ.poolBetaWs ⋆ array64 stJ.pWork2n sbJ.w2nWs ⋆
                  array64 stJ.pColNormHi sbJ.colNormHiWs ⋆
                    array (t := i8) stJ.pColNormOk sbJ.colNormOkBs ⋆
                  array (t := i8) stJ.pStackAssign sbJ.stackAssignBs ⋆
                    array64 stJ.pStackMm sbJ.stackMmWs ⋆
                  array64 stJ.pTileTheta sbJ.tileThetaWs ⋆ array64 stJ.pTileF64 sbJ.tileF64Ws ⋆
                  array64 stJ.pTileU64 sbJ.tileU64Ws ⋆ array64 stJ.pTileClG sbJ.tileClGWs ⋆
                  array64 stJ.pTileMpMax sbJ.tileMpMaxWs ⋆ array64 stJ.pTileMpCnt sbJ.tileMpCntWs ⋆
                  array64 stJ.pCjBuf sbJ.cjWs ⋆ array64 stJ.pTmpBeta sbJ.tmpBetaWs ⋆ R)) mJ := by
              unfold L0C1StateMem at hmJ; rw [l0c1StMem_split_cdt] at hmJ; unfold Shield; fperm hmJ
            have hStrJ : stJ.stride.toNat = bwenAlign8 P.p :=
              hPtJ.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸ hStrEq
            have hTaJL : sbJ.tileAssignBs.length = l0c1TileB * bwenAlign8 P.p :=
              hWfJ.2.2.2.2.2.2.2.1
            have hStr16k : bwenAlign8 P.p ≤ 16392 := n_align8_le_16392 hp16k
            have hStrGe : P.p ≤ bwenAlign8 P.p := n_le_align8 P.p
            sym =>
              fsteps_nogrp
              ftactic =>
                refine wp_loop_inv_same (ts := [i64, i64])
                  (fun (actMask, tBV, ()) => tBV.toNat ≤ st0.tileCnt.toNat ∧
                    (∀ k < tBV.toNat,
                      (((actMask >>> k) &&& 1#64) = 1#64) ↔
                        sbJ.tileAssignBs.getD (k * bwenAlign8 P.p + jBV.toNat) 0#8 ≠ 1#8) ∧
                    (∀ k : Nat, tBV.toNat ≤ k → k < 64 → actMask.getLsbD k = false))
                  (fun (_, tBV, ()) => st0.tileCnt.toNat - tBV.toNat)
                  (fun Jm hJm => by sym => fsteps; tactic => exact ⟨Nat.zero_le _,
                    fun _ hk => by simp at hk, fun _ _ _ => BitVec.getLsbD_zero⟩)
                  (fun Jm (actMask, tBV, ()) ⟨htLe, hMaskOk, hHi0⟩ ihm => ?_)
                by_cases htDone : st0.tileCnt.toNat ≤ tBV.toNat
                · have htEq : tBV.toNat = st0.tileCnt.toNat := Nat.le_antisymm htLe htDone
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      refine wp_join_group (ts := [])
                        (fun () mN =>
                          ∃ (stN : BwenL0C1StateStruct) (sbN : L0C1Bufs),
                            L0C1PtEq stN st0 ∧
                            stN.poolLen = st0.poolLen ∧ stN.sp = st0.sp ∧
                              stN.tileCnt = st0.tileCnt ∧
                            stN.curPos = st0.curPos ∧ stN.leavesChecked = st0.leavesChecked ∧
                              stN.minDLo = st0.minDLo ∧
                            sbN.poolPHiWs = sb0.poolPHiWs ∧ sbN.poolBetaWs = sb0.poolBetaWs ∧
                            sbN.stackAssignBs = sb0.stackAssignBs ∧ sbN.stackMmWs = sb0.stackMmWs ∧
                            sbN.tileAssignBs = sb0.tileAssignBs ∧
                              sbN.tileThetaWs = sb0.tileThetaWs ∧
                            sbN.tileU64Ws = sb0.tileU64Ws ∧
                            (∀ t < st0.tileCnt.toNat,
                              sbN.tileF64Ws.getD t 0#64 = sb1.tileF64Ws.getD t 0#64 ∧
                              sbN.tileF64Ws.getD (16 + t) 0#64 = sb1.tileF64Ws.getD (16 + t) 0#64 ∧
                              sbN.tileF64Ws.getD (32 + t) 0#64 = sb1.tileF64Ws.getD (32 + t) 0#64 ∧
                              sbN.tileF64Ws.getD (48 + t) 0#64 = sb1.tileF64Ws.getD (48 + t) 0#64) ∧
                            L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sbN ∧
                            (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr stN sbN ⋆ R) mN ∧
                            ColNormCacheOk P pb sbN.colNormHiWs sbN.colNormOkBs ∧
                            TileColScanInv P lam0 st0.flags st0.nComps.toNat compId st0.cardK.toNat
                              st0.tileCnt.toNat (jBV.toNat + 1) sbN)
                        (fun _ () mN ⟨stN, sbN, hPtN, hplN, hspN, htcN, hcurN, hlcN, hmdN,
                          hPhiN, hBetaN, hSaN, hSmN, hTaN, hThN, hTuN, hTfKeepN, hWfN, hmN, hCnN,
                            hScanN⟩ => by
                          sym =>
                            fsteps_nogrp
                            · tactic => rw [hj1]; exact n_sub_lt hjLt
                            · tactic =>
                                exact ⟨stN, sbN, hPtN, hplN, hspN, htcN, hcurN, hlcN, hmdN,
                                  hPhiN, hBetaN, hSaN, hSmN, hTaN, hThN, hTuN, hTfKeepN, hWfN, hmN,
                                  hj1.symm ▸ hjLt, hCnN, by rw [hj1]; exact hScanN⟩)
                        (fun Jnj hJnj => by
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                refine head_wp_call (vs :=
                                  (probPtr, lam0Ptr, compPtr, jBV, actMask, stPtr, ())) rfl
                                  (hColStep (probPtr, lam0Ptr, compPtr, jBV, actMask, stPtr,
                                    ()) mJ _ X
                                    ⟨ps, pb, P, lam0Ws, compWs, stJ, sbJ, R, hmJ,
                                      hPtJ.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸ hRo, hVal, hlam0L,
                                      hPtJ.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸ hcompL,
                                      hPtJ.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸
                                        hPtJ.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸ hWfJ,
                                      hStrJ, htcJ ▸ hbLe16,
                                        hPtJ.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸ hKLe, hjLt,
                                      hPtJ.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸
                                        hPtJ.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 ▸
                                          hCs,
                                      hCnJ,
                                      ⟨hPtJ.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸
                                        hPtJ.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸ hValid,
                                        hlam0Fin,
                                        fun t ht => by
                                          rw [htcJ] at ht; rw [hTaJ, hTuJ, ← hTa1, ← hTu1,
                                            hPtJ.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hStrJ]
                                          exact hWfNode t ht,
                                        by rw [hPtJ.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                                            hPtJ.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                                            hPtJ.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, htcJ]
                                           exact hScanJ,
                                        fun t ht => by
                                          rw [htcJ] at ht
                                          rw [hThJ, ← hTh1, (hTfKeepJ t ht).2.2.2,
                                            hPtJ.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
                                          exact hTau0 t ht,
                                        fun t ht => by
                                          rw [htcJ] at ht; rw [hStrJ]
                                          exact hMaskOk t (htEq.symm ▸ ht)⟩,
                                      fun okC stC sbC mC hPtC hplC hspC htcC hcurC hlcC hmdC
                                        hPhiC hBetaC hSaC hSmC hTaC hThC hTuC hTfC hWfC hmC
                                          hPostC => ?_⟩)
                                have hPtCJ : L0C1PtEq stC st0 := l0c1PtEq_trans hPtC hPtJ
                                have hWfC0 : L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat
                                  sbC := by
                                  rwa [hPtJ.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                                    hPtJ.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hWfC
                                cases okC
                                · sym => fsteps; tactic =>
                                    exact hQ false stC sbC mC hPtCJ (hplC.trans hplJ)
                                      (hspC.trans hspJ)
                                      (hcurC.trans hcurJ) (hPhiC.trans hPhiJ) (hBetaC.trans hBetaJ)
                                      (hSaC.trans hSaJ) (hSmC.trans hSmJ) hWfC0 hmC (fun h =>
                                        nomatch h)
                                obtain ⟨hCnC, hScanC⟩ := hPostC rfl
                                sym =>
                                  fsteps_nogrp
                                  tactic =>
                                    refine ⟨stC, sbC, hPtCJ, hplC.trans hplJ, hspC.trans hspJ,
                                      htcC.trans htcJ,
                                      hcurC.trans hcurJ, hlcC.trans hlcJ, hmdC.trans hmdJ,
                                      hPhiC.trans hPhiJ, hBetaC.trans hBetaJ, hSaC.trans hSaJ,
                                        hSmC.trans hSmJ,
                                      hTaC.trans hTaJ, hThC.trans hThJ, hTuC.trans hTuJ,
                                      fun t ht => ⟨(hTfC t (htcJ ▸ ht)).1.trans (hTfKeepJ t ht).1,
                                        (hTfC t (htcJ ▸ ht)).2.1.trans (hTfKeepJ t ht).2.1,
                                        (hTfC t (htcJ ▸ ht)).2.2.1.trans (hTfKeepJ t ht).2.2.1,
                                        (hTfC t (htcJ ▸ ht)).2.2.2.trans (hTfKeepJ t ht).2.2.2⟩,
                                      hWfC0, hmC, hCnC, ?_⟩
                                    rw [hPtJ.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                                      hPtJ.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                                      hPtJ.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                                        htcJ] at hScanC
                                    exact hScanC
                            · tactic =>
                                have hM0 : actMask = 0#64 := by assumption
                                have hAllF0 : ∀ t < st0.tileCnt.toNat,
                                    sbJ.tileAssignBs.getD (t * bwenAlign8 P.p + jBV.toNat) 0#8 =
                                      1#8 := by
                                  intro t ht
                                  refine Classical.byContradiction fun hne => ?_
                                  have h1 := (hMaskOk t (htEq.symm ▸ ht)).mpr hne
                                  rw [hM0] at h1; simp at h1
                                exact ⟨stJ, sbJ, hPtJ, hplJ, hspJ, htcJ, hcurJ, hlcJ, hmdJ,
                                  hPhiJ, hBetaJ, hSaJ, hSmJ, hTaJ, hThJ, hTuJ, hTfKeepJ, hWfJ, hmJ,
                                  hCnJ, tileColScanInv_skip_fixed0 hjLt hScanJ hAllF0⟩)
                · have htLt : tBV.toNat < st0.tileCnt.toNat := Nat.lt_of_not_ge htDone
                  have ht16 : tBV.toNat < l0c1TileB := Nat.lt_of_lt_of_le htLt hbLe16
                  have ht16' : tBV.toNat < 16 := ht16
                  have ht64 : tBV.toNat < 64 := Nat.lt_trans ht16' (by decide)
                  have ht1 := bv_inc tBV ht16' (Nat.le_refl 16) rfl
                  have hIdxLt : tBV.toNat * bwenAlign8 P.p + jBV.toNat < sbJ.tileAssignBs.length :=
                    hTaJL ▸ n_mul_add_lt ht16 (Nat.lt_of_lt_of_le hjLt hStrGe)
                  have hStr1Eq : st1.stride.toNat = bwenAlign8 P.p := by
                    rw [hPt1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hStrEq
                  have hIdxComm : jBV.toNat + tBV.toNat * st1.stride.toNat =
                      tBV.toNat * bwenAlign8 P.p + jBV.toNat := by
                    rw [hStr1Eq, Nat.add_comm]
                  have hIdxLt' : jBV.toNat + tBV.toNat * st1.stride.toNat <
                    sbJ.tileAssignBs.length := hIdxComm.symm ▸ hIdxLt
                  have hMulB : tBV.toNat * st1.stride.toNat ≤ 262272 := by
                    rw [hStr1Eq]; exact Nat.mul_le_mul (Nat.le_of_lt ht16') hStr16k
                  sym =>
                    fsteps_nogrp; fstep
                    ftactic =>
                      have hJact : ∀ am' : BitVec 64,
                          (∀ k < tBV.toNat + 1, (((am' >>> k) &&& 1#64) = 1#64) ↔
                            sbJ.tileAssignBs.getD (k * bwenAlign8 P.p + jBV.toNat) 0#8 ≠ 1#8) →
                          (∀ k, tBV.toNat + 1 ≤ k → k < 64 → am'.getLsbD k = false) →
                          J (am', ()) mJ := by
                        intro am' hM' hH'
                        apply hJ (am', ()) mJ
                        sym =>
                          fsteps_nogrp
                          · tactic => rw [ht1]; exact n_sub_lt htLt
                          · tactic =>
                              exact ⟨ht1.symm ▸ htLt, fun k hk => hM' k (by rwa [ht1] at hk),
                                fun k hk h64 => hH' k (by rwa [ht1] at hk) h64⟩
                      clear hJ
                      have hEqTa := getElem_eq_getD sbJ.tileAssignBs 0#8 hIdxLt' hIdxComm
                      by_cases hF0 : sbJ.tileAssignBs.getD (tBV.toNat * bwenAlign8 P.p +
                        jBV.toNat) 0#8 = 1#8
                      · have h32Eq : BitVec.setWidth 32 (sbJ.tileAssignBs[jBV.toNat + tBV.toNat *
                          st1.stride.toNat]'hIdxLt') = 1#32 := by
                          rw [hEqTa, hF0]; rfl
                        sym =>
                          fsteps_nogrp
                          · tactic =>
                              intro k hk
                              by_cases hkt : k = tBV.toNat
                              · subst hkt; simp only [hF0, not_true_eq_false, iff_false]
                                intro h1; have h0 := congrArg (fun bv => bv.getLsbD 0) h1
                                simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight,
                                  BitVec.getLsbD_one, Nat.add_zero] at h0
                                have hf := hHi0 tBV.toNat (Nat.le_refl _) ht64
                                simp [hf] at h0
                              · exact hMaskOk k (n_lt_succ_ne hk hkt)
                          · tactic =>
                              intro k hk hlt64; exact hHi0 k (Nat.le_of_succ_le hk) hlt64
                      · have h32Ne : BitVec.setWidth 32 (sbJ.tileAssignBs[jBV.toNat + tBV.toNat *
                          st1.stride.toNat]'hIdxLt') ≠ 1#32 := by
                          rw [hEqTa]; intro h; exact hF0 (bv8_eq_of_setWidth32_eq h)
                        sym =>
                          fsteps_nogrp
                          · tactic =>
                              intro k hk
                              have hk64 : k < 64 := Nat.lt_of_lt_of_le hk ht64
                              have hmod : tBV.toNat % 64 = tBV.toNat := Nat.mod_eq_of_lt ht64
                              rw [hmod, show (1 : BitVec 64) = 1#64 from rfl,
                                actMask_or_bit ht64 hk64]
                              by_cases hkt : k = tBV.toNat
                              · subst hkt; simp only [or_true, true_iff]; exact hF0
                              · simp [hkt, hMaskOk k (n_lt_succ_ne hk hkt)]
                          · tactic =>
                              intro k hk hlt64
                              have hmod : tBV.toNat % 64 = tBV.toNat := Nat.mod_eq_of_lt ht64
                              rw [hmod, show (1 : BitVec 64) = 1#64 from rfl]
                              simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
                                BitVec.getLsbD_one, hHi0 k (Nat.le_of_succ_le hk) hlt64,
                                Bool.false_or]
                              have hne : k - tBV.toNat ≠ 0 := Nat.ne_of_gt (Nat.sub_pos_of_lt hk)
                              simp [hne]

end

#assert_std3 l0c1_check_dual_tile_wp

end LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.CheckDualTile
