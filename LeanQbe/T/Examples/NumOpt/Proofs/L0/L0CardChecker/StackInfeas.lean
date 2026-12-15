/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.Specs
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.FrameHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.MathHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.StepHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.TileColStepHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.L0CardChecker.StackInfeas`: WP Proofs for Functions 16–17 (`<= std3`)

Verifies:
1. `l0c1_step_infeas_collapse` (`OP_INFEAS`, `OP_COLLAPSE0`, `OP_COLLAPSE1`) via
   `StepHelpers.{l0c1_poolInv_infeas, l0c1_poolInv_collapse0, l0c1_poolInv_collapse1}`.
2. `l0c1_step_buffer_leaf` (`OP_DUAL_PRUNE`, `OP_CLOSE_LEAF`) via
   `StepHelpers.l0c1_poolInv_buffer_leaf`, appending to the `B_tile = 16` tile buffer.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true
set_option framecalc.normIdx true

namespace LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.StackInfeas

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.L0CardChecker
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.FrameHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.MathHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.StepHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.TileColStepHelpers
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

/-! ## 1. Pure Helpers: Support Lower Bound, Box Infeasibility, Row Splits, & State Splits -/

private theorem wp_with_mem {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {e : Expr Val Cont rs} {m : Mem 64} (h : ∀ m' : Mem 64, m' = m → wp Γ Q X e m') :
    wp Γ Q X e m := h m rfl

private theorem decodeL0C1Stack_congr {p stride : Nat}
    {a1 a2 : List (BitVec 8)} {m1 m2 : List (BitVec 64)} :
    ∀ k : Nat,
      (∀ r < k, ∀ j : Fin p, a1.getD (r * stride + j.val) 0#8 = a2.getD (r * stride + j.val) 0#8) →
      (∀ r < k, m1.getD r 0#64 = m2.getD r 0#64) →
      decodeL0C1Stack p stride a1 m1 k = decodeL0C1Stack p stride a2 m2 k
  | 0, _, _ => rfl
  | k + 1, ha, hm => by
    simp only [decodeL0C1Stack]; congr 1
    · unfold decodeL0C1Node; congr 1
      · funext j; exact ha k (Nat.lt_succ_self k) j
      · exact hm k (Nat.lt_succ_self k)
    · exact decodeL0C1Stack_congr k (fun r hr => ha r (by omega)) (fun r hr => hm r (by omega))

private theorem i8_row_take_len {bs : List (BitVec 8)} {rows stride r : Nat}
    (hlen : bs.length = rows * stride) (hr : r < rows) :
    ((bs.drop (r * stride)).take stride).length = stride := by
  simp only [List.length_take, List.length_drop, hlen]
  have h1 : r * stride + stride = (r + 1) * stride := (Nat.succ_mul r stride).symm
  have h2 : (r + 1) * stride ≤ rows * stride := Nat.mul_le_mul_right stride hr
  omega

private theorem i8_row_take_getD {bs : List (BitVec 8)} {r stride j : Nat} (hj : j < stride) :
    ((bs.drop (r * stride)).take stride).getD j 0#8 = bs.getD (r * stride + j) 0#8 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop, hj, ↓reduceIte]

private theorem finCount_fin64_step {g : Nat} (hg : g < 64) (q : Fin 64 → Bool) :
    finCount (fun k : Fin 64 => decide (k.val < g + 1) && q k) =
      finCount (fun k : Fin 64 => decide (k.val < g) && q k) + (if q ⟨g, hg⟩ then 1 else 0) :=
  finCount_lt_step_eq hg q

private theorem finCount_lt_zero' {n : Nat} (q : Fin n → Bool) :
    finCount (fun k : Fin n => decide (k.val < 0) && q k) = 0 := by
  have h : (finCount (fun k : Fin n => decide (k.val < 0) && q k) : Rat) = 0 := by
    rw [finCount_cast_rat]
    have hz : (fun k : Fin n => if (decide (k.val < 0) && q k) = true then (1 : Rat) else 0) =
      fun _ => 0 :=
      funext fun _ => by simp
    rw [hz]; exact finSum_zero
  exact Rat.natCast_inj.mp h

private theorem finCount_lt_full {n : Nat} (q : Fin n → Bool) :
    finCount (fun k : Fin n => decide (k.val < n) && q k) = finCount q := by
  congr 1; funext k; simp [k.isLt]

/-- Lower bound on `supportCount β`: every `FIXED1` coordinate and every active SOS1 group
contributes a distinct nonzero entry of `β`! -/
private theorem supportCount_ge_k1_add_mp {p : Nat} {nd : L0C1Node p} {β : RVec p}
    (hcons : L0C1NodeConsistent nd β) :
    finCount (fun j : Fin p => nd.raw j == 2#8) +
      finCount (fun g : Fin 64 => bit64Test nd.mm g.val) ≤ supportCount β := by
  have hrat : ((finCount (fun j : Fin p => nd.raw j == 2#8) +
      finCount (fun g : Fin 64 => bit64Test nd.mm g.val) : Nat) : Rat) ≤ (supportCount β : Rat) :=
        by
    rw [Rat.natCast_add, finCount_cast_rat, finCount_cast_rat]
    unfold supportCount; rw [finCount_cast_rat]
    have hmpLe : finSum (fun g : Fin 64 => if bit64Test nd.mm g.val = true then (1 : Rat) else 0) ≤
        finSum (fun j : Fin p => if nd.raw j ≠ 2#8 ∧ β j ≠ 0 then (1 : Rat) else 0) := by
      have h1 : finSum (fun g : Fin 64 => if bit64Test nd.mm g.val = true then (1 : Rat) else 0) ≤
          finSum (fun g : Fin 64 => finSum (fun j : Fin p =>
            if nd.raw j = BitVec.ofNat 8 (3 + g.val) ∧ β j ≠ 0 then (1 : Rat) else 0)) := by
        refine finSum_le fun g => ?_
        by_cases hbt : bit64Test nd.mm g.val = true
        · simp only [hbt, ↓reduceIte]
          obtain ⟨j0, hj0r, hj0nz⟩ := hcons.2.2 g ((bit64Test_eq_true _ _).mp hbt)
          exact calc (1 : Rat) = finSum (fun j : Fin p => if j = j0 then (1 : Rat) else 0) :=
              (finSum_ite_eq j0 (1 : Rat)).symm
            _ ≤ _ := finSum_le fun j => by
              by_cases hjj : j = j0
              · subst hjj; simp [hj0r, hj0nz]
              · rw [ite_eq_right hjj]; split <;> decide
        · simp only [hbt]
          exact calc (0 : Rat) = finSum (fun _ : Fin p => (0 : Rat)) := finSum_zero.symm
            _ ≤ _ := finSum_le fun j => by split <;> decide
      have h2 : finSum (fun g : Fin 64 => finSum (fun j : Fin p =>
            if nd.raw j = BitVec.ofNat 8 (3 + g.val) ∧ β j ≠ 0 then (1 : Rat) else 0)) =
          finSum (fun j : Fin p => finSum (fun g : Fin 64 =>
            if nd.raw j = BitVec.ofNat 8 (3 + g.val) ∧ β j ≠ 0 then (1 : Rat) else 0)) :=
        finSum_swap _
      have h3 : finSum (fun j : Fin p => finSum (fun g : Fin 64 =>
            if nd.raw j = BitVec.ofNat 8 (3 + g.val) ∧ β j ≠ 0 then (1 : Rat) else 0)) ≤
          finSum (fun j : Fin p => if nd.raw j ≠ 2#8 ∧ β j ≠ 0 then (1 : Rat) else 0) := by
        refine finSum_le fun j => ?_
        by_cases hMP : ∃ g0 : Fin 64, nd.raw j = BitVec.ofNat 8 (3 + g0.val) ∧ β j ≠ 0
        · rcases hMP with ⟨g0, hg0r, hg0nz⟩
          have hne2 : nd.raw j ≠ 2#8 := by rw [hg0r]; exact (bv8_3_add_ne g0).2.2
          rw [ite_eq_left (by simp [hne2, hg0nz])]
          have hleG : finSum (fun g : Fin 64 =>
            if nd.raw j = BitVec.ofNat 8 (3 + g.val) ∧ β j ≠ 0 then (1 : Rat) else 0) ≤
              finSum (fun g : Fin 64 => if g = g0 then (1 : Rat) else 0) :=
            finSum_le fun g => by
              by_cases hgg : g = g0
              · subst hgg; simp [hg0r, hg0nz]
              · simp only [hgg, ↓reduceIte]
                have hneTag : nd.raw j ≠ BitVec.ofNat 8 (3 + g.val) := by
                  rw [hg0r]; intro heq
                  have h1 := congrArg BitVec.toNat heq; simp only [BitVec.toNat_ofNat] at h1
                  exact hgg (Fin.ext (by omega))
                simp [hneTag]
          rw [finSum_ite_eq g0 (1 : Rat)] at hleG; exact hleG
        · have hz : (fun g : Fin 64 => if nd.raw j = BitVec.ofNat 8 (3 + g.val) ∧
            β j ≠ 0 then (1 : Rat) else 0) =
              fun _ => 0 := funext fun g => by
            have hnot : ¬ (nd.raw j = BitVec.ofNat 8 (3 + g.val) ∧ β j ≠ 0) := fun h => hMP ⟨g, h⟩
            simp [hnot]
          rw [hz, finSum_zero]; split <;> decide
      grind
    have hsum : finSum (fun j : Fin p => if (nd.raw j == 2#8) = true then (1 : Rat) else 0) +
        finSum (fun j : Fin p => if nd.raw j ≠ 2#8 ∧ β j ≠ 0 then (1 : Rat) else 0) ≤
        finSum (fun j : Fin p => if (if β j = 0 then false else true) =
          true then (1 : Rat) else 0) := by
      rw [← finSum_add]
      refine finSum_le fun j => ?_
      by_cases h2 : nd.raw j = 2#8
      · have hnz := hcons.2.1 j h2
        simp [h2, hnz, Rat.add_zero]
      · by_cases hnz : β j = 0
        · simp [h2, hnz, Rat.add_zero]
        · simp [h2, hnz, Rat.zero_add]
    grind
  refine Classical.byContradiction fun hlt => ?_
  have hgt : supportCount β + 1 ≤ finCount (fun j : Fin p => nd.raw j == 2#8) +
      finCount (fun g : Fin 64 => bit64Test nd.mm g.val) := by omega
  have h1 : (supportCount β : Rat) + 1 ≤ ((finCount (fun j : Fin p => nd.raw j == 2#8) +
      finCount (fun g : Fin 64 => bit64Test nd.mm g.val) : Nat) : Rat) := by
    have hsub := Nat.add_sub_of_le hgt
    have hc : ((supportCount β + 1 + (finCount (fun j : Fin p => nd.raw j == 2#8) +
        finCount (fun g : Fin 64 => bit64Test nd.mm g.val) - (supportCount β + 1)) : Nat) : Rat) =
          _ :=
      congrArg (fun x : Nat => (x : Rat)) hsub
    simp only [Rat.natCast_add] at hc
    rw [show ((1 : Nat) : Rat) = 1 from rfl] at hc
    have hnn : (0 : Rat) ≤ ((finCount (fun j : Fin p => nd.raw j == 2#8) +
        finCount (fun g : Fin 64 => bit64Test nd.mm g.val) - (supportCount β + 1) : Nat) : Rat) :=
      Rat.natCast_nonneg
    grind
  grind

private theorem supportCount_le_k1_add_und {p : Nat} {nd : L0C1Node p} {β : RVec p}
    (hcons : L0C1NodeConsistent nd β) :
    supportCount β ≤
      finCount (fun k : Fin p => nd.raw k == 2#8) +
      finCount (fun k : Fin p => nd.raw k == 0#8 || decide (3 ≤ (nd.raw k).toNat)) := by
  have hle : (supportCount β : Rat) ≤
      ((finCount (fun k : Fin p => nd.raw k == 2#8) +
        finCount (fun k : Fin p => nd.raw k == 0#8 || decide (3 ≤
          (nd.raw k).toNat)) : Nat) : Rat) := by
    unfold supportCount
    simp only [Rat.natCast_add, finCount_cast_rat, ← finSum_add]
    refine finSum_le fun k => ?_
    by_cases hnz : β k = 0
    · simp [hnz]; split <;> split <;> grind
    · have hne1 : nd.raw k ≠ 1#8 := fun h1 => hnz (hcons.1 k h1)
      have htn : (nd.raw k).toNat ≠ 1 := fun h => hne1 (BitVec.eq_of_toNat_eq h)
      simp [hnz]
      by_cases h2 : nd.raw k = 2#8
      · simp [h2]; grind
      · have htn2 : (nd.raw k).toNat ≠ 2 := fun h => h2 (BitVec.eq_of_toNat_eq h)
        by_cases h0 : nd.raw k = 0#8
        · simp [h0]; grind
        · have htn0 : (nd.raw k).toNat ≠ 0 := fun h => h0 (BitVec.eq_of_toNat_eq h)
          have hge3 : 3 ≤ (nd.raw k).toNat := by omega
          simp [h2, h0, hge3]; grind
  refine Classical.byContradiction fun h => ?_
  have hgt : finCount (fun k : Fin p => nd.raw k == 2#8) +
      finCount (fun k : Fin p => nd.raw k == 0#8 || decide (3 ≤ (nd.raw k).toNat)) + 1 ≤
      supportCount β := by omega
  have hsub := Nat.add_sub_of_le hgt
  have hc : ((finCount (fun k : Fin p => nd.raw k == 2#8) +
      finCount (fun k : Fin p => nd.raw k == 0#8 || decide (3 ≤ (nd.raw k).toNat)) + 1 +
      (supportCount β - (finCount (fun k : Fin p => nd.raw k == 2#8) +
        finCount (fun k : Fin p => nd.raw k == 0#8 || decide (3 ≤ (nd.raw k).toNat)) +
          1)) : Nat) : Rat) = _ :=
    congrArg (fun x : Nat => (x : Rat)) hsub
  simp only [Rat.natCast_add] at hc
  rw [show ((1 : Nat) : Rat) = 1 from rfl] at hc
  have hnn : (0 : Rat) ≤ ((supportCount β - (finCount (fun k : Fin p => nd.raw k == 2#8) +
      finCount (fun k : Fin p => nd.raw k == 0#8 || decide (3 ≤ (nd.raw k).toNat)) +
        1) : Nat) : Rat) :=
    Rat.natCast_nonneg
  grind

private theorem box_infeas_minEff {loBit hiBit dminBit : BitVec 64} {loO hiO : Option Rat}
    (hloD : decodeLoBound loBit = some loO) (hhiD : decodeHiBound hiBit = some hiO)
    (hdF : f64IsFinite dminBit = true)
    (hgt : fcmpLeaf .gt .d loBit (dminBit ^^^ 0x8000000000000000#64) = true)
    (hlt : fcmpLeaf .lt .d hiBit dminBit = true) :
    ∀ z : Rat, loSat loO z → hiSat hiO z → f64ValRat dminBit ≤ z.abs → False := by
  have hloF : f64IsFinite loBit = true ∧ loO = some (f64ValRat loBit) := by
    unfold decodeLoBound at hloD
    by_cases hf : f64IsFinite loBit = true
    · simp only [hf, ↓reduceIte, Option.some.injEq] at hloD; exact ⟨hf, hloD.symm⟩
    · simp only [hf, Bool.false_eq_true, ↓reduceIte] at hloD
      split at hloD
      · rename_i heq; have hni : loBit = ivNInfBits := beq_iff_eq.mp heq
        subst hni
        have hndF : f64IsFinite (dminBit ^^^ 0x8000000000000000#64) = true := by
          rw [f64IsFinite_fneg]; exact hdF
        have hfa : (unpackFloat .d (dminBit ^^^ 0x8000000000000000#64)).isFinite = true :=
          (f64IsFinite_iff_isFinite _).symm.trans hndF
        unfold fcmpLeaf at hgt
        rw [show ivNInfBits = 0xFFF0000000000000#64 from rfl, unpack_ninf] at hgt
        cases hu : unpackFloat .d (dminBit ^^^ 0x8000000000000000#64) with
        | notANumber | infinity _ => rw [hu] at hfa; cases hfa
        | zero _ | finite _ _ _ _ => rw [hu] at hgt; cases hgt
      · cases hloD
  have hhiF : f64IsFinite hiBit = true ∧ hiO = some (f64ValRat hiBit) := by
    unfold decodeHiBound at hhiD
    by_cases hf : f64IsFinite hiBit = true
    · simp only [hf, ↓reduceIte, Option.some.injEq] at hhiD; exact ⟨hf, hhiD.symm⟩
    · simp only [hf, Bool.false_eq_true, ↓reduceIte] at hhiD
      split at hhiD
      · rename_i heq; have hpi : hiBit = ivPInfBits := beq_iff_eq.mp heq
        subst hpi
        have hfa : (unpackFloat .d dminBit).isFinite = true :=
          (f64IsFinite_iff_isFinite _).symm.trans hdF
        unfold fcmpLeaf at hlt
        rw [show ivPInfBits = 0x7FF0000000000000#64 from rfl, unpack_pinf] at hlt
        cases hu : unpackFloat .d dminBit with
        | notANumber | infinity _ => rw [hu] at hfa; cases hfa
        | zero _ | finite _ _ _ _ => rw [hu] at hlt; cases hlt
      · cases hhiD
  have hndF : f64IsFinite (dminBit ^^^ 0x8000000000000000#64) = true := by rwa [f64IsFinite_fneg]
  have hloGt : -f64ValRat dminBit < f64ValRat loBit := by
    have h := (fcmpLeaf_eq_rat_gt hloF.1 hndF).mp hgt
    rwa [f64ValRat_neg] at h
  have hhiLt : f64ValRat hiBit < f64ValRat dminBit := (fcmpLeaf_eq_rat_lt hhiF.1 hdF).mp hlt
  intro z hlo hhi habs
  rw [hloF.2] at hlo; rw [hhiF.2] at hhi
  change f64ValRat loBit ≤ z at hlo; change z ≤ f64ValRat hiBit at hhi
  unfold Rat.abs at habs; split at habs <;> grind

private theorem box_infeas_zero {loBit hiBit : BitVec 64} {loO hiO : Option Rat}
    (hloD : decodeLoBound loBit = some loO) (hhiD : decodeHiBound hiBit = some hiO)
    (heqL : fcmpLeaf .eq .d loBit 0#64 = true) (heqH : fcmpLeaf .eq .d hiBit 0#64 = true) :
    ∀ z : Rat, loSat loO z → hiSat hiO z → z = 0 := by
  have hloF : f64IsFinite loBit = true ∧ loO = some (f64ValRat loBit) := by
    unfold decodeLoBound at hloD
    by_cases hf : f64IsFinite loBit = true
    · simp only [hf, ↓reduceIte, Option.some.injEq] at hloD; exact ⟨hf, hloD.symm⟩
    · simp only [hf, Bool.false_eq_true, ↓reduceIte] at hloD
      split at hloD
      · rename_i heq; have hni : loBit = ivNInfBits := beq_iff_eq.mp heq
        subst hni; exact absurd heqL (by decide)
      · cases hloD
  have hhiF : f64IsFinite hiBit = true ∧ hiO = some (f64ValRat hiBit) := by
    unfold decodeHiBound at hhiD
    by_cases hf : f64IsFinite hiBit = true
    · simp only [hf, ↓reduceIte, Option.some.injEq] at hhiD; exact ⟨hf, hhiD.symm⟩
    · simp only [hf, Bool.false_eq_true, ↓reduceIte] at hhiD
      split at hhiD
      · rename_i heq; have hpi : hiBit = ivPInfBits := beq_iff_eq.mp heq
        subst hpi; exact absurd heqH (by decide)
      · cases hhiD
  have hl0 : f64ValRat loBit = 0 := by
    have h := (fcmpLeaf_eq_rat_eq hloF.1 f64IsFinite_zero).mp heqL
    rwa [f64ValRat_zero] at h
  have hh0 : f64ValRat hiBit = 0 := by
    have h := (fcmpLeaf_eq_rat_eq hhiF.1 f64IsFinite_zero).mp heqH
    rwa [f64ValRat_zero] at h
  intro z hlo hhi
  rw [hloF.2, hl0] at hlo; rw [hhiF.2, hh0] at hhi
  change (0 : Rat) ≤ z at hlo; change z ≤ 0 at hhi; grind

/-! ### Compact State Splits for Functions 16 & 17 -/

private def infStShield (stPtr : BitVec 64) (st : BwenL0C1StateStruct) : Mem 64 → Prop :=
  Shield (array64 stPtr [st.cert.certified, st.cert.D_lo, st.cert.P_hi, st.cert.gap_hi] ⋆
    array64 (stPtr + 40#64) [st.cert.tmp_lo, st.cert.tmp_hi, st.pPoolPHi, st.pPoolBeta,
      st.pWork2n, st.pColNormHi, st.pColNormOk] ⋆
    array64 (stPtr + 112#64) [st.pTileAssign, st.pTileTheta, st.pTileF64, st.pTileU64,
      st.pTileClG, st.pTileMpMax] ⋆
    array64 (stPtr + 168#64) [st.pCjBuf, st.pTmpBeta] ⋆
    array64 (stPtr + 200#64) [st.poolM, st.maxDepth, st.nComps, st.nEvents] ⋆
    cell64 (stPtr + 240#64) st.poolLen ⋆
    array64 (stPtr + 256#64) [st.tileCnt, st.curPos, st.leavesChecked] ⋆
    array64 (stPtr + 288#64) [st.nCoeffHi, st.etaN, st.minDLo])

private abbrev infStCells (stPtr : BitVec 64) (st : BwenL0C1StateStruct)
    (errC sp' : BitVec 64) : Mem 64 → Prop :=
  cell64 (stPtr + 32#64) errC ⋆
  cell64 (stPtr + 96#64) st.pStackAssign ⋆ cell64 (stPtr + 104#64) st.pStackMm ⋆
  cell64 (stPtr + 160#64) st.pTileMpCnt ⋆ cell64 (stPtr + 184#64) st.flags ⋆
  cell64 (stPtr + 192#64) st.cardK ⋆ cell64 (stPtr + 232#64) st.stride ⋆
  cell64 (stPtr + 248#64) sp' ⋆ cell64 (stPtr + 280#64) st.deltaMin ⋆
  infStShield stPtr st

fc_unfold infStCells

private theorem bv8_eq_of_setWidth32_eq {a b : BitVec 8}
    (h : BitVec.setWidth 32 a = BitVec.setWidth 32 b) : a = b := by
  have h' := congrArg BitVec.toNat h
  simp only [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans a.isLt (by decide : 2 ^ 8 <
    2 ^ 32)),
    Nat.mod_eq_of_lt (Nat.lt_trans b.isLt (by decide : 2 ^ 8 < 2 ^ 32))] at h'
  exact BitVec.eq_of_toNat_eq h'

private theorem bv8_ne_of_setWidth32_ne {a b : BitVec 8}
    (h : BitVec.setWidth 32 a ≠ BitVec.setWidth 32 b) : a ≠ b :=
  fun heq => h (congrArg (BitVec.setWidth 32) heq)

private theorem wp_join_group_eb {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {bodies : Tup Cont [ts] → Blocks Val Cont rs [ts]}
    {entry : Tup Cont [ts] → Expr Val Cont rs} (Inv : Tup Val ts → Mem 64 → Prop)
    (hentry : ∀ (J : Cont ts), (∀ xs m', Inv xs m' → J xs m') → wp Γ Q X (entry (J, ())) m)
    (hbody : ∀ (J : Cont ts) xs m', Inv xs m' → wp Γ Q X ((bodies (J, ())).get Member.here xs) m') :
    wp Γ Q X (Expr.group bodies entry) m :=
  wp_join_group Inv hbody hentry

private theorem l0c1StMem_split_inf (stPtr : BitVec 64) (st : BwenL0C1StateStruct) :
    BwenL0C1StateMem stPtr st = infStCells stPtr st st.cert.err_code st.sp := by
  unfold BwenL0C1StateMem infStCells infStShield Shield
  rw [l0c1StList_eq]; unfold l0c1StList
  let a0 := [st.cert.certified, st.cert.D_lo, st.cert.P_hi, st.cert.gap_hi]
  let a1 := [st.cert.err_code]
  let a2 := [st.cert.tmp_lo, st.cert.tmp_hi, st.pPoolPHi, st.pPoolBeta, st.pWork2n, st.pColNormHi,
    st.pColNormOk]
  let a3 := [st.pStackAssign, st.pStackMm]
  let a4 := [st.pTileAssign, st.pTileTheta, st.pTileF64, st.pTileU64, st.pTileClG, st.pTileMpMax]
  let a5 := [st.pTileMpCnt]
  let a6 := [st.pCjBuf, st.pTmpBeta]
  let a7 := [st.flags, st.cardK]
  let a8 := [st.poolM, st.maxDepth, st.nComps, st.nEvents]
  let a9 := [st.stride, st.poolLen, st.sp]
  let a10 := [st.tileCnt, st.curPos, st.leavesChecked]
  let a11 := [st.deltaMin]
  let a12 := [st.nCoeffHi, st.etaN, st.minDLo]
  change array64 stPtr (a0 ++ a1 ++ a2 ++ a3 ++ a4 ++ a5 ++ a6 ++ a7 ++ a8 ++ a9 ++ a10 ++ a11 ++
    a12) = _
  repeat rw [array64_append]
  have hl : a0.length = 4 ∧ a1.length = 1 ∧ a2.length = 7 ∧ a3.length = 2 ∧ a4.length = 6 ∧
      a5.length = 1 ∧ a6.length = 2 ∧ a7.length = 2 ∧ a8.length = 4 ∧ a9.length = 3 ∧
      a10.length = 3 ∧ a11.length = 1 :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  simp only [List.length_append, hl]
  have hc1 : array64 (stPtr + BitVec.ofNat 64 (8 * 4)) a1 = cell64 (stPtr +
    32#64) st.cert.err_code := by
    change (cell64 (stPtr + 32#64) st.cert.err_code ⋆ emp) = _; rw [sep_emp]
  have hc3 : array64 (stPtr + BitVec.ofNat 64 (8 * (4 + 1 + 7))) a3 =
      (cell64 (stPtr + 96#64) st.pStackAssign ⋆ cell64 (stPtr + 104#64) st.pStackMm) := by
    change (cell64 (stPtr + 96#64) st.pStackAssign ⋆ (cell64 (stPtr + 96#64 + 8#64) st.pStackMm ⋆
      emp)) = _
    rw [sep_emp, show stPtr + 96#64 + 8#64 = stPtr + 104#64 by rw [BitVec.add_assoc]; rfl]
  have hc5 : array64 (stPtr + BitVec.ofNat 64 (8 * (4 + 1 + 7 + 2 + 6))) a5 =
      cell64 (stPtr + 160#64) st.pTileMpCnt := by
    change (cell64 (stPtr + 160#64) st.pTileMpCnt ⋆ emp) = _; rw [sep_emp]
  have hc7 : array64 (stPtr + BitVec.ofNat 64 (8 * (4 + 1 + 7 + 2 + 6 + 1 + 2))) a7 =
      (cell64 (stPtr + 184#64) st.flags ⋆ cell64 (stPtr + 192#64) st.cardK) := by
    change (cell64 (stPtr + 184#64) st.flags ⋆ (cell64 (stPtr + 184#64 + 8#64) st.cardK ⋆ emp)) = _
    rw [sep_emp, show stPtr + 184#64 + 8#64 = stPtr + 192#64 by rw [BitVec.add_assoc]; rfl]
  have hc9 : array64 (stPtr + BitVec.ofNat 64 (8 * (4 + 1 + 7 + 2 + 6 + 1 + 2 + 2 + 4))) a9 =
      (cell64 (stPtr + 232#64) st.stride ⋆ cell64 (stPtr + 240#64) st.poolLen ⋆
        cell64 (stPtr + 248#64) st.sp) := by
    change (cell64 (stPtr + 232#64) st.stride ⋆
      (cell64 (stPtr + 232#64 + 8#64) st.poolLen ⋆ (cell64 (stPtr + 232#64 + 8#64 + 8#64) st.sp ⋆
        emp))) = _
    rw [sep_emp, show stPtr + 232#64 + 8#64 = stPtr + 240#64 by rw [BitVec.add_assoc]; rfl,
      show stPtr + 240#64 + 8#64 = stPtr + 248#64 by rw [BitVec.add_assoc]; rfl]; ac_rfl
  have hc11 : array64 (stPtr + BitVec.ofNat 64 (8 * (4 + 1 + 7 + 2 + 6 + 1 + 2 + 2 + 4 + 3 +
    3))) a11 =
      cell64 (stPtr + 280#64) st.deltaMin := by
    change (cell64 (stPtr + 280#64) st.deltaMin ⋆ emp) = _; rw [sep_emp]
  rw [hc1, hc3, hc5, hc7, hc9, hc11]
  change (array64 stPtr a0 ⋆ _ ⋆ array64 (stPtr + 40#64) a2 ⋆ _ ⋆ array64 (stPtr + 112#64) a4 ⋆ _ ⋆
    array64 (stPtr + 168#64) a6 ⋆ _ ⋆ array64 (stPtr + 200#64) a8 ⋆ _ ⋆
    array64 (stPtr + 256#64) a10 ⋆ _ ⋆ array64 (stPtr + 288#64) a12) = _
  ac_rfl

private theorem l0c1StMem_join_inf (stPtr : BitVec 64) (st : BwenL0C1StateStruct)
    (errC sp' : BitVec 64) :
    infStCells stPtr st errC sp' =
      BwenL0C1StateMem stPtr { st with cert := { st.cert with err_code := errC }, sp := sp' } :=
  (l0c1StMem_split_inf stPtr { st with cert := { st.cert with err_code := errC }, sp := sp' }).symm

private def infTag6Sh (stPtr : BitVec 64) (st0 : BwenL0C1StateStruct) (sb0 : L0C1Bufs)
    (RprobSh RsaRest RsbSh : Mem 64 → Prop) : Mem 64 → Prop :=
  Shield (RprobSh ⋆ cell64 (stPtr + 32#64) st0.cert.err_code ⋆
    cell64 (stPtr + 96#64) st0.pStackAssign ⋆ cell64 (stPtr + 104#64) st0.pStackMm ⋆
    cell64 (stPtr + 184#64) st0.flags ⋆ cell64 (stPtr + 192#64) st0.cardK ⋆
    cell64 (stPtr + 232#64) st0.stride ⋆ cell64 (stPtr + 248#64) st0.sp ⋆
    infStShield stPtr st0 ⋆ RsaRest ⋆ array64 st0.pStackMm sb0.stackMmWs ⋆ RsbSh)

/-! ## 2. `l0c1_step_infeas_collapse_wp` (Function 16) -/

public section

private c0_subexpr! infeasTag6Loop2Sub from l0c1_step_infeas_collapse_body at
  [to_jnz 1, jnzF, to_jnz 1, jnzT, to_loop 2]

private c0_subexpr! infeasTag6Loop3Sub from l0c1_step_infeas_collapse_body at
  [to_jnz 1, jnzF, to_jnz 1, jnzT, to_loop 3]

private theorem infeas_tag6_loop3_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr stPtr k1 nUnd : BitVec 64} {exactKB boxInf : Bool}
    {ps : BwenL0C1ProbStruct} {pb : L0C1ProbBufs} {P : UnifiedProb}
    {lam0 : RVec P.p} {compId : Fin P.p → Nat}
    {st0 : BwenL0C1StateStruct} {sb0 : L0C1Bufs}
    {tileLeaves : List (L0C1TileLeaf P.p)} {tolR : Rat} {extra : RVec P.p → Prop}
    {topInit : List (BitVec 8)} {mc2 : List (BitVec 64)}
    {R RprobSh RsbSh RsaRest : Mem 64 → Prop} {m2 : Mem 64}
    (hpM : P.p ≤ l0c1MaxP) (hStrEq : st0.stride.toNat = bwenAlign8 P.p)
    (hSaL : sb0.stackAssignBs.length = st0.maxDepth.toNat * bwenAlign8 P.p)
    (_hMmL : sb0.stackMmWs.length = st0.maxDepth.toNat)
    (_hMcL : sb0.tileMpCntWs.length = l0c1TileB * 64)
    (hspPos : 0 < st0.sp.toNat) (hspLe : st0.sp.toNat ≤ st0.maxDepth.toNat)
    (hspm1 : (st0.sp - 1#64).toNat = st0.sp.toNat - 1)
    (hProdLt : st0.maxDepth.toNat * bwenAlign8 P.p < 2 ^ 40)
    (h0BV : ((0 : BitVec 64)).toNat = 0)
    (hPtSelf : L0C1PtEq st0 st0)
    (hExactEq : exactKB = l0c1HasExactK st0.flags)
    (htopL : topInit.length = bwenAlign8 P.p)
    (htopDef : topInit = (sb0.stackAssignBs.drop ((st0.sp.toNat - 1) *
      bwenAlign8 P.p)).take (bwenAlign8 P.p))
    (hmc2L : mc2.length = l0c1TileB * 64)
    (hm2 : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
        ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆ RprobSh ⋆
      infStCells stPtr st0 st0.cert.err_code st0.sp ⋆
      array (t := i8) (st0.pStackAssign + (st0.sp - 1#64) * st0.stride) topInit ⋆ RsaRest ⋆
      array64 st0.pStackMm sb0.stackMmWs ⋆ array64 st0.pTileMpCnt mc2 ⋆ RsbSh ⋆ R) m2)
    (hRsaRest : RsaRest = Shield (array (t :=
      i8) st0.pStackAssign (sb0.stackAssignBs.take ((st0.sp.toNat - 1) * bwenAlign8 P.p)) ⋆
      array (t := i8) (st0.pStackAssign + BitVec.ofNat 64 ((st0.sp.toNat - 1) * bwenAlign8 P.p +
        bwenAlign8 P.p))
        (sb0.stackAssignBs.drop ((st0.sp.toNat - 1) * bwenAlign8 P.p + bwenAlign8 P.p))))
    (hInv0 : L0C1PoolInv P lam0 st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) compId
      st0.poolM.toNat
      (decodePool P.p sb0.poolPHiWs sb0.poolBetaWs st0.poolLen.toNat) tolR
      (decodeL0C1Node P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat - 1) ::
        decodeL0C1Stack P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat -
          1)) tileLeaves extra)
    (hk1Eq : k1.toNat = finCount (fun k : Fin P.p =>
      (decodeL0C1Node P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat -
        1)).raw k == 2#8))
    (hnuEq : nUnd.toNat = finCount (fun k : Fin P.p =>
      (decodeL0C1Node P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat -
        1)).raw k == 0#8 ||
      decide ((decodeL0C1Node P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat -
        1)).raw k ≥ 3#8)))
    (hmcAll : ∀ g : Fin 64, (mc2.getD g.val 0#64).toNat =
      finCount (fun k : Fin P.p =>
        (decodeL0C1Node P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat -
          1)).raw k == BitVec.ofNat 8 (3 + g.val)))
    (hboxOk : boxInf = true → ∀ β : RVec P.p,
      L0C1Feas P st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) compId β →
      ¬ L0C1NodeConsistent (decodeL0C1Node P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs
        (st0.sp.toNat - 1)) β)
    (hPack : ∀ (errC sp' : BitVec 64) (sa' : List (BitVec 8)) (mc' : List (BitVec 64)) (m' :
      Mem 64),
      (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
          ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆ RprobSh ⋆
        infStCells stPtr st0 errC sp' ⋆
        array (t := i8) st0.pStackAssign sa' ⋆ array64 st0.pStackMm sb0.stackMmWs ⋆
        array64 st0.pTileMpCnt mc' ⋆ RsbSh ⋆ R) m' →
      (L0C1ProbMem probPtr ps pb ⋆
        L0C1StateMem stPtr { st0 with cert := { st0.cert with err_code := errC }, sp := sp' }
          { sb0 with stackAssignBs := sa', tileMpCntWs := mc' } ⋆ R) m')
    (hMkWf : ∀ (sa' : List (BitVec 8)) (mc' : List (BitVec 64)),
      sa'.length = st0.maxDepth.toNat * bwenAlign8 P.p → mc'.length = l0c1TileB * 64 →
      L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat
        { sb0 with stackAssignBs := sa', tileMpCntWs := mc' })
    (hErrRow : ∀ (mc' : List (BitVec 64)) (m' : Mem 64), mc'.length = l0c1TileB * 64 →
      (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
          ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆ RprobSh ⋆
        infStCells stPtr st0 8#64 st0.sp ⋆
        array (t := i8) (st0.pStackAssign + (st0.sp - 1#64) * st0.stride) topInit ⋆ RsaRest ⋆
        array64 st0.pStackMm sb0.stackMmWs ⋆ array64 st0.pTileMpCnt mc' ⋆ RsbSh ⋆ R) m' →
      Q (false, ()) m')
    (hQ : ∀ (ok : Bool) (st' : BwenL0C1StateStruct) (sb' : L0C1Bufs) (m' : Mem 64),
      L0C1PtEq st' st0 →
      st'.poolLen = st0.poolLen → st'.tileCnt = st0.tileCnt → st'.curPos = st0.curPos →
      st'.leavesChecked = st0.leavesChecked → st'.minDLo = st0.minDLo →
      st'.sp.toNat ≤ st0.maxDepth.toNat →
      sb'.poolPHiWs = sb0.poolPHiWs → sb'.poolBetaWs = sb0.poolBetaWs →
      sb'.colNormHiWs = sb0.colNormHiWs → sb'.colNormOkBs = sb0.colNormOkBs →
      sb'.stackMmWs = sb0.stackMmWs → sb'.tileAssignBs = sb0.tileAssignBs →
      sb'.tileThetaWs = sb0.tileThetaWs → sb'.tileF64Ws = sb0.tileF64Ws →
      sb'.tileU64Ws = sb0.tileU64Ws →
      L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb' →
      (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr st' sb' ⋆ R) m' →
      (ok = true →
        L0C1PoolInv P lam0 st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) compId st0.poolM.toNat
          (decodePool P.p sb0.poolPHiWs sb0.poolBetaWs st0.poolLen.toNat) tolR
          (decodeL0C1Stack P.p st0.stride.toNat sb'.stackAssignBs sb0.stackMmWs st'.sp.toNat)
            tileLeaves extra) →
      Q (ok, ()) m') :
    wp Γ Q X (infeasTag6Loop3Sub stPtr st0.cardK exactKB (sb0.stackMmWs.getD (st0.sp.toNat -
      1) 0#64) k1 nUnd boxInf) m2 := by
  unfold infeasTag6Loop3Sub
  let ndTop : L0C1Node P.p := decodeL0C1Node P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs
    (st0.sp.toNat - 1)
  let restStack : List (L0C1Node P.p) := decodeL0C1Stack P.p (bwenAlign8 P.p) sb0.stackAssignBs
    sb0.stackMmWs (st0.sp.toNat - 1)
  have hMmTopEq : sb0.stackMmWs.getD (st0.sp.toNat - 1) 0#64 = ndTop.mm := rfl
  have hmc2L' : mc2.length = 1024 := by unfold l0c1TileB at hmc2L; exact hmc2L
  refine wp_loop_inv_same (ts := [i64, i64, .bool])
    (fun (gBV, mpAct, empMp, ()) =>
      gBV.toNat ≤ 64 ∧
      mpAct.toNat = finCount (fun g : Fin 64 =>
        decide (g.val < gBV.toNat) && bit64Test ndTop.mm g.val) ∧
      (empMp = true → ∀ β : RVec P.p,
        L0C1Feas P st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) compId β →
        ¬ L0C1NodeConsistent ndTop β))
    (fun (gBV, _, _, ()) => 64 - gBV.toNat)
    (fun J3 hJ3 => by
      sym =>
        fsteps
        all_goals tactic =>
          first
          | exact ⟨by rw [h0BV]; omega, by rw [h0BV, finCount_lt_zero'], fun h => nomatch h⟩
          | exact ⟨by rw [h0BV, finCount_lt_zero'], fun h => nomatch h⟩
          | (rw [h0BV]; omega)
          | rw [h0BV, finCount_lt_zero']
          | (intro h; cases h))
    (fun J3 (gBV, mpAct, empMp, ()) ⟨hgLe3, hmpActEq, hempOk⟩ ih3 => ?_)
  by_cases hgDone : 64 ≤ gBV.toNat
  · -- Exit Loop 3 (`g == 64`): check infeasibility condition & pop `sp = sp - 1`!
    have hgEq : gBV.toNat = 64 := by omega
    rw [hgEq, finCount_lt_full] at hmpActEq
    have hk1Eq' : k1.toNat = finCount (fun k : Fin P.p => ndTop.raw k == 2#8) := hk1Eq
    have hnuEq' : nUnd.toNat = finCount (fun k : Fin P.p =>
      ndTop.raw k == 0#8 || decide (ndTop.raw k ≥ 3#8)) := hnuEq
    have hNoInfPop : (boxInf = true ∨ empMp = true ∨ st0.cardK.toNat < k1.toNat + mpAct.toNat ∨
        (l0c1HasExactK st0.flags = true ∧ k1.toNat + nUnd.toNat < st0.cardK.toNat)) →
        ∀ β : RVec P.p,
          L0C1Feas P st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) compId β →
          ¬ L0C1NodeConsistent ndTop β := by
      intro hWhy β hβ hcons
      rcases hWhy with h1 | h2 | h3 | ⟨hex, h4⟩
      · exact hboxOk h1 β hβ hcons
      · exact hempOk h2 β hβ hcons
      · have hge := supportCount_ge_k1_add_mp hcons
        have hcard := hβ.2.1; unfold l0c1CardMode at hcard
        by_cases hx : l0c1HasExactK st0.flags = true
        · simp only [hx, ↓reduceIte, CardFeas] at hcard; omega
        · simp only [Bool.eq_false_iff.mpr hx, Bool.false_eq_true, ↓reduceIte, CardFeas] at hcard;
          omega
      · have hle := supportCount_le_k1_add_und hcons
        have hcard := hβ.2.1; unfold l0c1CardMode at hcard
        simp only [hex, ↓reduceIte, CardFeas] at hcard
        have hnuSame : finCount (fun k : Fin P.p =>
          ndTop.raw k == 0#8 || decide (3 ≤ (ndTop.raw k).toNat)) =
            finCount (fun k : Fin P.p => ndTop.raw k == 0#8 || decide (ndTop.raw k ≥ 3#8)) := by
          refine congrArg finCount (funext fun k => ?_)
          simp [BitVec.le_def]
        omega
    have hRej := array_i8_row_rejoin (base := st0.pStackAssign) (rowNew := topInit) (rBV :=
      st0.sp - 1#64) (sBV := st0.stride)
      hSaL htopL (by rw [hspm1]; omega) hStrEq hProdLt
    have hSaEq : sb0.stackAssignBs.take ((st0.sp - 1#64).toNat * bwenAlign8 P.p) ++
        topInit ++ sb0.stackAssignBs.drop ((st0.sp - 1#64).toNat * bwenAlign8 P.p +
          bwenAlign8 P.p) =
        sb0.stackAssignBs := by
      rw [hspm1]; rw [htopDef]
      rw [List.append_assoc, ← List.drop_drop, List.take_append_drop, List.take_append_drop]
    have hPopOk : (boxInf = true ∨ empMp = true ∨ st0.cardK.toNat < k1.toNat + mpAct.toNat ∨
        (l0c1HasExactK st0.flags = true ∧ k1.toNat + nUnd.toNat < st0.cardK.toNat)) →
        ∀ m', (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
            ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆ RprobSh ⋆
          infStCells stPtr st0 st0.cert.err_code (st0.sp - 1#64) ⋆
          array (t := i8) (st0.pStackAssign + (st0.sp - 1#64) * st0.stride) topInit ⋆ RsaRest ⋆
          array64 st0.pStackMm sb0.stackMmWs ⋆ array64 st0.pTileMpCnt mc2 ⋆ RsbSh ⋆ R) m' →
        Q (true, ()) m' := by
      intro hWhy m' hm'
      refine hQ true { st0 with sp := st0.sp - 1#64 } { sb0 with tileMpCntWs := mc2 } m'
        hPtSelf rfl rfl rfl rfl rfl (by rw [hspm1]; omega)
        rfl rfl rfl rfl rfl rfl rfl rfl rfl (hMkWf sb0.stackAssignBs mc2 hSaL hmc2L)
        (hPack _ _ _ _ m' (by
          rw [hRsaRest] at hm'; unfold Shield at hm'; rw [← hspm1] at hm'
          rw [← hSaEq, ← hRej.2.2]; framecalc))
        fun _ => ?_
      rw [hStrEq, hspm1]
      exact l0c1_poolInv_infeas hInv0 (hNoInfPop hWhy)
    have hk1B : k1.toNat ≤ P.p := by rw [hk1Eq']; exact finCount_le_card _
    have hnuB : nUnd.toNat ≤ P.p := by rw [hnuEq']; exact finCount_le_card _
    have hmpB : mpAct.toNat ≤ 64 := by rw [hmpActEq]; exact finCount_le_card _
    have hp16k : P.p ≤ 16384 := by unfold l0c1MaxP at hpM; exact hpM
    have hAdd1 : (k1 + mpAct).toNat = k1.toNat + mpAct.toNat := by
      rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
    have hAdd2 : (k1 + nUnd).toNat = k1.toNat + nUnd.toNat := by
      rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
    sym =>
      fsteps
      all_goals tactic =>
        first
        | exact hErrRow mc2 _ hmc2L (by framecalc)
        | exact hPopOk (Or.inl (by assumption)) _ (by framecalc)
        | exact hPopOk (Or.inr (Or.inl (by assumption))) _ (by framecalc)
        | exact hPopOk (Or.inr (Or.inr (Or.inl (by omega)))) _ (by framecalc)
        | exact hPopOk (Or.inr (Or.inr (Or.inr ⟨by rw [← hExactEq]; assumption,
            by omega⟩))) _ (by framecalc)
  · -- Body of Loop 3 (`g < 64`)
    have hgLt3 : gBV.toNat < 64 := by omega
    have hg1 := bv64_add1_toNat gBV (by omega)
    let gF : Fin 64 := ⟨gBV.toNat, hgLt3⟩
    have hmpB : mpAct.toNat ≤ 64 := by rw [hmpActEq]; exact finCount_le_card _
    have hmp1 : (mpAct + 1).toNat = mpAct.toNat + 1 := bv64_add1_toNat mpAct (by omega)
    sym =>
      fsteps
      all_goals tactic =>
        first
        | (rw [hg1]; omega)
        | (-- `((mm >> g) & 1) == 0`
           have hbtF : bit64Test ndTop.mm gBV.toNat = false :=
             Bool.eq_false_iff.mpr fun h => by
               rw [bit64Test_eq_true, ← hMmTopEq] at h
               have h0 : ((sb0.stackMmWs.getD (st0.sp.toNat -
                 1) 0#64 >>> (gBV.toNat % 64)) &&& 1#64) = 0#64 := by
                 first | assumption | (rw [Nat.mod_eq_of_lt hgLt3]; assumption)
               rw [Nat.mod_eq_of_lt hgLt3] at h0
               rw [h0] at h; cases h
           exact ⟨by rw [hg1]; omega,
             by rw [hg1, finCount_fin64_step hgLt3, hmpActEq]; simp [hbtF], hempOk⟩)
        | (-- `((mm >> g) & 1) != 0` & `mc2[g] != 0`
           have hnz : mc2[gBV.toNat]'(by unfold l0c1TileB at *; omega) ≠ 0 := by assumption
           have hbt : bit64Test ndTop.mm gBV.toNat = true := by
             rw [bit64Test_eq_true, ← hMmTopEq]
             exact bit_test_ne_zero_iff.mp (by assumption)
           exact ⟨by rw [hg1]; omega,
             by rw [hg1, hmp1, finCount_fin64_step hgLt3, hmpActEq]; simp [hbt], hempOk⟩)
        | (-- `((mm >> g) & 1) != 0` & `mc2[g] == 0` → `empMp = true`!
           have hbt : bit64Test ndTop.mm gF.val = true := by
             rw [bit64Test_eq_true, ← hMmTopEq]
             exact bit_test_ne_zero_iff.mp (by assumption)
           have hbt' : bit64Test ndTop.mm gBV.toNat = true := hbt
           have hmc0 : (mc2.getD gF.val 0#64).toNat = 0 := by
             rw [← getElem_eq_getD mc2 0#64 (by unfold l0c1TileB at *; omega) rfl]
             have h : mc2[gBV.toNat]'(by unfold l0c1TileB at *; omega) = 0 := by assumption
             rw [h]; rfl
           exact ⟨by rw [hg1]; omega,
             by rw [hg1, hmp1, finCount_fin64_step hgLt3, hmpActEq]; simp [hbt'],
             fun _ β _ hcons => by
               obtain ⟨j0, hj0r, _⟩ := hcons.2.2 gF ((bit64Test_eq_true _ _).mp hbt)
               have hc0 := hmcAll gF; rw [hmc0] at hc0
               have hrat : (0 : Rat) = finSum (fun k : Fin P.p =>
                   if (ndTop.raw k == BitVec.ofNat 8 (3 + gF.val)) = true then (1 : Rat) else 0) :=
                     by
                 rw [← finCount_cast_rat, ← hc0]; rfl
               have hge1 : finSum (fun k : Fin P.p => if k = j0 then (1 : Rat) else 0) ≤
                   finSum (fun k : Fin P.p =>
                     if (ndTop.raw k == BitVec.ofNat 8 (3 + gF.val)) =
                       true then (1 : Rat) else 0) :=
                 finSum_le fun k => by
                   by_cases hkj : k = j0
                   · subst hkj; simp [hj0r]
                   · rw [ite_eq_right hkj]; split
                     · exact (by decide : (0 : Rat) ≤ 1)
                     · exact Rat.le_refl
               rw [finSum_ite_eq] at hge1
               grind⟩)

private theorem infeas_tag6_loop2_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr stPtr topPtr : BitVec 64} {exactKB minEffB : Bool}
    {ps : BwenL0C1ProbStruct} {pb : L0C1ProbBufs} {P : UnifiedProb}
    {lam0 : RVec P.p} {compId : Fin P.p → Nat}
    {st0 : BwenL0C1StateStruct} {sb0 : L0C1Bufs}
    {tileLeaves : List (L0C1TileLeaf P.p)} {tolR : Rat} {extra : RVec P.p → Prop}
    {topInit : List (BitVec 8)} {mc1 : List (BitVec 64)}
    {R RprobSh RsbSh RsaRest : Mem 64 → Prop} {m1 : Mem 64}
    (hVal : ValidatedL0C1Prob ps pb P)
    (hPp : ps.p.toNat = P.p) (hpM : P.p ≤ l0c1MaxP)
    (hStrEq : st0.stride.toNat = bwenAlign8 P.p)
    (hSaL : sb0.stackAssignBs.length = st0.maxDepth.toNat * bwenAlign8 P.p)
    (hMmL : sb0.stackMmWs.length = st0.maxDepth.toNat)
    (hMcL : sb0.tileMpCntWs.length = l0c1TileB * 64)
    (hspPos : 0 < st0.sp.toNat) (hspLe : st0.sp.toNat ≤ st0.maxDepth.toNat)
    (hspm1 : (st0.sp - 1#64).toNat = st0.sp.toNat - 1)
    (hProdLt : st0.maxDepth.toNat * bwenAlign8 P.p < 2 ^ 40)
    (h0BV : ((0 : BitVec 64)).toNat = 0)
    (_h64BV : ((64 : BitVec 64)).toNat = 64)
    (hPtSelf : L0C1PtEq st0 st0)
    (hExactEq : exactKB = l0c1HasExactK st0.flags)
    (hMinEffEq : minEffB = l0c1HasMinEff st0.flags)
    (hMinEff : l0c1HasMinEff st0.flags = true → f64IsFinite st0.deltaMin = true ∧
      0 < f64ValRat st0.deltaMin)
    (htopPtr : st0.pStackAssign + (st0.sp - 1#64) * st0.stride = topPtr)
    (htopL : topInit.length = bwenAlign8 P.p)
    (htopDef : topInit = (sb0.stackAssignBs.drop ((st0.sp.toNat - 1) *
      bwenAlign8 P.p)).take (bwenAlign8 P.p))
    (hTopEq : ∀ k : Fin P.p, topInit.getD k.val 0#8 =
      (decodeL0C1Node P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat -
        1)).raw k)
    (hmc1L : mc1.length = l0c1TileB * 64)
    (hzeroAll : ∀ g : Fin 64, (mc1.getD g.val 0#64).toNat = 0)
    (hm1 : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
        ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆ RprobSh ⋆
      infStCells stPtr st0 st0.cert.err_code st0.sp ⋆
      array (t := i8) (st0.pStackAssign + (st0.sp - 1#64) * st0.stride) topInit ⋆ RsaRest ⋆
      array64 st0.pStackMm sb0.stackMmWs ⋆ array64 st0.pTileMpCnt mc1 ⋆ RsbSh ⋆ R) m1)
    (hRsaRest : RsaRest = Shield (array (t :=
      i8) st0.pStackAssign (sb0.stackAssignBs.take ((st0.sp.toNat - 1) * bwenAlign8 P.p)) ⋆
      array (t := i8) (st0.pStackAssign + BitVec.ofNat 64 ((st0.sp.toNat - 1) * bwenAlign8 P.p +
        bwenAlign8 P.p))
        (sb0.stackAssignBs.drop ((st0.sp.toNat - 1) * bwenAlign8 P.p + bwenAlign8 P.p))))
    (hInv0 : L0C1PoolInv P lam0 st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) compId
      st0.poolM.toNat
      (decodePool P.p sb0.poolPHiWs sb0.poolBetaWs st0.poolLen.toNat) tolR
      (decodeL0C1Node P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat - 1) ::
        decodeL0C1Stack P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat -
          1)) tileLeaves extra)
    (hPack : ∀ (errC sp' : BitVec 64) (sa' : List (BitVec 8)) (mc' : List (BitVec 64)) (m' :
      Mem 64),
      (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
          ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆ RprobSh ⋆
        infStCells stPtr st0 errC sp' ⋆
        array (t := i8) st0.pStackAssign sa' ⋆ array64 st0.pStackMm sb0.stackMmWs ⋆
        array64 st0.pTileMpCnt mc' ⋆ RsbSh ⋆ R) m' →
      (L0C1ProbMem probPtr ps pb ⋆
        L0C1StateMem stPtr { st0 with cert := { st0.cert with err_code := errC }, sp := sp' }
          { sb0 with stackAssignBs := sa', tileMpCntWs := mc' } ⋆ R) m')
    (hMkWf : ∀ (sa' : List (BitVec 8)) (mc' : List (BitVec 64)),
      sa'.length = st0.maxDepth.toNat * bwenAlign8 P.p → mc'.length = l0c1TileB * 64 →
      L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat
        { sb0 with stackAssignBs := sa', tileMpCntWs := mc' })
    (hErrRow : ∀ (mc' : List (BitVec 64)) (m' : Mem 64), mc'.length = l0c1TileB * 64 →
      (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
          ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆ RprobSh ⋆
        infStCells stPtr st0 8#64 st0.sp ⋆
        array (t := i8) (st0.pStackAssign + (st0.sp - 1#64) * st0.stride) topInit ⋆ RsaRest ⋆
        array64 st0.pStackMm sb0.stackMmWs ⋆ array64 st0.pTileMpCnt mc' ⋆ RsbSh ⋆ R) m' →
      Q (false, ()) m')
    (hQ : ∀ (ok : Bool) (st' : BwenL0C1StateStruct) (sb' : L0C1Bufs) (m' : Mem 64),
      L0C1PtEq st' st0 →
      st'.poolLen = st0.poolLen → st'.tileCnt = st0.tileCnt → st'.curPos = st0.curPos →
      st'.leavesChecked = st0.leavesChecked → st'.minDLo = st0.minDLo →
      st'.sp.toNat ≤ st0.maxDepth.toNat →
      sb'.poolPHiWs = sb0.poolPHiWs → sb'.poolBetaWs = sb0.poolBetaWs →
      sb'.colNormHiWs = sb0.colNormHiWs → sb'.colNormOkBs = sb0.colNormOkBs →
      sb'.stackMmWs = sb0.stackMmWs → sb'.tileAssignBs = sb0.tileAssignBs →
      sb'.tileThetaWs = sb0.tileThetaWs → sb'.tileF64Ws = sb0.tileF64Ws →
      sb'.tileU64Ws = sb0.tileU64Ws →
      L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb' →
      (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr st' sb' ⋆ R) m' →
      (ok = true →
        L0C1PoolInv P lam0 st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) compId st0.poolM.toNat
          (decodePool P.p sb0.poolPHiWs sb0.poolBetaWs st0.poolLen.toNat) tolR
          (decodeL0C1Stack P.p st0.stride.toNat sb'.stackAssignBs sb0.stackMmWs st'.sp.toNat)
            tileLeaves extra) →
      Q (ok, ()) m') :
    wp Γ Q X (infeasTag6Loop2Sub probPtr stPtr ps.p st0.cardK exactKB minEffB topPtr
      (sb0.stackMmWs.getD (st0.sp.toNat - 1) 0#64)) m1 := by
  unfold infeasTag6Loop2Sub
  subst htopPtr
  have hloL := hVal.hloL; have hhiL := hVal.hhiL
  have hStrGe : P.p ≤ bwenAlign8 P.p := by unfold bwenAlign8; omega
  let ndTop : L0C1Node P.p := decodeL0C1Node P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs
    (st0.sp.toNat - 1)
  refine wp_loop_inv (ts := [i64, i64, .bool, i64])
    (fun (k1, nUnd, boxInf, jBV, ()) m2 =>
      ∃ mc2 : List (BitVec 64),
        (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
            ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆ RprobSh ⋆
          infStCells stPtr st0 st0.cert.err_code st0.sp ⋆
          array (t := i8) (st0.pStackAssign + (st0.sp - 1#64) * st0.stride) topInit ⋆ RsaRest ⋆
          array64 st0.pStackMm sb0.stackMmWs ⋆ array64 st0.pTileMpCnt mc2 ⋆ RsbSh ⋆ R) m2 ∧
        mc2.length = l0c1TileB * 64 ∧ jBV.toNat ≤ P.p ∧
        k1.toNat = finCount (fun k : Fin P.p =>
          decide (k.val < jBV.toNat) && (ndTop.raw k == 2#8)) ∧
        nUnd.toNat = finCount (fun k : Fin P.p => decide (k.val < jBV.toNat) &&
          (ndTop.raw k == 0#8 || decide (3 ≤ (ndTop.raw k).toNat))) ∧
        (∀ g : Fin 64, (mc2.getD g.val 0#64).toNat =
          finCount (fun k : Fin P.p => decide (k.val < jBV.toNat) &&
            (ndTop.raw k == BitVec.ofNat 8 (3 + g.val)))) ∧
        (boxInf = true → ∀ β : RVec P.p,
          L0C1Feas P st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) compId β →
          ¬ L0C1NodeConsistent ndTop β))
    (fun (_, _, _, jBV, ()) _ => P.p - jBV.toNat)
    (fun J2 hJ2 => by
      sym => fsteps; tactic =>
        exact ⟨mc1, hm1, hmc1L, by omega, by rw [h0BV, finCount_lt_zero'],
          by rw [h0BV, finCount_lt_zero'], fun g => by rw [hzeroAll g, h0BV, finCount_lt_zero'],
          fun h => nomatch h⟩)
    (fun J2 (k1, nUnd, boxInf, jBV, ()) m2 ⟨mc2, hm2, hmc2L, hjLe2, hk1Eq, hnuEq, hmcEq,
      hboxOk⟩ ih2 => ?_)
  have hmc2L' : mc2.length = 1024 := by rw [hmc2L]; rfl
  by_cases hjDone : P.p ≤ jBV.toNat
  · have hjEqP : jBV.toNat = P.p := by omega
    rw [hjEqP, finCount_lt_full] at hk1Eq hnuEq
    have hmcFull : ∀ g : Fin 64, (mc2.getD g.val 0#64).toNat =
        finCount (fun k : Fin P.p => ndTop.raw k == BitVec.ofNat 8 (3 + g.val)) := by
      intro g; have h := hmcEq g; rwa [hjEqP, finCount_lt_full] at h
    sym =>
      fsteps_nogrp
      ftactic =>
        have hnuEq' : nUnd.toNat = finCount (fun k : Fin P.p =>
            ndTop.raw k == 0#8 || decide (ndTop.raw k ≥ 3#8)) := hnuEq
        fsplit_wp (infeas_tag6_loop3_wp hpM hStrEq hSaL hMmL hMcL hspPos hspLe hspm1 hProdLt h0BV
          hPtSelf hExactEq htopL htopDef hmc2L hm2 hRsaRest hInv0 hk1Eq hnuEq' hmcFull hboxOk
          hPack hMkWf hErrRow hQ)
  · have hjLt2 : jBV.toNat < P.p := by omega
    have hj1 := bv64_add1_toNat jBV (by unfold l0c1MaxP at hpM; omega)
    let jF : Fin P.p := ⟨jBV.toNat, hjLt2⟩
    have hk1B : k1.toNat ≤ P.p := by rw [hk1Eq]; exact finCount_le_card _
    have hnuB : nUnd.toNat ≤ P.p := by rw [hnuEq]; exact finCount_le_card _
    have hk1Inc : (k1 + 1).toNat = k1.toNat + 1 :=
      bv64_add1_toNat k1 (by unfold l0c1MaxP at hpM; omega)
    have hnuInc : (nUnd + 1).toNat = nUnd.toNat + 1 :=
      bv64_add1_toNat nUnd (by unfold l0c1MaxP at hpM; omega)
    have h0n : (0#8 : BitVec 8).toNat = 0 := rfl
    have h1n : (1#8 : BitVec 8).toNat = 1 := rfl
    have h2n : (2#8 : BitVec 8).toNat = 2 := rfl
    have hm2S : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
          ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
        cell64 (stPtr + 160#64) st0.pTileMpCnt ⋆ cell64 (stPtr + 280#64) st0.deltaMin ⋆
        array (t := i8) (st0.pStackAssign + (st0.sp - 1#64) * st0.stride) topInit ⋆
        array64 st0.pTileMpCnt mc2 ⋆
        infTag6Sh stPtr st0 sb0 RprobSh RsaRest RsbSh ⋆ R) m2 := by
      dsimp only [infStCells] at hm2; unfold infTag6Sh Shield; exact sep_cast hm2 (by ac_rfl)
    have hUnpack2 : ∀ (mc' : List (BitVec 64)) (m' : Mem 64),
        (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
            ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
          cell64 (stPtr + 160#64) st0.pTileMpCnt ⋆ cell64 (stPtr + 280#64) st0.deltaMin ⋆
          array (t := i8) (st0.pStackAssign + (st0.sp - 1#64) * st0.stride) topInit ⋆
          array64 st0.pTileMpCnt mc' ⋆
          infTag6Sh stPtr st0 sb0 RprobSh RsaRest RsbSh ⋆ R) m' →
        (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
            ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆ RprobSh ⋆
          infStCells stPtr st0 st0.cert.err_code st0.sp ⋆
          array (t := i8) (st0.pStackAssign + (st0.sp - 1#64) * st0.stride) topInit ⋆ RsaRest ⋆
          array64 st0.pStackMm sb0.stackMmWs ⋆ array64 st0.pTileMpCnt mc' ⋆ RsbSh ⋆ R) m' := by
      intro mc' m' hm'; dsimp only [infStCells]; unfold infTag6Sh Shield at hm';
      exact sep_cast hm' (by ac_rfl)
    have hm2Keep : Unit → _ := fun _ => hm2; clear hm2
    have hUnpack2' := hUnpack2
    clear hErrRow hPack hMkWf hQ hInv0
    sym =>
      fsteps
      all_goals tactic =>
        have hsRaw : topInit[jBV.toNat]'(by omega) = ndTop.raw jF := by
          rw [getElem_eq_getD topInit 0#8 (by omega) rfl]; exact hTopEq jF
        first
        | (rw [hj1]; omega)
        | (-- `s == 2`: `box_inf = true` via `min_eff` or `lo == 0 && hi == 0`
           have hs2 : ndTop.raw jF = 2#8 := by
             rw [← hsRaw]; have h1 : BitVec.setWidth 32 (topInit[jBV.toNat]'(by omega)) = 2 := by
               assumption
             exact bv8_eq_of_setWidth32_eq (b := 2#8) h1
           have hNewBox : ∀ β : RVec P.p,
               L0C1Feas P st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) compId β →
               ¬ L0C1NodeConsistent ndTop β := by
             intro β hβ hcons
             have hnz := hcons.2.1 jF hs2
             first
             | (have hmf : l0c1HasMinEff st0.flags = true := by rw [← hMinEffEq]; assumption
                have hgt : fcmpLeaf .gt .d (pb.loWs.getD jBV.toNat 0#64)
                  (st0.deltaMin ^^^ 0x8000000000000000#64) = true := by
                  rw [← getElem_eq_getD pb.loWs 0#64 (by rw [hVal.hloL]; omega) rfl]; assumption
                have hlt : fcmpLeaf .lt .d (pb.hiWs.getD jBV.toNat 0#64) st0.deltaMin = true := by
                  rw [← getElem_eq_getD pb.hiWs 0#64 (by rw [hVal.hhiL]; omega) rfl]; assumption
                exact box_infeas_minEff (hVal.hloDec jF) (hVal.hhiDec jF) (hMinEff hmf).1 hgt hlt
                  (β jF) (hβ.1 jF).1 (hβ.1 jF).2 ((hβ.2.2.1 hmf jF).resolve_left hnz))
             | (have heqL : fcmpLeaf .eq .d (pb.loWs.getD jBV.toNat 0#64) 0#64 = true := by
                  rw [← getElem_eq_getD pb.loWs 0#64 (by rw [hVal.hloL]; omega) rfl]; assumption
                have heqH : fcmpLeaf .eq .d (pb.hiWs.getD jBV.toNat 0#64) 0#64 = true := by
                  rw [← getElem_eq_getD pb.hiWs 0#64 (by rw [hVal.hhiL]; omega) rfl]; assumption
                exact hnz (box_infeas_zero (hVal.hloDec jF) (hVal.hhiDec jF) heqL heqH
                  (β jF) (hβ.1 jF).1 (hβ.1 jF).2))
           exact ⟨mc2, hm2Keep (), hmc2L, by rw [hj1]; omega,
             by rw [hj1, hk1Inc, finCount_lt_step_eq hjLt2, hk1Eq]; simp [jF, hs2],
             by rw [hj1, finCount_lt_step_eq hjLt2, hnuEq]; simp [jF, hs2, h2n],
             fun g => by rw [hj1, finCount_lt_step_eq hjLt2, hmcEq g]; simp [jF, hs2,
               (bv8_3_add_ne g).2.2.symm],
             fun _ => hNewBox⟩)
        | (-- `s == 2`: keep `boxInf`
           have hs2 : ndTop.raw jF = 2#8 := by
             rw [← hsRaw]; have h1 : BitVec.setWidth 32 (topInit[jBV.toNat]'(by omega)) = 2 := by
               assumption
             exact bv8_eq_of_setWidth32_eq (b := 2#8) h1
           exact ⟨mc2, hm2Keep (), hmc2L, by rw [hj1]; omega,
             by rw [hj1, hk1Inc, finCount_lt_step_eq hjLt2, hk1Eq]; simp [jF, hs2],
             by rw [hj1, finCount_lt_step_eq hjLt2, hnuEq]; simp [jF, hs2, h2n],
             fun g => by rw [hj1, finCount_lt_step_eq hjLt2, hmcEq g]; simp [jF, hs2,
               (bv8_3_add_ne g).2.2.symm],
             hboxOk⟩)
        | (-- `s == 0`: `nUnd + 1`
           have hs0 : ndTop.raw jF = 0#8 := by
             rw [← hsRaw]; have h1 : BitVec.setWidth 32 (topInit[jBV.toNat]'(by omega)) = 0 := by
               assumption
             exact bv8_eq_of_setWidth32_eq (b := 0#8) h1
           exact ⟨mc2, hm2Keep (), hmc2L, by rw [hj1]; omega,
             by rw [hj1, finCount_lt_step_eq hjLt2, hk1Eq]; simp [jF, hs0],
             by rw [hj1, hnuInc, finCount_lt_step_eq hjLt2, hnuEq]; simp [jF, hs0, h0n],
             fun g => by rw [hj1, finCount_lt_step_eq hjLt2, hmcEq g]; simp [jF, hs0,
               (bv8_3_add_ne g).1.symm],
             hboxOk⟩)
        | (-- `s >= 3`, `mg < 64`: `nUnd + 1`, `mc2[mg]++`
           have hsGe3 : 3 ≤ (ndTop.raw jF).toNat := by rw [← hsRaw]; omega
           have hmgLt : (ndTop.raw jF).toNat - 3 < 64 := by rw [← hsRaw]; omega
           let mgF : Fin 64 := ⟨(ndTop.raw jF).toNat - 3, hmgLt⟩
           have hsEqG : ndTop.raw jF = BitVec.ofNat 8 (3 + mgF.val) := by
             apply BitVec.eq_of_toNat_eq; simp [mgF]; omega
           have hmcInc : ((mc2.getD mgF.val 0#64) + 1#64).toNat = (mc2.getD mgF.val 0#64).toNat +
             1 := by
             have hb : (mc2.getD mgF.val 0#64).toNat ≤ P.p := by
               rw [hmcEq mgF]; exact finCount_le_card _
             exact bv64_add1_toNat _ (by unfold l0c1MaxP at hpM; omega)
           rename_i pk hpk _ hmPost
           exact ⟨pk, hUnpack2' pk _ (sep_cast hmPost (by ac_rfl)), by rw [hpk, List.length_set,
             hmc2L], by rw [hj1]; omega,
             by rw [hj1, finCount_lt_step_eq hjLt2, hk1Eq]; simp [jF, hsEqG,
               (bv8_3_add_ne mgF).2.2],
             by rw [hj1, hnuInc, finCount_lt_step_eq hjLt2, hnuEq]; simp [jF, hsGe3],
             fun g => by
               rw [hj1, finCount_lt_step_eq hjLt2, ← hmcEq g]
               rw [hpk, list_set_getD_eq _ _ _ _ _ (by omega)]
               have hIdxEq : (topInit[jBV.toNat]'(by omega)).toNat - 3 = mgF.val := by rw [hsRaw]
               by_cases hgg : g = mgF
               · subst hgg
                 have h1 : mgF.val = (topInit[jBV.toNat]'(by omega)).toNat - 3 := hIdxEq.symm
                 rw [ite_eq_left h1, getElem_eq_getD mc2 0#64 (by omega) rfl, hIdxEq, hmcInc]
                 simp [jF, hsEqG]
               · have hneV : g.val ≠ (topInit[jBV.toNat]'(by omega)).toNat - 3 := fun h =>
                   hgg (Fin.ext (by omega))
                 have hneT : ndTop.raw jF ≠ BitVec.ofNat 8 (3 + g.val) := by
                   rw [hsEqG]; intro heq
                   have h1 := congrArg BitVec.toNat heq; simp only [BitVec.toNat_ofNat] at h1
                   exact hgg (Fin.ext (by omega))
                 rw [ite_eq_right hneV]; simp [jF, hneT],
             hboxOk⟩)
        | (-- `s >= 3`, `mg >= 64`: `nUnd + 1`, `mc2` unchanged
           have hsGe3 : 3 ≤ (ndTop.raw jF).toNat := by rw [← hsRaw]; omega
           have hmgGe : 64 ≤ (ndTop.raw jF).toNat - 3 := by rw [← hsRaw]; omega
           have hne2 : ndTop.raw jF ≠ 2#8 := by intro h; rw [h] at hsGe3; omega
           have hneG : ∀ g : Fin 64, ndTop.raw jF ≠ BitVec.ofNat 8 (3 + g.val) := by
             intro g h; have h1 := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at h1;
             omega
           exact ⟨mc2, hm2Keep (), hmc2L, by rw [hj1]; omega,
             by rw [hj1, finCount_lt_step_eq hjLt2, hk1Eq]; simp [jF, hne2],
             by rw [hj1, hnuInc, finCount_lt_step_eq hjLt2, hnuEq]; simp [jF, hsGe3],
             fun g => by rw [hj1, finCount_lt_step_eq hjLt2, hmcEq g]; simp [jF, hneG g],
             hboxOk⟩)
        | (-- `s == 1` (`FIXED0`): nothing changes
           have hs1 : ndTop.raw jF = 1#8 := by
             have hne0 : ndTop.raw jF ≠ 0#8 := by
               rw [← hsRaw]; have h1 : BitVec.setWidth 32 (topInit[jBV.toNat]'(by omega)) ≠ 0 := by
                 assumption
               exact bv8_ne_of_setWidth32_ne (b := 0#8) h1
             have hne2 : ndTop.raw jF ≠ 2#8 := by
               rw [← hsRaw]; have h1 : BitVec.setWidth 32 (topInit[jBV.toNat]'(by omega)) ≠ 2 := by
                 assumption
               exact bv8_ne_of_setWidth32_ne (b := 2#8) h1
             have hlt3 : (ndTop.raw jF).toNat < 3 := by rw [← hsRaw]; assumption
             apply BitVec.eq_of_toNat_eq
             have h1 : (ndTop.raw jF).toNat ≠ 0 := fun h => hne0 (BitVec.eq_of_toNat_eq h)
             have h2 : (ndTop.raw jF).toNat ≠ 2 := fun h => hne2 (BitVec.eq_of_toNat_eq h)
             omega
           exact ⟨mc2, hm2Keep (), hmc2L, by rw [hj1]; omega,
             by rw [hj1, finCount_lt_step_eq hjLt2, hk1Eq]; simp [jF, hs1],
             by rw [hj1, finCount_lt_step_eq hjLt2, hnuEq]; simp [jF, hs1, h1n],
             fun g => by rw [hj1, finCount_lt_step_eq hjLt2, hmcEq g]; simp [jF, hs1,
               (bv8_3_add_ne g).2.1.symm],
             hboxOk⟩)

private theorem l0c1_step_infeas_tag6_wp (Γ : Env)
    (probPtr stPtr : BitVec 64) (mem : Mem 64) (Q : Post [.bool]) (X : XPost)
    (hpre : l0c1StepInfeasCollapseSpec (probPtr, 6#64, stPtr, ()) mem Q X) :
    Func.wp Γ l0c1_step_infeas_collapse_body (probPtr, 6#64, stPtr, ()) mem Q X := by
  rcases hpre with
    ⟨ps, pb, P, lam0, compId, st0, sb0, tileLeaves, tol, extra, R, hm, _hTag, hVal, hsbWf, hStrEq,
     hspLe, hmdLe, hKLe, hMinEff, hTileM, hInv0, hQ⟩
  unfold Func.wp l0c1_step_infeas_collapse_body
  let pool := decodePool P.p sb0.poolPHiWs sb0.poolBetaWs st0.poolLen.toNat
  have hPp := hVal.hp; have hpM := hVal.hpM
  have hloL := hVal.hloL; have hhiL := hVal.hhiL
  have hp16k : P.p ≤ 16384 := by unfold l0c1MaxP at hpM; exact hpM
  have hPtSelf : L0C1PtEq st0 st0 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hStrGe : P.p ≤ bwenAlign8 P.p := by unfold bwenAlign8; omega
  have hProdLt : st0.maxDepth.toNat * bwenAlign8 P.p < 2 ^ 40 := by
    have h1 : bwenAlign8 P.p ≤ 16392 := by unfold bwenAlign8 l0c1MaxP at *; omega
    have h2 : st0.maxDepth.toNat ≤ 16386 := by unfold l0c1MaxP at hpM; omega
    have := Nat.mul_le_mul h2 h1; omega
  have hSaL : sb0.stackAssignBs.length = st0.maxDepth.toNat * bwenAlign8 P.p := hsbWf.2.2.2.2.2.1
  have hMmL : sb0.stackMmWs.length = st0.maxDepth.toNat := hsbWf.2.2.2.2.2.2.1
  have hMcL : sb0.tileMpCntWs.length = l0c1TileB * 64 := hsbWf.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let RprobSh : Mem 64 → Prop :=
    Shield (array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆ array64 ps.pLamPos pb.lpWs ⋆
      array64 ps.pLamNeg pb.lnWs ⋆ array64 ps.pRho pb.rhoWs)
  let RsbSh : Mem 64 → Prop :=
    Shield (array64 st0.pPoolPHi sb0.poolPHiWs ⋆ array64 st0.pPoolBeta sb0.poolBetaWs ⋆
      array64 st0.pWork2n sb0.w2nWs ⋆ array64 st0.pColNormHi sb0.colNormHiWs ⋆
      array (t := i8) st0.pColNormOk sb0.colNormOkBs ⋆
      array (t := i8) st0.pTileAssign sb0.tileAssignBs ⋆ array64 st0.pTileTheta sb0.tileThetaWs ⋆
      array64 st0.pTileF64 sb0.tileF64Ws ⋆ array64 st0.pTileU64 sb0.tileU64Ws ⋆
      array64 st0.pTileClG sb0.tileClGWs ⋆ array64 st0.pTileMpMax sb0.tileMpMaxWs ⋆
      array64 st0.pCjBuf sb0.cjWs ⋆ array64 st0.pTmpBeta sb0.tmpBetaWs)
  have hPack : ∀ (errC sp' : BitVec 64) (sa' : List (BitVec 8)) (mc' : List (BitVec 64)) (m' :
    Mem 64),
      (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
          ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆ RprobSh ⋆
        infStCells stPtr st0 errC sp' ⋆
        array (t := i8) st0.pStackAssign sa' ⋆ array64 st0.pStackMm sb0.stackMmWs ⋆
        array64 st0.pTileMpCnt mc' ⋆ RsbSh ⋆ R) m' →
      (L0C1ProbMem probPtr ps pb ⋆
        L0C1StateMem stPtr { st0 with cert := { st0.cert with err_code := errC }, sp := sp' }
          { sb0 with stackAssignBs := sa', tileMpCntWs := mc' } ⋆ R) m' := by
    intro errC sp' sa' mc' m' hm'
    unfold L0C1ProbMem BwenL0C1ProbMem BwenL0C1ProbStruct.toWords L0C1StateMem
    rw [← l0c1StMem_join_inf stPtr st0 errC sp']
    dsimp only [RprobSh, RsbSh] at hm'; unfold Shield at hm'; exact sep_cast hm' (by ac_rfl)
  have hMkWf : ∀ (sa' : List (BitVec 8)) (mc' : List (BitVec 64)),
      sa'.length = st0.maxDepth.toNat * bwenAlign8 P.p → mc'.length = l0c1TileB * 64 →
      L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat
        { sb0 with stackAssignBs := sa', tileMpCntWs := mc' } := fun sa' mc' h1 h2 =>
    ⟨hsbWf.1, hsbWf.2.1, hsbWf.2.2.1, hsbWf.2.2.2.1, hsbWf.2.2.2.2.1,
     h1, hsbWf.2.2.2.2.2.2.1, hsbWf.2.2.2.2.2.2.2.1, hsbWf.2.2.2.2.2.2.2.2.1,
     hsbWf.2.2.2.2.2.2.2.2.2.1, hsbWf.2.2.2.2.2.2.2.2.2.2.1, hsbWf.2.2.2.2.2.2.2.2.2.2.2.1,
     hsbWf.2.2.2.2.2.2.2.2.2.2.2.2.1, h2, hsbWf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
     hsbWf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  have hErrRet : ∀ (sa' : List (BitVec 8)) (mc' : List (BitVec 64)) (m' : Mem 64),
      sa'.length = st0.maxDepth.toNat * bwenAlign8 P.p → mc'.length = l0c1TileB * 64 →
      (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
          ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆ RprobSh ⋆
        infStCells stPtr st0 8#64 st0.sp ⋆
        array (t := i8) st0.pStackAssign sa' ⋆ array64 st0.pStackMm sb0.stackMmWs ⋆
        array64 st0.pTileMpCnt mc' ⋆ RsbSh ⋆ R) m' →
      Q (false, ()) m' := by
    intro sa' mc' m' h1 h2 hm'
    exact hQ false { st0 with cert := { st0.cert with err_code := 8#64 } }
      { sb0 with stackAssignBs := sa', tileMpCntWs := mc' } m'
      hPtSelf rfl rfl rfl rfl rfl hspLe rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (hMkWf sa' mc' h1 h2) (hPack 8#64 st0.sp sa' mc' m' hm') (fun h => nomatch h)
  have hmU : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
        ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆ RprobSh ⋆
      infStCells stPtr st0 st0.cert.err_code st0.sp ⋆
      array (t := i8) st0.pStackAssign sb0.stackAssignBs ⋆ array64 st0.pStackMm sb0.stackMmWs ⋆
      array64 st0.pTileMpCnt sb0.tileMpCntWs ⋆ RsbSh ⋆ R) mem := by
    unfold L0C1ProbMem BwenL0C1ProbMem BwenL0C1ProbStruct.toWords L0C1StateMem at hm
    rw [l0c1StMem_split_inf] at hm; dsimp only [RprobSh, RsbSh]; unfold Shield;
    exact sep_cast hm (by ac_rfl)
  clear hm
  have h0BV : ((0 : BitVec 64)).toNat = 0 := rfl
  have h64BV : ((64 : BitVec 64)).toNat = 64 := rfl
  have hMcL' : sb0.tileMpCntWs.length = 1024 := by rw [hMcL]; rfl
  by_cases hsp0 : st0.sp = 0#64
  · sym => fsteps_nogrp; tactic =>
      exact hErrRet sb0.stackAssignBs sb0.tileMpCntWs _ hSaL hMcL (by framecalc)
  have hspPos : 0 < st0.sp.toNat := by
    have : st0.sp.toNat ≠ 0 := fun h => hsp0 (BitVec.eq_of_toNat_eq h); omega
  have hspm1 : (st0.sp - 1#64).toNat = st0.sp.toNat - 1 := by
    rw [BitVec.toNat_sub]; have : (1#64 : BitVec 64).toNat = 1 := rfl; omega
  have hRowSplit := array_i8_row_split (base := st0.pStackAssign) (rBV := st0.sp - 1#64) (sBV :=
    st0.stride)
    hSaL (by rw [hspm1]; omega) hStrEq hProdLt
  let topInit := (sb0.stackAssignBs.drop ((st0.sp.toNat - 1) *
    bwenAlign8 P.p)).take (bwenAlign8 P.p)
  have htopL : topInit.length = bwenAlign8 P.p := i8_row_take_len hSaL (by omega)
  let RsaRest : Mem 64 → Prop :=
    Shield (array (t := i8) st0.pStackAssign (sb0.stackAssignBs.take ((st0.sp.toNat - 1) *
      bwenAlign8 P.p)) ⋆
      array (t := i8) (st0.pStackAssign + BitVec.ofNat 64 ((st0.sp.toNat - 1) * bwenAlign8 P.p +
        bwenAlign8 P.p))
        (sb0.stackAssignBs.drop ((st0.sp.toNat - 1) * bwenAlign8 P.p + bwenAlign8 P.p)))
  have hmRow : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
        ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆ RprobSh ⋆
      infStCells stPtr st0 st0.cert.err_code st0.sp ⋆
      array (t := i8) (st0.pStackAssign + (st0.sp - 1#64) * st0.stride) topInit ⋆ RsaRest ⋆
      array64 st0.pStackMm sb0.stackMmWs ⋆ array64 st0.pTileMpCnt sb0.tileMpCntWs ⋆ RsbSh ⋆
        R) mem := by
    rw [hRowSplit] at hmU; rw [hspm1] at hmU; dsimp only [topInit, RsaRest]; unfold Shield
    exact sep_cast hmU (by ac_rfl)
  clear hmU
  have hErrRow : ∀ (top' : List (BitVec 8)) (mc' : List (BitVec 64)) (m' : Mem 64),
      top'.length = bwenAlign8 P.p → mc'.length = l0c1TileB * 64 →
      (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
          ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆ RprobSh ⋆
        infStCells stPtr st0 8#64 st0.sp ⋆
        array (t := i8) (st0.pStackAssign + (st0.sp - 1#64) * st0.stride) top' ⋆ RsaRest ⋆
        array64 st0.pStackMm sb0.stackMmWs ⋆ array64 st0.pTileMpCnt mc' ⋆ RsbSh ⋆ R) m' →
      Q (false, ()) m' := by
    intro top' mc' m' h1 h2 hm'
    have hRej := array_i8_row_rejoin (base := st0.pStackAssign) (rBV := st0.sp - 1#64) (sBV :=
      st0.stride)
      hSaL h1 (by rw [hspm1]; omega) hStrEq hProdLt
    refine hErrRet _ mc' m' hRej.1 h2 ?_
    dsimp only [RsaRest] at hm'; unfold Shield at hm'; rw [← hspm1] at hm'
    rw [← hRej.2.2]; exact sep_cast hm' (by ac_rfl)
  let ndTop : L0C1Node P.p := decodeL0C1Node P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs
    (st0.sp.toNat - 1)
  let restStack : List (L0C1Node P.p) := decodeL0C1Stack P.p (bwenAlign8 P.p) sb0.stackAssignBs
    sb0.stackMmWs (st0.sp.toNat - 1)
  have hStackDecomp : decodeL0C1Stack P.p st0.stride.toNat sb0.stackAssignBs sb0.stackMmWs
    st0.sp.toNat =
      ndTop :: restStack := by
    rw [hStrEq, show st0.sp.toNat = (st0.sp.toNat - 1) + 1 by omega]; rfl
  rw [hStackDecomp] at hInv0
  have hTopEq : ∀ k : Fin P.p, topInit.getD k.val 0#8 = ndTop.raw k := fun k => by
    dsimp only [topInit]; exact i8_row_take_getD (by omega)
  have hMmTopEq : sb0.stackMmWs.getD (st0.sp.toNat - 1) 0#64 = ndTop.mm := rfl
  sym =>
    fsteps
    ftactic =>
      -- Loop 1: zero `tile_mp_cnt[0..63]`
      refine wp_loop_inv (ts := [i64])
        (fun (gBV, ()) m1 =>
          ∃ mc1 : List (BitVec 64),
            (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
                ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
                  RprobSh ⋆
              infStCells stPtr st0 st0.cert.err_code st0.sp ⋆
              array (t := i8) (st0.pStackAssign + (st0.sp - 1#64) * st0.stride) topInit ⋆ RsaRest ⋆
              array64 st0.pStackMm sb0.stackMmWs ⋆ array64 st0.pTileMpCnt mc1 ⋆ RsbSh ⋆ R) m1 ∧
            mc1.length = l0c1TileB * 64 ∧ gBV.toNat ≤ 64 ∧
            ∀ g : Fin 64, g.val < gBV.toNat → (mc1.getD g.val 0#64).toNat = 0)
        (fun (gBV, ()) _ => 64 - gBV.toNat)
        (fun J1 hJ1 => by sym => fsteps; tactic =>
          exact ⟨sb0.tileMpCntWs, hmRow, hMcL, by omega, fun _ h => by omega⟩)
        (fun J1 (gBV, ()) m1 ⟨mc1, hm1, hmc1L, hgLe1, hzero1⟩ ih1 => ?_)
      have hmc1L' : mc1.length = 1024 := by rw [hmc1L]; rfl
      sym =>
        fsteps_nogrp
        · tactic =>
            have hgLt : gBV.toNat < 64 := by omega
            have hg1 := bv64_add1_toNat gBV (by omega)
            rw [hg1]; omega
        · tactic =>
            have hgLt : gBV.toNat < 64 := by omega
            have hg1 := bv64_add1_toNat gBV (by omega)
            rename_i pk hpk _ hmPost
            refine ⟨pk, by exact sep_cast hmPost (by ac_rfl), by rw [hpk, List.length_set, hmc1L],
              by rw [hg1]; omega, fun g hg => ?_⟩
            rw [hg1] at hg; rw [hpk, list_set_getD_eq _ _ _ _ _ (by omega)]
            by_cases hgg : g.val = gBV.toNat
            · simp [hgg]
            · simp [hgg]; exact hzero1 g (by omega)
        · -- Exit zeroing loop → delegate Loop 2 + Loop 3 to `infeas_tag6_loop2_wp`!
          ftactic =>
            have hzeroAll : ∀ g : Fin 64, (mc1.getD g.val 0#64).toNat = 0 := fun g =>
              hzero1 g (by omega)
            have hmmGet : sb0.stackMmWs[st0.sp.toNat - 1]'(by omega) =
                sb0.stackMmWs.getD (st0.sp.toNat - 1) 0#64 :=
              getElem_eq_getD sb0.stackMmWs 0#64 (by omega) rfl
            rw [hmmGet]
            have hExactEq : (st0.flags &&& 1 != 0) = l0c1HasExactK st0.flags := rfl
            have hMinEffEq : (st0.flags &&& 4 != 0) = l0c1HasMinEff st0.flags := rfl
            have hQ2 : ∀ (ok : Bool) (st' : BwenL0C1StateStruct) (sb' : L0C1Bufs) (m' : Mem 64),
                L0C1PtEq st' st0 →
                st'.poolLen = st0.poolLen → st'.tileCnt = st0.tileCnt → st'.curPos = st0.curPos →
                st'.leavesChecked = st0.leavesChecked → st'.minDLo = st0.minDLo →
                st'.sp.toNat ≤ st0.maxDepth.toNat →
                sb'.poolPHiWs = sb0.poolPHiWs → sb'.poolBetaWs = sb0.poolBetaWs →
                sb'.colNormHiWs = sb0.colNormHiWs → sb'.colNormOkBs = sb0.colNormOkBs →
                sb'.stackMmWs = sb0.stackMmWs → sb'.tileAssignBs = sb0.tileAssignBs →
                sb'.tileThetaWs = sb0.tileThetaWs → sb'.tileF64Ws = sb0.tileF64Ws →
                sb'.tileU64Ws = sb0.tileU64Ws →
                L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb' →
                (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr st' sb' ⋆ R) m' →
                (ok = true →
                  L0C1PoolInv P lam0 st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) compId
                    st0.poolM.toNat
                    (decodePool P.p sb0.poolPHiWs sb0.poolBetaWs st0.poolLen.toNat) tol
                    (decodeL0C1Stack P.p st0.stride.toNat sb'.stackAssignBs sb0.stackMmWs
                      st'.sp.toNat) tileLeaves extra) →
                Q (ok, ()) m' := by
              intro ok st' sb' m' hpt h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 hwf hm'
                hInv'
              refine hQ ok st' sb' m' hpt h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 hwf hm'
                fun hok => ?_
              have hStr' : st'.stride = st0.stride :=
                hpt.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
              have h := hInv' hok
              dsimp only; rw [h1, h7, h8, h11, hStr']; exact h
            fsplit_wp (infeas_tag6_loop2_wp (topPtr := st0.pStackAssign + (st0.sp - 1) * st0.stride)
              hVal hPp hpM hStrEq hSaL hMmL hMcL
              hspPos hspLe hspm1 hProdLt h0BV h64BV hPtSelf hExactEq hMinEffEq hMinEff
              rfl htopL rfl hTopEq hmc1L hzeroAll hm1 rfl hInv0 hPack hMkWf
              (fun mc' m' hmc' hm' => hErrRow topInit mc' m' htopL hmc' hm') hQ2)

private theorem l0c1_step_infeas_tag7_wp (Γ : Env)
    (probPtr stPtr : BitVec 64) (mem : Mem 64) (Q : Post [.bool]) (X : XPost)
    (hpre : l0c1StepInfeasCollapseSpec (probPtr, 7#64, stPtr, ()) mem Q X) :
    Func.wp Γ l0c1_step_infeas_collapse_body (probPtr, 7#64, stPtr, ()) mem Q X := by
  rcases hpre with
    ⟨ps, pb, P, lam0, compId, st0, sb0, tileLeaves, tol, extra, R, hm, _hTag, hVal, hsbWf, hStrEq,
     hspLe, hmdLe, hKLe, hMinEff, hTileM, hInv0, hQ⟩
  unfold Func.wp l0c1_step_infeas_collapse_body
  let pool := decodePool P.p sb0.poolPHiWs sb0.poolBetaWs st0.poolLen.toNat
  have hPp := hVal.hp; have hpM := hVal.hpM
  have hloL := hVal.hloL; have hhiL := hVal.hhiL
  have hp16k : P.p ≤ 16384 := by unfold l0c1MaxP at hpM; exact hpM
  have hPtSelf : L0C1PtEq st0 st0 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hStrGe : P.p ≤ bwenAlign8 P.p := by unfold bwenAlign8; omega
  have hProdLt : st0.maxDepth.toNat * bwenAlign8 P.p < 2 ^ 40 := by
    have h1 : bwenAlign8 P.p ≤ 16392 := by unfold bwenAlign8 l0c1MaxP at *; omega
    have h2 : st0.maxDepth.toNat ≤ 16386 := by unfold l0c1MaxP at hpM; omega
    have := Nat.mul_le_mul h2 h1; omega
  have hSaL : sb0.stackAssignBs.length = st0.maxDepth.toNat * bwenAlign8 P.p := hsbWf.2.2.2.2.2.1
  have hMmL : sb0.stackMmWs.length = st0.maxDepth.toNat := hsbWf.2.2.2.2.2.2.1
  have hMcL : sb0.tileMpCntWs.length = l0c1TileB * 64 := hsbWf.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let RprobSh : Mem 64 → Prop :=
    Shield (array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆ array64 ps.pLamPos pb.lpWs ⋆
      array64 ps.pLamNeg pb.lnWs ⋆ array64 ps.pRho pb.rhoWs)
  let RsbSh : Mem 64 → Prop :=
    Shield (array64 st0.pPoolPHi sb0.poolPHiWs ⋆ array64 st0.pPoolBeta sb0.poolBetaWs ⋆
      array64 st0.pWork2n sb0.w2nWs ⋆ array64 st0.pColNormHi sb0.colNormHiWs ⋆
      array (t := i8) st0.pColNormOk sb0.colNormOkBs ⋆
      array (t := i8) st0.pTileAssign sb0.tileAssignBs ⋆ array64 st0.pTileTheta sb0.tileThetaWs ⋆
      array64 st0.pTileF64 sb0.tileF64Ws ⋆ array64 st0.pTileU64 sb0.tileU64Ws ⋆
      array64 st0.pTileClG sb0.tileClGWs ⋆ array64 st0.pTileMpMax sb0.tileMpMaxWs ⋆
      array64 st0.pCjBuf sb0.cjWs ⋆ array64 st0.pTmpBeta sb0.tmpBetaWs)
  have hPack : ∀ (errC sp' : BitVec 64) (sa' : List (BitVec 8)) (mc' : List (BitVec 64)) (m' :
    Mem 64),
      (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
          ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆ RprobSh ⋆
        infStCells stPtr st0 errC sp' ⋆
        array (t := i8) st0.pStackAssign sa' ⋆ array64 st0.pStackMm sb0.stackMmWs ⋆
        array64 st0.pTileMpCnt mc' ⋆ RsbSh ⋆ R) m' →
      (L0C1ProbMem probPtr ps pb ⋆
        L0C1StateMem stPtr { st0 with cert := { st0.cert with err_code := errC }, sp := sp' }
          { sb0 with stackAssignBs := sa', tileMpCntWs := mc' } ⋆ R) m' := by
    intro errC sp' sa' mc' m' hm'
    unfold L0C1ProbMem BwenL0C1ProbMem BwenL0C1ProbStruct.toWords L0C1StateMem
    rw [← l0c1StMem_join_inf stPtr st0 errC sp']
    dsimp only [RprobSh, RsbSh] at hm'; unfold Shield at hm'; exact sep_cast hm' (by ac_rfl)
  have hMkWf : ∀ (sa' : List (BitVec 8)) (mc' : List (BitVec 64)),
      sa'.length = st0.maxDepth.toNat * bwenAlign8 P.p → mc'.length = l0c1TileB * 64 →
      L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat
        { sb0 with stackAssignBs := sa', tileMpCntWs := mc' } := fun sa' mc' h1 h2 =>
    ⟨hsbWf.1, hsbWf.2.1, hsbWf.2.2.1, hsbWf.2.2.2.1, hsbWf.2.2.2.2.1,
     h1, hsbWf.2.2.2.2.2.2.1, hsbWf.2.2.2.2.2.2.2.1, hsbWf.2.2.2.2.2.2.2.2.1,
     hsbWf.2.2.2.2.2.2.2.2.2.1, hsbWf.2.2.2.2.2.2.2.2.2.2.1, hsbWf.2.2.2.2.2.2.2.2.2.2.2.1,
     hsbWf.2.2.2.2.2.2.2.2.2.2.2.2.1, h2, hsbWf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
     hsbWf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  have hErrRet : ∀ (sa' : List (BitVec 8)) (mc' : List (BitVec 64)) (m' : Mem 64),
      sa'.length = st0.maxDepth.toNat * bwenAlign8 P.p → mc'.length = l0c1TileB * 64 →
      (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
          ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆ RprobSh ⋆
        infStCells stPtr st0 8#64 st0.sp ⋆
        array (t := i8) st0.pStackAssign sa' ⋆ array64 st0.pStackMm sb0.stackMmWs ⋆
        array64 st0.pTileMpCnt mc' ⋆ RsbSh ⋆ R) m' →
      Q (false, ()) m' := by
    intro sa' mc' m' h1 h2 hm'
    exact hQ false { st0 with cert := { st0.cert with err_code := 8#64 } }
      { sb0 with stackAssignBs := sa', tileMpCntWs := mc' } m'
      hPtSelf rfl rfl rfl rfl rfl hspLe rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (hMkWf sa' mc' h1 h2) (hPack 8#64 st0.sp sa' mc' m' hm') (fun h => nomatch h)
  have hmU : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
        ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆ RprobSh ⋆
      infStCells stPtr st0 st0.cert.err_code st0.sp ⋆
      array (t := i8) st0.pStackAssign sb0.stackAssignBs ⋆ array64 st0.pStackMm sb0.stackMmWs ⋆
      array64 st0.pTileMpCnt sb0.tileMpCntWs ⋆ RsbSh ⋆ R) mem := by
    unfold L0C1ProbMem BwenL0C1ProbMem BwenL0C1ProbStruct.toWords L0C1StateMem at hm
    rw [l0c1StMem_split_inf] at hm; dsimp only [RprobSh, RsbSh]; unfold Shield;
    exact sep_cast hm (by ac_rfl)
  clear hm
  have h0BV : ((0 : BitVec 64)).toNat = 0 := rfl
  have h64BV : ((64 : BitVec 64)).toNat = 64 := rfl
  have hMcL' : sb0.tileMpCntWs.length = 1024 := by rw [hMcL]; rfl
  by_cases hsp0 : st0.sp = 0#64
  · sym => fsteps_nogrp; tactic =>
      exact hErrRet sb0.stackAssignBs sb0.tileMpCntWs _ hSaL hMcL (by framecalc)
  have hspPos : 0 < st0.sp.toNat := by
    have : st0.sp.toNat ≠ 0 := fun h => hsp0 (BitVec.eq_of_toNat_eq h); omega
  have hspm1 : (st0.sp - 1#64).toNat = st0.sp.toNat - 1 := by
    rw [BitVec.toNat_sub]; have : (1#64 : BitVec 64).toNat = 1 := rfl; omega
  have hRowSplit := array_i8_row_split (base := st0.pStackAssign) (rBV := st0.sp - 1#64) (sBV :=
    st0.stride)
    hSaL (by rw [hspm1]; omega) hStrEq hProdLt
  let topInit := (sb0.stackAssignBs.drop ((st0.sp.toNat - 1) *
    bwenAlign8 P.p)).take (bwenAlign8 P.p)
  have htopL : topInit.length = bwenAlign8 P.p := i8_row_take_len hSaL (by omega)
  let RsaRest : Mem 64 → Prop :=
    Shield (array (t := i8) st0.pStackAssign (sb0.stackAssignBs.take ((st0.sp.toNat - 1) *
      bwenAlign8 P.p)) ⋆
      array (t := i8) (st0.pStackAssign + BitVec.ofNat 64 ((st0.sp.toNat - 1) * bwenAlign8 P.p +
        bwenAlign8 P.p))
        (sb0.stackAssignBs.drop ((st0.sp.toNat - 1) * bwenAlign8 P.p + bwenAlign8 P.p)))
  have hmRow : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
        ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆ RprobSh ⋆
      infStCells stPtr st0 st0.cert.err_code st0.sp ⋆
      array (t := i8) (st0.pStackAssign + (st0.sp - 1#64) * st0.stride) topInit ⋆ RsaRest ⋆
      array64 st0.pStackMm sb0.stackMmWs ⋆ array64 st0.pTileMpCnt sb0.tileMpCntWs ⋆ RsbSh ⋆
        R) mem := by
    rw [hRowSplit] at hmU; rw [hspm1] at hmU; dsimp only [topInit, RsaRest]; unfold Shield
    exact sep_cast hmU (by ac_rfl)
  clear hmU
  have hErrRow : ∀ (top' : List (BitVec 8)) (mc' : List (BitVec 64)) (m' : Mem 64),
      top'.length = bwenAlign8 P.p → mc'.length = l0c1TileB * 64 →
      (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
          ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆ RprobSh ⋆
        infStCells stPtr st0 8#64 st0.sp ⋆
        array (t := i8) (st0.pStackAssign + (st0.sp - 1#64) * st0.stride) top' ⋆ RsaRest ⋆
        array64 st0.pStackMm sb0.stackMmWs ⋆ array64 st0.pTileMpCnt mc' ⋆ RsbSh ⋆ R) m' →
      Q (false, ()) m' := by
    intro top' mc' m' h1 h2 hm'
    have hRej := array_i8_row_rejoin (base := st0.pStackAssign) (rBV := st0.sp - 1#64) (sBV :=
      st0.stride)
      hSaL h1 (by rw [hspm1]; omega) hStrEq hProdLt
    refine hErrRet _ mc' m' hRej.1 h2 ?_
    dsimp only [RsaRest] at hm'; unfold Shield at hm'; rw [← hspm1] at hm'
    rw [← hRej.2.2]; exact sep_cast hm' (by ac_rfl)
  let ndTop : L0C1Node P.p := decodeL0C1Node P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs
    (st0.sp.toNat - 1)
  let restStack : List (L0C1Node P.p) := decodeL0C1Stack P.p (bwenAlign8 P.p) sb0.stackAssignBs
    sb0.stackMmWs (st0.sp.toNat - 1)
  have hStackDecomp : decodeL0C1Stack P.p st0.stride.toNat sb0.stackAssignBs sb0.stackMmWs
    st0.sp.toNat =
      ndTop :: restStack := by
    rw [hStrEq, show st0.sp.toNat = (st0.sp.toNat - 1) + 1 by omega]; rfl
  rw [hStackDecomp] at hInv0
  have hTopEq : ∀ k : Fin P.p, topInit.getD k.val 0#8 = ndTop.raw k := fun k => by
    dsimp only [topInit]; exact i8_row_take_getD (by omega)
  have hMmTopEq : sb0.stackMmWs.getD (st0.sp.toNat - 1) 0#64 = ndTop.mm := rfl
  sym =>
    fsteps_nogrp
    ftactic =>
      -- Loop 1 (`g < 64`): count `mp_act`
      refine wp_loop_inv_same (ts := [i64, i64])
        (fun (mpAct, gBV, ()) => gBV.toNat ≤ 64 ∧
          mpAct.toNat = finCount (fun g : Fin 64 =>
            decide (g.val < gBV.toNat) && bit64Test ndTop.mm g.val))
        (fun (_, gBV, ()) => 64 - gBV.toNat)
        (fun J1 hJ1 => by sym => fsteps; tactic => rw [h0BV, finCount_lt_zero'])
        (fun J1 (mpAct, gBV, ()) ⟨hgLe, hmpEq⟩ ih1 => ?_)
      by_cases hgDone : 64 ≤ gBV.toNat
      · have hgEq : gBV.toNat = 64 := by omega
        rw [hgEq, finCount_lt_full] at hmpEq
        sym =>
          fsteps_nogrp
          ftactic =>
            -- Loop 2 (`j < p`): count `k1`
            refine wp_loop_inv_same (ts := [i64, i64])
              (fun (k1, jBV, ()) => jBV.toNat ≤ P.p ∧
                k1.toNat = finCount (fun k : Fin P.p =>
                  decide (k.val < jBV.toNat) && (ndTop.raw k == 2#8)))
              (fun (_, jBV, ()) => P.p - jBV.toNat)
              (fun J2 hJ2 => by sym => fsteps; tactic =>
                exact ⟨by omega, by rw [h0BV, finCount_lt_zero']⟩)
              (fun J2 (k1, jBV, ()) ⟨hjLe, hk1Eq⟩ ih2 => ?_)
            by_cases hjDone : P.p ≤ jBV.toNat
            · have hjEq : jBV.toNat = P.p := by omega
              rw [hjEq, finCount_lt_full] at hk1Eq
              have hk1B : k1.toNat ≤ P.p := by rw [hk1Eq]; exact finCount_le_card _
              have hmpB : mpAct.toNat ≤ 64 := by rw [hmpEq]; exact finCount_le_card _
              have hAdd : (k1 + mpAct).toNat = k1.toNat + mpAct.toNat := by
                rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt (by unfold l0c1MaxP at hpM; omega)
              sym =>
                fsteps_nogrp
                · tactic => exact hErrRow topInit sb0.tileMpCntWs _ htopL hMcL (by framecalc)
                · ftactic =>
                    have hFull : finCount (fun k : Fin P.p => ndTop.raw k == 2#8) +
                        finCount (fun g : Fin 64 =>
                          bit64Test ndTop.mm g.val) = st0.cardK.toNat := by
                      have heq : k1 + mpAct = st0.cardK := by assumption
                      have := congrArg BitVec.toNat heq; rw [hAdd, hk1Eq, hmpEq] at this; exact this
                    -- Loop 3 (`j < p`): rewrite `top[j] == 0` → `1`!
                    refine wp_loop_inv (ts := [i64])
                      (fun (jBV, ()) m3 =>
                        ∃ top3 : List (BitVec 8),
                          (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos,
                            ps.pLamNeg,
                              ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pLo pb.loWs ⋆
                                array64 ps.pHi pb.hiWs ⋆ RprobSh ⋆
                            infStCells stPtr st0 st0.cert.err_code st0.sp ⋆
                            array (t := i8) (st0.pStackAssign + (st0.sp - 1#64) * st0.stride) top3 ⋆
                              RsaRest ⋆
                            array64 st0.pStackMm sb0.stackMmWs ⋆
                              array64 st0.pTileMpCnt sb0.tileMpCntWs ⋆ RsbSh ⋆ R) m3 ∧
                          top3.length = bwenAlign8 P.p ∧ jBV.toNat ≤ P.p ∧
                          ∀ k : Fin P.p, top3.getD k.val 0#8 =
                            if k.val < jBV.toNat ∧ ndTop.raw k = 0#8 then 1#8 else ndTop.raw k)
                      (fun (jBV, ()) _ => P.p - jBV.toNat)
                      (fun J3 hJ3 => by
                        sym => fsteps; tactic =>
                          exact ⟨topInit, hmRow, htopL, by omega, fun k => by
                            simp only [h0BV, Nat.not_lt_zero, false_and, ↓reduceIte]
                            exact hTopEq k⟩)
                      (fun J3 (jBV, ()) m3 ⟨top3, hm3, htop3L, hjLe3, htop3Eq⟩ ih3 => ?_)
                    by_cases hjDone3 : P.p ≤ jBV.toNat
                    · sym =>
                        fsteps_nogrp
                        tactic =>
                          have hRej := array_i8_row_rejoin (base := st0.pStackAssign) (rBV :=
                            st0.sp - 1#64) (sBV := st0.stride)
                            hSaL htop3L (by rw [hspm1]; omega) hStrEq hProdLt
                          let saFin := sb0.stackAssignBs.take ((st0.sp - 1#64).toNat *
                            bwenAlign8 P.p) ++
                            top3 ++ sb0.stackAssignBs.drop ((st0.sp - 1#64).toNat * bwenAlign8 P.p +
                              bwenAlign8 P.p)
                          refine hQ true st0 { sb0 with stackAssignBs := saFin } m3
                            hPtSelf rfl rfl rfl rfl rfl hspLe rfl rfl rfl rfl rfl rfl rfl rfl rfl
                            (hMkWf saFin sb0.tileMpCntWs hRej.1 hMcL)
                            (hPack _ _ _ _ m3 (by
                              dsimp only [RsaRest,
                              saFin] at hm3 ⊢; unfold Shield at hm3; rw [← hspm1] at hm3;
                              rw [← hRej.2.2]; framecalc using hm3))
                            fun _ => ?_
                          have hStFin : decodeL0C1Stack P.p st0.stride.toNat saFin sb0.stackMmWs
                            st0.sp.toNat =
                              decodeL0C1Node P.p (bwenAlign8 P.p) saFin sb0.stackMmWs
                                (st0.sp.toNat - 1) :: restStack := by
                            rw [hStrEq, show st0.sp.toNat = (st0.sp.toNat - 1) + 1 by omega]
                            simp only [decodeL0C1Stack]; congr 1
                            refine decodeL0C1Stack_congr (st0.sp.toNat - 1) (fun r hr j =>
                              ?_) (fun _ _ => rfl)
                            rw [hRej.2.1 r (by omega) j.val (by omega), hspm1];
                            simp [show r ≠ st0.sp.toNat - 1 by omega]
                          rw [hStFin]
                          refine l0c1_poolInv_collapse0 hInv0 hFull rfl fun k => ?_
                          dsimp only [decodeL0C1Node];
                          rw [hRej.2.1 (st0.sp.toNat - 1) (by omega) k.val (by omega), hspm1]
                          simp only [↓reduceIte]; rw [htop3Eq k];
                          simp [show k.val < jBV.toNat by omega]
                    · have hjLt3 : jBV.toNat < P.p := by omega
                      have hj1 := bv64_add1_toNat jBV (by unfold l0c1MaxP at hpM; omega)
                      let jF : Fin P.p := ⟨jBV.toNat, hjLt3⟩
                      have hcurJ : top3.getD jBV.toNat 0#8 = ndTop.raw jF := by
                        have h := htop3Eq jF; dsimp only [jF] at h; simp at h; exact h
                      sym =>
                        fsteps
                        all_goals tactic =>
                          first
                          | (rw [hj1]; omega)
                          | (have hs0 : ndTop.raw jF = 0#8 := by
                               rw [← hcurJ, ← getElem_eq_getD top3 0#8 (by omega) rfl]
                               have h1 : BitVec.setWidth 32 (top3[jBV.toNat]'(by omega)) = 0 := by
                                 assumption
                               exact bv8_eq_of_setWidth32_eq (b := 0#8) h1
                             rename_i pk hpk _ hmPost
                             refine ⟨pk, by exact sep_cast hmPost (by ac_rfl), by rw [hpk,
                               List.length_set, htop3L], by rw [hj1]; omega, fun k => by
                               rw [hpk, hj1, list_set_getD_eq _ _ _ _ _ (by omega)]
                               by_cases hkj : k.val = jBV.toNat
                               · have hkf : k = jF := Fin.ext hkj; subst hkf; rw [hkj]; simp [hs0]
                               · simp only [hkj, ↓reduceIte, htop3Eq k]
                                 have hiff : (k.val < jBV.toNat + 1) ↔ (k.val < jBV.toNat) := by
                                   omega
                                 simp [hiff]⟩)
                          | (have hne0 : ndTop.raw jF ≠ 0#8 := by
                               rw [← hcurJ, ← getElem_eq_getD top3 0#8 (by omega) rfl]
                               have h1 : BitVec.setWidth 32 (top3[jBV.toNat]'(by omega)) ≠ 0 := by
                                 assumption
                               exact bv8_ne_of_setWidth32_ne (b := 0#8) h1
                             refine ⟨top3, hm3, htop3L, by rw [hj1]; omega, fun k => by
                               rw [hj1, htop3Eq k]
                               by_cases hkj : k.val = jBV.toNat
                               · have hkf : k = jF := Fin.ext hkj; subst hkf; rw [hkj]; simp [hne0]
                               · have hiff : (k.val < jBV.toNat + 1) ↔ (k.val < jBV.toNat) := by
                                   omega
                                 simp [hiff]⟩)
            · have hjLt : jBV.toNat < P.p := by omega
              have hj1 := bv64_add1_toNat jBV (by unfold l0c1MaxP at hpM; omega)
              let jF : Fin P.p := ⟨jBV.toNat, hjLt⟩
              have hk1B : k1.toNat ≤ P.p := by rw [hk1Eq]; exact finCount_le_card _
              have hk1Inc : (k1 + 1).toNat = k1.toNat + 1 :=
                bv64_add1_toNat k1 (by unfold l0c1MaxP at hpM; omega)
              sym =>
                fsteps
                all_goals tactic =>
                  first
                  | (rw [hj1]; omega)
                  | (have hs2 : ndTop.raw jF = 2#8 := by
                       rw [← hTopEq jF, ← getElem_eq_getD topInit 0#8 (by omega) rfl]
                       have h1 : BitVec.setWidth 32 (topInit[jBV.toNat]'(by omega)) = 2 := by
                         assumption
                       exact bv8_eq_of_setWidth32_eq (b := 2#8) h1
                     exact ⟨by rw [hj1]; omega, (by
                       rw [hj1, hk1Inc, finCount_lt_step_eq hjLt, hk1Eq]; simp [jF, hs2])⟩)
                  | (have hne2 : ndTop.raw jF ≠ 2#8 := by
                       rw [← hTopEq jF, ← getElem_eq_getD topInit 0#8 (by omega) rfl]
                       have h1 : BitVec.setWidth 32 (topInit[jBV.toNat]'(by omega)) ≠ 2 := by
                         assumption
                       exact bv8_ne_of_setWidth32_ne (b := 2#8) h1
                     exact ⟨by rw [hj1]; omega, (by
                       rw [hj1, finCount_lt_step_eq hjLt, hk1Eq]; simp [jF, hne2])⟩)
      · have hgLt : gBV.toNat < 64 := by omega
        have hg1 := bv64_add1_toNat gBV (by omega)
        let gF : Fin 64 := ⟨gBV.toNat, hgLt⟩
        have hmpB : mpAct.toNat ≤ 64 := by rw [hmpEq]; exact finCount_le_card _
        have hmp1 : (mpAct + 1).toNat = mpAct.toNat + 1 := bv64_add1_toNat mpAct (by omega)
        sym =>
          fsteps
          all_goals tactic =>
            first
            | (rw [hg1]; omega)
            | (have hbt : bit64Test ndTop.mm gF.val = true := by
                 rw [bit64Test_eq_true, ← hMmTopEq,
                   ← getElem_eq_getD sb0.stackMmWs 0#64 (by omega) rfl]
                 exact bit_test_ne_zero_iff.mp (by assumption)
               exact ⟨by rw [hg1]; omega, (by
                 rw [hg1, hmp1, finCount_fin64_step hgLt, hmpEq]; simp [gF, hbt])⟩)
            | (have hbtF : bit64Test ndTop.mm gF.val = false :=
                 Bool.eq_false_iff.mpr fun h => by
                   rw [bit64Test_eq_true, ← hMmTopEq,
                     ← getElem_eq_getD sb0.stackMmWs 0#64 (by omega) rfl] at h
                   have h0 : ((sb0.stackMmWs[st0.sp.toNat - 1]'(by omega) >>> gBV.toNat) &&& 1#64) =
                     0#64 := by assumption
                   rw [h0] at h; cases h
               exact ⟨by rw [hg1]; omega, (by
                 rw [hg1, finCount_fin64_step hgLt, hmpEq]; simp [gF, hbtF])⟩)

private theorem l0c1_step_infeas_tag8_wp (Γ : Env)
    (probPtr stPtr : BitVec 64) (mem : Mem 64) (Q : Post [.bool]) (X : XPost)
    (hpre : l0c1StepInfeasCollapseSpec (probPtr, 8#64, stPtr, ()) mem Q X) :
    Func.wp Γ l0c1_step_infeas_collapse_body (probPtr, 8#64, stPtr, ()) mem Q X := by
  rcases hpre with
    ⟨ps, pb, P, lam0, compId, st0, sb0, tileLeaves, tol, extra, R, hm, _hTag, hVal, hsbWf, hStrEq,
     hspLe, hmdLe, hKLe, hMinEff, hTileM, hInv0, hQ⟩
  unfold Func.wp l0c1_step_infeas_collapse_body
  let pool := decodePool P.p sb0.poolPHiWs sb0.poolBetaWs st0.poolLen.toNat
  have hPp := hVal.hp; have hpM := hVal.hpM
  have hloL := hVal.hloL; have hhiL := hVal.hhiL
  have hp16k : P.p ≤ 16384 := by unfold l0c1MaxP at hpM; exact hpM
  have hPtSelf : L0C1PtEq st0 st0 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hStrGe : P.p ≤ bwenAlign8 P.p := by unfold bwenAlign8; omega
  have hProdLt : st0.maxDepth.toNat * bwenAlign8 P.p < 2 ^ 40 := by
    have h1 : bwenAlign8 P.p ≤ 16392 := by unfold bwenAlign8 l0c1MaxP at *; omega
    have h2 : st0.maxDepth.toNat ≤ 16386 := by unfold l0c1MaxP at hpM; omega
    have := Nat.mul_le_mul h2 h1; omega
  have hSaL : sb0.stackAssignBs.length = st0.maxDepth.toNat * bwenAlign8 P.p := hsbWf.2.2.2.2.2.1
  have hMmL : sb0.stackMmWs.length = st0.maxDepth.toNat := hsbWf.2.2.2.2.2.2.1
  have hMcL : sb0.tileMpCntWs.length = l0c1TileB * 64 := hsbWf.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let RprobSh : Mem 64 → Prop :=
    Shield (array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆ array64 ps.pLamPos pb.lpWs ⋆
      array64 ps.pLamNeg pb.lnWs ⋆ array64 ps.pRho pb.rhoWs)
  let RsbSh : Mem 64 → Prop :=
    Shield (array64 st0.pPoolPHi sb0.poolPHiWs ⋆ array64 st0.pPoolBeta sb0.poolBetaWs ⋆
      array64 st0.pWork2n sb0.w2nWs ⋆ array64 st0.pColNormHi sb0.colNormHiWs ⋆
      array (t := i8) st0.pColNormOk sb0.colNormOkBs ⋆
      array (t := i8) st0.pTileAssign sb0.tileAssignBs ⋆ array64 st0.pTileTheta sb0.tileThetaWs ⋆
      array64 st0.pTileF64 sb0.tileF64Ws ⋆ array64 st0.pTileU64 sb0.tileU64Ws ⋆
      array64 st0.pTileClG sb0.tileClGWs ⋆ array64 st0.pTileMpMax sb0.tileMpMaxWs ⋆
      array64 st0.pCjBuf sb0.cjWs ⋆ array64 st0.pTmpBeta sb0.tmpBetaWs)
  have hPack : ∀ (errC sp' : BitVec 64) (sa' : List (BitVec 8)) (mc' : List (BitVec 64)) (m' :
    Mem 64),
      (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
          ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆ RprobSh ⋆
        infStCells stPtr st0 errC sp' ⋆
        array (t := i8) st0.pStackAssign sa' ⋆ array64 st0.pStackMm sb0.stackMmWs ⋆
        array64 st0.pTileMpCnt mc' ⋆ RsbSh ⋆ R) m' →
      (L0C1ProbMem probPtr ps pb ⋆
        L0C1StateMem stPtr { st0 with cert := { st0.cert with err_code := errC }, sp := sp' }
          { sb0 with stackAssignBs := sa', tileMpCntWs := mc' } ⋆ R) m' := by
    intro errC sp' sa' mc' m' hm'
    unfold L0C1ProbMem BwenL0C1ProbMem BwenL0C1ProbStruct.toWords L0C1StateMem
    rw [← l0c1StMem_join_inf stPtr st0 errC sp']
    dsimp only [RprobSh, RsbSh] at hm'; unfold Shield at hm'; exact sep_cast hm' (by ac_rfl)
  have hMkWf : ∀ (sa' : List (BitVec 8)) (mc' : List (BitVec 64)),
      sa'.length = st0.maxDepth.toNat * bwenAlign8 P.p → mc'.length = l0c1TileB * 64 →
      L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat
        { sb0 with stackAssignBs := sa', tileMpCntWs := mc' } := fun sa' mc' h1 h2 =>
    ⟨hsbWf.1, hsbWf.2.1, hsbWf.2.2.1, hsbWf.2.2.2.1, hsbWf.2.2.2.2.1,
     h1, hsbWf.2.2.2.2.2.2.1, hsbWf.2.2.2.2.2.2.2.1, hsbWf.2.2.2.2.2.2.2.2.1,
     hsbWf.2.2.2.2.2.2.2.2.2.1, hsbWf.2.2.2.2.2.2.2.2.2.2.1, hsbWf.2.2.2.2.2.2.2.2.2.2.2.1,
     hsbWf.2.2.2.2.2.2.2.2.2.2.2.2.1, h2, hsbWf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
     hsbWf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  have hErrRet : ∀ (sa' : List (BitVec 8)) (mc' : List (BitVec 64)) (m' : Mem 64),
      sa'.length = st0.maxDepth.toNat * bwenAlign8 P.p → mc'.length = l0c1TileB * 64 →
      (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
          ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆ RprobSh ⋆
        infStCells stPtr st0 8#64 st0.sp ⋆
        array (t := i8) st0.pStackAssign sa' ⋆ array64 st0.pStackMm sb0.stackMmWs ⋆
        array64 st0.pTileMpCnt mc' ⋆ RsbSh ⋆ R) m' →
      Q (false, ()) m' := by
    intro sa' mc' m' h1 h2 hm'
    exact hQ false { st0 with cert := { st0.cert with err_code := 8#64 } }
      { sb0 with stackAssignBs := sa', tileMpCntWs := mc' } m'
      hPtSelf rfl rfl rfl rfl rfl hspLe rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (hMkWf sa' mc' h1 h2) (hPack 8#64 st0.sp sa' mc' m' hm') (fun h => nomatch h)
  have hmU : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
        ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆ RprobSh ⋆
      infStCells stPtr st0 st0.cert.err_code st0.sp ⋆
      array (t := i8) st0.pStackAssign sb0.stackAssignBs ⋆ array64 st0.pStackMm sb0.stackMmWs ⋆
      array64 st0.pTileMpCnt sb0.tileMpCntWs ⋆ RsbSh ⋆ R) mem := by
    unfold L0C1ProbMem BwenL0C1ProbMem BwenL0C1ProbStruct.toWords L0C1StateMem at hm
    rw [l0c1StMem_split_inf] at hm; dsimp only [RprobSh, RsbSh]; unfold Shield;
    exact sep_cast hm (by ac_rfl)
  clear hm
  have h0BV : ((0 : BitVec 64)).toNat = 0 := rfl
  have h64BV : ((64 : BitVec 64)).toNat = 64 := rfl
  have hMcL' : sb0.tileMpCntWs.length = 1024 := by rw [hMcL]; rfl
  by_cases hsp0 : st0.sp = 0#64
  · sym => fsteps_nogrp; tactic =>
      exact hErrRet sb0.stackAssignBs sb0.tileMpCntWs _ hSaL hMcL (by framecalc)
  have hspPos : 0 < st0.sp.toNat := by
    have : st0.sp.toNat ≠ 0 := fun h => hsp0 (BitVec.eq_of_toNat_eq h); omega
  have hspm1 : (st0.sp - 1#64).toNat = st0.sp.toNat - 1 := by
    rw [BitVec.toNat_sub]; have : (1#64 : BitVec 64).toNat = 1 := rfl; omega
  have hRowSplit := array_i8_row_split (base := st0.pStackAssign) (rBV := st0.sp - 1#64) (sBV :=
    st0.stride)
    hSaL (by rw [hspm1]; omega) hStrEq hProdLt
  let topInit := (sb0.stackAssignBs.drop ((st0.sp.toNat - 1) *
    bwenAlign8 P.p)).take (bwenAlign8 P.p)
  have htopL : topInit.length = bwenAlign8 P.p := i8_row_take_len hSaL (by omega)
  let RsaRest : Mem 64 → Prop :=
    Shield (array (t := i8) st0.pStackAssign (sb0.stackAssignBs.take ((st0.sp.toNat - 1) *
      bwenAlign8 P.p)) ⋆
      array (t := i8) (st0.pStackAssign + BitVec.ofNat 64 ((st0.sp.toNat - 1) * bwenAlign8 P.p +
        bwenAlign8 P.p))
        (sb0.stackAssignBs.drop ((st0.sp.toNat - 1) * bwenAlign8 P.p + bwenAlign8 P.p)))
  have hmRow : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
        ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆ RprobSh ⋆
      infStCells stPtr st0 st0.cert.err_code st0.sp ⋆
      array (t := i8) (st0.pStackAssign + (st0.sp - 1#64) * st0.stride) topInit ⋆ RsaRest ⋆
      array64 st0.pStackMm sb0.stackMmWs ⋆ array64 st0.pTileMpCnt sb0.tileMpCntWs ⋆ RsbSh ⋆
        R) mem := by
    rw [hRowSplit] at hmU; rw [hspm1] at hmU; dsimp only [topInit, RsaRest]; unfold Shield
    exact sep_cast hmU (by ac_rfl)
  clear hmU
  have hErrRow : ∀ (top' : List (BitVec 8)) (mc' : List (BitVec 64)) (m' : Mem 64),
      top'.length = bwenAlign8 P.p → mc'.length = l0c1TileB * 64 →
      (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
          ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆ RprobSh ⋆
        infStCells stPtr st0 8#64 st0.sp ⋆
        array (t := i8) (st0.pStackAssign + (st0.sp - 1#64) * st0.stride) top' ⋆ RsaRest ⋆
        array64 st0.pStackMm sb0.stackMmWs ⋆ array64 st0.pTileMpCnt mc' ⋆ RsbSh ⋆ R) m' →
      Q (false, ()) m' := by
    intro top' mc' m' h1 h2 hm'
    have hRej := array_i8_row_rejoin (base := st0.pStackAssign) (rBV := st0.sp - 1#64) (sBV :=
      st0.stride)
      hSaL h1 (by rw [hspm1]; omega) hStrEq hProdLt
    refine hErrRet _ mc' m' hRej.1 h2 ?_
    dsimp only [RsaRest] at hm'; unfold Shield at hm'; rw [← hspm1] at hm'
    rw [← hRej.2.2]; exact sep_cast hm' (by ac_rfl)
  let ndTop : L0C1Node P.p := decodeL0C1Node P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs
    (st0.sp.toNat - 1)
  let restStack : List (L0C1Node P.p) := decodeL0C1Stack P.p (bwenAlign8 P.p) sb0.stackAssignBs
    sb0.stackMmWs (st0.sp.toNat - 1)
  have hStackDecomp : decodeL0C1Stack P.p st0.stride.toNat sb0.stackAssignBs sb0.stackMmWs
    st0.sp.toNat =
      ndTop :: restStack := by
    rw [hStrEq, show st0.sp.toNat = (st0.sp.toNat - 1) + 1 by omega]; rfl
  rw [hStackDecomp] at hInv0
  have hTopEq : ∀ k : Fin P.p, topInit.getD k.val 0#8 = ndTop.raw k := fun k => by
    dsimp only [topInit]; exact i8_row_take_getD (by omega)
  have hMmTopEq : sb0.stackMmWs.getD (st0.sp.toNat - 1) 0#64 = ndTop.mm := rfl
  sym => fsteps_nogrp; fstep; ftactic =>
    have hJe : J () mem := by
      apply hJ () mem; sym => fsteps_nogrp; tactic =>
        exact hErrRow topInit sb0.tileMpCntWs _ htopL hMcL (by framecalc)
    clear hJ
    sym => fsteps_nogrp; ftactic =>
      have hexT : l0c1HasExactK st0.flags = true := by
        unfold l0c1HasExactK l0c1FlagExactK
        have hne : (st0.flags &&& 1#64) ≠ 0#64 := by assumption
        simp [hne]
      have hmm0 : ndTop.mm = 0#64 := by
        rw [← hMmTopEq, ← getElem_eq_getD sb0.stackMmWs 0#64 (by omega) rfl]; assumption
      refine wp_loop_inv_same (ts := [i64, i64, i64])
        (fun (k1, nUnd, jBV, ()) => jBV.toNat ≤ P.p ∧
          k1.toNat = finCount (fun k : Fin P.p =>
            decide (k.val < jBV.toNat) && (ndTop.raw k == 2#8)) ∧
          nUnd.toNat = finCount (fun k : Fin P.p =>
            decide (k.val < jBV.toNat) && (ndTop.raw k == 0#8)) ∧
          ∀ k : Fin P.p, k.val < jBV.toNat → ndTop.raw k = 0#8 ∨ ndTop.raw k = 1#8 ∨
            ndTop.raw k = 2#8)
        (fun (_, _, jBV, ()) => P.p - jBV.toNat)
        (fun J1 hJ1 => by
          sym => fsteps; tactic =>
            exact ⟨by omega, by rw [h0BV, finCount_lt_zero'], by rw [h0BV, finCount_lt_zero'],
              fun _ h => by omega⟩)
        (fun J1 (k1, nUnd, jBV, ()) ⟨hjLe, hk1Eq, hnuEq, hnoMp⟩ ih1 => ?_)
      by_cases hjDone : P.p ≤ jBV.toNat
      · have hjEq : jBV.toNat = P.p := by omega
        rw [hjEq, finCount_lt_full] at hk1Eq hnuEq
        have hk1B : k1.toNat ≤ P.p := by rw [hk1Eq]; exact finCount_le_card _
        have hnuB : nUnd.toNat ≤ P.p := by rw [hnuEq]; exact finCount_le_card _
        have hAdd : (k1 + nUnd).toNat = k1.toNat + nUnd.toNat := by
          rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt (by unfold l0c1MaxP at hpM; omega)
        sym =>
          fsteps_nogrp
          · tactic => exact hErrRow topInit sb0.tileMpCntWs _ htopL hMcL (by framecalc)
          · ftactic =>
              have hFull : finCount (fun k : Fin P.p => ndTop.raw k == 2#8) +
                  finCount (fun k : Fin P.p => ndTop.raw k == 0#8) = st0.cardK.toNat := by
                have heq : k1 + nUnd = st0.cardK := by assumption
                have := congrArg BitVec.toNat heq; rw [hAdd, hk1Eq, hnuEq] at this; exact this
              refine wp_loop_inv (ts := [i64])
                (fun (jBV, ()) m2 =>
                  ∃ top2 : List (BitVec 8),
                    (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
                        ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
                          RprobSh ⋆
                      infStCells stPtr st0 st0.cert.err_code st0.sp ⋆
                      array (t := i8) (st0.pStackAssign + (st0.sp - 1#64) * st0.stride) top2 ⋆
                        RsaRest ⋆
                      array64 st0.pStackMm sb0.stackMmWs ⋆ array64 st0.pTileMpCnt sb0.tileMpCntWs ⋆
                        RsbSh ⋆ R) m2 ∧
                    top2.length = bwenAlign8 P.p ∧ jBV.toNat ≤ P.p ∧
                    ∀ k : Fin P.p, top2.getD k.val 0#8 =
                      if k.val < jBV.toNat ∧ ndTop.raw k = 0#8 then 2#8 else ndTop.raw k)
                (fun (jBV, ()) _ => P.p - jBV.toNat)
                (fun J2 hJ2 => by sym => fsteps; tactic =>
                  exact ⟨topInit, hmRow, htopL, by omega, fun k => by rw [hTopEq k]; simp⟩)
                (fun J2 (jBV, ()) m2 ⟨top2, hm2, htop2L, hjLe2, htop2Eq⟩ ih2 => ?_)
              by_cases hjDone2 : P.p ≤ jBV.toNat
              · sym =>
                  fsteps_nogrp
                  tactic =>
                    have hRej := array_i8_row_rejoin (base := st0.pStackAssign) (rBV :=
                      st0.sp - 1#64) (sBV := st0.stride)
                      hSaL htop2L (by rw [hspm1]; omega) hStrEq hProdLt
                    let saFin := sb0.stackAssignBs.take ((st0.sp - 1#64).toNat * bwenAlign8 P.p) ++
                      top2 ++ sb0.stackAssignBs.drop ((st0.sp - 1#64).toNat * bwenAlign8 P.p +
                        bwenAlign8 P.p)
                    refine hQ true st0 { sb0 with stackAssignBs := saFin } m2
                      hPtSelf rfl rfl rfl rfl rfl hspLe rfl rfl rfl rfl rfl rfl rfl rfl rfl
                      (hMkWf saFin sb0.tileMpCntWs hRej.1 hMcL)
                      (hPack _ _ _ _ m2 (by
                        dsimp only [RsaRest, saFin] at hm2 ⊢
                        unfold Shield at hm2
                        rw [← hspm1] at hm2; rw [← hRej.2.2]; exact (by framecalc using hm2)))
                      fun _ => ?_
                    have hStFin : decodeL0C1Stack P.p st0.stride.toNat saFin sb0.stackMmWs
                      st0.sp.toNat =
                        decodeL0C1Node P.p (bwenAlign8 P.p) saFin sb0.stackMmWs (st0.sp.toNat -
                          1) :: restStack := by
                      rw [hStrEq, show st0.sp.toNat = (st0.sp.toNat - 1) + 1 by omega]
                      simp only [decodeL0C1Stack]; congr 1
                      refine decodeL0C1Stack_congr (st0.sp.toNat - 1) (fun r hr j => ?_) (fun _ _ =>
                        rfl)
                      rw [hRej.2.1 r (by omega) j.val (by omega), hspm1];
                      simp [show r ≠ st0.sp.toNat - 1 by omega]
                    rw [hStFin]
                    refine l0c1_poolInv_collapse1 hInv0 hexT (fun k =>
                      hnoMp k (by omega)) hFull hmm0 fun k => ?_
                    dsimp only [decodeL0C1Node];
                    rw [hRej.2.1 (st0.sp.toNat - 1) (by omega) k.val (by omega), hspm1]
                    simp only [↓reduceIte]; rw [htop2Eq k]; simp [show k.val < jBV.toNat by omega]
              · have hjLt2 : jBV.toNat < P.p := by omega
                have hj1 := bv64_add1_toNat jBV (by unfold l0c1MaxP at hpM; omega)
                let jF : Fin P.p := ⟨jBV.toNat, hjLt2⟩
                have hcurJ : top2.getD jBV.toNat 0#8 = ndTop.raw jF := by
                  have h := htop2Eq jF; dsimp only [jF] at h;
                  simp only [Nat.lt_irrefl, false_and, ↓reduceIte] at h; exact h
                sym =>
                  fsteps
                  all_goals tactic =>
                    first
                    | (rw [hj1]; omega)
                    | (have hs0 : ndTop.raw jF = 0#8 := by
                         rw [← hcurJ, ← getElem_eq_getD top2 0#8 (by omega) rfl]
                         have h1 : BitVec.setWidth 32 (top2[jBV.toNat]'(by omega)) = 0 := by
                           assumption
                         exact bv8_eq_of_setWidth32_eq (b := 0#8) h1
                       rename_i pk hpk _ hmPost
                       refine ⟨pk, by exact sep_cast hmPost (by ac_rfl), by rw [hpk,
                         List.length_set, htop2L], by rw [hj1]; omega, fun k => by
                         rw [hpk, hj1, list_set_getD_eq _ _ _ _ _ (by omega)]
                         by_cases hkj : k.val = jBV.toNat
                         · have hkf : k = jF := Fin.ext hkj; subst hkf; rw [hkj]; simp [hs0]
                         · simp only [hkj, ↓reduceIte, htop2Eq k]
                           have hiff : (k.val < jBV.toNat + 1) ↔ (k.val < jBV.toNat) := by omega
                           simp [hiff]⟩)
                    | (have hne0 : ndTop.raw jF ≠ 0#8 := by
                         rw [← hcurJ, ← getElem_eq_getD top2 0#8 (by omega) rfl]
                         have h1 : BitVec.setWidth 32 (top2[jBV.toNat]'(by omega)) ≠ 0 := by
                           assumption
                         exact bv8_ne_of_setWidth32_ne (b := 0#8) h1
                       refine ⟨top2, hm2, htop2L, by rw [hj1]; omega, fun k => by
                         rw [hj1, htop2Eq k]
                         by_cases hkj : k.val = jBV.toNat
                         · have hkf : k = jF := Fin.ext hkj; subst hkf; rw [hkj]; simp [hne0]
                         · have hiff : (k.val < jBV.toNat + 1) ↔ (k.val < jBV.toNat) := by omega
                           simp [hiff]⟩)
      · have hjLt : jBV.toNat < P.p := by omega
        have hj1 := bv64_add1_toNat jBV (by unfold l0c1MaxP at hpM; omega)
        let jF : Fin P.p := ⟨jBV.toNat, hjLt⟩
        have hk1B : k1.toNat ≤ P.p := by rw [hk1Eq]; exact finCount_le_card _
        have hnuB : nUnd.toNat ≤ P.p := by rw [hnuEq]; exact finCount_le_card _
        have hk1Inc : (k1 + 1).toNat = k1.toNat + 1 :=
          bv64_add1_toNat k1 (by unfold l0c1MaxP at hpM; omega)
        have hnuInc : (nUnd + 1).toNat = nUnd.toNat + 1 :=
          bv64_add1_toNat nUnd (by unfold l0c1MaxP at hpM; omega)
        sym =>
          fsteps
          all_goals tactic =>
            first
            | exact hErrRow topInit sb0.tileMpCntWs _ htopL hMcL (by framecalc)
            | (rw [hj1]; omega)
            | (have hs2 : ndTop.raw jF = 2#8 := by
                 rw [← hTopEq jF, ← getElem_eq_getD topInit 0#8 (by omega) rfl]
                 have h1 : BitVec.setWidth 32 (topInit[jBV.toNat]'(by omega)) = 2 := by assumption
                 exact bv8_eq_of_setWidth32_eq (b := 2#8) h1
               exact ⟨by rw [hj1]; omega, (by
                 rw [hj1, hk1Inc, finCount_lt_step_eq hjLt, hk1Eq]; simp [jF, hs2]),
                 by rw [hj1, finCount_lt_step_eq hjLt, hnuEq]; simp [jF, hs2],
                 fun k hk => by
                   rw [hj1] at hk; by_cases hkj : k.val = jBV.toNat
                   · exact Or.inr (Or.inr (by have : k = jF := Fin.ext hkj; subst this; exact hs2))
                   · exact hnoMp k (by omega)⟩)
            | (have hs0 : ndTop.raw jF = 0#8 := by
                 rw [← hTopEq jF, ← getElem_eq_getD topInit 0#8 (by omega) rfl]
                 have h1 : BitVec.setWidth 32 (topInit[jBV.toNat]'(by omega)) = 0 := by assumption
                 exact bv8_eq_of_setWidth32_eq (b := 0#8) h1
               exact ⟨by rw [hj1]; omega, by rw [hj1, finCount_lt_step_eq hjLt, hk1Eq]; simp [jF,
                 hs0],
                 by rw [hj1, hnuInc, finCount_lt_step_eq hjLt, hnuEq]; simp [jF, hs0],
                 fun k hk => by
                   rw [hj1] at hk; by_cases hkj : k.val = jBV.toNat
                   · exact Or.inl (by have : k = jF := Fin.ext hkj; subst this; exact hs0)
                   · exact hnoMp k (by omega)⟩)
            | (have hs1 : ndTop.raw jF = 1#8 := by
                 have hne0 : ndTop.raw jF ≠ 0#8 := by
                   rw [← hTopEq jF, ← getElem_eq_getD topInit 0#8 (by omega) rfl]
                   have h1 : BitVec.setWidth 32 (topInit[jBV.toNat]'(by omega)) ≠ 0 := by assumption
                   exact bv8_ne_of_setWidth32_ne (b := 0#8) h1
                 have hne2 : ndTop.raw jF ≠ 2#8 := by
                   rw [← hTopEq jF, ← getElem_eq_getD topInit 0#8 (by omega) rfl]
                   have h1 : BitVec.setWidth 32 (topInit[jBV.toNat]'(by omega)) ≠ 2 := by assumption
                   exact bv8_ne_of_setWidth32_ne (b := 2#8) h1
                 have hlt3 : (ndTop.raw jF).toNat < 3 := by
                   rw [← hTopEq jF, ← getElem_eq_getD topInit 0#8 (by omega) rfl]; assumption
                 apply BitVec.eq_of_toNat_eq
                 have h1v : (1#8 : BitVec 8).toNat = 1 := rfl
                 have h1 : (ndTop.raw jF).toNat ≠ 0 := fun h => hne0 (BitVec.eq_of_toNat_eq h)
                 have h2 : (ndTop.raw jF).toNat ≠ 2 := fun h => hne2 (BitVec.eq_of_toNat_eq h)
                 omega
               exact ⟨by rw [hj1]; omega, by rw [hj1, finCount_lt_step_eq hjLt, hk1Eq]; simp [jF,
                 hs1],
                 by rw [hj1, finCount_lt_step_eq hjLt, hnuEq]; simp [jF, hs1],
                 fun k hk => by
                   rw [hj1] at hk; by_cases hkj : k.val = jBV.toNat
                   · exact Or.inr (Or.inl (by have : k = jF := Fin.ext hkj; subst this; exact hs1))
                   · exact hnoMp k (by omega)⟩)


theorem l0c1_step_infeas_collapse_wp (Γ : Env) :
    ∀ xs m Q X, l0c1StepInfeasCollapseSpec xs m Q X →
      Func.wp Γ l0c1_step_infeas_collapse_body xs m Q X := by
  rintro ⟨probPtr, tag, stPtr, ⟨⟩⟩ mem Q X hpre
  have hTag : tag = 6#64 ∨ tag = 7#64 ∨ tag = 8#64 := by
    rcases hpre with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hT, _⟩; exact hT
  rcases hTag with rfl | rfl | rfl
  · exact l0c1_step_infeas_tag6_wp Γ probPtr stPtr mem Q X hpre
  · exact l0c1_step_infeas_tag7_wp Γ probPtr stPtr mem Q X hpre
  · exact l0c1_step_infeas_tag8_wp Γ probPtr stPtr mem Q X hpre


end

#assert_std3 l0c1_step_infeas_collapse_wp

end LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.StackInfeas
