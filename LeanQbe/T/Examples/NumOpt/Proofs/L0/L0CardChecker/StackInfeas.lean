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
open Spec Src.L0CardChecker Proofs CheckerHelpers L0CardSpecs Specs FrameHelpers MathHelpers
open StepHelpers TileColStepHelpers Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

private theorem n_sub_lt {a b : Nat} (h : a < b) : b - (a + 1) < b - a := by
  rw [Nat.sub_succ']; exact Nat.sub_lt (Nat.sub_pos_of_lt h) Nat.zero_lt_one
private theorem n_lt_ne {k a : Nat} (h : k < a + 1) (hne : k ≠ a) : k < a :=
  Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp h) hne
private theorem n_lt_succ_iff_ne {k a : Nat} (hne : k ≠ a) : (k < a + 1) ↔ (k < a) :=
  ⟨fun h => n_lt_ne h hne, fun h => Nat.lt_succ_of_lt h⟩
private theorem n_sub1_lt {a : Nat} (h : 0 < a) : a - 1 < a := Nat.sub_lt h Nat.zero_lt_one
private theorem n_sub1_add1 {a : Nat} (h : 0 < a) : a = (a - 1) + 1 := (Nat.sub_add_cancel h).symm
private theorem bv_pos_of_ne0 {x : BitVec 64} (h : x ≠ 0#64) : 0 < x.toNat :=
  Nat.pos_of_ne_zero fun hz => h (BitVec.eq_of_toNat_eq hz)
private theorem bv_sub1_toNat {x : BitVec 64} (h : 0 < x.toNat) : (x - 1#64).toNat = x.toNat - 1 :=
  BitVec.toNat_sub_of_le (BitVec.le_def.mpr h)
private theorem n_align8_ge (x : Nat) : x ≤ bwenAlign8 x := by
  have h1 := Nat.div_add_mod (x + 7) 8
  have h2 : (x + 7) % 8 ≤ 7 := Nat.le_of_lt_succ (Nat.mod_lt (x + 7) (by decide : 0 < 8))
  rw [bwenAlign8, Nat.mul_comm]
  exact Nat.le_of_add_le_add_right (h1 ▸ Nat.add_le_add_left h2 _)
private theorem n_align8_le (x : Nat) : bwenAlign8 x ≤ x + 7 := by
  rw [bwenAlign8, Nat.mul_comm]
  exact Nat.le_trans (Nat.le_add_right _ ((x + 7) % 8)) (Nat.le_of_eq (Nat.div_add_mod (x + 7) 8))
private theorem rat_ite01_nn (c : Prop) [Decidable c] : (0 : Rat) ≤ if c then (1 : Rat) else 0 :=
  if h : c then (ite_eq_left h) ▸ (by decide : (0 : Rat) ≤ 1)
  else (ite_eq_right h) ▸ Rat.le_refl
private theorem bv8_eq_3_add {a : BitVec 8} (h3 : 3 ≤ a.toNat) :
    a = BitVec.ofNat 8 (3 + (a.toNat - 3)) :=
  BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.add_sub_of_le h3, Nat.mod_eq_of_lt a.isLt])
private theorem bv8_ge3_of_ne012 {a : BitVec 8} (h0 : a ≠ 0#8) (h1 : a ≠ 1#8) (h2 : a ≠ 2#8) :
    3 ≤ a.toNat := by
  match hm : a.toNat with
  | 0 => exact absurd (BitVec.eq_of_toNat_eq hm) h0
  | 1 => exact absurd (BitVec.eq_of_toNat_eq hm) h1
  | 2 => exact absurd (BitVec.eq_of_toNat_eq hm) h2
  | n + 3 => exact Nat.le_add_left 3 n
private theorem bv8_eq1_of_lt3 {a : BitVec 8} (hlt : a.toNat < 3) (h0 : a ≠ 0#8) (h2 : a ≠ 2#8) :
    a = 1#8 := by
  match hm : a.toNat with
  | 0 => exact absurd (BitVec.eq_of_toNat_eq hm) h0
  | 1 => exact BitVec.eq_of_toNat_eq hm
  | 2 => exact absurd (BitVec.eq_of_toNat_eq hm) h2
  | n + 3 => rw [hm] at hlt; exact absurd hlt (Nat.not_lt_of_ge (Nat.le_add_left 3 n))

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
    · exact decodeL0C1Stack_congr k
        (fun r hr => ha r (Nat.lt_succ_of_lt hr)) (fun r hr => hm r (Nat.lt_succ_of_lt hr))

private theorem i8_row_take_len {bs : List (BitVec 8)} {rows stride r : Nat}
    (hlen : bs.length = rows * stride) (hr : r < rows) :
    ((bs.drop (r * stride)).take stride).length = stride := by
  simp only [List.length_take, List.length_drop, hlen]
  exact Nat.min_eq_left (Nat.le_sub_of_add_le'
    ((Nat.succ_mul r stride).symm ▸ Nat.mul_le_mul_right stride hr))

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
              · rw [ite_eq_right hjj]; exact rat_ite01_nn _
        · simp only [hbt]
          exact calc (0 : Rat) = finSum (fun _ : Fin p => (0 : Rat)) := finSum_zero.symm
            _ ≤ _ := finSum_le fun j => rat_ite01_nn _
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
                have hneTag : nd.raw j ≠ BitVec.ofNat 8 (3 + g.val) := fun heq =>
                  hgg (bv8_3_add_inj (hg0r.symm.trans heq)).symm
                simp [hneTag]
          rw [finSum_ite_eq g0 (1 : Rat)] at hleG; exact hleG
        · have hz : (fun g : Fin 64 => if nd.raw j = BitVec.ofNat 8 (3 + g.val) ∧
            β j ≠ 0 then (1 : Rat) else 0) =
              fun _ => 0 := funext fun g => by
            have hnot : ¬ (nd.raw j = BitVec.ofNat 8 (3 + g.val) ∧ β j ≠ 0) := fun h => hMP ⟨g, h⟩
            simp [hnot]
          rw [hz, finSum_zero]; exact rat_ite01_nn _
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
  exact Rat.natCast_le_natCast.mp hrat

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
    · simp only [hnz, ↓reduceIte, Bool.false_eq_true]
      exact Rat.add_nonneg (rat_ite01_nn _) (rat_ite01_nn _)
    · have hne1 : nd.raw k ≠ 1#8 := fun h1 => hnz (hcons.1 k h1)
      simp only [hnz, ↓reduceIte]
      by_cases h2 : nd.raw k = 2#8
      · simp [h2]; grind
      · by_cases h0 : nd.raw k = 0#8
        · simp [h0]; grind
        · have hge3 : 3 ≤ (nd.raw k).toNat := bv8_ge3_of_ne012 h0 hne1 h2
          simp [h2, hge3]; grind
  exact Rat.natCast_le_natCast.mp hle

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
      by_cases heq : (loBit == ivNInfBits) = true
      · have hni : loBit = ivNInfBits := beq_iff_eq.mp heq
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
      · dsimp only [ivNInfBits] at heq; rw [ite_eq_right heq] at hloD; cases hloD
  have hhiF : f64IsFinite hiBit = true ∧ hiO = some (f64ValRat hiBit) := by
    unfold decodeHiBound at hhiD
    by_cases hf : f64IsFinite hiBit = true
    · simp only [hf, ↓reduceIte, Option.some.injEq] at hhiD; exact ⟨hf, hhiD.symm⟩
    · simp only [hf, Bool.false_eq_true, ↓reduceIte] at hhiD
      by_cases heq : (hiBit == ivPInfBits) = true
      · have hpi : hiBit = ivPInfBits := beq_iff_eq.mp heq
        subst hpi
        have hfa : (unpackFloat .d dminBit).isFinite = true :=
          (f64IsFinite_iff_isFinite _).symm.trans hdF
        unfold fcmpLeaf at hlt
        rw [show ivPInfBits = 0x7FF0000000000000#64 from rfl, unpack_pinf] at hlt
        cases hu : unpackFloat .d dminBit with
        | notANumber | infinity _ => rw [hu] at hfa; cases hfa
        | zero _ | finite _ _ _ _ => rw [hu] at hlt; cases hlt
      · dsimp only [ivPInfBits] at heq; rw [ite_eq_right heq] at hhiD; cases hhiD
  have hndF : f64IsFinite (dminBit ^^^ 0x8000000000000000#64) = true := by rwa [f64IsFinite_fneg]
  have hloGt : -f64ValRat dminBit < f64ValRat loBit := by
    have h := (fcmpLeaf_eq_rat_gt hloF.1 hndF).mp hgt
    rwa [f64ValRat_neg] at h
  have hhiLt : f64ValRat hiBit < f64ValRat dminBit := (fcmpLeaf_eq_rat_lt hhiF.1 hdF).mp hlt
  intro z hlo hhi habs
  rw [hloF.2] at hlo; rw [hhiF.2] at hhi
  change f64ValRat loBit ≤ z at hlo; change z ≤ f64ValRat hiBit at hhi
  rw [rat_abs_eq] at habs
  by_cases hnn : 0 ≤ z
  · rw [ite_eq_left hnn] at habs; grind
  · rw [ite_eq_right hnn] at habs; grind

private theorem box_infeas_zero {loBit hiBit : BitVec 64} {loO hiO : Option Rat}
    (hloD : decodeLoBound loBit = some loO) (hhiD : decodeHiBound hiBit = some hiO)
    (heqL : fcmpLeaf .eq .d loBit 0#64 = true) (heqH : fcmpLeaf .eq .d hiBit 0#64 = true) :
    ∀ z : Rat, loSat loO z → hiSat hiO z → z = 0 := by
  have hloF : f64IsFinite loBit = true ∧ loO = some (f64ValRat loBit) := by
    unfold decodeLoBound at hloD
    by_cases hf : f64IsFinite loBit = true
    · simp only [hf, ↓reduceIte, Option.some.injEq] at hloD; exact ⟨hf, hloD.symm⟩
    · simp only [hf, Bool.false_eq_true, ↓reduceIte] at hloD
      by_cases heq : (loBit == ivNInfBits) = true
      · have hni : loBit = ivNInfBits := beq_iff_eq.mp heq
        subst hni; exact absurd heqL (by decide)
      · dsimp only [ivNInfBits] at heq; rw [ite_eq_right heq] at hloD; cases hloD
  have hhiF : f64IsFinite hiBit = true ∧ hiO = some (f64ValRat hiBit) := by
    unfold decodeHiBound at hhiD
    by_cases hf : f64IsFinite hiBit = true
    · simp only [hf, ↓reduceIte, Option.some.injEq] at hhiD; exact ⟨hf, hhiD.symm⟩
    · simp only [hf, Bool.false_eq_true, ↓reduceIte] at hhiD
      by_cases heq : (hiBit == ivPInfBits) = true
      · have hpi : hiBit = ivPInfBits := beq_iff_eq.mp heq
        subst hpi; exact absurd heqH (by decide)
      · dsimp only [ivPInfBits] at heq; rw [ite_eq_right heq] at hhiD; cases hhiD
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
          | exact ⟨Nat.zero_le _, by rw [h0BV, finCount_lt_zero'], fun h => nomatch h⟩
          | exact ⟨by rw [h0BV, finCount_lt_zero'], fun h => nomatch h⟩
          | exact Nat.zero_le _
          | rw [h0BV, finCount_lt_zero']
          | (intro h; cases h))
    (fun J3 (gBV, mpAct, empMp, ()) ⟨hgLe3, hmpActEq, hempOk⟩ ih3 => ?_)
  by_cases hgDone : 64 ≤ gBV.toNat
  · -- Exit Loop 3 (`g == 64`): check infeasibility condition & pop `sp = sp - 1`!
    have hgEq : gBV.toNat = 64 := Nat.le_antisymm hgLe3 hgDone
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
        rw [hk1Eq', hmpActEq] at h3
        by_cases hx : l0c1HasExactK st0.flags = true
        · simp only [hx, ↓reduceIte, CardFeas] at hcard
          exact Nat.not_lt_of_ge (hcard ▸ hge) h3
        · simp only [Bool.eq_false_iff.mpr hx, Bool.false_eq_true, ↓reduceIte, CardFeas] at hcard
          exact Nat.not_lt_of_ge (Nat.le_trans hge hcard) h3
      · have hle := supportCount_le_k1_add_und hcons
        have hcard := hβ.2.1; unfold l0c1CardMode at hcard
        simp only [hex, ↓reduceIte, CardFeas] at hcard
        have hnuSame : finCount (fun k : Fin P.p =>
          ndTop.raw k == 0#8 || decide (3 ≤ (ndTop.raw k).toNat)) =
            finCount (fun k : Fin P.p => ndTop.raw k == 0#8 || decide (ndTop.raw k ≥ 3#8)) := by
          refine congrArg finCount (funext fun k => ?_)
          simp [BitVec.le_def]
        rw [hk1Eq', hnuEq', ← hnuSame, ← hcard] at h4
        exact Nat.not_lt_of_ge hle h4
    have hspM1Lt : st0.sp.toNat - 1 < st0.maxDepth.toNat :=
      Nat.lt_of_lt_of_le (n_sub1_lt hspPos) hspLe
    have hRej := array_i8_row_rejoin (base := st0.pStackAssign) (rowNew := topInit) (rBV :=
      st0.sp - 1#64) (sBV := st0.stride)
      hSaL htopL (hspm1.symm ▸ hspM1Lt) hStrEq hProdLt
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
        hPtSelf rfl rfl rfl rfl rfl (hspm1.symm ▸ Nat.le_trans (Nat.sub_le _ 1) hspLe)
        rfl rfl rfl rfl rfl rfl rfl rfl rfl (hMkWf sb0.stackAssignBs mc2 hSaL hmc2L)
        (hPack _ _ _ _ m' (by
          rw [hRsaRest] at hm'; unfold Shield at hm'; rw [← hspm1] at hm'
          rw [← hSaEq, ← hRej.2.2]; fperm hm'))
        fun _ => ?_
      rw [hStrEq, hspm1]
      exact l0c1_poolInv_infeas hInv0 (hNoInfPop hWhy)
    have hk1B : k1.toNat ≤ P.p := by rw [hk1Eq']; exact finCount_le_card _
    have hnuB : nUnd.toNat ≤ P.p := by rw [hnuEq']; exact finCount_le_card _
    have hmpB : mpAct.toNat ≤ 64 := by rw [hmpActEq]; exact finCount_le_card _
    have hp16k : P.p ≤ 16384 := by unfold l0c1MaxP at hpM; exact hpM
    sym =>
      fsteps
      all_goals tactic =>
        first
        | exact hErrRow mc2 _ hmc2L (by framecalc)
        | exact hPopOk (Or.inl (by assumption)) _ (by framecalc)
        | exact hPopOk (Or.inr (Or.inl (by assumption))) _ (by framecalc)
        | exact hPopOk (Or.inr (Or.inr (Or.inl (by
            first | assumption | exact Nat.lt_of_not_ge (by assumption))))) _ (by framecalc)
        | exact hPopOk (Or.inr (Or.inr (Or.inr ⟨by rw [← hExactEq]; assumption, by
            first | assumption | exact Nat.lt_of_not_ge (by assumption)⟩))) _ (by framecalc)
  · -- Body of Loop 3 (`g < 64`)
    have hgLt3 : gBV.toNat < 64 := Nat.lt_of_not_ge hgDone
    have hg1 := bv64_add1_toNat gBV (Nat.lt_trans (Nat.add_lt_add_right hgLt3 1) (by decide))
    let gF : Fin 64 := ⟨gBV.toNat, hgLt3⟩
    have hmpB : mpAct.toNat ≤ 64 := by rw [hmpActEq]; exact finCount_le_card _
    have hmp1 : (mpAct + 1).toNat = mpAct.toNat + 1 :=
      bv64_add1_toNat mpAct (Nat.lt_of_le_of_lt (Nat.add_le_add_right hmpB 1) (by decide))
    have hgMc : gBV.toNat < mc2.length := hmc2L' ▸ Nat.lt_trans hgLt3 (by decide)
    sym =>
      fsteps
      all_goals tactic =>
        first
        | (rw [hg1]; exact n_sub_lt hgLt3)
        | (-- `((mm >> g) & 1) == 0`
           have hbtF : bit64Test ndTop.mm gBV.toNat = false :=
             Bool.eq_false_iff.mpr fun h => by
               rw [bit64Test_eq_true, ← hMmTopEq] at h
               have h0 : ((sb0.stackMmWs.getD (st0.sp.toNat -
                 1) 0#64 >>> (gBV.toNat % 64)) &&& 1#64) = 0#64 := by
                 first | assumption | (rw [Nat.mod_eq_of_lt hgLt3]; assumption)
               rw [Nat.mod_eq_of_lt hgLt3] at h0
               rw [h0] at h; cases h
           exact ⟨hg1 ▸ hgLt3,
             by rw [hg1, finCount_fin64_step hgLt3, hmpActEq]; simp [hbtF], hempOk⟩)
        | (-- `((mm >> g) & 1) != 0` & `mc2[g] != 0`
           have hnz : mc2[gBV.toNat]'hgMc ≠ 0 := by assumption
           have hbt : bit64Test ndTop.mm gBV.toNat = true := by
             rw [bit64Test_eq_true, ← hMmTopEq]
             exact bit_test_ne_zero_iff.mp (by assumption)
           exact ⟨hg1 ▸ hgLt3,
             by rw [hg1, hmp1, finCount_fin64_step hgLt3, hmpActEq]; simp [hbt], hempOk⟩)
        | (-- `((mm >> g) & 1) != 0` & `mc2[g] == 0` → `empMp = true`!
           have hbt : bit64Test ndTop.mm gF.val = true := by
             rw [bit64Test_eq_true, ← hMmTopEq]
             exact bit_test_ne_zero_iff.mp (by assumption)
           have hbt' : bit64Test ndTop.mm gBV.toNat = true := hbt
           have hmc0 : (mc2.getD gF.val 0#64).toNat = 0 := by
             rw [← getElem_eq_getD mc2 0#64 hgMc rfl]
             have h : mc2[gBV.toNat]'hgMc = 0 := by assumption
             rw [h]; rfl
           exact ⟨hg1 ▸ hgLt3,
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
                   · rw [ite_eq_right hkj]; exact rat_ite01_nn _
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
  have hStrGe : P.p ≤ bwenAlign8 P.p := n_align8_ge P.p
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
        exact ⟨mc1, hm1, hmc1L, Nat.zero_le _, by rw [h0BV, finCount_lt_zero'],
          by rw [h0BV, finCount_lt_zero'], fun g => by rw [hzeroAll g, h0BV, finCount_lt_zero'],
          fun h => nomatch h⟩)
    (fun J2 (k1, nUnd, boxInf, jBV, ()) m2 ⟨mc2, hm2, hmc2L, hjLe2, hk1Eq, hnuEq, hmcEq,
      hboxOk⟩ ih2 => ?_)
  have hmc2L' : mc2.length = 1024 := by rw [hmc2L]; rfl
  by_cases hjDone : P.p ≤ jBV.toNat
  · have hjEqP : jBV.toNat = P.p := Nat.le_antisymm hjLe2 hjDone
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
  · have hjLt2 : jBV.toNat < P.p := Nat.lt_of_not_ge hjDone
    have hj1 := bv64_add1_toNat jBV
      (Nat.lt_of_le_of_lt hjLt2 (Nat.lt_of_le_of_lt hpM (by decide)))
    let jF : Fin P.p := ⟨jBV.toNat, hjLt2⟩
    have hk1B : k1.toNat ≤ P.p := by rw [hk1Eq]; exact finCount_le_card _
    have hnuB : nUnd.toNat ≤ P.p := by rw [hnuEq]; exact finCount_le_card _
    have hk1Inc : (k1 + 1).toNat = k1.toNat + 1 :=
      bv64_add1_toNat k1 (Nat.lt_of_le_of_lt
        (Nat.add_le_add_right (Nat.le_trans hk1B hpM) 1) (by decide))
    have hnuInc : (nUnd + 1).toNat = nUnd.toNat + 1 :=
      bv64_add1_toNat nUnd (Nat.lt_of_le_of_lt
        (Nat.add_le_add_right (Nat.le_trans hnuB hpM) 1) (by decide))
    have h0n : (0#8 : BitVec 8).toNat = 0 := rfl
    have h1n : (1#8 : BitVec 8).toNat = 1 := rfl
    have h2n : (2#8 : BitVec 8).toNat = 2 := rfl
    have hm2S : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
          ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
        cell64 (stPtr + 160#64) st0.pTileMpCnt ⋆ cell64 (stPtr + 280#64) st0.deltaMin ⋆
        array (t := i8) (st0.pStackAssign + (st0.sp - 1#64) * st0.stride) topInit ⋆
        array64 st0.pTileMpCnt mc2 ⋆
        infTag6Sh stPtr st0 sb0 RprobSh RsaRest RsbSh ⋆ R) m2 := by
      dsimp only [infStCells] at hm2; unfold infTag6Sh Shield; fperm hm2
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
      intro mc' m' hm'; dsimp only [infStCells]; unfold infTag6Sh Shield at hm'; fperm hm'
    have hm2Keep : Unit → _ := fun _ => hm2; clear hm2
    have hUnpack2' := hUnpack2
    clear hErrRow hPack hMkWf hQ hInv0
    have hjTop : jBV.toNat < topInit.length := htopL ▸ Nat.lt_of_lt_of_le hjLt2 hStrGe
    sym =>
      fsteps
      all_goals tactic =>
        have hsRaw : topInit[jBV.toNat]'hjTop = ndTop.raw jF := by
          rw [getElem_eq_getD topInit 0#8 hjTop rfl]; exact hTopEq jF
        first
        | (rw [hj1]; exact n_sub_lt hjLt2)
        | (-- `s == 2`: `box_inf = true` via `min_eff` or `lo == 0 && hi == 0`
           have hs2 : ndTop.raw jF = 2#8 := by
             rw [← hsRaw]; have h1 : BitVec.setWidth 32 (topInit[jBV.toNat]'hjTop) = 2 := by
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
                  rw [← getElem_eq_getD pb.loWs 0#64 (hVal.hloL ▸ hjLt2) rfl]; assumption
                have hlt : fcmpLeaf .lt .d (pb.hiWs.getD jBV.toNat 0#64) st0.deltaMin = true := by
                  rw [← getElem_eq_getD pb.hiWs 0#64 (hVal.hhiL ▸ hjLt2) rfl]; assumption
                exact box_infeas_minEff (hVal.hloDec jF) (hVal.hhiDec jF) (hMinEff hmf).1 hgt hlt
                  (β jF) (hβ.1 jF).1 (hβ.1 jF).2 ((hβ.2.2.1 hmf jF).resolve_left hnz))
             | (have heqL : fcmpLeaf .eq .d (pb.loWs.getD jBV.toNat 0#64) 0#64 = true := by
                  rw [← getElem_eq_getD pb.loWs 0#64 (hVal.hloL ▸ hjLt2) rfl]; assumption
                have heqH : fcmpLeaf .eq .d (pb.hiWs.getD jBV.toNat 0#64) 0#64 = true := by
                  rw [← getElem_eq_getD pb.hiWs 0#64 (hVal.hhiL ▸ hjLt2) rfl]; assumption
                exact hnz (box_infeas_zero (hVal.hloDec jF) (hVal.hhiDec jF) heqL heqH
                  (β jF) (hβ.1 jF).1 (hβ.1 jF).2))
           exact ⟨mc2, hm2Keep (), hmc2L, hj1 ▸ hjLt2,
             by rw [hj1, hk1Inc, finCount_lt_step_eq hjLt2, hk1Eq]; simp [jF, hs2],
             by rw [hj1, finCount_lt_step_eq hjLt2, hnuEq]; simp [jF, hs2, h2n],
             fun g => by rw [hj1, finCount_lt_step_eq hjLt2, hmcEq g]; simp [jF, hs2,
               (bv8_3_add_ne g).2.2.symm],
             fun _ => hNewBox⟩)
        | (-- `s == 2`: keep `boxInf`
           have hs2 : ndTop.raw jF = 2#8 := by
             rw [← hsRaw]; have h1 : BitVec.setWidth 32 (topInit[jBV.toNat]'hjTop) = 2 := by
               assumption
             exact bv8_eq_of_setWidth32_eq (b := 2#8) h1
           exact ⟨mc2, hm2Keep (), hmc2L, hj1 ▸ hjLt2,
             by rw [hj1, hk1Inc, finCount_lt_step_eq hjLt2, hk1Eq]; simp [jF, hs2],
             by rw [hj1, finCount_lt_step_eq hjLt2, hnuEq]; simp [jF, hs2, h2n],
             fun g => by rw [hj1, finCount_lt_step_eq hjLt2, hmcEq g]; simp [jF, hs2,
               (bv8_3_add_ne g).2.2.symm],
             hboxOk⟩)
        | (-- `s == 0`: `nUnd + 1`
           have hs0 : ndTop.raw jF = 0#8 := by
             rw [← hsRaw]; have h1 : BitVec.setWidth 32 (topInit[jBV.toNat]'hjTop) = 0 := by
               assumption
             exact bv8_eq_of_setWidth32_eq (b := 0#8) h1
           exact ⟨mc2, hm2Keep (), hmc2L, hj1 ▸ hjLt2,
             by rw [hj1, finCount_lt_step_eq hjLt2, hk1Eq]; simp [jF, hs0],
             by rw [hj1, hnuInc, finCount_lt_step_eq hjLt2, hnuEq]; simp [jF, hs0, h0n],
             fun g => by rw [hj1, finCount_lt_step_eq hjLt2, hmcEq g]; simp [jF, hs0,
               (bv8_3_add_ne g).1.symm],
             hboxOk⟩)
        | (-- `s >= 3`, `mg < 64`: `nUnd + 1`, `mc2[mg]++`
           have hsGe3 : 3 ≤ (ndTop.raw jF).toNat := by
             rw [← hsRaw]; first | assumption | exact Nat.le_of_not_lt (by assumption)
           have hmgLt : (ndTop.raw jF).toNat - 3 < 64 := by
             rw [← hsRaw]; first | assumption | exact Nat.lt_of_not_ge (by assumption)
           let mgF : Fin 64 := ⟨(ndTop.raw jF).toNat - 3, hmgLt⟩
           have hsEqG : ndTop.raw jF = BitVec.ofNat 8 (3 + mgF.val) := bv8_eq_3_add hsGe3
           have hmcInc : ((mc2.getD mgF.val 0#64) + 1#64).toNat = (mc2.getD mgF.val 0#64).toNat +
             1 := by
             have hb : (mc2.getD mgF.val 0#64).toNat ≤ P.p := by
               rw [hmcEq mgF]; exact finCount_le_card _
             exact bv64_add1_toNat _
               (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.le_trans hb hpM) 1) (by decide))
           have hIdxEq : (topInit[jBV.toNat]'hjTop).toNat - 3 = mgF.val := by rw [hsRaw]
           have hIdxMc : (topInit[jBV.toNat]'hjTop).toNat - 3 < mc2.length :=
             hmc2L' ▸ hIdxEq.symm ▸ Nat.lt_trans mgF.isLt (by decide)
           rename_i pk hpk _ hmPost
           exact ⟨pk, hUnpack2' pk _ (by fperm hmPost), by rw [hpk, List.length_set, hmc2L],
             hj1 ▸ hjLt2,
             by rw [hj1, finCount_lt_step_eq hjLt2, hk1Eq]; simp [jF, hsEqG,
               (bv8_3_add_ne mgF).2.2],
             by rw [hj1, hnuInc, finCount_lt_step_eq hjLt2, hnuEq]; simp [jF, hsGe3],
             fun g => by
               rw [hj1, finCount_lt_step_eq hjLt2, ← hmcEq g,
                 hpk, list_set_getD_eq _ _ _ _ _ hIdxMc]
               by_cases hgg : g = mgF
               · subst hgg
                 rw [ite_eq_left hIdxEq.symm, getElem_eq_getD mc2 0#64 hIdxMc rfl, hIdxEq, hmcInc]
                 simp [jF, hsEqG]
               · have hneV : g.val ≠ (topInit[jBV.toNat]'hjTop).toNat - 3 := fun h =>
                   hgg (Fin.ext (h.trans hIdxEq))
                 have hneT : ndTop.raw jF ≠ BitVec.ofNat 8 (3 + g.val) := fun heq =>
                   hgg (bv8_3_add_inj (hsEqG.symm.trans heq)).symm
                 rw [ite_eq_right hneV]; simp [jF, hneT],
             hboxOk⟩)
        | (-- `s >= 3`, `mg >= 64`: `nUnd + 1`, `mc2` unchanged
           have hsGe3 : 3 ≤ (ndTop.raw jF).toNat := by
             rw [← hsRaw]; first | assumption | exact Nat.le_of_not_lt (by assumption)
           have hmgGe : 64 ≤ (ndTop.raw jF).toNat - 3 := by
             rw [← hsRaw]; first | assumption | exact Nat.le_of_not_lt (by assumption)
           have hne2 : ndTop.raw jF ≠ 2#8 := fun h => by
             rw [h] at hsGe3; exact absurd hsGe3 (by decide)
           have hneG : ∀ g : Fin 64, ndTop.raw jF ≠ BitVec.ofNat 8 (3 + g.val) := fun g h => by
             have h1 := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at h1
             rw [Nat.mod_eq_of_lt
               (Nat.lt_of_lt_of_le (Nat.add_lt_add_left g.isLt 3) (by decide))] at h1
             rw [h1, Nat.add_sub_cancel_left] at hmgGe
             exact Nat.not_lt_of_ge hmgGe g.isLt
           exact ⟨mc2, hm2Keep (), hmc2L, hj1 ▸ hjLt2,
             by rw [hj1, finCount_lt_step_eq hjLt2, hk1Eq]; simp [jF, hne2],
             by rw [hj1, hnuInc, finCount_lt_step_eq hjLt2, hnuEq]; simp [jF, hsGe3],
             fun g => by rw [hj1, finCount_lt_step_eq hjLt2, hmcEq g]; simp [jF, hneG g],
             hboxOk⟩)
        | (-- `s == 1` (`FIXED0`): nothing changes
           have hs1 : ndTop.raw jF = 1#8 := by
             have hne0 : ndTop.raw jF ≠ 0#8 := by
               rw [← hsRaw]; have h1 : BitVec.setWidth 32 (topInit[jBV.toNat]'hjTop) ≠ 0 := by
                 assumption
               exact bv8_ne_of_setWidth32_ne (b := 0#8) h1
             have hne2 : ndTop.raw jF ≠ 2#8 := by
               rw [← hsRaw]; have h1 : BitVec.setWidth 32 (topInit[jBV.toNat]'hjTop) ≠ 2 := by
                 assumption
               exact bv8_ne_of_setWidth32_ne (b := 2#8) h1
             have hlt3 : (ndTop.raw jF).toNat < 3 := by rw [← hsRaw]; assumption
             exact bv8_eq1_of_lt3 hlt3 hne0 hne2
           exact ⟨mc2, hm2Keep (), hmc2L, hj1 ▸ hjLt2,
             by rw [hj1, finCount_lt_step_eq hjLt2, hk1Eq]; simp [jF, hs1],
             by rw [hj1, finCount_lt_step_eq hjLt2, hnuEq]; simp [jF, hs1, h1n],
             fun g => by rw [hj1, finCount_lt_step_eq hjLt2, hmcEq g]; simp [jF, hs1,
               (bv8_3_add_ne g).2.1.symm],
             hboxOk⟩)

private def infProbSh (ps : BwenL0C1ProbStruct) (pb : L0C1ProbBufs) : Mem 64 → Prop :=
  Shield (array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆ array64 ps.pLamPos pb.lpWs ⋆
    array64 ps.pLamNeg pb.lnWs ⋆ array64 ps.pRho pb.rhoWs)

private def infSbSh (st0 : BwenL0C1StateStruct) (sb0 : L0C1Bufs) : Mem 64 → Prop :=
  Shield (array64 st0.pPoolPHi sb0.poolPHiWs ⋆ array64 st0.pPoolBeta sb0.poolBetaWs ⋆
    array64 st0.pWork2n sb0.w2nWs ⋆ array64 st0.pColNormHi sb0.colNormHiWs ⋆
    array (t := i8) st0.pColNormOk sb0.colNormOkBs ⋆
    array (t := i8) st0.pTileAssign sb0.tileAssignBs ⋆ array64 st0.pTileTheta sb0.tileThetaWs ⋆
    array64 st0.pTileF64 sb0.tileF64Ws ⋆ array64 st0.pTileU64 sb0.tileU64Ws ⋆
    array64 st0.pTileClG sb0.tileClGWs ⋆ array64 st0.pTileMpMax sb0.tileMpMaxWs ⋆
    array64 st0.pCjBuf sb0.cjWs ⋆ array64 st0.pTmpBeta sb0.tmpBetaWs)

private def infSaRest (st0 : BwenL0C1StateStruct) (sb0 : L0C1Bufs) (p : Nat) : Mem 64 → Prop :=
  Shield (array (t := i8) st0.pStackAssign (sb0.stackAssignBs.take ((st0.sp.toNat - 1) *
    bwenAlign8 p)) ⋆
    array (t := i8) (st0.pStackAssign + BitVec.ofNat 64 ((st0.sp.toNat - 1) * bwenAlign8 p +
      bwenAlign8 p))
      (sb0.stackAssignBs.drop ((st0.sp.toNat - 1) * bwenAlign8 p + bwenAlign8 p)))

private def infMem (probPtr stPtr errC sp' : BitVec 64)
    (ps : BwenL0C1ProbStruct) (pb : L0C1ProbBufs) (st0 : BwenL0C1StateStruct) (sb0 : L0C1Bufs)
    (sa : List (BitVec 8)) (mc : List (BitVec 64)) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
      ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
    infProbSh ps pb ⋆ infStCells stPtr st0 errC sp' ⋆
    array (t := i8) st0.pStackAssign sa ⋆ array64 st0.pStackMm sb0.stackMmWs ⋆
    array64 st0.pTileMpCnt mc ⋆ infSbSh st0 sb0 ⋆ R

private def infRowMem (probPtr stPtr errC sp' : BitVec 64) (p : Nat)
    (ps : BwenL0C1ProbStruct) (pb : L0C1ProbBufs) (st0 : BwenL0C1StateStruct) (sb0 : L0C1Bufs)
    (top : List (BitVec 8)) (mc : List (BitVec 64)) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
      ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
    infProbSh ps pb ⋆ infStCells stPtr st0 errC sp' ⋆
    array (t := i8) (st0.pStackAssign + (st0.sp - 1#64) * st0.stride) top ⋆
    infSaRest st0 sb0 p ⋆ array64 st0.pStackMm sb0.stackMmWs ⋆
    array64 st0.pTileMpCnt mc ⋆ infSbSh st0 sb0 ⋆ R

private theorem inf_prod_lt {p md : Nat} (hp : p ≤ 16384) (hmd : md ≤ p + 2) :
    md * bwenAlign8 p < 2 ^ 40 :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.le_trans hmd (Nat.add_le_add_right hp 2))
    (Nat.le_trans (n_align8_le p) (Nat.add_le_add_right hp 7))) (by decide)

private theorem inf_mk_wf {n p M maxD : Nat} {sb0 : L0C1Bufs}
    {sa' : List (BitVec 8)} {mc' : List (BitVec 64)}
    (hsbWf : L0C1BufsWf n p M maxD sb0)
    (h1 : sa'.length = maxD * bwenAlign8 p) (h2 : mc'.length = l0c1TileB * 64) :
    L0C1BufsWf n p M maxD { sb0 with stackAssignBs := sa', tileMpCntWs := mc' } :=
  ⟨hsbWf.1, hsbWf.2.1, hsbWf.2.2.1, hsbWf.2.2.2.1, hsbWf.2.2.2.2.1,
   h1, hsbWf.2.2.2.2.2.2.1, hsbWf.2.2.2.2.2.2.2.1, hsbWf.2.2.2.2.2.2.2.2.1,
   hsbWf.2.2.2.2.2.2.2.2.2.1, hsbWf.2.2.2.2.2.2.2.2.2.2.1, hsbWf.2.2.2.2.2.2.2.2.2.2.2.1,
   hsbWf.2.2.2.2.2.2.2.2.2.2.2.2.1, h2, hsbWf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
   hsbWf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

private theorem inf_pack {probPtr stPtr errC sp' : BitVec 64}
    {ps : BwenL0C1ProbStruct} {pb : L0C1ProbBufs}
    {st0 : BwenL0C1StateStruct} {sb0 : L0C1Bufs}
    {sa' : List (BitVec 8)} {mc' : List (BitVec 64)} {R : Mem 64 → Prop} {m' : Mem 64}
    (hm' : infMem probPtr stPtr errC sp' ps pb st0 sb0 sa' mc' R m') :
    (L0C1ProbMem probPtr ps pb ⋆
      L0C1StateMem stPtr { st0 with cert := { st0.cert with err_code := errC }, sp := sp' }
        { sb0 with stackAssignBs := sa', tileMpCntWs := mc' } ⋆ R) m' := by
  unfold L0C1ProbMem BwenL0C1ProbMem BwenL0C1ProbStruct.toWords L0C1StateMem
  rw [← l0c1StMem_join_inf stPtr st0 errC sp']
  unfold infMem infProbSh infSbSh Shield at hm'; fperm hm'

private theorem inf_unpack {probPtr stPtr : BitVec 64}
    {ps : BwenL0C1ProbStruct} {pb : L0C1ProbBufs}
    {st0 : BwenL0C1StateStruct} {sb0 : L0C1Bufs} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr st0 sb0 ⋆ R) m) :
    infMem probPtr stPtr st0.cert.err_code st0.sp ps pb st0 sb0
      sb0.stackAssignBs sb0.tileMpCntWs R m := by
  unfold L0C1ProbMem BwenL0C1ProbMem BwenL0C1ProbStruct.toWords L0C1StateMem at hm
  rw [l0c1StMem_split_inf] at hm; unfold infMem infProbSh infSbSh Shield; fperm hm

private theorem inf_row_split {probPtr stPtr : BitVec 64} {p : Nat}
    {ps : BwenL0C1ProbStruct} {pb : L0C1ProbBufs}
    {st0 : BwenL0C1StateStruct} {sb0 : L0C1Bufs} {R : Mem 64 → Prop} {m : Mem 64}
    (hSaL : sb0.stackAssignBs.length = st0.maxDepth.toNat * bwenAlign8 p)
    (hspm1 : (st0.sp - 1#64).toNat = st0.sp.toNat - 1)
    (hspM1Lt : st0.sp.toNat - 1 < st0.maxDepth.toNat)
    (hStrEq : st0.stride.toNat = bwenAlign8 p)
    (hProdLt : st0.maxDepth.toNat * bwenAlign8 p < 2 ^ 40)
    (hmU : infMem probPtr stPtr st0.cert.err_code st0.sp ps pb st0 sb0
      sb0.stackAssignBs sb0.tileMpCntWs R m) :
    infRowMem probPtr stPtr st0.cert.err_code st0.sp p ps pb st0 sb0
      ((sb0.stackAssignBs.drop ((st0.sp.toNat - 1) * bwenAlign8 p)).take (bwenAlign8 p))
      sb0.tileMpCntWs R m := by
  have hRowSplit := array_i8_row_split (base := st0.pStackAssign) (rBV := st0.sp - 1#64)
    (sBV := st0.stride) hSaL (hspm1.symm ▸ hspM1Lt) hStrEq hProdLt
  unfold infMem at hmU; rw [hRowSplit, hspm1] at hmU
  unfold infRowMem infSaRest Shield; fperm hmU

private theorem inf_row_rejoin {probPtr stPtr errC sp' : BitVec 64} {p : Nat}
    {ps : BwenL0C1ProbStruct} {pb : L0C1ProbBufs}
    {st0 : BwenL0C1StateStruct} {sb0 : L0C1Bufs}
    {top' : List (BitVec 8)} {mc' : List (BitVec 64)} {R : Mem 64 → Prop} {m' : Mem 64}
    (hSaL : sb0.stackAssignBs.length = st0.maxDepth.toNat * bwenAlign8 p)
    (htopL : top'.length = bwenAlign8 p)
    (hspm1 : (st0.sp - 1#64).toNat = st0.sp.toNat - 1)
    (hspM1Lt : st0.sp.toNat - 1 < st0.maxDepth.toNat)
    (hStrEq : st0.stride.toNat = bwenAlign8 p)
    (hProdLt : st0.maxDepth.toNat * bwenAlign8 p < 2 ^ 40)
    (hm' : infRowMem probPtr stPtr errC sp' p ps pb st0 sb0 top' mc' R m') :
    infMem probPtr stPtr errC sp' ps pb st0 sb0
      (sb0.stackAssignBs.take ((st0.sp - 1#64).toNat * bwenAlign8 p) ++ top' ++
        sb0.stackAssignBs.drop ((st0.sp - 1#64).toNat * bwenAlign8 p + bwenAlign8 p))
      mc' R m' := by
  have hRej := array_i8_row_rejoin (base := st0.pStackAssign) (rBV := st0.sp - 1#64)
    (sBV := st0.stride) hSaL htopL (hspm1.symm ▸ hspM1Lt) hStrEq hProdLt
  unfold infRowMem infSaRest Shield at hm'; rw [← hspm1] at hm'
  unfold infMem; rw [← hRej.2.2]; fperm hm'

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
  have hp16k : P.p ≤ 16384 := by unfold l0c1MaxP at hpM; exact hpM
  have hPtSelf : L0C1PtEq st0 st0 := l0c1PtEq_refl st0
  have hStrGe : P.p ≤ bwenAlign8 P.p := n_align8_ge P.p
  have hProdLt : st0.maxDepth.toNat * bwenAlign8 P.p < 2 ^ 40 := inf_prod_lt hp16k hmdLe
  have hSaL : sb0.stackAssignBs.length = st0.maxDepth.toNat * bwenAlign8 P.p := hsbWf.2.2.2.2.2.1
  have hMmL : sb0.stackMmWs.length = st0.maxDepth.toNat := hsbWf.2.2.2.2.2.2.1
  have hMcL : sb0.tileMpCntWs.length = l0c1TileB * 64 := hsbWf.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hErrRet : ∀ (sa' : List (BitVec 8)) (mc' : List (BitVec 64)) (m' : Mem 64),
      sa'.length = st0.maxDepth.toNat * bwenAlign8 P.p → mc'.length = l0c1TileB * 64 →
      infMem probPtr stPtr 8#64 st0.sp ps pb st0 sb0 sa' mc' R m' → Q (false, ()) m' :=
    fun sa' mc' m' h1 h2 hm' => hQ false { st0 with cert := { st0.cert with err_code := 8#64 } }
      { sb0 with stackAssignBs := sa', tileMpCntWs := mc' } m'
      hPtSelf rfl rfl rfl rfl rfl hspLe rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (inf_mk_wf hsbWf h1 h2) (inf_pack hm') (fun h => nomatch h)
  have hmU := inf_unpack hm; clear hm; unfold infMem at hmU
  have h0BV : ((0 : BitVec 64)).toNat = 0 := rfl
  have h64BV : ((64 : BitVec 64)).toNat = 64 := rfl
  by_cases hsp0 : st0.sp = 0#64
  · sym => fsteps_nogrp; tactic =>
      exact hErrRet sb0.stackAssignBs sb0.tileMpCntWs _ hSaL hMcL (by unfold infMem; framecalc)
  have hspPos : 0 < st0.sp.toNat := bv_pos_of_ne0 hsp0
  have hspm1 : (st0.sp - 1#64).toNat = st0.sp.toNat - 1 := bv_sub1_toNat hspPos
  have hspM1Lt : st0.sp.toNat - 1 < st0.maxDepth.toNat :=
    Nat.lt_of_lt_of_le (n_sub1_lt hspPos) hspLe
  let topInit := (sb0.stackAssignBs.drop ((st0.sp.toNat - 1) *
    bwenAlign8 P.p)).take (bwenAlign8 P.p)
  have htopL : topInit.length = bwenAlign8 P.p := i8_row_take_len hSaL hspM1Lt
  have hmRow := inf_row_split hSaL hspm1 hspM1Lt hStrEq hProdLt hmU; clear hmU
  unfold infRowMem at hmRow
  have hErrRow : ∀ (top' : List (BitVec 8)) (mc' : List (BitVec 64)) (m' : Mem 64),
      top'.length = bwenAlign8 P.p → mc'.length = l0c1TileB * 64 →
      infRowMem probPtr stPtr 8#64 st0.sp P.p ps pb st0 sb0 top' mc' R m' → Q (false, ()) m' :=
    fun top' mc' m' h1 h2 hm' =>
      hErrRet _ mc' m' (array_i8_row_rejoin (base := st0.pStackAssign) (rBV := st0.sp - 1#64)
        (sBV := st0.stride) hSaL h1 (hspm1.symm ▸ hspM1Lt) hStrEq hProdLt).1 h2
        (inf_row_rejoin hSaL h1 hspm1 hspM1Lt hStrEq hProdLt hm')
  let ndTop : L0C1Node P.p := decodeL0C1Node P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs
    (st0.sp.toNat - 1)
  let restStack : List (L0C1Node P.p) := decodeL0C1Stack P.p (bwenAlign8 P.p) sb0.stackAssignBs
    sb0.stackMmWs (st0.sp.toNat - 1)
  have hStackDecomp : decodeL0C1Stack P.p st0.stride.toNat sb0.stackAssignBs sb0.stackMmWs
    st0.sp.toNat =
      ndTop :: restStack := by
    rw [hStrEq, n_sub1_add1 hspPos]; rfl
  rw [hStackDecomp] at hInv0
  have hTopEq : ∀ k : Fin P.p, topInit.getD k.val 0#8 = ndTop.raw k := fun k => by
    dsimp only [topInit]; exact i8_row_take_getD (Nat.lt_of_lt_of_le k.isLt hStrGe)
  sym =>
    fsteps
    ftactic =>
      -- Loop 1: zero `tile_mp_cnt[0..63]`
      refine wp_loop_inv (ts := [i64])
        (fun (gBV, ()) m1 =>
          ∃ mc1 : List (BitVec 64),
            infRowMem probPtr stPtr st0.cert.err_code st0.sp P.p ps pb st0 sb0 topInit mc1 R m1 ∧
            mc1.length = l0c1TileB * 64 ∧ gBV.toNat ≤ 64 ∧
            ∀ g : Fin 64, g.val < gBV.toNat → (mc1.getD g.val 0#64).toNat = 0)
        (fun (gBV, ()) _ => 64 - gBV.toNat)
        (fun J1 hJ1 => by
          sym => fsteps; tactic =>
            exact ⟨sb0.tileMpCntWs, hmRow, hMcL, Nat.zero_le _,
              fun _ h => absurd h (Nat.not_lt_zero _)⟩)
        (fun J1 (gBV, ()) m1 ⟨mc1, hm1, hmc1L, hgLe1, hzero1⟩ ih1 => ?_)
      unfold infRowMem at hm1
      have hmc1L' : mc1.length = 1024 := by rw [hmc1L]; rfl
      sym =>
        fsteps_nogrp
        · tactic =>
            have hgLt : gBV.toNat < 64 := by assumption
            have hg1 := bv64_add1_toNat gBV (Nat.lt_trans (Nat.add_lt_add_right hgLt 1) (by decide))
            rw [hg1]; exact n_sub_lt hgLt
        · tactic =>
            have hgLt : gBV.toNat < 64 := by assumption
            have hg1 := bv64_add1_toNat gBV (Nat.lt_trans (Nat.add_lt_add_right hgLt 1) (by decide))
            rename_i pk hpk _ hmPost
            refine ⟨pk, by unfold infRowMem; fperm hmPost, by rw [hpk, List.length_set, hmc1L],
              hg1 ▸ hgLt, fun g hg => ?_⟩
            rw [hg1] at hg
            rw [hpk, list_set_getD_eq _ _ _ _ _ (hmc1L' ▸ Nat.lt_trans hgLt (by decide))]
            by_cases hgg : g.val = gBV.toNat
            · simp [hgg]
            · simp [hgg]; exact hzero1 g (n_lt_ne hg hgg)
        · -- Exit zeroing loop → delegate Loop 2 + Loop 3 to `infeas_tag6_loop2_wp`!
          ftactic =>
            have hgDone : 64 ≤ gBV.toNat := Nat.le_of_not_lt (by assumption)
            have hzeroAll : ∀ g : Fin 64, (mc1.getD g.val 0#64).toNat = 0 := fun g =>
              hzero1 g (Nat.lt_of_lt_of_le g.isLt hgDone)
            have hspM1Mm : st0.sp.toNat - 1 < sb0.stackMmWs.length := hMmL ▸ hspM1Lt
            have hmmGet : sb0.stackMmWs[st0.sp.toNat - 1]'hspM1Mm =
                sb0.stackMmWs.getD (st0.sp.toNat - 1) 0#64 :=
              getElem_eq_getD sb0.stackMmWs 0#64 hspM1Mm rfl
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
              rfl htopL rfl hTopEq hmc1L hzeroAll hm1 rfl hInv0
              (fun _ _ _ _ _ hm' => inf_pack hm') (fun _ _ h1 h2 => inf_mk_wf hsbWf h1 h2)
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
  have hp16k : P.p ≤ 16384 := by unfold l0c1MaxP at hpM; exact hpM
  have hPtSelf : L0C1PtEq st0 st0 := l0c1PtEq_refl st0
  have hStrGe : P.p ≤ bwenAlign8 P.p := n_align8_ge P.p
  have hProdLt : st0.maxDepth.toNat * bwenAlign8 P.p < 2 ^ 40 := inf_prod_lt hp16k hmdLe
  have hSaL : sb0.stackAssignBs.length = st0.maxDepth.toNat * bwenAlign8 P.p := hsbWf.2.2.2.2.2.1
  have hMmL : sb0.stackMmWs.length = st0.maxDepth.toNat := hsbWf.2.2.2.2.2.2.1
  have hMcL : sb0.tileMpCntWs.length = l0c1TileB * 64 := hsbWf.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hErrRet : ∀ (sa' : List (BitVec 8)) (mc' : List (BitVec 64)) (m' : Mem 64),
      sa'.length = st0.maxDepth.toNat * bwenAlign8 P.p → mc'.length = l0c1TileB * 64 →
      infMem probPtr stPtr 8#64 st0.sp ps pb st0 sb0 sa' mc' R m' → Q (false, ()) m' :=
    fun sa' mc' m' h1 h2 hm' => hQ false { st0 with cert := { st0.cert with err_code := 8#64 } }
      { sb0 with stackAssignBs := sa', tileMpCntWs := mc' } m'
      hPtSelf rfl rfl rfl rfl rfl hspLe rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (inf_mk_wf hsbWf h1 h2) (inf_pack hm') (fun h => nomatch h)
  have hmU := inf_unpack hm; clear hm; unfold infMem at hmU
  have h0BV : ((0 : BitVec 64)).toNat = 0 := rfl
  by_cases hsp0 : st0.sp = 0#64
  · sym => fsteps_nogrp; tactic =>
      exact hErrRet sb0.stackAssignBs sb0.tileMpCntWs _ hSaL hMcL (by unfold infMem; framecalc)
  have hspPos : 0 < st0.sp.toNat := bv_pos_of_ne0 hsp0
  have hspm1 : (st0.sp - 1#64).toNat = st0.sp.toNat - 1 := bv_sub1_toNat hspPos
  have hspM1Lt : st0.sp.toNat - 1 < st0.maxDepth.toNat :=
    Nat.lt_of_lt_of_le (n_sub1_lt hspPos) hspLe
  let topInit := (sb0.stackAssignBs.drop ((st0.sp.toNat - 1) *
    bwenAlign8 P.p)).take (bwenAlign8 P.p)
  have htopL : topInit.length = bwenAlign8 P.p := i8_row_take_len hSaL hspM1Lt
  have hmRow := inf_row_split hSaL hspm1 hspM1Lt hStrEq hProdLt hmU; clear hmU
  unfold infRowMem at hmRow
  have hErrRow : ∀ (top' : List (BitVec 8)) (mc' : List (BitVec 64)) (m' : Mem 64),
      top'.length = bwenAlign8 P.p → mc'.length = l0c1TileB * 64 →
      infRowMem probPtr stPtr 8#64 st0.sp P.p ps pb st0 sb0 top' mc' R m' → Q (false, ()) m' :=
    fun top' mc' m' h1 h2 hm' =>
      hErrRet _ mc' m' (array_i8_row_rejoin (base := st0.pStackAssign) (rBV := st0.sp - 1#64)
        (sBV := st0.stride) hSaL h1 (hspm1.symm ▸ hspM1Lt) hStrEq hProdLt).1 h2
        (inf_row_rejoin hSaL h1 hspm1 hspM1Lt hStrEq hProdLt hm')
  let ndTop : L0C1Node P.p := decodeL0C1Node P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs
    (st0.sp.toNat - 1)
  let restStack : List (L0C1Node P.p) := decodeL0C1Stack P.p (bwenAlign8 P.p) sb0.stackAssignBs
    sb0.stackMmWs (st0.sp.toNat - 1)
  have hStackDecomp : decodeL0C1Stack P.p st0.stride.toNat sb0.stackAssignBs sb0.stackMmWs
    st0.sp.toNat =
      ndTop :: restStack := by
    rw [hStrEq, n_sub1_add1 hspPos]; rfl
  rw [hStackDecomp] at hInv0
  have hTopEq : ∀ k : Fin P.p, topInit.getD k.val 0#8 = ndTop.raw k := fun k => by
    dsimp only [topInit]; exact i8_row_take_getD (Nat.lt_of_lt_of_le k.isLt hStrGe)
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
      · have hgEq : gBV.toNat = 64 := Nat.le_antisymm hgLe hgDone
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
                exact ⟨Nat.zero_le _, by rw [h0BV, finCount_lt_zero']⟩)
              (fun J2 (k1, jBV, ()) ⟨hjLe, hk1Eq⟩ ih2 => ?_)
            by_cases hjDone : P.p ≤ jBV.toNat
            · have hjEq : jBV.toNat = P.p := Nat.le_antisymm hjLe hjDone
              rw [hjEq, finCount_lt_full] at hk1Eq
              have hk1B : k1.toNat ≤ P.p := by rw [hk1Eq]; exact finCount_le_card _
              have hmpB : mpAct.toNat ≤ 64 := by rw [hmpEq]; exact finCount_le_card _
              have hAdd : (k1 + mpAct).toNat = k1.toNat + mpAct.toNat := by
                rw [BitVec.toNat_add]
                exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt
                  (Nat.add_le_add (Nat.le_trans hk1B hp16k) hmpB) (by decide))
              sym =>
                fsteps_nogrp
                · tactic =>
                    exact hErrRow topInit sb0.tileMpCntWs _ htopL hMcL
                      (by unfold infRowMem; framecalc)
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
                          infRowMem probPtr stPtr st0.cert.err_code st0.sp P.p ps pb st0 sb0
                            top3 sb0.tileMpCntWs R m3 ∧
                          top3.length = bwenAlign8 P.p ∧ jBV.toNat ≤ P.p ∧
                          ∀ k : Fin P.p, top3.getD k.val 0#8 =
                            if k.val < jBV.toNat ∧ ndTop.raw k = 0#8 then 1#8 else ndTop.raw k)
                      (fun (jBV, ()) _ => P.p - jBV.toNat)
                      (fun J3 hJ3 => by
                        sym => fsteps; tactic =>
                          exact ⟨topInit, hmRow, htopL, Nat.zero_le _, fun k => by
                            simp only [h0BV, Nat.not_lt_zero, false_and, ↓reduceIte]
                            exact hTopEq k⟩)
                      (fun J3 (jBV, ()) m3 ⟨top3, hm3, htop3L, hjLe3, htop3Eq⟩ ih3 => ?_)
                    unfold infRowMem at hm3
                    by_cases hjDone3 : P.p ≤ jBV.toNat
                    · sym =>
                        fsteps_nogrp
                        tactic =>
                          have hRej := array_i8_row_rejoin (base := st0.pStackAssign) (rBV :=
                            st0.sp - 1#64) (sBV := st0.stride)
                            hSaL htop3L (hspm1.symm ▸ hspM1Lt) hStrEq hProdLt
                          let saFin := sb0.stackAssignBs.take ((st0.sp - 1#64).toNat *
                            bwenAlign8 P.p) ++
                            top3 ++ sb0.stackAssignBs.drop ((st0.sp - 1#64).toNat * bwenAlign8 P.p +
                              bwenAlign8 P.p)
                          refine hQ true st0 { sb0 with stackAssignBs := saFin } m3
                            hPtSelf rfl rfl rfl rfl rfl hspLe rfl rfl rfl rfl rfl rfl rfl rfl rfl
                            (inf_mk_wf hsbWf hRej.1 hMcL)
                            (inf_pack (inf_row_rejoin hSaL htop3L hspm1 hspM1Lt hStrEq hProdLt hm3))
                            fun _ => ?_
                          have hStFin : decodeL0C1Stack P.p st0.stride.toNat saFin sb0.stackMmWs
                            st0.sp.toNat =
                              decodeL0C1Node P.p (bwenAlign8 P.p) saFin sb0.stackMmWs
                                (st0.sp.toNat - 1) :: restStack := by
                            rw [hStrEq, n_sub1_add1 hspPos]
                            simp only [decodeL0C1Stack]; congr 1
                            refine decodeL0C1Stack_congr (st0.sp.toNat - 1) (fun r hr j =>
                              ?_) (fun _ _ => rfl)
                            rw [hRej.2.1 r (Nat.lt_trans hr hspM1Lt) j.val
                              (Nat.lt_of_lt_of_le j.isLt hStrGe), hspm1]
                            simp [Nat.ne_of_lt hr]
                          rw [hStFin]
                          refine l0c1_poolInv_collapse0 hInv0 hFull rfl fun k => ?_
                          dsimp only [decodeL0C1Node]
                          rw [hRej.2.1 (st0.sp.toNat - 1) hspM1Lt k.val
                            (Nat.lt_of_lt_of_le k.isLt hStrGe), hspm1]
                          simp only [↓reduceIte]; rw [htop3Eq k]
                          simp [Nat.lt_of_lt_of_le k.isLt hjDone3]
                    · have hjLt3 : jBV.toNat < P.p := Nat.lt_of_not_ge hjDone3
                      have hj1 := bv64_add1_toNat jBV
                        (Nat.lt_of_le_of_lt hjLt3 (Nat.lt_of_le_of_lt hp16k (by decide)))
                      let jF : Fin P.p := ⟨jBV.toNat, hjLt3⟩
                      have hjTop3 : jBV.toNat < top3.length :=
                        htop3L ▸ Nat.lt_of_lt_of_le hjLt3 hStrGe
                      have hcurJ : top3.getD jBV.toNat 0#8 = ndTop.raw jF := by
                        have h := htop3Eq jF; dsimp only [jF] at h; simp at h; exact h
                      sym =>
                        fsteps
                        all_goals tactic =>
                          first
                          | (rw [hj1]; exact n_sub_lt hjLt3)
                          | (have hs0 : ndTop.raw jF = 0#8 := by
                               rw [← hcurJ, ← getElem_eq_getD top3 0#8 hjTop3 rfl]
                               have h1 : BitVec.setWidth 32 (top3[jBV.toNat]'hjTop3) = 0 := by
                                 assumption
                               exact bv8_eq_of_setWidth32_eq (b := 0#8) h1
                             rename_i pk hpk _ hmPost
                             refine ⟨pk, by unfold infRowMem; fperm hmPost,
                               by rw [hpk, List.length_set, htop3L],
                               hj1 ▸ hjLt3, fun k => by
                               rw [hpk, hj1, list_set_getD_eq _ _ _ _ _ hjTop3]
                               by_cases hkj : k.val = jBV.toNat
                               · have hkf : k = jF := Fin.ext hkj; subst hkf; rw [hkj]; simp [hs0]
                               · simp only [hkj, ↓reduceIte, htop3Eq k, n_lt_succ_iff_ne hkj]⟩)
                          | (have hne0 : ndTop.raw jF ≠ 0#8 := by
                               rw [← hcurJ, ← getElem_eq_getD top3 0#8 hjTop3 rfl]
                               have h1 : BitVec.setWidth 32 (top3[jBV.toNat]'hjTop3) ≠ 0 := by
                                 assumption
                               exact bv8_ne_of_setWidth32_ne (b := 0#8) h1
                             refine ⟨top3, hm3, htop3L, hj1 ▸ hjLt3, fun k => by
                               rw [hj1, htop3Eq k]
                               by_cases hkj : k.val = jBV.toNat
                               · have hkf : k = jF := Fin.ext hkj; subst hkf; rw [hkj]; simp [hne0]
                               · simp [n_lt_succ_iff_ne hkj]⟩)
            · have hjLt : jBV.toNat < P.p := Nat.lt_of_not_ge hjDone
              have hj1 := bv64_add1_toNat jBV
                (Nat.lt_of_le_of_lt hjLt (Nat.lt_of_le_of_lt hp16k (by decide)))
              let jF : Fin P.p := ⟨jBV.toNat, hjLt⟩
              have hk1B : k1.toNat ≤ P.p := by rw [hk1Eq]; exact finCount_le_card _
              have hk1Inc : (k1 + 1).toNat = k1.toNat + 1 :=
                bv64_add1_toNat k1 (Nat.lt_of_le_of_lt
                  (Nat.add_le_add_right (Nat.le_trans hk1B hp16k) 1) (by decide))
              have hjTop : jBV.toNat < topInit.length := htopL ▸ Nat.lt_of_lt_of_le hjLt hStrGe
              sym =>
                fsteps
                all_goals tactic =>
                  first
                  | (rw [hj1]; exact n_sub_lt hjLt)
                  | (have hs2 : ndTop.raw jF = 2#8 := by
                       rw [← hTopEq jF, ← getElem_eq_getD topInit 0#8 hjTop rfl]
                       have h1 : BitVec.setWidth 32 (topInit[jBV.toNat]'hjTop) = 2 := by assumption
                       exact bv8_eq_of_setWidth32_eq (b := 2#8) h1
                     exact ⟨hj1 ▸ hjLt, (by
                       rw [hj1, hk1Inc, finCount_lt_step_eq hjLt, hk1Eq]; simp [jF, hs2])⟩)
                  | (have hne2 : ndTop.raw jF ≠ 2#8 := by
                       rw [← hTopEq jF, ← getElem_eq_getD topInit 0#8 hjTop rfl]
                       have h1 : BitVec.setWidth 32 (topInit[jBV.toNat]'hjTop) ≠ 2 := by assumption
                       exact bv8_ne_of_setWidth32_ne (b := 2#8) h1
                     exact ⟨hj1 ▸ hjLt, (by
                       rw [hj1, finCount_lt_step_eq hjLt, hk1Eq]; simp [jF, hne2])⟩)
      · have hgLt : gBV.toNat < 64 := Nat.lt_of_not_ge hgDone
        have hg1 := bv64_add1_toNat gBV (Nat.lt_trans (Nat.add_lt_add_right hgLt 1) (by decide))
        let gF : Fin 64 := ⟨gBV.toNat, hgLt⟩
        have hmpB : mpAct.toNat ≤ 64 := by rw [hmpEq]; exact finCount_le_card _
        have hmp1 : (mpAct + 1).toNat = mpAct.toNat + 1 :=
          bv64_add1_toNat mpAct (Nat.lt_of_le_of_lt (Nat.add_le_add_right hmpB 1) (by decide))
        have hspM1Mm : st0.sp.toNat - 1 < sb0.stackMmWs.length := hMmL ▸ hspM1Lt
        sym =>
          fsteps
          all_goals tactic =>
            first
            | (rw [hg1]; exact n_sub_lt hgLt)
            | (have hbt : bit64Test ndTop.mm gF.val = true := by
                 rw [bit64Test_eq_true, ← hMmTopEq,
                   ← getElem_eq_getD sb0.stackMmWs 0#64 hspM1Mm rfl]
                 exact bit_test_ne_zero_iff.mp (by assumption)
               exact ⟨hg1 ▸ hgLt, (by
                 rw [hg1, hmp1, finCount_fin64_step hgLt, hmpEq]; simp [gF, hbt])⟩)
            | (have hbtF : bit64Test ndTop.mm gF.val = false :=
                 Bool.eq_false_iff.mpr fun h => by
                   rw [bit64Test_eq_true, ← hMmTopEq,
                     ← getElem_eq_getD sb0.stackMmWs 0#64 hspM1Mm rfl] at h
                   have h0 : ((sb0.stackMmWs[st0.sp.toNat - 1]'hspM1Mm >>> gBV.toNat) &&& 1#64) =
                     0#64 := by assumption
                   rw [h0] at h; cases h
               exact ⟨hg1 ▸ hgLt, (by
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
  have hp16k : P.p ≤ 16384 := by unfold l0c1MaxP at hpM; exact hpM
  have hPtSelf : L0C1PtEq st0 st0 := l0c1PtEq_refl st0
  have hStrGe : P.p ≤ bwenAlign8 P.p := n_align8_ge P.p
  have hProdLt : st0.maxDepth.toNat * bwenAlign8 P.p < 2 ^ 40 := inf_prod_lt hp16k hmdLe
  have hSaL : sb0.stackAssignBs.length = st0.maxDepth.toNat * bwenAlign8 P.p := hsbWf.2.2.2.2.2.1
  have hMmL : sb0.stackMmWs.length = st0.maxDepth.toNat := hsbWf.2.2.2.2.2.2.1
  have hMcL : sb0.tileMpCntWs.length = l0c1TileB * 64 := hsbWf.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hErrRet : ∀ (sa' : List (BitVec 8)) (mc' : List (BitVec 64)) (m' : Mem 64),
      sa'.length = st0.maxDepth.toNat * bwenAlign8 P.p → mc'.length = l0c1TileB * 64 →
      infMem probPtr stPtr 8#64 st0.sp ps pb st0 sb0 sa' mc' R m' → Q (false, ()) m' :=
    fun sa' mc' m' h1 h2 hm' => hQ false { st0 with cert := { st0.cert with err_code := 8#64 } }
      { sb0 with stackAssignBs := sa', tileMpCntWs := mc' } m'
      hPtSelf rfl rfl rfl rfl rfl hspLe rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (inf_mk_wf hsbWf h1 h2) (inf_pack hm') (fun h => nomatch h)
  have hmU := inf_unpack hm; clear hm; unfold infMem at hmU
  have h0BV : ((0 : BitVec 64)).toNat = 0 := rfl
  by_cases hsp0 : st0.sp = 0#64
  · sym => fsteps_nogrp; tactic =>
      exact hErrRet sb0.stackAssignBs sb0.tileMpCntWs _ hSaL hMcL (by unfold infMem; framecalc)
  have hspPos : 0 < st0.sp.toNat := bv_pos_of_ne0 hsp0
  have hspm1 : (st0.sp - 1#64).toNat = st0.sp.toNat - 1 := bv_sub1_toNat hspPos
  have hspM1Lt : st0.sp.toNat - 1 < st0.maxDepth.toNat :=
    Nat.lt_of_lt_of_le (n_sub1_lt hspPos) hspLe
  let topInit := (sb0.stackAssignBs.drop ((st0.sp.toNat - 1) *
    bwenAlign8 P.p)).take (bwenAlign8 P.p)
  have htopL : topInit.length = bwenAlign8 P.p := i8_row_take_len hSaL hspM1Lt
  have hmRow := inf_row_split hSaL hspm1 hspM1Lt hStrEq hProdLt hmU; clear hmU
  unfold infRowMem at hmRow
  have hErrRow : ∀ (top' : List (BitVec 8)) (mc' : List (BitVec 64)) (m' : Mem 64),
      top'.length = bwenAlign8 P.p → mc'.length = l0c1TileB * 64 →
      infRowMem probPtr stPtr 8#64 st0.sp P.p ps pb st0 sb0 top' mc' R m' → Q (false, ()) m' :=
    fun top' mc' m' h1 h2 hm' =>
      hErrRet _ mc' m' (array_i8_row_rejoin (base := st0.pStackAssign) (rBV := st0.sp - 1#64)
        (sBV := st0.stride) hSaL h1 (hspm1.symm ▸ hspM1Lt) hStrEq hProdLt).1 h2
        (inf_row_rejoin hSaL h1 hspm1 hspM1Lt hStrEq hProdLt hm')
  let ndTop : L0C1Node P.p := decodeL0C1Node P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs
    (st0.sp.toNat - 1)
  let restStack : List (L0C1Node P.p) := decodeL0C1Stack P.p (bwenAlign8 P.p) sb0.stackAssignBs
    sb0.stackMmWs (st0.sp.toNat - 1)
  have hStackDecomp : decodeL0C1Stack P.p st0.stride.toNat sb0.stackAssignBs sb0.stackMmWs
    st0.sp.toNat =
      ndTop :: restStack := by
    rw [hStrEq, n_sub1_add1 hspPos]; rfl
  rw [hStackDecomp] at hInv0
  have hTopEq : ∀ k : Fin P.p, topInit.getD k.val 0#8 = ndTop.raw k := fun k => by
    dsimp only [topInit]; exact i8_row_take_getD (Nat.lt_of_lt_of_le k.isLt hStrGe)
  have hMmTopEq : sb0.stackMmWs.getD (st0.sp.toNat - 1) 0#64 = ndTop.mm := rfl
  sym => fsteps_nogrp; fstep; ftactic =>
    have hJe : J () mem := by
      apply hJ () mem; sym => fsteps_nogrp; tactic =>
        exact hErrRow topInit sb0.tileMpCntWs _ htopL hMcL (by unfold infRowMem; framecalc)
    clear hJ
    sym => fsteps_nogrp; ftactic =>
      have hexT : l0c1HasExactK st0.flags = true := by
        unfold l0c1HasExactK l0c1FlagExactK
        have hne : (st0.flags &&& 1#64) ≠ 0#64 := by assumption
        simp [hne]
      have hspM1Mm : st0.sp.toNat - 1 < sb0.stackMmWs.length := hMmL ▸ hspM1Lt
      have hmm0 : ndTop.mm = 0#64 := by
        rw [← hMmTopEq, ← getElem_eq_getD sb0.stackMmWs 0#64 hspM1Mm rfl]; assumption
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
            exact ⟨Nat.zero_le _, by rw [h0BV, finCount_lt_zero'], by rw [h0BV, finCount_lt_zero'],
              fun _ h => absurd h (Nat.not_lt_zero _)⟩)
        (fun J1 (k1, nUnd, jBV, ()) ⟨hjLe, hk1Eq, hnuEq, hnoMp⟩ ih1 => ?_)
      by_cases hjDone : P.p ≤ jBV.toNat
      · have hjEq : jBV.toNat = P.p := Nat.le_antisymm hjLe hjDone
        rw [hjEq, finCount_lt_full] at hk1Eq hnuEq
        have hk1B : k1.toNat ≤ P.p := by rw [hk1Eq]; exact finCount_le_card _
        have hnuB : nUnd.toNat ≤ P.p := by rw [hnuEq]; exact finCount_le_card _
        have hAdd : (k1 + nUnd).toNat = k1.toNat + nUnd.toNat := by
          rw [BitVec.toNat_add]
          exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt
            (Nat.add_le_add (Nat.le_trans hk1B hp16k) (Nat.le_trans hnuB hp16k)) (by decide))
        sym =>
          fsteps_nogrp
          · tactic =>
              exact hErrRow topInit sb0.tileMpCntWs _ htopL hMcL
                (by unfold infRowMem; framecalc)
          · ftactic =>
              have hFull : finCount (fun k : Fin P.p => ndTop.raw k == 2#8) +
                  finCount (fun k : Fin P.p => ndTop.raw k == 0#8) = st0.cardK.toNat := by
                have heq : k1 + nUnd = st0.cardK := by assumption
                have := congrArg BitVec.toNat heq; rw [hAdd, hk1Eq, hnuEq] at this; exact this
              refine wp_loop_inv (ts := [i64])
                (fun (jBV, ()) m2 =>
                  ∃ top2 : List (BitVec 8),
                    infRowMem probPtr stPtr st0.cert.err_code st0.sp P.p ps pb st0 sb0
                      top2 sb0.tileMpCntWs R m2 ∧
                    top2.length = bwenAlign8 P.p ∧ jBV.toNat ≤ P.p ∧
                    ∀ k : Fin P.p, top2.getD k.val 0#8 =
                      if k.val < jBV.toNat ∧ ndTop.raw k = 0#8 then 2#8 else ndTop.raw k)
                (fun (jBV, ()) _ => P.p - jBV.toNat)
                (fun J2 hJ2 => by sym => fsteps; tactic =>
                  exact ⟨topInit, hmRow, htopL, Nat.zero_le _, fun k => by rw [hTopEq k]; simp⟩)
                (fun J2 (jBV, ()) m2 ⟨top2, hm2, htop2L, hjLe2, htop2Eq⟩ ih2 => ?_)
              unfold infRowMem at hm2
              by_cases hjDone2 : P.p ≤ jBV.toNat
              · sym =>
                  fsteps_nogrp
                  tactic =>
                    have hRej := array_i8_row_rejoin (base := st0.pStackAssign) (rBV :=
                      st0.sp - 1#64) (sBV := st0.stride)
                      hSaL htop2L (hspm1.symm ▸ hspM1Lt) hStrEq hProdLt
                    let saFin := sb0.stackAssignBs.take ((st0.sp - 1#64).toNat * bwenAlign8 P.p) ++
                      top2 ++ sb0.stackAssignBs.drop ((st0.sp - 1#64).toNat * bwenAlign8 P.p +
                        bwenAlign8 P.p)
                    refine hQ true st0 { sb0 with stackAssignBs := saFin } m2
                      hPtSelf rfl rfl rfl rfl rfl hspLe rfl rfl rfl rfl rfl rfl rfl rfl rfl
                      (inf_mk_wf hsbWf hRej.1 hMcL)
                      (inf_pack (inf_row_rejoin hSaL htop2L hspm1 hspM1Lt hStrEq hProdLt hm2))
                      fun _ => ?_
                    have hStFin : decodeL0C1Stack P.p st0.stride.toNat saFin sb0.stackMmWs
                      st0.sp.toNat =
                        decodeL0C1Node P.p (bwenAlign8 P.p) saFin sb0.stackMmWs (st0.sp.toNat -
                          1) :: restStack := by
                      rw [hStrEq, n_sub1_add1 hspPos]
                      simp only [decodeL0C1Stack]; congr 1
                      refine decodeL0C1Stack_congr (st0.sp.toNat - 1) (fun r hr j => ?_) (fun _ _ =>
                        rfl)
                      rw [hRej.2.1 r (Nat.lt_trans hr hspM1Lt) j.val
                        (Nat.lt_of_lt_of_le j.isLt hStrGe), hspm1]
                      simp [Nat.ne_of_lt hr]
                    rw [hStFin]
                    refine l0c1_poolInv_collapse1 hInv0 hexT (fun k =>
                      hnoMp k (Nat.lt_of_lt_of_le k.isLt hjDone)) hFull hmm0 fun k => ?_
                    dsimp only [decodeL0C1Node]
                    rw [hRej.2.1 (st0.sp.toNat - 1) hspM1Lt k.val
                      (Nat.lt_of_lt_of_le k.isLt hStrGe), hspm1]
                    simp only [↓reduceIte]; rw [htop2Eq k]
                    simp [Nat.lt_of_lt_of_le k.isLt hjDone2]
              · have hjLt2 : jBV.toNat < P.p := Nat.lt_of_not_ge hjDone2
                have hj1 := bv64_add1_toNat jBV
                  (Nat.lt_of_le_of_lt hjLt2 (Nat.lt_of_le_of_lt hp16k (by decide)))
                let jF : Fin P.p := ⟨jBV.toNat, hjLt2⟩
                have hjTop2 : jBV.toNat < top2.length :=
                  htop2L ▸ Nat.lt_of_lt_of_le hjLt2 hStrGe
                have hcurJ : top2.getD jBV.toNat 0#8 = ndTop.raw jF := by
                  have h := htop2Eq jF; dsimp only [jF] at h;
                  simp only [Nat.lt_irrefl, false_and, ↓reduceIte] at h; exact h
                sym =>
                  fsteps
                  all_goals tactic =>
                    first
                    | (rw [hj1]; exact n_sub_lt hjLt2)
                    | (have hs0 : ndTop.raw jF = 0#8 := by
                         rw [← hcurJ, ← getElem_eq_getD top2 0#8 hjTop2 rfl]
                         have h1 : BitVec.setWidth 32 (top2[jBV.toNat]'hjTop2) = 0 := by assumption
                         exact bv8_eq_of_setWidth32_eq (b := 0#8) h1
                       rename_i pk hpk _ hmPost
                       refine ⟨pk, by unfold infRowMem; fperm hmPost,
                         by rw [hpk, List.length_set, htop2L],
                         hj1 ▸ hjLt2, fun k => by
                         rw [hpk, hj1, list_set_getD_eq _ _ _ _ _ hjTop2]
                         by_cases hkj : k.val = jBV.toNat
                         · have hkf : k = jF := Fin.ext hkj; subst hkf; rw [hkj]; simp [hs0]
                         · simp only [hkj, ↓reduceIte, htop2Eq k, n_lt_succ_iff_ne hkj]⟩)
                    | (have hne0 : ndTop.raw jF ≠ 0#8 := by
                         rw [← hcurJ, ← getElem_eq_getD top2 0#8 hjTop2 rfl]
                         have h1 : BitVec.setWidth 32 (top2[jBV.toNat]'hjTop2) ≠ 0 := by assumption
                         exact bv8_ne_of_setWidth32_ne (b := 0#8) h1
                       refine ⟨top2, hm2, htop2L, hj1 ▸ hjLt2, fun k => by
                         rw [hj1, htop2Eq k]
                         by_cases hkj : k.val = jBV.toNat
                         · have hkf : k = jF := Fin.ext hkj; subst hkf; rw [hkj]; simp [hne0]
                         · simp [n_lt_succ_iff_ne hkj]⟩)
      · have hjLt : jBV.toNat < P.p := Nat.lt_of_not_ge hjDone
        have hj1 := bv64_add1_toNat jBV
          (Nat.lt_of_le_of_lt hjLt (Nat.lt_of_le_of_lt hp16k (by decide)))
        let jF : Fin P.p := ⟨jBV.toNat, hjLt⟩
        have hk1B : k1.toNat ≤ P.p := by rw [hk1Eq]; exact finCount_le_card _
        have hnuB : nUnd.toNat ≤ P.p := by rw [hnuEq]; exact finCount_le_card _
        have hk1Inc : (k1 + 1).toNat = k1.toNat + 1 :=
          bv64_add1_toNat k1 (Nat.lt_of_le_of_lt
            (Nat.add_le_add_right (Nat.le_trans hk1B hp16k) 1) (by decide))
        have hnuInc : (nUnd + 1).toNat = nUnd.toNat + 1 :=
          bv64_add1_toNat nUnd (Nat.lt_of_le_of_lt
            (Nat.add_le_add_right (Nat.le_trans hnuB hp16k) 1) (by decide))
        have hjTop : jBV.toNat < topInit.length := htopL ▸ Nat.lt_of_lt_of_le hjLt hStrGe
        sym =>
          fsteps
          all_goals tactic =>
            first
            | exact hErrRow topInit sb0.tileMpCntWs _ htopL hMcL (by unfold infRowMem; framecalc)
            | (rw [hj1]; exact n_sub_lt hjLt)
            | (have hs2 : ndTop.raw jF = 2#8 := by
                 rw [← hTopEq jF, ← getElem_eq_getD topInit 0#8 hjTop rfl]
                 have h1 : BitVec.setWidth 32 (topInit[jBV.toNat]'hjTop) = 2 := by assumption
                 exact bv8_eq_of_setWidth32_eq (b := 2#8) h1
               exact ⟨hj1 ▸ hjLt, (by
                 rw [hj1, hk1Inc, finCount_lt_step_eq hjLt, hk1Eq]; simp [jF, hs2]),
                 by rw [hj1, finCount_lt_step_eq hjLt, hnuEq]; simp [jF, hs2],
                 fun k hk => by
                   rw [hj1] at hk; by_cases hkj : k.val = jBV.toNat
                   · exact Or.inr (Or.inr (by have : k = jF := Fin.ext hkj; subst this; exact hs2))
                   · exact hnoMp k (n_lt_ne hk hkj)⟩)
            | (have hs0 : ndTop.raw jF = 0#8 := by
                 rw [← hTopEq jF, ← getElem_eq_getD topInit 0#8 hjTop rfl]
                 have h1 : BitVec.setWidth 32 (topInit[jBV.toNat]'hjTop) = 0 := by assumption
                 exact bv8_eq_of_setWidth32_eq (b := 0#8) h1
               exact ⟨hj1 ▸ hjLt, by rw [hj1, finCount_lt_step_eq hjLt, hk1Eq]; simp [jF, hs0],
                 by rw [hj1, hnuInc, finCount_lt_step_eq hjLt, hnuEq]; simp [jF, hs0],
                 fun k hk => by
                   rw [hj1] at hk; by_cases hkj : k.val = jBV.toNat
                   · exact Or.inl (by have : k = jF := Fin.ext hkj; subst this; exact hs0)
                   · exact hnoMp k (n_lt_ne hk hkj)⟩)
            | (have hs1 : ndTop.raw jF = 1#8 := by
                 have hne0 : ndTop.raw jF ≠ 0#8 := by
                   rw [← hTopEq jF, ← getElem_eq_getD topInit 0#8 hjTop rfl]
                   have h1 : BitVec.setWidth 32 (topInit[jBV.toNat]'hjTop) ≠ 0 := by assumption
                   exact bv8_ne_of_setWidth32_ne (b := 0#8) h1
                 have hne2 : ndTop.raw jF ≠ 2#8 := by
                   rw [← hTopEq jF, ← getElem_eq_getD topInit 0#8 hjTop rfl]
                   have h1 : BitVec.setWidth 32 (topInit[jBV.toNat]'hjTop) ≠ 2 := by assumption
                   exact bv8_ne_of_setWidth32_ne (b := 2#8) h1
                 have hlt3 : (ndTop.raw jF).toNat < 3 := by
                   rw [← hTopEq jF, ← getElem_eq_getD topInit 0#8 hjTop rfl]; assumption
                 exact bv8_eq1_of_lt3 hlt3 hne0 hne2
               exact ⟨hj1 ▸ hjLt, by rw [hj1, finCount_lt_step_eq hjLt, hk1Eq]; simp [jF, hs1],
                 by rw [hj1, finCount_lt_step_eq hjLt, hnuEq]; simp [jF, hs1],
                 fun k hk => by
                   rw [hj1] at hk; by_cases hkj : k.val = jBV.toNat
                   · exact Or.inr (Or.inl (by have : k = jF := Fin.ext hkj; subst this; exact hs1))
                   · exact hnoMp k (n_lt_ne hk hkj)⟩)


public section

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
