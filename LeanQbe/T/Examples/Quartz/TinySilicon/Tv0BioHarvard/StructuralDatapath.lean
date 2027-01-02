/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.StructuralDatapathCore
meta import LeanQbe.T.Native.Std3Guard

/-!
# Structural Datapath Equivalence Proofs (Part 2: `CLZ`, `CPOP`, Pass-5, Wave-4)

Re-exports `StructuralDatapathCore` and completes `qClz32Fast_eq_spec`, `qCpop32Wallace_eq_spec`,
Pass-5 (`qHcAdder32`, `qReadRegBioOneHot`, `qMux8Bit`), and Wave-4 parallel-prefix proofs.
-/

set_option autoImplicit false
set_option backward.match.sparseCases false
set_option compiler.extract_closed false

namespace LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.StructuralDatapath

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.Core
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioV3.SpecV3
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.SpecHarvard

@[expose] public section

/-! ### 5.3 Proof of `qClz32Fast_eq_spec` -/

private def clzBits (x : BitVec 32) (hi : Nat) : Nat → Nat
  | 0 => 0
  | w + 1 => if x.getLsbD (hi - 1) then 0 else 1 + clzBits x (hi - 1) w

private theorem clzBits_eq_go (x : BitVec 32) :
    ∀ k ≤ 32, clz32Nat.go x k = (32 - k) + clzBits x k k
  | 0, _ => by simp [clz32Nat.go, clzBits]
  | k + 1, hk => by
    unfold clz32Nat.go clzBits
    simp only [Nat.add_sub_cancel]
    cases x.getLsbD k
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [clzBits_eq_go x k (by omega)]
      omega
    · simp

private theorem clzBits_le (x : BitVec 32) : ∀ hi w, clzBits x hi w ≤ w
  | _, 0 => by simp [clzBits]
  | hi, w + 1 => by
    unfold clzBits
    cases x.getLsbD (hi - 1)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have := clzBits_le x (hi - 1) w; omega
    · simp

private theorem clzBits_split (x : BitVec 32) (lo w : Nat) :
    clzBits x (lo + 2 * w) (2 * w) =
      if clzBits x (lo + 2 * w) w = w then w + clzBits x (lo + w) w
      else clzBits x (lo + 2 * w) w := by
  suffices h : ∀ m hi, m ≤ w →
      clzBits x hi (m + w) =
        if clzBits x hi m = m then m + clzBits x (hi - m) w else clzBits x hi m by
    have h2w : clzBits x (lo + 2 * w) (2 * w) = clzBits x (lo + 2 * w) (w + w) := by
      congr 1; omega
    have h1 := h w (lo + 2 * w) (Nat.le_refl w)
    have h2 : lo + 2 * w - w = lo + w := by omega
    rw [h2w, h1, h2]
  intro m
  induction m with
  | zero => intro hi _; simp [clzBits]
  | succ m ih =>
    intro hi hm
    have hrew : m + 1 + w = (m + w) + 1 := by omega
    rw [hrew, clzBits, clzBits]
    cases x.getLsbD (hi - 1)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [ih (hi - 1) (by omega)]
      have hsub : hi - 1 - m = hi - (m + 1) := by omega
      rw [hsub]
      by_cases hfull : clzBits x (hi - 1) m = m
      · have hm1 : 1 + m = m + 1 := by omega
        simp only [hfull, hm1, ↓reduceIte]; omega
      · have hfull' : ¬(1 + clzBits x (hi - 1) m = m + 1) := by omega
        simp [hfull, hfull']
    · simp

private theorem clzNibble_spec (b3 b2 b1 b0 : Bool) :
    let z  := (!(b3 || b2)) && (!(b1 || b0))
    let c1 := !(b3 || b2)
    let c0 := !(b3 || ((!b2) && b1))
    let ref := if b3 then 0 else if b2 then 1 else if b1 then 2 else if b0 then 3 else 4
    z = decide (ref = 4) ∧
    (z = false → (if c1 then 2 else 0) + (if c0 then 1 else 0) = ref) := by
  cases b3 <;> cases b2 <;> cases b1 <;> cases b0 <;> decide

private theorem clzByte_spec (x : BitVec 32) (lo : Nat)
    (zH zL : BitVec 1) (cH cL : BitVec 2)
    (hZH : zH = BitVec.ofBool (decide (clzBits x (lo + 8) 4 = 4)))
    (hZL : zL = BitVec.ofBool (decide (clzBits x (lo + 4) 4 = 4)))
    (hCH : clzBits x (lo + 8) 4 ≠ 4 → cH.toNat = clzBits x (lo + 8) 4)
    (hCL : clzBits x (lo + 4) 4 ≠ 4 → cL.toNat = clzBits x (lo + 4) 4) :
    let pz : BitVec 1 := zH &&& zL
    let pc : BitVec 3 := zH ++ (if (zH != 0#1) = true then cL else cH)
    pz = BitVec.ofBool (decide (clzBits x (lo + 8) 8 = 8)) ∧
    (clzBits x (lo + 8) 8 ≠ 8 → pc.toNat = clzBits x (lo + 8) 8) := by
  have hsp : clzBits x (lo + 8) 8 =
      if clzBits x (lo + 8) 4 = 4 then 4 + clzBits x (lo + 4) 4 else clzBits x (lo + 8) 4 :=
    clzBits_split x lo 4
  have hbH := clzBits_le x (lo + 8) 4
  have hbL := clzBits_le x (lo + 4) 4
  subst hZH; subst hZL
  by_cases hH : clzBits x (lo + 8) 4 = 4
  · by_cases hL : clzBits x (lo + 4) 4 = 4
    · have hall : clzBits x (lo + 8) 8 = 8 := by rw [hsp, ite_eq_left hH, hL]
      simp [hH, hL, hall]
    · have hall : clzBits x (lo + 8) 8 = 4 + clzBits x (lo + 4) 4 := by rw [hsp, ite_eq_left hH]
      have hne : clzBits x (lo + 8) 8 ≠ 8 := by omega
      constructor
      · simp [hH, hL, hne]
      · intro _
        simp only [hH, decide_true, BitVec.ofBool_true]
        change (1#1 ++ cL : BitVec 3).toNat = clzBits x (lo + 8) 8
        rw [BitVec.toNat_append, hCL hL, hall]
        have : clzBits x (lo + 4) 4 = 0 ∨ clzBits x (lo + 4) 4 = 1 ∨
               clzBits x (lo + 4) 4 = 2 ∨ clzBits x (lo + 4) 4 = 3 := by omega
        rcases this with h | h | h | h <;> simp [h]
  · have hall : clzBits x (lo + 8) 8 = clzBits x (lo + 8) 4 := by rw [hsp, ite_eq_right hH]
    have hne : clzBits x (lo + 8) 8 ≠ 8 := by omega
    constructor
    · simp only [hH, hne, decide_false, BitVec.ofBool_false]
      cases decide (clzBits x (lo + 4) 4 = 4) <;> rfl
    · intro _
      simp only [hH, decide_false, BitVec.ofBool_false]
      change (0#1 ++ cH : BitVec 3).toNat = clzBits x (lo + 8) 8
      rw [BitVec.toNat_append, show (0#1 : BitVec 1).toNat = 0 from rfl,
        Nat.zero_shiftLeft, Nat.zero_or, hCH hH, hall]

private theorem clzHalf_spec (x : BitVec 32) (lo : Nat)
    (zH zL : BitVec 1) (cH cL : BitVec 3)
    (hZH : zH = BitVec.ofBool (decide (clzBits x (lo + 16) 8 = 8)))
    (hZL : zL = BitVec.ofBool (decide (clzBits x (lo + 8) 8 = 8)))
    (hCH : clzBits x (lo + 16) 8 ≠ 8 → cH.toNat = clzBits x (lo + 16) 8)
    (hCL : clzBits x (lo + 8) 8 ≠ 8 → cL.toNat = clzBits x (lo + 8) 8) :
    let hz : BitVec 1 := zH &&& zL
    let hc : BitVec 4 := zH ++ (if (zH != 0#1) = true then cL else cH)
    hz = BitVec.ofBool (decide (clzBits x (lo + 16) 16 = 16)) ∧
    (clzBits x (lo + 16) 16 ≠ 16 → hc.toNat = clzBits x (lo + 16) 16) := by
  have hsp : clzBits x (lo + 16) 16 =
      if clzBits x (lo + 16) 8 = 8 then 8 + clzBits x (lo + 8) 8 else clzBits x (lo + 16) 8 :=
    clzBits_split x lo 8
  have hbH := clzBits_le x (lo + 16) 8
  have hbL := clzBits_le x (lo + 8) 8
  subst hZH; subst hZL
  by_cases hH : clzBits x (lo + 16) 8 = 8
  · by_cases hL : clzBits x (lo + 8) 8 = 8
    · have hall : clzBits x (lo + 16) 16 = 16 := by rw [hsp, ite_eq_left hH, hL]
      simp [hH, hL, hall]
    · have hall : clzBits x (lo + 16) 16 = 8 + clzBits x (lo + 8) 8 := by rw [hsp, ite_eq_left hH]
      have hne : clzBits x (lo + 16) 16 ≠ 16 := by omega
      constructor
      · simp [hH, hL, hne]
      · intro _
        simp only [hH, decide_true, BitVec.ofBool_true]
        change (1#1 ++ cL : BitVec 4).toNat = clzBits x (lo + 16) 16
        rw [BitVec.toNat_append, hCL hL, hall]
        have : clzBits x (lo + 8) 8 = 0 ∨ clzBits x (lo + 8) 8 = 1 ∨
               clzBits x (lo + 8) 8 = 2 ∨ clzBits x (lo + 8) 8 = 3 ∨
               clzBits x (lo + 8) 8 = 4 ∨ clzBits x (lo + 8) 8 = 5 ∨
               clzBits x (lo + 8) 8 = 6 ∨ clzBits x (lo + 8) 8 = 7 := by omega
        rcases this with h | h | h | h | h | h | h | h <;> simp [h]
  · have hall : clzBits x (lo + 16) 16 = clzBits x (lo + 16) 8 := by rw [hsp, ite_eq_right hH]
    have hne : clzBits x (lo + 16) 16 ≠ 16 := by omega
    constructor
    · simp only [hH, hne, decide_false, BitVec.ofBool_false]
      cases decide (clzBits x (lo + 8) 8 = 8) <;> rfl
    · intro _
      simp only [hH, decide_false, BitVec.ofBool_false]
      change (0#1 ++ cH : BitVec 4).toNat = clzBits x (lo + 16) 16
      rw [BitVec.toNat_append, show (0#1 : BitVec 1).toNat = 0 from rfl,
        Nat.zero_shiftLeft, Nat.zero_or, hCH hH, hall]

private theorem nat_16_or_lt16 (v : Nat) (hv : v < 16) : 16 ||| v = 16 + v := by
  have : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 ∨ v = 7 ∨
         v = 8 ∨ v = 9 ∨ v = 10 ∨ v = 11 ∨ v = 12 ∨ v = 13 ∨ v = 14 ∨ v = 15 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                   rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem clzWord_spec (x : BitVec 32)
    (zH zL : BitVec 1) (cH cL : BitVec 4)
    (hZH : zH = BitVec.ofBool (decide (clzBits x 32 16 = 16)))
    (hZL : zL = BitVec.ofBool (decide (clzBits x 16 16 = 16)))
    (hCH : clzBits x 32 16 ≠ 16 → cH.toNat = clzBits x 32 16)
    (hCL : clzBits x 16 16 ≠ 16 → cL.toNat = clzBits x 16 16) :
    let allz : BitVec 1 := zH &&& zL
    let r4   : BitVec 1 := zH &&& BitVec.ofBool (zL == 0#1)
    let r30  : BitVec 4 := if (zH != 0#1) = true then cL else cH
    let cnt4 : BitVec 4 := if (allz != 0#1) = true then 0#4 else r30
    (0#26 ++ (allz ++ (r4 ++ cnt4)) : BitVec 32) = clz32 x := by
  have hsp : clzBits x 32 32 =
      if clzBits x 32 16 = 16 then 16 + clzBits x 16 16 else clzBits x 32 16 := by
    simpa only [Nat.zero_add] using clzBits_split x 0 16
  have hclz : clz32 x = BitVec.ofNat 32 (clzBits x 32 32) := by
    unfold clz32 clz32Nat
    rw [clzBits_eq_go x 32 (Nat.le_refl 32)]
    simp
  rw [hclz]
  have hbH := clzBits_le x 32 16
  have hbL := clzBits_le x 16 16
  subst hZH; subst hZL
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat]
  by_cases hH : clzBits x 32 16 = 16
  · by_cases hL : clzBits x 16 16 = 16
    · have hall : clzBits x 32 32 = 32 := by rw [hsp, ite_eq_left hH, hL]
      simp [hH, hL, hall]
    · have hall : clzBits x 32 32 = 16 + clzBits x 16 16 := by rw [hsp, ite_eq_left hH]
      have hlt : clzBits x 16 16 < 16 := by omega
      simp only [hH, hL, decide_true, decide_false, BitVec.ofBool_true, BitVec.ofBool_false]
      change (0#26 ++ (0#1 ++ (1#1 ++ cL)) : BitVec 32).toNat = clzBits x 32 32 % 2 ^ 32
      rw [BitVec.toNat_append, BitVec.toNat_append, BitVec.toNat_append,
        show (0#26 : BitVec 26).toNat = 0 from rfl, show (0#1 : BitVec 1).toNat = 0 from rfl,
        show (1#1 : BitVec 1).toNat = 1 from rfl, Nat.zero_shiftLeft, Nat.zero_or,
        Nat.zero_shiftLeft, Nat.zero_or, hCL hL, hall, Nat.mod_eq_of_lt (by omega),
        show 1 <<< 4 = 16 from rfl]
      exact nat_16_or_lt16 _ hlt
  · have hall : clzBits x 32 32 = clzBits x 32 16 := by rw [hsp, ite_eq_right hH]
    simp only [hH, decide_false]
    cases decide (clzBits x 16 16 = 16)
    all_goals
      change (0#26 ++ (0#1 ++ (0#1 ++ cH)) : BitVec 32).toNat = clzBits x 32 32 % 2 ^ 32
      rw [BitVec.toNat_append, BitVec.toNat_append, BitVec.toNat_append,
        show (0#26 : BitVec 26).toNat = 0 from rfl, show (0#1 : BitVec 1).toNat = 0 from rfl,
        Nat.zero_shiftLeft, Nat.zero_or, Nat.zero_shiftLeft, Nat.zero_or,
        Nat.zero_shiftLeft, Nat.zero_or, hCH hH, hall, Nat.mod_eq_of_lt (by omega)]

private theorem bv8_gather_bit (x : BitVec 32) (off k : Nat) (hk : k < 8) :
    ((((x.extractLsb' (28 + off) 1 ++ x.extractLsb' (24 + off) 1) ++
       (x.extractLsb' (20 + off) 1 ++ x.extractLsb' (16 + off) 1)) ++
      ((x.extractLsb' (12 + off) 1 ++ x.extractLsb' (8 + off) 1) ++
       (x.extractLsb' (4 + off) 1 ++ x.extractLsb' off 1)) : BitVec 8)).getLsbD k =
      x.getLsbD (4 * k + off) := by
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => simp
  | _ + 8, hk => omega

private theorem clzNibble_extract_spec (x : BitVec 32) (k : Nat) (hk : k < 8)
    (b0 b1 b2 b3 : BitVec 8)
    (hb0 : b0.getLsbD k = x.getLsbD (4 * k))
    (hb1 : b1.getLsbD k = x.getLsbD (4 * k + 1))
    (hb2 : b2.getLsbD k = x.getLsbD (4 * k + 2))
    (hb3 : b3.getLsbD k = x.getLsbD (4 * k + 3)) :
    let nc1 := ~~~(b3 ||| b2)
    let loZ := ~~~(b1 ||| b0)
    let nz  := nc1 &&& loZ
    let nc0 := ~~~(b3 ||| ((~~~b2) &&& b1))
    nz.extractLsb' k 1 = BitVec.ofBool (decide (clzBits x (4 * k + 4) 4 = 4)) ∧
    (clzBits x (4 * k + 4) 4 ≠ 4 →
      (nc1.extractLsb' k 1 ++ nc0.extractLsb' k 1 : BitVec 2).toNat = clzBits x (4 * k + 4) 4) := by
  have href : clzBits x (4 * k + 4) 4 =
      if x.getLsbD (4 * k + 3) then 0
      else if x.getLsbD (4 * k + 2) then 1
      else if x.getLsbD (4 * k + 1) then 2
      else if x.getLsbD (4 * k) then 3
      else 4 := by
    unfold clzBits; simp only [show 4 * k + 4 - 1 = 4 * k + 3 by omega]
    cases x.getLsbD (4 * k + 3)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      unfold clzBits; simp only [show 4 * k + 3 - 1 = 4 * k + 2 by omega]
      cases x.getLsbD (4 * k + 2)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        unfold clzBits; simp only [show 4 * k + 2 - 1 = 4 * k + 1 by omega]
        cases x.getLsbD (4 * k + 1)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          unfold clzBits; simp only [show 4 * k + 1 - 1 = 4 * k by omega]
          cases x.getLsbD (4 * k) <;> simp [clzBits]
        · simp
      · simp
    · simp
  have hns := clzNibble_spec (x.getLsbD (4 * k + 3)) (x.getLsbD (4 * k + 2))
    (x.getLsbD (4 * k + 1)) (x.getLsbD (4 * k))
  dsimp only at hns ⊢
  rw [href]
  have hnzBit : ((~~~(b3 ||| b2)) &&& (~~~(b1 ||| b0))).getLsbD k =
      ((!(x.getLsbD (4 * k + 3) || x.getLsbD (4 * k + 2))) &&
       (!(x.getLsbD (4 * k + 1) || x.getLsbD (4 * k)))) := by
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_or, hk,
      decide_true, Bool.true_and, hb0, hb1, hb2, hb3]
  have hnc1Bit : (~~~(b3 ||| b2)).getLsbD k =
      (!(x.getLsbD (4 * k + 3) || x.getLsbD (4 * k + 2))) := by
    simp only [BitVec.getLsbD_not, BitVec.getLsbD_or, hk, decide_true, Bool.true_and, hb2, hb3]
  have hnc0Bit : (~~~(b3 ||| ((~~~b2) &&& b1))).getLsbD k =
      (!(x.getLsbD (4 * k + 3) || ((!x.getLsbD (4 * k + 2)) && x.getLsbD (4 * k + 1)))) := by
    simp only [BitVec.getLsbD_not, BitVec.getLsbD_or, BitVec.getLsbD_and, hk,
      decide_true, Bool.true_and, hb1, hb2, hb3]
  have hext1 : ∀ (v : BitVec 8), v.extractLsb' k 1 = BitVec.ofBool (v.getLsbD k) := by
    intro v; apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hi0 : i = 0 := by omega
    subst hi0; simp
  rw [hext1, hext1, hext1, hnzBit, hnc1Bit, hnc0Bit]
  refine ⟨by rw [hns.1], fun hne => ?_⟩
  have hzf : ((!(x.getLsbD (4 * k + 3) || x.getLsbD (4 * k + 2))) &&
      (!(x.getLsbD (4 * k + 1) || x.getLsbD (4 * k)))) = false := by
    rw [hns.1]; exact decide_eq_false hne
  have h2 := hns.2 hzf
  rw [← h2]
  cases !(x.getLsbD (4 * k + 3) || x.getLsbD (4 * k + 2)) <;>
    cases !(x.getLsbD (4 * k + 3) || ((!x.getLsbD (4 * k + 2)) && x.getLsbD (4 * k + 1))) <;>
    decide

/-- Exact bit-for-bit denotational equivalence of the balanced prefix `qClz32Fast` against
`SpecV3.clz32` (`<= std3`). -/
theorem qClz32Fast_eq_spec (ex : QExpr QType.interp QType.interpFn (.bits 32)) :
    (qClz32Fast ex).interp = clz32 ex.interp := by
  dsimp only [qClz32Fast, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp]
  simp only [bv_cast_eq]
  generalize ex.interp = x
  let b0 : BitVec 8 :=
    ((x.extractLsb' 28 1 ++ x.extractLsb' 24 1) ++ (x.extractLsb' 20 1 ++ x.extractLsb' 16 1)) ++
    ((x.extractLsb' 12 1 ++ x.extractLsb' 8 1) ++ (x.extractLsb' 4 1 ++ x.extractLsb' 0 1))
  let b1 : BitVec 8 :=
    ((x.extractLsb' 29 1 ++ x.extractLsb' 25 1) ++ (x.extractLsb' 21 1 ++ x.extractLsb' 17 1)) ++
    ((x.extractLsb' 13 1 ++ x.extractLsb' 9 1) ++ (x.extractLsb' 5 1 ++ x.extractLsb' 1 1))
  let b2 : BitVec 8 :=
    ((x.extractLsb' 30 1 ++ x.extractLsb' 26 1) ++ (x.extractLsb' 22 1 ++ x.extractLsb' 18 1)) ++
    ((x.extractLsb' 14 1 ++ x.extractLsb' 10 1) ++ (x.extractLsb' 6 1 ++ x.extractLsb' 2 1))
  let b3 : BitVec 8 :=
    ((x.extractLsb' 31 1 ++ x.extractLsb' 27 1) ++ (x.extractLsb' 23 1 ++ x.extractLsb' 19 1)) ++
    ((x.extractLsb' 15 1 ++ x.extractLsb' 11 1) ++ (x.extractLsb' 7 1 ++ x.extractLsb' 3 1))
  have hn : ∀ k < 8,
      let nc1 := ~~~(b3 ||| b2)
      let loZ := ~~~(b1 ||| b0)
      let nz  := nc1 &&& loZ
      let nc0 := ~~~(b3 ||| ((~~~b2) &&& b1))
      nz.extractLsb' k 1 = BitVec.ofBool (decide (clzBits x (4 * k + 4) 4 = 4)) ∧
      (clzBits x (4 * k + 4) 4 ≠ 4 →
        (nc1.extractLsb' k 1 ++ nc0.extractLsb' k 1 : BitVec 2).toNat = clzBits x (4 * k + 4) 4) :=
    fun k hk => clzNibble_extract_spec x k hk b0 b1 b2 b3
      (bv8_gather_bit x 0 k hk) (bv8_gather_bit x 1 k hk)
      (bv8_gather_bit x 2 k hk) (bv8_gather_bit x 3 k hk)
  obtain ⟨hz0, hc0⟩ := hn 0 (by decide)
  obtain ⟨hz1, hc1⟩ := hn 1 (by decide)
  obtain ⟨hz2, hc2⟩ := hn 2 (by decide)
  obtain ⟨hz3, hc3⟩ := hn 3 (by decide)
  obtain ⟨hz4, hc4⟩ := hn 4 (by decide)
  obtain ⟨hz5, hc5⟩ := hn 5 (by decide)
  obtain ⟨hz6, hc6⟩ := hn 6 (by decide)
  obtain ⟨hz7, hc7⟩ := hn 7 (by decide)
  obtain ⟨hpz0, hpc0⟩ := clzByte_spec x 0 _ _ _ _ hz1 hz0 hc1 hc0
  obtain ⟨hpz1, hpc1⟩ := clzByte_spec x 8 _ _ _ _ hz3 hz2 hc3 hc2
  obtain ⟨hpz2, hpc2⟩ := clzByte_spec x 16 _ _ _ _ hz5 hz4 hc5 hc4
  obtain ⟨hpz3, hpc3⟩ := clzByte_spec x 24 _ _ _ _ hz7 hz6 hc7 hc6
  obtain ⟨hhz0, hhc0⟩ := clzHalf_spec x 0 _ _ _ _ hpz1 hpz0 hpc1 hpc0
  obtain ⟨hhz1, hhc1⟩ := clzHalf_spec x 16 _ _ _ _ hpz3 hpz2 hpc3 hpc2
  exact clzWord_spec x _ _ _ _ hhz1 hhz0 hhc1 hhc0

/-! ### 5.4 Proof of `qCpop32Wallace_eq_spec` -/

/-- Exact Hamming weight (bit popcount) of a `BitVec n`. -/
private def popNat {n : Nat} (v : BitVec n) : Nat :=
  go n
where
  go : Nat → Nat
  | 0 => 0
  | k + 1 => (if v.getLsbD k then 1 else 0) + go k

/-- Opaque pure Lean `3:2` FA twin of `qFaVec` (keeps proof terms O(1)!). -/
private def faVec {n : Nat} (a b c : BitVec n) : BitVec n × BitVec n :=
  let p := a ^^^ b
  (p ^^^ c, (a &&& b) ||| (p &&& c))

/-- Opaque pure Lean `2:2` HA twin of `qHaVec`. -/
private def haVec {n : Nat} (a b : BitVec n) : BitVec n × BitVec n :=
  (a ^^^ b, a &&& b)

private theorem qFaVec_interp {n : Nat} {t : QType}
    (ea eb ec : QExpr QType.interp QType.interpFn (.bits n))
    (k : QExpr QType.interp QType.interpFn (.bits n) →
         QExpr QType.interp QType.interpFn (.bits n) →
         QEExpr QType.interp QType.interpFn t) :
    (qFaVec ea eb ec k).interp =
      (k (.var (faVec ea.interp eb.interp ec.interp).1)
         (.var (faVec ea.interp eb.interp ec.interp).2)).interp := rfl

private theorem qHaVec_interp {n : Nat} {t : QType}
    (ea eb : QExpr QType.interp QType.interpFn (.bits n))
    (k : QExpr QType.interp QType.interpFn (.bits n) →
         QExpr QType.interp QType.interpFn (.bits n) →
         QEExpr QType.interp QType.interpFn t) :
    (qHaVec ea eb k).interp =
      (k (.var (haVec ea.interp eb.interp).1)
         (.var (haVec ea.interp eb.interp).2)).interp := rfl

private theorem popNat_go_ext {n m : Nat} (u : BitVec n) (v : BitVec m) :
    ∀ k, (∀ i < k, u.getLsbD i = v.getLsbD i) → popNat.go u k = popNat.go v k
  | 0, _ => rfl
  | k + 1, h => by
    unfold popNat.go
    rw [h k (by omega), popNat_go_ext u v k (fun i hi => h i (by omega))]

private theorem popNat_cast {n m : Nat} (h : n = m) (v : BitVec n) :
    popNat (v.cast h) = popNat v := by
  subst h; rfl

private theorem popNat_one (b : BitVec 1) : popNat b = b.toNat := by
  revert b; decide

private theorem popNat_append {m n : Nat} (hi : BitVec m) (lo : BitVec n) :
    popNat (hi ++ lo) = popNat hi + popNat lo := by
  unfold popNat
  suffices h : ∀ k ≤ m, popNat.go (hi ++ lo) (k + n) = popNat.go hi k + popNat.go lo n from
    h m (Nat.le_refl m)
  intro k
  induction k with
  | zero =>
    intro _
    simp only [Nat.zero_add, popNat.go]
    exact popNat_go_ext (hi ++ lo) lo n (fun i hlt => by simp [BitVec.getLsbD_append, hlt])
  | succ k ih =>
    intro hk
    have hrew : k + 1 + n = (k + n) + 1 := by omega
    rw [hrew, popNat.go, popNat.go]
    have hge : ¬(k + n < n) := by omega
    have hsub : k + n - n = k := by omega
    simp only [BitVec.getLsbD_append, hge, ↓reduceIte, hsub]
    rw [ih (by omega)]
    omega

private theorem popNat_split {n : Nat} (v : BitVec n) (k len : Nat) (hEq : len + k = n) :
    popNat v = popNat (v.extractLsb' k len) + popNat (v.extractLsb' 0 k) := by
  have heq : v = (v.extractLsb' k len ++ v.extractLsb' 0 k).cast hEq := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_cast, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
    by_cases hik : i < k
    · simp [hik]
    · have hlt : i - k < len := by omega
      have hadd : k + (i - k) = i := by omega
      simp [hik, hlt, hadd]
  have h1 := congrArg popNat heq
  rw [popNat_cast, popNat_append] at h1
  exact h1

private theorem popNat_faVec {n : Nat} (a b c : BitVec n) :
    popNat (faVec a b c).1 + 2 * popNat (faVec a b c).2 = popNat a + popNat b + popNat c := by
  dsimp only [faVec, popNat]
  suffices h : ∀ k ≤ n,
      popNat.go ((a ^^^ b) ^^^ c) k + 2 * popNat.go ((a &&& b) ||| ((a ^^^ b) &&& c)) k =
      popNat.go a k + popNat.go b k + popNat.go c k from h n (Nat.le_refl n)
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    unfold popNat.go
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_or]
    have := ih (by omega)
    cases a.getLsbD k <;> cases b.getLsbD k <;> cases c.getLsbD k <;>
      simp only [Bool.false_xor, Bool.true_xor, Bool.false_and, Bool.true_and,
        Bool.false_or, Bool.true_or, Bool.not_true, Bool.not_false,
        Bool.false_eq_true, ↓reduceIte] <;> omega

private theorem popNat_haVec {n : Nat} (a b : BitVec n) :
    popNat (haVec a b).1 + 2 * popNat (haVec a b).2 = popNat a + popNat b := by
  dsimp only [haVec, popNat]
  suffices h : ∀ k ≤ n,
      popNat.go (a ^^^ b) k + 2 * popNat.go (a &&& b) k = popNat.go a k + popNat.go b k
    from h n (Nat.le_refl n)
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    unfold popNat.go
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and]
    have := ih (by omega)
    cases a.getLsbD k <;> cases b.getLsbD k <;>
      simp only [Bool.false_xor, Bool.true_xor, Bool.false_and, Bool.true_and,
        Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] <;> omega

private theorem popNat_eq_rvCpopAux (x : BitVec 32) :
    popNat x = rvCpopAux x 32 := by
  dsimp only [popNat]
  suffices h : ∀ k, popNat.go x k = rvCpopAux x k from h 32
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold popNat.go rvCpopAux
    rw [ih]

private theorem bv32_of_bits6 (b5 b4 b3 b2 b1 b0 : BitVec 1) :
    (0#26 ++ (((b5 ++ b4) ++ (b3 ++ b2)) ++ (b1 ++ b0)) : BitVec 32).toNat =
      b0.toNat + 2 * b1.toNat + 4 * b2.toNat + 8 * b3.toNat + 16 * b4.toNat + 32 * b5.toNat := by
  revert b5 b4 b3 b2 b1 b0; decide

private theorem popNat_split32_10 (x : BitVec 32) :
    popNat x = popNat (x.extractLsb' 30 2) + popNat (x.extractLsb' 20 10) +
      popNat (x.extractLsb' 10 10) + popNat (x.extractLsb' 0 10) := by
  have h1 := popNat_split x 30 2 rfl
  have h2 := popNat_split (x.extractLsb' 0 30) 20 10 rfl
  have h3 := popNat_split ((x.extractLsb' 0 30).extractLsb' 0 20) 10 10 rfl
  have he1 : (x.extractLsb' 0 30).extractLsb' 20 10 = x.extractLsb' 20 10 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
  have he2 : ((x.extractLsb' 0 30).extractLsb' 0 20).extractLsb' 10 10 = x.extractLsb' 10 10 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
  have he3 : ((x.extractLsb' 0 30).extractLsb' 0 20).extractLsb' 0 10 = x.extractLsb' 0 10 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
  rw [he1] at h2; rw [he2, he3] at h3; omega

private theorem popNat_split10_442 (v : BitVec 10) :
    popNat v = popNat (v.extractLsb' 6 4) + popNat (v.extractLsb' 2 4) +
      popNat (v.extractLsb' 0 2) := by
  have h1 := popNat_split v 6 4 rfl
  have h2 := popNat_split (v.extractLsb' 0 6) 2 4 rfl
  have he1 : (v.extractLsb' 0 6).extractLsb' 2 4 = v.extractLsb' 2 4 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
  have he2 : (v.extractLsb' 0 6).extractLsb' 0 2 = v.extractLsb' 0 2 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
  rw [he1, he2] at h2; omega

private theorem popNat_split10_1333 (v : BitVec 10) :
    popNat v = popNat (v.extractLsb' 9 1) + popNat (v.extractLsb' 6 3) +
      popNat (v.extractLsb' 3 3) + popNat (v.extractLsb' 0 3) := by
  have h1 := popNat_split v 9 1 rfl
  have h2 := popNat_split (v.extractLsb' 0 9) 6 3 rfl
  have h3 := popNat_split ((v.extractLsb' 0 9).extractLsb' 0 6) 3 3 rfl
  have he1 : (v.extractLsb' 0 9).extractLsb' 6 3 = v.extractLsb' 6 3 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
  have he2 : ((v.extractLsb' 0 9).extractLsb' 0 6).extractLsb' 3 3 = v.extractLsb' 3 3 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
  have he3 : ((v.extractLsb' 0 9).extractLsb' 0 6).extractLsb' 0 3 = v.extractLsb' 0 3 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
  rw [he1] at h2; rw [he2, he3] at h3; omega

private theorem popNat_split4_1111 (v : BitVec 4) :
    popNat v = popNat (v.extractLsb' 3 1) + popNat (v.extractLsb' 2 1) +
      popNat (v.extractLsb' 1 1) + popNat (v.extractLsb' 0 1) := by
  revert v; decide

private theorem popNat_split4_121 (v : BitVec 4) :
    popNat v = popNat (v.extractLsb' 3 1) + popNat (v.extractLsb' 1 2) +
      popNat (v.extractLsb' 0 1) := by
  revert v; decide

private theorem popNat_split3_111 (v : BitVec 3) :
    popNat v = popNat (v.extractLsb' 2 1) + popNat (v.extractLsb' 1 1) +
      popNat (v.extractLsb' 0 1) := by
  revert v; decide

private theorem popNat_split2_11 (v : BitVec 2) :
    popNat v = popNat (v.extractLsb' 1 1) + popNat (v.extractLsb' 0 1) := by
  revert v; decide

/-- Exact bit-for-bit denotational equivalence of the 8-level `3:2` CSA Wallace-tree popcount
`qCpop32Wallace` against `SpecHarvard.cpop32` (`<= std3`). -/
theorem qCpop32Wallace_eq_spec (ex : QExpr QType.interp QType.interpFn (.bits 32)) :
    (qCpop32Wallace ex).interp = cpop32 ex.interp := by
  dsimp only [qCpop32Wallace, QEExpr.interp]
  generalize ex.interp = x
  repeat first | rw [qFaVec_interp] | rw [qHaVec_interp]
  dsimp only [QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp]
  simp only [bv_cast_eq]
  let f1_0 := faVec (x.extractLsb' 0 10) (x.extractLsb' 10 10) (x.extractLsb' 20 10)
  let a2_0 : BitVec 4 := (x.extractLsb' 30 2 ++ f1_0.1.extractLsb' 0 2).cast (by decide)
  let f2_0 := faVec a2_0 (f1_0.1.extractLsb' 2 4) (f1_0.1.extractLsb' 6 4)
  let f2_1 := faVec (f1_0.2.extractLsb' 0 3) (f1_0.2.extractLsb' 3 3) (f1_0.2.extractLsb' 6 3)
  let f3_0 := faVec (f2_0.1.extractLsb' 0 1) (f2_0.1.extractLsb' 1 1) (f2_0.1.extractLsb' 2 1)
  let a3_1 : BitVec 2 := (f1_0.2.extractLsb' 9 1 ++ f2_0.2.extractLsb' 0 1).cast (by decide)
  let c3_1 : BitVec 2 := (f2_0.2.extractLsb' 3 1 ++ f2_1.1.extractLsb' 0 1).cast (by decide)
  let f3_1 := faVec a3_1 (f2_0.2.extractLsb' 1 2) c3_1
  let f3_2 := faVec (f2_1.2.extractLsb' 0 1) (f2_1.2.extractLsb' 1 1) (f2_1.2.extractLsb' 2 1)
  let h4_0 := haVec (f2_0.1.extractLsb' 3 1) f3_0.1
  let f4_1a := faVec (f2_1.1.extractLsb' 1 1) (f2_1.1.extractLsb' 2 1) (f3_1.1.extractLsb' 0 1)
  let h4_1b := haVec (f3_1.1.extractLsb' 1 1) f3_0.2
  let f4_2 := faVec f3_2.1 (f3_1.2.extractLsb' 0 1) (f3_1.2.extractLsb' 1 1)
  let f5_1 := faVec h4_0.2 f4_1a.1 h4_1b.1
  let f5_2 := faVec f4_2.1 f4_1a.2 h4_1b.2
  let h6_2 := haVec f5_1.2 f5_2.1
  let f6_3 := faVec f3_2.2 f4_2.2 f5_2.2
  let h7_3 := haVec h6_2.2 f6_3.1
  let h8_4 := haVec f6_3.2 h7_3.2
  have hxSplit := popNat_split32_10 x
  have hs1Split := popNat_split10_442 f1_0.1
  have hk1Split := popNat_split10_1333 f1_0.2
  have hs20Split := popNat_split4_1111 f2_0.1
  have hk21Split := popNat_split4_121 f2_0.2
  have hs21Split := popNat_split3_111 f2_1.1
  have hk22Split := popNat_split3_111 f2_1.2
  have hs31Split := popNat_split2_11 f3_1.1
  have hk32Split := popNat_split2_11 f3_1.2
  have ha20 : popNat a2_0 = popNat (x.extractLsb' 30 2) + popNat (f1_0.1.extractLsb' 0 2) := by
    simp only [a2_0, popNat_cast, popNat_append]
  have ha31 : popNat a3_1 = popNat (f1_0.2.extractLsb' 9 1) + popNat (f2_0.2.extractLsb' 0 1) := by
    simp only [a3_1, popNat_cast, popNat_append]
  have hc31 : popNat c3_1 = popNat (f2_0.2.extractLsb' 3 1) + popNat (f2_1.1.extractLsb' 0 1) := by
    simp only [c3_1, popNat_cast, popNat_append]
  have hf1_0 : popNat f1_0.1 + 2 * popNat f1_0.2 =
      popNat (x.extractLsb' 0 10) + popNat (x.extractLsb' 10 10) + popNat (x.extractLsb' 20 10) :=
    popNat_faVec _ _ _
  have hf2_0 : popNat f2_0.1 + 2 * popNat f2_0.2 =
      popNat a2_0 + popNat (f1_0.1.extractLsb' 2 4) + popNat (f1_0.1.extractLsb' 6 4) :=
    popNat_faVec _ _ _
  have hf2_1 : popNat f2_1.1 + 2 * popNat f2_1.2 =
      popNat (f1_0.2.extractLsb' 0 3) + popNat (f1_0.2.extractLsb' 3 3) +
      popNat (f1_0.2.extractLsb' 6 3) :=
    popNat_faVec _ _ _
  have hf3_0 : popNat f3_0.1 + 2 * popNat f3_0.2 =
      popNat (f2_0.1.extractLsb' 0 1) + popNat (f2_0.1.extractLsb' 1 1) +
      popNat (f2_0.1.extractLsb' 2 1) :=
    popNat_faVec _ _ _
  have hf3_1 : popNat f3_1.1 + 2 * popNat f3_1.2 =
      popNat a3_1 + popNat (f2_0.2.extractLsb' 1 2) + popNat c3_1 :=
    popNat_faVec _ _ _
  have hf3_2 : popNat f3_2.1 + 2 * popNat f3_2.2 =
      popNat (f2_1.2.extractLsb' 0 1) + popNat (f2_1.2.extractLsb' 1 1) +
      popNat (f2_1.2.extractLsb' 2 1) :=
    popNat_faVec _ _ _
  have hh4_0 : popNat h4_0.1 + 2 * popNat h4_0.2 =
      popNat (f2_0.1.extractLsb' 3 1) + popNat f3_0.1 :=
    popNat_haVec _ _
  have hf4_1a : popNat f4_1a.1 + 2 * popNat f4_1a.2 =
      popNat (f2_1.1.extractLsb' 1 1) + popNat (f2_1.1.extractLsb' 2 1) +
      popNat (f3_1.1.extractLsb' 0 1) :=
    popNat_faVec _ _ _
  have hh4_1b : popNat h4_1b.1 + 2 * popNat h4_1b.2 =
      popNat (f3_1.1.extractLsb' 1 1) + popNat f3_0.2 :=
    popNat_haVec _ _
  have hf4_2 : popNat f4_2.1 + 2 * popNat f4_2.2 =
      popNat f3_2.1 + popNat (f3_1.2.extractLsb' 0 1) + popNat (f3_1.2.extractLsb' 1 1) :=
    popNat_faVec _ _ _
  have hf5_1 : popNat f5_1.1 + 2 * popNat f5_1.2 =
      popNat h4_0.2 + popNat f4_1a.1 + popNat h4_1b.1 :=
    popNat_faVec _ _ _
  have hf5_2 : popNat f5_2.1 + 2 * popNat f5_2.2 =
      popNat f4_2.1 + popNat f4_1a.2 + popNat h4_1b.2 :=
    popNat_faVec _ _ _
  have hh6_2 : popNat h6_2.1 + 2 * popNat h6_2.2 = popNat f5_1.2 + popNat f5_2.1 :=
    popNat_haVec _ _
  have hf6_3 : popNat f6_3.1 + 2 * popNat f6_3.2 =
      popNat f3_2.2 + popNat f4_2.2 + popNat f5_2.2 :=
    popNat_faVec _ _ _
  have hh7_3 : popNat h7_3.1 + 2 * popNat h7_3.2 = popNat h6_2.2 + popNat f6_3.1 :=
    popNat_haVec _ _
  have hh8_4 : popNat h8_4.1 + 2 * popNat h8_4.2 = popNat f6_3.2 + popNat h7_3.2 :=
    popNat_haVec _ _
  have hFinal :
      popNat h4_0.1 + 2 * popNat f5_1.1 + 4 * popNat h6_2.1 +
      8 * popNat h7_3.1 + 16 * popNat h8_4.1 + 32 * popNat h8_4.2 = popNat x := by
    omega
  change (0#26 ++ (((h8_4.2 ++ h8_4.1) ++ (h7_3.1 ++ h6_2.1)) ++ (f5_1.1 ++ h4_0.1)) : BitVec 32) =
    cpop32 x
  unfold cpop32 Kraken.RISCV.rvCpop
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, bv32_of_bits6, ← popNat_eq_rvCpopAux, ← hFinal,
    popNat_one h4_0.1, popNat_one f5_1.1, popNat_one h6_2.1,
    popNat_one h7_3.1, popNat_one h8_4.1, popNat_one h8_4.2]
  have hlt : h4_0.1.toNat + 2 * f5_1.1.toNat + 4 * h6_2.1.toNat +
      8 * h7_3.1.toNat + 16 * h8_4.1.toNat + 32 * h8_4.2.toNat < 2 ^ 32 := by
    have := h4_0.1.isLt; have := f5_1.1.isLt; have := h6_2.1.isLt
    have := h7_3.1.isLt; have := h8_4.1.isLt; have := h8_4.2.isLt; omega
  exact (Nat.mod_eq_of_lt hlt).symm

/-! ### 5.5 Proofs of Pass-5 Primitives (`qHcAdder32`, `qReadRegBioOneHot`, `qMux8Bit`) -/

private theorem qExtractEven32_getLsbD (v : BitVec 32) (j : Nat) (hj : j < 16) :
    ((qExtractEven32 (var := QType.interp) (fn := QType.interpFn) (.const v)).interp).getLsbD j =
      v.getLsbD (2 * j) := by
  dsimp only [qExtractEven32, QExpr.interp, QUnop.interp, QBinop.interp]
  simp only [bv_cast_eq, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  match j, hj with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _
  | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ => simp
  | _ + 16, hj => omega

private theorem qExtractOdd32_getLsbD (v : BitVec 32) (j : Nat) (hj : j < 16) :
    ((qExtractOdd32 (var := QType.interp) (fn := QType.interpFn) (.const v)).interp).getLsbD j =
      v.getLsbD (2 * j + 1) := by
  dsimp only [qExtractOdd32, QExpr.interp, QUnop.interp, QBinop.interp]
  simp only [bv_cast_eq, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  match j, hj with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _
  | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ => simp
  | _ + 16, hj => omega

private theorem qInterleave16_getLsbD (cOdd cEven : BitVec 16) (k : Nat) (hk : k < 32) :
    ((qInterleave16 (var := QType.interp) (fn := QType.interpFn)
        (.const cOdd) (.const cEven)).interp).getLsbD k =
      if k % 2 = 0 then cEven.getLsbD (k / 2) else cOdd.getLsbD (k / 2) := by
  dsimp only [qInterleave16, QExpr.interp, QUnop.interp, QBinop.interp]
  simp only [bv_cast_eq, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  match k, hk with
  | 0, _  | 1, _  | 2, _  | 3, _  | 4, _  | 5, _  | 6, _  | 7, _
  | 8, _  | 9, _  | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _
  | 16, _ | 17, _ | 18, _ | 19, _ | 20, _ | 21, _ | 22, _ | 23, _
  | 24, _ | 25, _ | 26, _ | 27, _ | 28, _ | 29, _ | 30, _ | 31, _ => simp
  | _ + 32, hk => omega

private theorem qExtractEven32_var_eq (v : BitVec 32) :
    (qExtractEven32 (var := QType.interp) (fn := QType.interpFn) (.var v)).interp =
      (qExtractEven32 (var := QType.interp) (fn := QType.interpFn) (.const v)).interp := rfl

private theorem qExtractOdd32_var_eq (v : BitVec 32) :
    (qExtractOdd32 (var := QType.interp) (fn := QType.interpFn) (.var v)).interp =
      (qExtractOdd32 (var := QType.interp) (fn := QType.interpFn) (.const v)).interp := rfl

private theorem qInterleave16_var_eq (o e : BitVec 16) :
    (qInterleave16 (var := QType.interp) (fn := QType.interpFn) (.var o) (.var e)).interp =
      (qInterleave16 (var := QType.interp) (fn := QType.interpFn) (.const o) (.const e)).interp :=
  rfl

/-- Exact bit-for-bit denotational equivalence of the 32-bit Han-Carlson parallel-prefix adder
`qHcAdder32` against `a + b` (`<= std3`). -/
theorem qHcAdder32_eq_spec (eA eB : QExpr QType.interp QType.interpFn (.bits 32)) :
    (qHcAdder32 eA eB).interp = eA.interp + eB.interp := by
  dsimp only [qHcAdder32, QEExpr.interp]
  generalize eA.interp = a; generalize eB.interp = b
  dsimp only [QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp]
  simp only [qExtractEven32_var_eq, qExtractOdd32_var_eq, qInterleave16_var_eq]
  let a36 : BitVec 36 := (0#4 ++ a).cast (by decide)
  let b36 : BitVec 36 := (0#4 ++ b).cast (by decide)
  have ha36 : ∀ k < 32, a36.getLsbD k = a.getLsbD k := by
    intro k hk; simp only [a36, BitVec.getLsbD_cast, BitVec.getLsbD_append, hk, ↓reduceIte]
  have hb36 : ∀ k < 32, b36.getLsbD k = b.getLsbD k := by
    intro k hk; simp only [b36, BitVec.getLsbD_cast, BitVec.getLsbD_append, hk, ↓reduceIte]
  let p0 : BitVec 32 := a ||| b
  let g0 : BitVec 32 := a &&& b
  let px : BitVec 32 := p0 &&& ~~~g0
  let gpG : BitVec 32 := (g0.extractLsb' 0 31 ++ 0#1).cast (by decide)
  let gpP : BitVec 32 := (p0.extractLsb' 0 31 ++ 0#1).cast (by decide)
  let gEven : BitVec 16 :=
    (qExtractEven32 (var := QType.interp) (fn := QType.interpFn) (.const gpG)).interp
  let pEven : BitVec 16 :=
    (qExtractEven32 (var := QType.interp) (fn := QType.interpFn) (.const gpP)).interp
  let gOdd : BitVec 16 :=
    (qExtractOdd32 (var := QType.interp) (fn := QType.interpFn) (.const gpG)).interp
  let pOdd : BitVec 16 :=
    (qExtractOdd32 (var := QType.interp) (fn := QType.interpFn) (.const gpP)).interp
  let g1 : BitVec 16 := gOdd ||| (pOdd &&& gEven)
  let p1 : BitVec 16 := pOdd &&& pEven
  let cOdd : BitVec 16 :=
    (qKsCore16 (var := QType.interp) (fn := QType.interpFn) (.var g1) (.var p1)).interp
  let cEven : BitVec 16 := gEven ||| (pEven &&& (cOdd.extractLsb' 0 15 ++ 0#1).cast (by decide))
  let c32 : BitVec 32 :=
    (qInterleave16 (var := QType.interp) (fn := QType.interpFn) (.const cOdd) (.const cEven)).interp
  change px ^^^ c32 = a + b
  let gpGf (k : Nat) := if k = 0 then false else a36.getLsbD (k - 1) && b36.getLsbD (k - 1)
  let gpPf (k : Nat) := if k = 0 then false else a36.getLsbD (k - 1) || b36.getLsbD (k - 1)
  let g1f (j : Nat) := gpGf (2 * j + 1) || (gpPf (2 * j + 1) && gpGf (2 * j))
  let p1f (j : Nat) := gpPf (2 * j + 1) && gpPf (2 * j)
  have hgpG : ∀ k < 32, gpG.getLsbD k = gpGf k := by
    intro k hk
    simp only [gpG, g0, gpGf, BitVec.getLsbD_cast, BitVec.getLsbD_append,
      BitVec.getLsbD_extractLsb', BitVec.getLsbD_and, BitVec.getLsbD_zero]
    by_cases hk0 : k = 0
    · subst hk0; simp
    · simp [hk0, show ¬(k < 1) by omega, show k - 1 < 31 by omega,
        ha36 (k - 1) (by omega), hb36 (k - 1) (by omega)]
  have hgpP : ∀ k < 32, gpP.getLsbD k = gpPf k := by
    intro k hk
    simp only [gpP, p0, gpPf, BitVec.getLsbD_cast, BitVec.getLsbD_append,
      BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_zero]
    by_cases hk0 : k = 0
    · subst hk0; simp
    · simp [hk0, show ¬(k < 1) by omega, show k - 1 < 31 by omega,
        ha36 (k - 1) (by omega), hb36 (k - 1) (by omega)]
  have hp1f0 : p1f 0 = false := by simp [p1f, gpPf]
  have hS1 : ∀ j < 16, (g1.getLsbD j, p1.getLsbD j) = gpSpan g1f p1f j 1 := by
    intro j hj; rw [gpSpan_one]
    simp only [g1, p1, gEven, pEven, gOdd, pOdd, BitVec.getLsbD_or, BitVec.getLsbD_and,
      qExtractEven32_getLsbD _ j hj, qExtractOdd32_getLsbD _ j hj,
      hgpG (2 * j) (by omega), hgpG (2 * j + 1) (by omega),
      hgpP (2 * j) (by omega), hgpP (2 * j + 1) (by omega), g1f, p1f]
  have hBk := qKsCore16_spec g1f p1f hp1f0 (.var g1) (.var p1) hS1
  have hOdd : ∀ j < 16, cOdd.getLsbD j = carryChain a36 b36 false (2 * j + 1) := by
    intro j hj
    exact (hBk j hj).trans (gpSpan_eq_carryChain_odd a36 b36 false j 16 hj)
  have hEven : ∀ j < 16, cEven.getLsbD j = carryChain a36 b36 false (2 * j) := by
    intro j hj
    simp only [cEven, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_cast,
      BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', BitVec.getLsbD_zero,
      gEven, pEven, qExtractEven32_getLsbD _ j hj, hgpG (2 * j) (by omega), hgpP (2 * j) (by omega)]
    cases j with
    | zero => simp [gpGf, gpPf, carryChain]
    | succ j' =>
      have hj1 : ¬(j' + 1 < 1) := by omega
      have hj15 : j' < 15 := by omega
      simp only [hj1, ↓reduceIte, Nat.add_sub_cancel, hj15, decide_true, Bool.true_and,
        Nat.zero_add, hOdd j' (by omega)]
      have h2j : 2 * (j' + 1) = (2 * j' + 1) + 1 := by omega
      simp only [gpGf, gpPf, h2j, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, carryChain]
      cases a36.getLsbD (2 * j' + 1) <;> cases b36.getLsbD (2 * j' + 1) <;>
        cases carryChain a36 b36 false (2 * j' + 1) <;> rfl
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  have hsum36 : (a + b).getLsbD k = (a36 + b36 + (0#1 : BitVec 1).zeroExtend 36).getLsbD k := by
    have haNat : a36.toNat = a.toNat := by simp [a36, BitVec.toNat_append]
    have hbNat : b36.toNat = b.toNat := by simp [b36, BitVec.toNat_append]
    have h0Nat : ((0#1 : BitVec 1).zeroExtend 36).toNat = 0 := rfl
    simp only [BitVec.getLsbD, BitVec.toNat_add, haNat, hbNat, h0Nat, Nat.add_zero]
    rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
    simp [hk, show k < 36 by omega]
  rw [hsum36, bv36_add_cin_getLsbD a36 b36 0#1 k (by omega)]
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_zero, c32, qInterleave16_getLsbD cOdd cEven k hk,
    px, p0, g0, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, hk, decide_true,
    Bool.true_and, ha36 k hk, hb36 k hk]
  have hCar : (if k % 2 = 0 then cEven.getLsbD (k / 2) else cOdd.getLsbD (k / 2)) =
      carryChain a36 b36 false k := by
    by_cases he : k % 2 = 0
    · simp only [he, ↓reduceIte, hEven (k / 2) (by omega), show 2 * (k / 2) = k by omega]
    · simp only [he, ↓reduceIte, hOdd (k / 2) (by omega), show 2 * (k / 2) + 1 = k by omega]
  rw [hCar]
  cases a.getLsbD k <;> cases b.getLsbD k <;> cases carryChain a36 b36 false k <;> rfl

private theorem bv32_or_zero_l (x : BitVec 32) : (0#32 ||| x) = x := BitVec.zero_or
private theorem bv32_or_zero_r (x : BitVec 32) : (x ||| 0#32) = x := BitVec.or_zero
private theorem bv8_or_zero_l (x : BitVec 8) : (0#8 ||| x) = x := BitVec.zero_or
private theorem bv8_or_zero_r (x : BitVec 8) : (x ||| 0#8) = x := BitVec.or_zero
private theorem bv32_zext8_eq (x : BitVec 8) :
    ((0#24 ++ x).cast (Nat.add_comm 24 8) : BitVec 32) = x.setWidth 32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_cast, BitVec.getLsbD_append, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_zero, hi, decide_true, Bool.true_and]
  by_cases h8 : i < 8
  · simp [h8]
  · simp [h8, BitVec.getLsbD_of_ge x i (by omega)]
private theorem bv32_split_hi24_lo8 (x : BitVec 32) :
    ((x.extractLsb' 8 24 ++ x.extractLsb' 0 8).cast (Nat.add_comm 24 8) : BitVec 32) = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_cast, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h8 : i < 8
  · simp [h8]
  · simp [h8, show i - 8 < 24 by omega, show 8 + (i - 8) = i by omega]

private theorem bv4_cases (x : BitVec 4) :
    x = 0#4 ∨ x = 1#4 ∨ x = 2#4 ∨ x = 3#4 ∨ x = 4#4 ∨ x = 5#4 ∨ x = 6#4 ∨ x = 7#4 ∨
    x = 8#4 ∨ x = 9#4 ∨ x = 10#4 ∨ x = 11#4 ∨ x = 12#4 ∨ x = 13#4 ∨ x = 14#4 ∨ x = 15#4 := by
  revert x; decide

private theorem gpr_oh_eq (f : Nat → BitVec 32) (rlo : BitVec 4) :
    let g0 := (if (rlo == 1#4) then f 0 else 0#32) |||
              (if (rlo == 2#4) then f 1 else 0#32) |||
              (if (rlo == 3#4) then f 2 else 0#32)
    let g1 := (if (rlo == 4#4) then f 3 else 0#32) |||
              (if (rlo == 5#4) then f 4 else 0#32) |||
              (if (rlo == 6#4) then f 5 else 0#32) |||
              (if (rlo == 7#4) then f 6 else 0#32)
    let g2 := (if (rlo == 8#4) then f 7 else 0#32) |||
              (if (rlo == 9#4) then f 8 else 0#32) |||
              (if (rlo == 10#4) then f 9 else 0#32) |||
              (if (rlo == 11#4) then f 10 else 0#32)
    let g3 := (if (rlo == 12#4) then f 11 else 0#32) |||
              (if (rlo == 13#4) then f 12 else 0#32) |||
              (if (rlo == 14#4) then f 13 else 0#32) |||
              (if (rlo == 15#4) then f 14 else 0#32)
    ((g0 ||| g1) ||| (g2 ||| g3)) =
      if (rlo == 0#4) then 0#32 else f (rlo - 1#4).toNat := by
  rcases bv4_cases rlo with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp (config := { ground := true }) only [↓reduceIte, bv32_or_zero_l, bv32_or_zero_r]

private theorem bio_oh_eq (bo bd bm bi : BitVec 8) (cyc : BitVec 32) (r : BitVec 5)
    (hHi : r.extractLsb' 4 1 = 1#1) :
    let rlo := r.extractLsb' 0 4
    let isCyc := rlo == 4#4
    let bioLo8 : BitVec 8 :=
      (if isCyc then cyc.extractLsb' 0 8 else 0#8) |||
      (if (rlo == 5#4) then bi else 0#8) |||
      (if ((rlo == 6#4) || (rlo == 7#4)) then bo else 0#8) |||
      (if (rlo == 8#4) then bd else 0#8) |||
      (if (rlo == 9#4) then bm else 0#8)
    (((if isCyc then cyc.extractLsb' 8 24 else 0#24) ++ bioLo8).cast (Nat.add_comm 24 8) :
      BitVec 32) =
      if (r == 20#5) then cyc
      else if (r == 21#5) then bi.setWidth 32
      else if ((r == 22#5) || (r == 23#5)) then bo.setWidth 32
      else if (r == 24#5) then bd.setWidth 32
      else if (r == 25#5) then bm.setWidth 32
      else 0#32 := by
  have hr : r = 16#5 ∨ r = 17#5 ∨ r = 18#5 ∨ r = 19#5 ∨ r = 20#5 ∨ r = 21#5 ∨ r = 22#5 ∨
      r = 23#5 ∨ r = 24#5 ∨ r = 25#5 ∨ r = 26#5 ∨ r = 27#5 ∨ r = 28#5 ∨ r = 29#5 ∨
      r = 30#5 ∨ r = 31#5 := by
    revert r hHi; decide
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp (config := { ground := true }) only [↓reduceIte, bv8_or_zero_l, bv8_or_zero_r,
      bv32_zext8_eq, bv32_split_hi24_lo8]

private theorem bv1_ofBool_bne0_eq (b : Bool) : (BitVec.ofBool b != 0#1) = b := by
  cases b <;> rfl

private theorem bv1_ofBool_or_eq (a b : Bool) :
    (BitVec.ofBool a ||| BitVec.ofBool b) = BitVec.ofBool (a || b) := by
  cases a <;> cases b <;> rfl

/-- Exact bit-for-bit equivalence of `qReadRegBioOneHot` against `Tv0Bio.Core.qReadRegBio` across
all 32 register indices (`x0..x31`, `<= std3`). -/
theorem qReadRegBioOneHot_eq_spec
    (eRegs : QExpr QType.interp QType.interpFn (.array (.bits 32) 15))
    (eOut eDir eMask eIn : QExpr QType.interp QType.interpFn (.bits 8))
    (eCyc : QExpr QType.interp QType.interpFn (.bits 32))
    (eR : QExpr QType.interp QType.interpFn (.bits 5)) :
    (qReadRegBioOneHot eRegs eOut eDir eMask eIn eCyc eR).interp =
      (qReadRegBio eRegs eOut eDir eMask eIn eCyc eR).interp := by
  dsimp only [qReadRegBioOneHot, qReadRegBio, QEExpr.interp, QExpr.interp, QUnop.interp,
    QBinop.interp, QPath.get, QPath.plug, QType.default]
  let f : Nat → BitVec 32 := eRegs.interp.getD 0#32
  let bo : BitVec 8 := eOut.interp; let bd : BitVec 8 := eDir.interp
  let bm : BitVec 8 := eMask.interp; let bi : BitVec 8 := eIn.interp
  let cyc : BitVec 32 := eCyc.interp; let r : BitVec 5 := eR.interp
  change (if (BitVec.ofBool (r.extractLsb' 4 1 == 0#1) != 0#1) = true then _ else _) =
    (if (BitVec.ofBool (r.extractLsb' 4 1 == 0#1) != 0#1) = true then _ else _)
  simp only [bv1_ofBool_or_eq, bv1_ofBool_bne0_eq]
  cases hHi : (r.extractLsb' 4 1 == 0#1)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have h1 : r.extractLsb' 4 1 = 1#1 := by
      generalize r.extractLsb' 4 1 = b at hHi; revert b hHi; decide
    exact bio_oh_eq bo bd bm bi cyc r h1
  · simp only [↓reduceIte]
    have hEq0 : (r == 0#5) = (r.extractLsb' 0 4 == 0#4) :=
      (show ∀ x : BitVec 5, (x.extractLsb' 4 1 == 0#1) = true →
        (x == 0#5) = (x.extractLsb' 0 4 == 0#4) by decide) r hHi
    rw [hEq0]
    exact gpr_oh_eq f (r.extractLsb' 0 4)

/-- Exact equivalence of 3-gate `qIsLegalRegFast` against `Tv0Bio.Core.qIsLegalReg` (`<= std3`). -/
theorem qIsLegalRegFast_eq_spec (eR : QExpr QType.interp QType.interpFn (.bits 5)) :
    (qIsLegalRegFast eR).interp = (qIsLegalReg eR).interp := by
  dsimp only [qIsLegalRegFast, qIsLegalReg, QExpr.interp, QUnop.interp, QBinop.interp]
  generalize eR.interp = r; revert r; decide

private theorem qMux8Bit_spec_aux (v : BitVec 8) (s : BitVec 3) :
    (qMux8Bit (var := QType.interp) (fn := QType.interpFn) (.const v) (.const s)).interp =
      (v >>> ((0#5 ++ s).cast (Nat.add_comm 5 3))).extractLsb' 0 1 := by
  dsimp only [qMux8Bit, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp]
  have hs : s = 0#3 ∨ s = 1#3 ∨ s = 2#3 ∨ s = 3#3 ∨ s = 4#3 ∨ s = 5#3 ∨ s = 6#3 ∨ s = 7#3 := by
    revert s; decide
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp (config := { ground := true }) only [↓reduceIte]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hi0 : i = 0 := by omega
    subst hi0; simp

/-- Exact bit-for-bit equivalence of balanced 8:1 `qMux8Bit` against `(v >>> s)[0]` (`<= std3`). -/
theorem qMux8Bit_eq_spec
    (eV : QExpr QType.interp QType.interpFn (.bits 8))
    (eS : QExpr QType.interp QType.interpFn (.bits 3)) :
    (qMux8Bit eV eS).interp =
      (eV.interp >>> ((0#5 ++ eS.interp).cast (Nat.add_comm 5 3))).extractLsb' 0 1 :=
  qMux8Bit_spec_aux eV.interp eS.interp

private theorem bv16_or_zero_l (x : BitVec 16) : (0#16 ||| x) = x := BitVec.zero_or
private theorem bv16_or_zero_r (x : BitVec 16) : (x ||| 0#16) = x := BitVec.or_zero

private theorem bv32_split_8_16_8 (x : BitVec 32) :
    (((x.extractLsb' 24 8 ++ x.extractLsb' 8 16).cast (Nat.add_comm 8 16) ++
      x.extractLsb' 0 8).cast (Nat.add_comm 24 8) : BitVec 32) = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_cast, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h8 : i < 8
  · simp [h8]
  · by_cases h24 : i < 24
    · simp [h8, show i - 8 < 16 by omega, show 8 + (i - 8) = i by omega]
    · simp [h8, show ¬(i - 8 < 16) by omega, show i - 8 - 16 < 8 by omega,
        show 24 + (i - 8 - 16) = i by omega]

private theorem bv32_zext24_split (x : BitVec 24) :
    (((0#8 ++ x.extractLsb' 8 16).cast (Nat.add_comm 8 16) ++
      x.extractLsb' 0 8).cast (Nat.add_comm 24 8) : BitVec 32) = x.setWidth 32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_cast, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_setWidth, BitVec.getLsbD_zero, hi, decide_true, Bool.true_and]
  by_cases h8 : i < 8
  · simp [h8]
  · by_cases h24 : i < 24
    · simp [h8, show i - 8 < 16 by omega, show 8 + (i - 8) = i by omega]
    · simp [h8, show ¬(i - 8 < 16) by omega, BitVec.getLsbD_of_ge x i (by omega)]

private theorem bv32_zext11_split (x : BitVec 11) :
    (((0#8 ++ (0#13 ++ x.extractLsb' 8 3).cast (Nat.add_comm 13 3)).cast (Nat.add_comm 8 16) ++
      x.extractLsb' 0 8).cast (Nat.add_comm 24 8) : BitVec 32) = x.setWidth 32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_cast, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_setWidth, BitVec.getLsbD_zero, hi, decide_true, Bool.true_and]
  by_cases h8 : i < 8
  · simp [h8]
  · by_cases h11 : i < 11
    · simp [h8, show i - 8 < 16 by omega, show i - 8 < 3 by omega,
        show 8 + (i - 8) = i by omega]
    · by_cases h24 : i < 24
      · simp [h8, show i - 8 < 16 by omega, show ¬(i - 8 < 3) by omega,
          BitVec.getLsbD_of_ge x i (by omega)]
      · simp [h8, show ¬(i - 8 < 16) by omega, BitVec.getLsbD_of_ge x i (by omega)]

private theorem bv32_zext8_cat (x : BitVec 8) {h : 24 + 8 = 32} :
    ((0#24 ++ x).cast h : BitVec 32) = x.setWidth 32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_cast, BitVec.getLsbD_append, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_zero, hi, decide_true, Bool.true_and]
  by_cases h8 : i < 8
  · simp [h8]
  · simp [h8, BitVec.getLsbD_of_ge x i (by omega)]

private theorem readRegBio24_oh_eq (f : Nat → BitVec 32) (bo : BitVec 11) (bd bm : BitVec 8)
    (bi : BitVec 24) (cyc : BitVec 32) (r : BitVec 5) :
    let g0 : BitVec 32 :=
      (if (r == 1#5) then f 0 else 0#32) |||
      (if (r == 2#5) then f 1 else 0#32) |||
      (if (r == 3#5) then f 2 else 0#32) |||
      (if (r == 20#5) then cyc else 0#32)
    let g1 : BitVec 32 :=
      (if (r == 4#5) then f 3 else 0#32) |||
      (if (r == 5#5) then f 4 else 0#32) |||
      (if (r == 6#5) then f 5 else 0#32) |||
      (if (r == 7#5) then f 6 else 0#32)
    let g2 : BitVec 32 :=
      (if (r == 8#5) then f 7 else 0#32) |||
      (if (r == 9#5) then f 8 else 0#32) |||
      (if (r == 10#5) then f 9 else 0#32) |||
      (if (r == 11#5) then f 10 else 0#32)
    let g3 : BitVec 32 :=
      (if (r == 12#5) then f 11 else 0#32) |||
      (if (r == 13#5) then f 12 else 0#32) |||
      (if (r == 14#5) then f 13 else 0#32) |||
      (if (r == 15#5) then f 14 else 0#32)
    let isIn := r == 21#5; let isOut := (r == 22#5) || (r == 23#5)
    let bioLo8 : BitVec 8 :=
      (if isIn then bi.extractLsb' 0 8 else 0#8) |||
      (if isOut then bo.extractLsb' 0 8 else 0#8) |||
      (if (r == 24#5) then bd else 0#8) |||
      (if (r == 25#5) then bm else 0#8)
    let bioHi16 : BitVec 16 :=
      (if isIn then bi.extractLsb' 8 16 else 0#16) |||
      (if isOut then (0#13 ++ bo.extractLsb' 8 3).cast (Nat.add_comm 13 3) else 0#16)
    (((g0 ||| g1) ||| (g2 ||| g3)) |||
      (((0#8 ++ bioHi16).cast (Nat.add_comm 8 16) ++ bioLo8).cast (Nat.add_comm 24 8) :
        BitVec 32)) =
      if r.extractLsb' 4 1 == 0#1 then
        if r == 0#5 then 0#32 else f (r.extractLsb' 0 4 - 1#4).toNat
      else if r == 20#5 then cyc
      else if r == 21#5 then bi.setWidth 32
      else if (r == 22#5) || (r == 23#5) then bo.setWidth 32
      else if r == 24#5 then bd.setWidth 32
      else if r == 25#5 then bm.setWidth 32
      else 0#32 := by
  have hr : r = 0#5 ∨ r = 1#5 ∨ r = 2#5 ∨ r = 3#5 ∨ r = 4#5 ∨ r = 5#5 ∨ r = 6#5 ∨ r = 7#5 ∨
      r = 8#5 ∨ r = 9#5 ∨ r = 10#5 ∨ r = 11#5 ∨ r = 12#5 ∨ r = 13#5 ∨ r = 14#5 ∨ r = 15#5 ∨
      r = 16#5 ∨ r = 17#5 ∨ r = 18#5 ∨ r = 19#5 ∨ r = 20#5 ∨ r = 21#5 ∨ r = 22#5 ∨ r = 23#5 ∨
      r = 24#5 ∨ r = 25#5 ∨ r = 26#5 ∨ r = 27#5 ∨ r = 28#5 ∨ r = 29#5 ∨ r = 30#5 ∨ r = 31#5 := by
    revert r; decide
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp (config := { ground := true }) only [↓reduceIte, BitVec.zero_or, BitVec.or_zero,
       bv32_zext24_split, bv32_zext11_split];
     try exact bv32_zext8_cat _)

/-- Exact bit-for-bit denotation of Pass-5D `qReadRegBioOneHot24` across all 32 registers:
1. For GPRs `x0..x15` (`r[4] = 0`), matches `qReadRegBio` unconditionally (ignoring `bioOut[10:8]`
   and `bioIn[23:8]`).
2. For `x20..x25` (`r[4] = 1`), exposes atomic 24-bit `bioIn` on `x21` (`extiPend ++ uiSync2 ++
   pinBioIn`) and 11-bit `bioOut` on `x22/x23` (`<= std3`). -/
theorem qReadRegBioOneHot24_eq_spec
    (eRegs : QExpr QType.interp QType.interpFn (.array (.bits 32) 15))
    (eOut : QExpr QType.interp QType.interpFn (.bits 11))
    (eDir eMask : QExpr QType.interp QType.interpFn (.bits 8))
    (eIn : QExpr QType.interp QType.interpFn (.bits 24))
    (eCyc : QExpr QType.interp QType.interpFn (.bits 32))
    (eR : QExpr QType.interp QType.interpFn (.bits 5)) :
    (qReadRegBioOneHot24 eRegs eOut eDir eMask eIn eCyc eR).interp =
      if eR.interp.extractLsb' 4 1 == 0#1 then
        if eR.interp == 0#5 then 0#32
        else eRegs.interp.getD 0#32 (eR.interp.extractLsb' 0 4 - 1#4).toNat
      else if eR.interp == 20#5 then eCyc.interp
      else if eR.interp == 21#5 then eIn.interp.setWidth 32
      else if (eR.interp == 22#5) || (eR.interp == 23#5) then eOut.interp.setWidth 32
      else if eR.interp == 24#5 then eDir.interp.setWidth 32
      else if eR.interp == 25#5 then eMask.interp.setWidth 32
      else 0#32 := by
  dsimp only [qReadRegBioOneHot24, QEExpr.interp, QExpr.interp, QUnop.interp,
    QBinop.interp, QPath.get, QPath.plug, QType.default]
  simp only [bv1_ofBool_or_eq, bv1_ofBool_bne0_eq]
  exact readRegBio24_oh_eq (eRegs.interp.getD 0#32) eOut.interp eDir.interp eMask.interp
    eIn.interp eCyc.interp eR.interp

/-! ## 6. Wave-4 Parallel-Prefix Proofs (`qParCmp32`, `qParInc32`, `qParAdd20`, `qParAdd19`,
  `<= std3`) -/

private theorem bv_extract_double_toNat {w : Nat} (a : BitVec w) (lo s : Nat) :
    (a.extractLsb' lo (s + s)).toNat =
      (a.extractLsb' (lo + s) s).toNat * 2 ^ s + (a.extractLsb' lo s).toNat := by
  simp only [BitVec.extractLsb'_toNat]
  have hpow : 2 ^ (s + s) = 2 ^ s * 2 ^ s := by rw [Nat.pow_add]
  have h1 : a.toNat >>> (lo + s) = (a.toNat >>> lo) / 2 ^ s := by
    simp only [Nat.shiftRight_eq_div_pow, Nat.pow_add, Nat.div_div_eq_div_mul]
  rw [h1, hpow]
  have hpos : 0 < 2 ^ s := Nat.two_pow_pos s
  let x := a.toNat >>> lo
  let q := x / 2 ^ s
  let r := x % 2 ^ s
  have hx : x = q * 2 ^ s + r := by
    have := Nat.div_add_mod x (2 ^ s); rw [Nat.mul_comm] at this; exact this.symm
  have hr : r < 2 ^ s := Nat.mod_lt x hpos
  have hq := Nat.div_add_mod q (2 ^ s)
  have hrew : q * 2 ^ s + r = (2 ^ s * 2 ^ s) * (q / 2 ^ s) + ((q % 2 ^ s) * 2 ^ s + r) := by
    have hmul : q * 2 ^ s = (2 ^ s * (q / 2 ^ s) + q % 2 ^ s) * 2 ^ s := by rw [hq]
    rw [hmul, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (q / 2 ^ s) (2 ^ s), ← Nat.mul_assoc]
    omega
  have hlt : (q % 2 ^ s) * 2 ^ s + r < 2 ^ s * 2 ^ s := by
    have hqm : q % 2 ^ s + 1 ≤ 2 ^ s := Nat.mod_lt q hpos
    calc (q % 2 ^ s) * 2 ^ s + r
        < (q % 2 ^ s) * 2 ^ s + 2 ^ s := by omega
      _ = (q % 2 ^ s + 1) * 2 ^ s := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ 2 ^ s * 2 ^ s := Nat.mul_le_mul_right _ hqm
  change x % (2 ^ s * 2 ^ s) = (q % 2 ^ s) * 2 ^ s + r
  rw [hx, hrew, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]

private theorem bv_slice_cmp_combine {w : Nat} (a b : BitVec w) (lo s : Nat) :
    ((a.extractLsb' lo (s + s)).ult (b.extractLsb' lo (s + s)) =
      ((a.extractLsb' (lo + s) s).ult (b.extractLsb' (lo + s) s) ||
       (((a.extractLsb' (lo + s) s) == (b.extractLsb' (lo + s) s)) &&
        (a.extractLsb' lo s).ult (b.extractLsb' lo s)))) ∧
    (((a.extractLsb' lo (s + s)) == (b.extractLsb' lo (s + s))) =
      (((a.extractLsb' (lo + s) s) == (b.extractLsb' (lo + s) s)) &&
       ((a.extractLsb' lo s) == (b.extractLsb' lo s)))) := by
  have hA := bv_extract_double_toNat a lo s
  have hB := bv_extract_double_toNat b lo s
  have hloA : (a.extractLsb' lo s).toNat < 2 ^ s := (a.extractLsb' lo s).isLt
  have hloB : (b.extractLsb' lo s).toNat < 2 ^ s := (b.extractLsb' lo s).isLt
  have hEq : ∀ {m : Nat} (x y : BitVec m), (x == y) = decide (x.toNat = y.toNat) := by
    intro m x y
    cases h : (x == y)
    · simp only [beq_eq_false_iff_ne] at h
      symm; simp only [decide_eq_false_iff_not]; intro ht
      exact h (BitVec.eq_of_toNat_eq ht)
    · simp only [beq_iff_eq] at h; subst h; simp
  simp only [BitVec.ult, hEq, hA, hB]
  let hiA := (a.extractLsb' (lo + s) s).toNat
  let hiB := (b.extractLsb' (lo + s) s).toNat
  let loA := (a.extractLsb' lo s).toNat
  let loB := (b.extractLsb' lo s).toNat
  change (decide (hiA * 2 ^ s + loA < hiB * 2 ^ s + loB) =
      (decide (hiA < hiB) || (decide (hiA = hiB) && decide (loA < loB)))) ∧
    (decide (hiA * 2 ^ s + loA = hiB * 2 ^ s + loB) =
      (decide (hiA = hiB) && decide (loA = loB)))
  constructor
  · by_cases hlt : hiA < hiB
    · have hlt2 : hiA * 2 ^ s + loA < hiB * 2 ^ s + loB := by
        have : (hiA + 1) * 2 ^ s ≤ hiB * 2 ^ s := Nat.mul_le_mul_right _ hlt
        rw [Nat.add_mul, Nat.one_mul] at this; omega
      simp [hlt, hlt2]
    · by_cases heq : hiA = hiB
      · simp [heq]
      · have hgt : hiB < hiA := by omega
        have hgt2 : ¬(hiA * 2 ^ s + loA < hiB * 2 ^ s + loB) := by
          have : (hiB + 1) * 2 ^ s ≤ hiA * 2 ^ s := Nat.mul_le_mul_right _ hgt
          rw [Nat.add_mul, Nat.one_mul] at this; omega
        simp [hlt, heq, hgt2]
  · by_cases heq : hiA = hiB
    · simp [heq]
    · have hne : hiA * 2 ^ s + loA ≠ hiB * 2 ^ s + loB := by
        intro h
        by_cases hlt : hiA < hiB
        · have : (hiA + 1) * 2 ^ s ≤ hiB * 2 ^ s := Nat.mul_le_mul_right _ hlt
          rw [Nat.add_mul, Nat.one_mul] at this; omega
        · have hgt : hiB < hiA := by omega
          have : (hiB + 1) * 2 ^ s ≤ hiA * 2 ^ s := Nat.mul_le_mul_right _ hgt
          rw [Nat.add_mul, Nat.one_mul] at this; omega
      simp [heq, hne]

/-- Exact bit-for-bit denotation of 5-stage parallel-prefix comparator `qParCmp32` (`M12_PAR_LTU`,
`<= std3`): returns `(BitVec.ofBool (a.ult b), BitVec.ofBool (a == b))`. -/
theorem qParCmp32_eq_spec
    (ea eb : QExpr QType.interp QType.interpFn (.bits 32)) :
    (qParCmp32 ea eb).interp =
      (BitVec.ofBool (ea.interp.ult eb.interp), BitVec.ofBool (ea.interp == eb.interp)) := by
  dsimp only [qParCmp32, QEExpr.interp, QExpr.interp, QBinop.interp, QUnop.interp]
  generalize ea.interp = a; generalize eb.interp = b
  let lt0 : BitVec 32 := (~~~a) &&& b
  let eq0 : BitVec 32 := ~~~(a ^^^ b)
  have h0 : ∀ j < 32,
      lt0.getLsbD j = (a.extractLsb' j 1).ult (b.extractLsb' j 1) ∧
      eq0.getLsbD j = (a.extractLsb' j 1 == b.extractLsb' j 1) := by
    intro j hj
    have h1 : ∀ (x y : BitVec 1),
        ((!x.getLsbD 0) && y.getLsbD 0) = x.ult y ∧
        (!(x.getLsbD 0 ^^ y.getLsbD 0)) = (x == y) := by decide
    have hxy := h1 (a.extractLsb' j 1) (b.extractLsb' j 1)
    simpa [lt0, eq0, hj] using hxy
  let lt1 := (qExtractOdd32 (var := QType.interp) (fn := QType.interpFn) (.const lt0)).interp |||
    ((qExtractOdd32 (var := QType.interp) (fn := QType.interpFn) (.const eq0)).interp &&&
     (qExtractEven32 (var := QType.interp) (fn := QType.interpFn) (.const lt0)).interp)
  let eq1 := (qExtractOdd32 (var := QType.interp) (fn := QType.interpFn) (.const eq0)).interp &&&
    (qExtractEven32 (var := QType.interp) (fn := QType.interpFn) (.const eq0)).interp
  have h1 : ∀ j < 16,
      lt1.getLsbD j = (a.extractLsb' (2 * j) 2).ult (b.extractLsb' (2 * j) 2) ∧
      eq1.getLsbD j = (a.extractLsb' (2 * j) 2 == b.extractLsb' (2 * j) 2) := by
    intro j hj
    have hc := bv_slice_cmp_combine a b (2 * j) 1
    have ho := h0 (2 * j + 1) (by omega); have he := h0 (2 * j) (by omega)
    simp only [lt1, eq1, BitVec.getLsbD_or, BitVec.getLsbD_and,
      qExtractOdd32_getLsbD _ j hj, qExtractEven32_getLsbD _ j hj, ho.1, ho.2, he.1, he.2]
    exact ⟨hc.1.symm, hc.2.symm⟩
  let lt2 := (qOdd16 (var := QType.interp) (fn := QType.interpFn) (.var lt1)).interp |||
    ((qOdd16 (var := QType.interp) (fn := QType.interpFn) (.var eq1)).interp &&&
     (qEven16 (var := QType.interp) (fn := QType.interpFn) (.var lt1)).interp)
  let eq2 := (qOdd16 (var := QType.interp) (fn := QType.interpFn) (.var eq1)).interp &&&
    (qEven16 (var := QType.interp) (fn := QType.interpFn) (.var eq1)).interp
  have h2 : ∀ j < 8,
      lt2.getLsbD j = (a.extractLsb' (4 * j) 4).ult (b.extractLsb' (4 * j) 4) ∧
      eq2.getLsbD j = (a.extractLsb' (4 * j) 4 == b.extractLsb' (4 * j) 4) := by
    intro j hj
    have hc := bv_slice_cmp_combine a b (4 * j) 2
    have ho := h1 (2 * j + 1) (by omega); have he := h1 (2 * j) (by omega)
    have h2o : 2 * (2 * j + 1) = 4 * j + 2 := by omega
    have h2e : 2 * (2 * j) = 4 * j := by omega
    rw [h2o] at ho; rw [h2e] at he
    simp only [lt2, eq2, BitVec.getLsbD_or, BitVec.getLsbD_and,
      qOdd16_getLsbD _ j hj, qEven16_getLsbD _ j hj, ho.1, ho.2, he.1, he.2]
    exact ⟨hc.1.symm, hc.2.symm⟩
  let lt3 := (qOdd8 (var := QType.interp) (fn := QType.interpFn) (.var lt2)).interp |||
    ((qOdd8 (var := QType.interp) (fn := QType.interpFn) (.var eq2)).interp &&&
     (qEven8 (var := QType.interp) (fn := QType.interpFn) (.var lt2)).interp)
  let eq3 := (qOdd8 (var := QType.interp) (fn := QType.interpFn) (.var eq2)).interp &&&
    (qEven8 (var := QType.interp) (fn := QType.interpFn) (.var eq2)).interp
  have h3 : ∀ j < 4,
      lt3.getLsbD j = (a.extractLsb' (8 * j) 8).ult (b.extractLsb' (8 * j) 8) ∧
      eq3.getLsbD j = (a.extractLsb' (8 * j) 8 == b.extractLsb' (8 * j) 8) := by
    intro j hj
    have hc := bv_slice_cmp_combine a b (8 * j) 4
    have ho := h2 (2 * j + 1) (by omega); have he := h2 (2 * j) (by omega)
    have h4o : 4 * (2 * j + 1) = 8 * j + 4 := by omega
    have h4e : 4 * (2 * j) = 8 * j := by omega
    rw [h4o] at ho; rw [h4e] at he
    simp only [lt3, eq3, BitVec.getLsbD_or, BitVec.getLsbD_and,
      qOdd8_getLsbD _ j hj, qEven8_getLsbD _ j hj, ho.1, ho.2, he.1, he.2]
    exact ⟨hc.1.symm, hc.2.symm⟩
  let lt4 := (qOdd4 (var := QType.interp) (fn := QType.interpFn) (.var lt3)).interp |||
    ((qOdd4 (var := QType.interp) (fn := QType.interpFn) (.var eq3)).interp &&&
     (qEven4 (var := QType.interp) (fn := QType.interpFn) (.var lt3)).interp)
  let eq4 := (qOdd4 (var := QType.interp) (fn := QType.interpFn) (.var eq3)).interp &&&
    (qEven4 (var := QType.interp) (fn := QType.interpFn) (.var eq3)).interp
  have h4 : ∀ j < 2,
      lt4.getLsbD j = (a.extractLsb' (16 * j) 16).ult (b.extractLsb' (16 * j) 16) ∧
      eq4.getLsbD j = (a.extractLsb' (16 * j) 16 == b.extractLsb' (16 * j) 16) := by
    intro j hj
    have hc := bv_slice_cmp_combine a b (16 * j) 8
    have ho := h3 (2 * j + 1) (by omega); have he := h3 (2 * j) (by omega)
    have h8o : 8 * (2 * j + 1) = 16 * j + 8 := by omega
    have h8e : 8 * (2 * j) = 16 * j := by omega
    rw [h8o] at ho; rw [h8e] at he
    simp only [lt4, eq4, BitVec.getLsbD_or, BitVec.getLsbD_and,
      qOdd4_getLsbD _ j hj, qEven4_getLsbD _ j hj, ho.1, ho.2, he.1, he.2]
    exact ⟨hc.1.symm, hc.2.symm⟩
  have h5 := bv_slice_cmp_combine a b 0 16
  have ha32 : a.extractLsb' 0 32 = a := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
  have hb32 : b.extractLsb' 0 32 = b := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
  rw [ha32, hb32] at h5
  have ho := h4 1 (by omega); have he := h4 0 (by omega)
  simp only [Nat.mul_one, Nat.mul_zero] at ho he
  change (lt4.extractLsb' 1 1 ||| (eq4.extractLsb' 1 1 &&& lt4.extractLsb' 0 1),
          eq4.extractLsb' 1 1 &&& eq4.extractLsb' 0 1) = _
  refine Prod.ext ?_ ?_
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    match i, hi with
    | 0, _ =>
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_ofBool, show 0 < 1 by omega, decide_true, Bool.true_and, Nat.add_zero,
        ho.1, ho.2, he.1, h5.1]
    | _ + 1, hi => omega
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    match i, hi with
    | 0, _ =>
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_extractLsb', BitVec.getLsbD_ofBool,
        show 0 < 1 by omega, decide_true, Bool.true_and, Nat.add_zero, ho.2, he.2, h5.2]
    | _ + 1, hi => omega

private def carryChainW {w : Nat} (a b : BitVec w) (cin : Bool) : Nat → Bool
  | 0 => cin
  | k + 1 =>
    let ck := carryChainW a b cin k
    (a.getLsbD k && b.getLsbD k) || ((a.getLsbD k ^^ b.getLsbD k) && ck)

private theorem carryChainW_div_pow {w : Nat} (a b : BitVec w) (cin : Bool) :
    ∀ k ≤ w,
      (a.toNat % 2 ^ k + b.toNat % 2 ^ k + (if cin then 1 else 0)) / 2 ^ k =
        if carryChainW a b cin k then 1 else 0
  | 0, _ => by cases cin <;> simp [carryChainW, Nat.mod_one]
  | k + 1, hk => by
    have ih := carryChainW_div_pow a b cin k (by omega)
    have hpow : 0 < 2 ^ k := Nat.two_pow_pos k
    have hrem : (a.toNat % 2 ^ k + b.toNat % 2 ^ k + (if cin then 1 else 0)) % 2 ^ k < 2 ^ k :=
      Nat.mod_lt _ hpow
    have hdecomp := Nat.div_add_mod
      (a.toNat % 2 ^ k + b.toNat % 2 ^ k + (if cin then 1 else 0)) (2 ^ k)
    rw [ih] at hdecomp
    rw [nat_mod_pow_succ a.toNat k, nat_mod_pow_succ b.toNat k]
    have ha : a.toNat.testBit k = a.getLsbD k := rfl
    have hb : b.toNat.testBit k = b.getLsbD k := rfl
    rw [ha, hb]
    unfold carryChainW
    generalize a.getLsbD k = ak
    generalize b.getLsbD k = bk
    generalize carryChainW a b cin k = ck at hdecomp ⊢
    have hsum :
        a.toNat % 2 ^ k + (if ak then 2 ^ k else 0) +
          (b.toNat % 2 ^ k + (if bk then 2 ^ k else 0)) + (if cin then 1 else 0) =
        2 ^ k * ((if ak then 1 else 0) + (if bk then 1 else 0) + (if ck then 1 else 0)) +
          (a.toNat % 2 ^ k + b.toNat % 2 ^ k + (if cin then 1 else 0)) % 2 ^ k := by
      cases ak <;> cases bk <;> cases ck <;>
        simp only [↓reduceIte, Bool.false_eq_true, Nat.mul_zero, Nat.mul_one,
          Nat.mul_add] at hdecomp ⊢ <;>
        omega
    rw [hsum, Nat.pow_succ, ← Nat.div_div_eq_div_mul,
        Nat.mul_add_div hpow, Nat.div_eq_of_lt hrem, Nat.add_zero]
    cases ak <;> cases bk <;> cases ck <;> rfl

private theorem bv_add_getLsbD_gen {w : Nat} (hw : 1 ≤ w) (a b : BitVec w) (cin : Bool)
    (k : Nat) (hk : k < w) :
    (a + b + BitVec.ofNat w (if cin then 1 else 0)).getLsbD k =
      ((a.getLsbD k ^^ b.getLsbD k) ^^ carryChainW a b cin k) := by
  have h1mod : 1 % 2 ^ w = 1 := by
    have : 2 ≤ 2 ^ w := Nat.le_self_pow (by omega) 2
    exact Nat.mod_eq_of_lt (by omega)
  have hcinVal : (BitVec.ofNat w (if cin then 1 else 0)).toNat = if cin then 1 else 0 := by
    cases cin <;> simp [h1mod]
  have htot : (a + b + BitVec.ofNat w (if cin then 1 else 0)).toNat =
      (a.toNat + b.toNat + (if cin then 1 else 0)) % 2 ^ w := by
    rw [BitVec.toNat_add, BitVec.toNat_add, hcinVal, Nat.mod_add_mod]
  rw [BitVec.getLsbD, htot]
  have hdiv : ((a.toNat + b.toNat + (if cin then 1 else 0)) % 2 ^ w).testBit k =
      (a.toNat + b.toNat + (if cin then 1 else 0)).testBit k := by
    rw [Nat.testBit_mod_two_pow]; simp [hk]
  rw [hdiv, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm 1, Nat.and_one_is_mod]
  have hpow : 0 < 2 ^ k := Nat.two_pow_pos k
  have hmod1 : (a.toNat + b.toNat + (if cin then 1 else 0)) / 2 ^ k =
      a.toNat / 2 ^ k + b.toNat / 2 ^ k +
      (a.toNat % 2 ^ k + b.toNat % 2 ^ k + (if cin then 1 else 0)) / 2 ^ k := by
    have ha := Nat.div_add_mod a.toNat (2 ^ k)
    have hb := Nat.div_add_mod b.toNat (2 ^ k)
    have hrew : a.toNat + b.toNat + (if cin then 1 else 0) =
        2 ^ k * (a.toNat / 2 ^ k + b.toNat / 2 ^ k) +
        (a.toNat % 2 ^ k + b.toNat % 2 ^ k + (if cin then 1 else 0)) := by
      rw [Nat.mul_add]; omega
    rw [hrew, Nat.mul_add_div hpow]
  rw [hmod1, carryChainW_div_pow a b cin k (by omega)]
  have haBit : (a.toNat / 2 ^ k) % 2 = if a.getLsbD k then 1 else 0 :=
    (nat_testBit_iff_div_mod a.toNat k).symm
  have hbBit : (b.toNat / 2 ^ k) % 2 = if b.getLsbD k then 1 else 0 :=
    (nat_testBit_iff_div_mod b.toNat k).symm
  have hmod2 :
      (a.toNat / 2 ^ k + b.toNat / 2 ^ k +
        (if carryChainW a b cin k then 1 else 0)) % 2 =
      ((a.toNat / 2 ^ k) % 2 + (b.toNat / 2 ^ k) % 2 +
        (if carryChainW a b cin k then 1 else 0)) % 2 := by omega
  rw [hmod2, haBit, hbBit]
  cases a.getLsbD k <;> cases b.getLsbD k <;> cases carryChainW a b cin k <;> rfl

private def allOnesSpan (a : BitVec 32) (j : Nat) : Nat → Bool
  | 0 => true
  | s + 1 => a.getLsbD j && (if j = 0 then true else allOnesSpan a (j - 1) s)

private theorem allOnesSpan_eq_of_lt (a : BitVec 32) :
    ∀ (s1 s2 j : Nat), j < s1 → allOnesSpan a j (s1 + s2) = allOnesSpan a j s1
  | 0, _, _, h => by omega
  | s1 + 1, s2, 0, _ => by
    rw [show s1 + 1 + s2 = (s1 + s2) + 1 by omega]; simp [allOnesSpan]
  | s1 + 1, s2, j + 1, h => by
    rw [show s1 + 1 + s2 = (s1 + s2) + 1 by omega]
    simp only [allOnesSpan, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    rw [allOnesSpan_eq_of_lt a s1 s2 j (by omega)]

private theorem allOnesSpan_combine (a : BitVec 32) :
    ∀ (s1 s2 j : Nat),
      allOnesSpan a j (s1 + s2) =
        (allOnesSpan a j s1 && (if j < s1 then true else allOnesSpan a (j - s1) s2))
  | 0, s2, j => by simp [allOnesSpan]
  | s1 + 1, s2, 0 => by
    rw [show s1 + 1 + s2 = (s1 + s2) + 1 by omega]; simp [allOnesSpan]
  | s1 + 1, s2, j + 1 => by
    rw [show s1 + 1 + s2 = (s1 + s2) + 1 by omega]
    simp only [allOnesSpan, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    rw [allOnesSpan_combine a s1 s2 j, Bool.and_assoc]
    congr 2
    by_cases h : j < s1
    · simp [h, show j + 1 < s1 + 1 by omega]
    · simp [h, show ¬(j + 1 < s1 + 1) by omega, show j + 1 - (s1 + 1) = j - s1 by omega]

private theorem allOnesSpan_eq_carryChainW (a : BitVec 32) :
    ∀ (k : Nat), k < 32 →
      carryChainW a 0#32 true k = (if k = 0 then true else allOnesSpan a (k - 1) 32)
  | 0, _ => rfl
  | k + 1, hk => by
    have ih := allOnesSpan_eq_carryChainW a k (by omega)
    simp only [carryChainW, BitVec.getLsbD_zero, Bool.and_false, Bool.xor_false, Bool.false_or,
      Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    rw [ih]
    cases k with
    | zero =>
      simp only [↓reduceIte, Bool.and_true]
      simp [allOnesSpan]
    | succ k' =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      have h32 : allOnesSpan a (k' + 1) 32 =
          (a.getLsbD (k' + 1) && allOnesSpan a k' 31) := by rfl
      rw [h32]
      exact congrArg (a.getLsbD (k' + 1) && ·) (allOnesSpan_eq_of_lt a 31 1 k' (by omega))

private theorem incStep32_spec (a : BitVec 32) (d : Nat) (hd : 1 ≤ d ∧ d ≤ 16)
    (pv : BitVec 32) (onesD : BitVec d) (hOnes : ∀ i < d, onesD.getLsbD i = true)
    (hInv : ∀ j < 32, pv.getLsbD j = allOnesSpan a j d) :
    let pSh : BitVec 32 := (pv.extractLsb' 0 (32 - d) ++ onesD).cast (by omega)
    ∀ j < 32, (pv &&& pSh).getLsbD j = allOnesSpan a j (d + d) := by
  intro pSh j hj
  rw [allOnesSpan_combine a d d j]
  simp only [BitVec.getLsbD_and, pSh, BitVec.getLsbD_cast, BitVec.getLsbD_append,
    BitVec.getLsbD_extractLsb', hInv j hj]
  by_cases hlt : j < d
  · simp [hlt, hOnes j hlt]
  · simp [hlt, show j - d < 32 - d by omega, hInv (j - d) (by omega)]

/-- Exact bit-for-bit denotation of 5-stage Kogge-Stone incrementer `qParInc32` (`M14_PAR_NEGB`,
`<= std3`): matches `a + 1#32` identically across all 32 bits! -/
theorem qParInc32_eq_spec (ea : QExpr QType.interp QType.interpFn (.bits 32)) :
    (qParInc32 ea).interp = ea.interp + 1#32 := by
  dsimp only [qParInc32, QEExpr.interp, QExpr.interp, QBinop.interp, QUnop.interp]
  generalize ea.interp = a
  have h0 : ∀ j < 32, a.getLsbD j = allOnesSpan a j 1 := by
    intro j _; by_cases hj : j = 0 <;> simp [allOnesSpan, hj]
  have h1 := incStep32_spec a 1 (by omega) a 1#1 (by decide) h0
  have h2 := incStep32_spec a 2 (by omega) _ 3#2 (by decide) h1
  have h4 := incStep32_spec a 4 (by omega) _ 15#4 (by decide) h2
  have h8 := incStep32_spec a 8 (by omega) _ 255#8 (by decide) h4
  have h16 := incStep32_spec a 16 (by omega) _ 65535#16 (by decide) h8
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  have hadd := bv_add_getLsbD_gen (by omega) a 0#32 true k hk
  simp only [BitVec.add_zero, BitVec.getLsbD_zero, Bool.xor_false, ↓reduceIte] at hadd
  change (a ^^^ ((_ : BitVec 32).extractLsb' 0 31 ++ 1#1).cast (Nat.add_comm 31 1)).getLsbD k =
    (a + BitVec.ofNat 32 1).getLsbD k
  rw [hadd, allOnesSpan_eq_carryChainW a k hk]
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_cast, BitVec.getLsbD_append,
    BitVec.getLsbD_extractLsb']
  cases k with
  | zero => simp
  | succ k' =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
      show ¬(k' + 1 < 1) by omega, show k' < 31 by omega, decide_true, Bool.true_and, Nat.zero_add]
    exact congrArg (a.getLsbD (k' + 1) ^^ ·) (h16 k' (by omega))

/-- Shift-in-zero prefix-scan `(gSpan, pSpan)` for unrestricted `p 0` (exact match to Kogge-Stone
stages `d = 1, 2, 4, 8, 16`!). -/
private def gpSpanZ (g p : Nat → Bool) (j : Nat) : Nat → Bool × Bool
  | 0 => (false, true)
  | s + 1 =>
    if j = 0 then (g 0, if s = 0 then p 0 else false)
    else
      let (gL, pL) := gpSpanZ g p (j - 1) s
      (g j || (p j && gL), p j && pL)

private theorem gpSpanZ_snd_false_of_lt (g p : Nat → Bool) :
    ∀ (s j : Nat), j + 1 < s → (gpSpanZ g p j s).2 = false
  | 0, _, h => by omega
  | 1, _, h => by omega
  | s + 2, 0, _ => by simp [gpSpanZ]
  | s + 2, j + 1, h => by
    unfold gpSpanZ
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    rw [gpSpanZ_snd_false_of_lt g p (s + 1) j (by omega), Bool.and_false]

private theorem gpSpanZ_fst_eq_of_lt (g p : Nat → Bool) :
    ∀ (s1 s2 j : Nat), j < s1 → (gpSpanZ g p j (s1 + s2)).1 = (gpSpanZ g p j s1).1
  | 0, _, _, h => by omega
  | s1 + 1, s2, 0, _ => by
    rw [show s1 + 1 + s2 = (s1 + s2) + 1 by omega]; simp [gpSpanZ]
  | s1 + 1, s2, j + 1, h => by
    rw [show s1 + 1 + s2 = (s1 + s2) + 1 by omega]
    simp only [gpSpanZ, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    rw [gpSpanZ_fst_eq_of_lt g p s1 s2 j (by omega)]

private theorem gpSpanZ_combine (g p : Nat → Bool) :
    ∀ (s1 s2 j : Nat), 1 ≤ s2 →
      let (gH, pH) := gpSpanZ g p j s1
      let (gL, pL) := if j < s1 then (false, false) else gpSpanZ g p (j - s1) s2
      (gH || (pH && gL), pH && pL) = gpSpanZ g p j (s1 + s2)
  | 0, s2, j, _ => by simp [gpSpanZ]
  | s1 + 1, s2, 0, hs2 => by
    rw [show s1 + 1 + s2 = (s1 + s2) + 1 by omega]
    have hlt0 : 0 < s1 + 1 := by omega
    simp [gpSpanZ, hlt0]
    intro _ h0; omega
  | s1 + 1, s2, j + 1, hs2 => by
    by_cases hlt : j + 1 < s1 + 1
    · have hf := gpSpanZ_fst_eq_of_lt g p (s1 + 1) s2 (j + 1) hlt
      have hs := gpSpanZ_snd_false_of_lt g p (s1 + 1 + s2) (j + 1) (by omega)
      dsimp only
      simp only [hlt, ↓reduceIte, Bool.and_false, Bool.or_false]
      exact Prod.ext hf.symm hs.symm
    · have hge : ¬(j < s1) := by omega
      have ih := gpSpanZ_combine g p s1 s2 j hs2
      dsimp only at ih ⊢
      simp only [hge, ↓reduceIte] at ih
      simp only [hlt, ↓reduceIte, show j + 1 - (s1 + 1) = j - s1 by omega,
        show s1 + 1 + s2 = (s1 + s2) + 1 by omega, gpSpanZ, Nat.succ_ne_zero, Nat.add_sub_cancel]
      rw [← ih]
      cases gpSpanZ g p j s1; cases gpSpanZ g p (j - s1) s2
      cases g (j + 1) <;> cases p (j + 1) <;> simp [Bool.and_or_distrib_left]

private theorem ksStepZ_spec (w : Nat) (g p : Nat → Bool)
    (d : Nat) (hd : 1 ≤ d ∧ d < w) (gv pv : BitVec w)
    (hInv : ∀ j < w, (gv.getLsbD j, pv.getLsbD j) = gpSpanZ g p j d) :
    let gSh : BitVec w := (gv.extractLsb' 0 (w - d) ++ 0#d).cast (by omega)
    let pSh : BitVec w := (pv.extractLsb' 0 (w - d) ++ 0#d).cast (by omega)
    ∀ j < w, ((gv ||| (pv &&& gSh)).getLsbD j, (pv &&& pSh).getLsbD j) = gpSpanZ g p j (d + d) := by
  intro gSh pSh j hj
  have hcur := hInv j hj
  have hcg : gv.getLsbD j = (gpSpanZ g p j d).1 := congrArg Prod.fst hcur
  have hcp : pv.getLsbD j = (gpSpanZ g p j d).2 := congrArg Prod.snd hcur
  have hcomb := gpSpanZ_combine g p d d j (by omega)
  dsimp only at hcomb
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, gSh, pSh, BitVec.getLsbD_cast,
    BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', BitVec.getLsbD_zero, hcg, hcp]
  by_cases hlt : j < d
  · simp only [hlt, ↓reduceIte, Bool.and_false, Bool.or_false] at hcomb ⊢
    exact hcomb
  · have hsub : j - d < w - d := by omega
    have hprev := hInv (j - d) (by omega)
    have hpg : gv.getLsbD (j - d) = (gpSpanZ g p (j - d) d).1 := congrArg Prod.fst hprev
    have hpp : pv.getLsbD (j - d) = (gpSpanZ g p (j - d) d).2 := congrArg Prod.snd hprev
    simp only [hlt, ↓reduceIte, hsub, decide_true, Bool.true_and, Nat.zero_add, hpg, hpp] at hcomb ⊢
    exact hcomb

private theorem gpSpanZ_eq_carryChainW {w : Nat} (a b : BitVec w) :
    let g := fun j => a.getLsbD j && b.getLsbD j
    let p := fun j => a.getLsbD j ^^ b.getLsbD j
    ∀ (k s : Nat), k < s → (gpSpanZ g p k s).1 = carryChainW a b false (k + 1) := by
  intro g p k s hks
  induction k generalizing s with
  | zero =>
    cases s with
    | zero => omega
    | succ s' => simp [gpSpanZ, g, carryChainW]
  | succ k' ih =>
    cases s with
    | zero => omega
    | succ s' =>
      simp only [gpSpanZ, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      rw [ih s' (by omega)]
      simp [g, p, carryChainW]

private theorem ksAdd_eq_spec_gen (w : Nat) (hw : 17 ≤ w ∧ w ≤ 32) (a b : BitVec w) :
    let p0 := a ^^^ b; let g0 := a &&& b
    let g1 := g0 ||| (p0 &&& (g0.extractLsb' 0 (w - 1) ++ 0#1).cast (by omega))
    let p1 := p0 &&& (p0.extractLsb' 0 (w - 1) ++ 0#1).cast (by omega)
    let g2 := g1 ||| (p1 &&& (g1.extractLsb' 0 (w - 2) ++ 0#2).cast (by omega))
    let p2 := p1 &&& (p1.extractLsb' 0 (w - 2) ++ 0#2).cast (by omega)
    let g3 := g2 ||| (p2 &&& (g2.extractLsb' 0 (w - 4) ++ 0#4).cast (by omega))
    let p3 := p2 &&& (p2.extractLsb' 0 (w - 4) ++ 0#4).cast (by omega)
    let g4 := g3 ||| (p3 &&& (g3.extractLsb' 0 (w - 8) ++ 0#8).cast (by omega))
    let p4 := p3 &&& (p3.extractLsb' 0 (w - 8) ++ 0#8).cast (by omega)
    let g5 := g4 ||| (p4 &&& (g4.extractLsb' 0 (w - 16) ++ 0#16).cast (by omega))
    (p0 ^^^ (g5.extractLsb' 0 (w - 1) ++ 0#1).cast (by omega)) = a + b := by
  intro p0 g0 g1 p1 g2 p2 g3 p3 g4 p4 g5
  let gf : Nat → Bool := fun j => a.getLsbD j && b.getLsbD j
  let pf : Nat → Bool := fun j => a.getLsbD j ^^ b.getLsbD j
  have hS0 : ∀ j < w, (g0.getLsbD j, p0.getLsbD j) = gpSpanZ gf pf j 1 := by
    intro j _; cases j <;> simp [g0, p0, gf, pf, gpSpanZ]
  have hS1 := ksStepZ_spec w gf pf 1 (by omega) g0 p0 hS0
  have hS2 := ksStepZ_spec w gf pf 2 (by omega) g1 p1 hS1
  have hS3 := ksStepZ_spec w gf pf 4 (by omega) g2 p2 hS2
  have hS4 := ksStepZ_spec w gf pf 8 (by omega) g3 p3 hS3
  have hS5 := ksStepZ_spec w gf pf 16 (by omega) g4 p4 hS4
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  have hadd := bv_add_getLsbD_gen (by omega) a b false k hk
  simp only [show BitVec.ofNat w (if false then 1 else 0) = 0#w from rfl, BitVec.add_zero] at hadd
  rw [hadd]
  simp only [BitVec.getLsbD_xor, p0, BitVec.getLsbD_cast, BitVec.getLsbD_append,
    BitVec.getLsbD_extractLsb', BitVec.getLsbD_zero]
  cases k with
  | zero => simp [carryChainW]
  | succ k' =>
    have hgt : ¬(k' + 1 < 1) := by omega
    have hlt : k' < w - 1 := by omega
    simp only [hgt, ↓reduceIte, Nat.add_sub_cancel, hlt, decide_true, Bool.true_and, Nat.zero_add]
    have hg5 : g5.getLsbD k' = (gpSpanZ gf pf k' 32).1 := congrArg Prod.fst (hS5 k' (by omega))
    rw [hg5, gpSpanZ_eq_carryChainW a b k' 32 (by omega)]

/-- Exact bit-for-bit denotation of 5-stage Kogge-Stone 20-bit adder `qParAdd20` (`M17_PAR_PC_ADD`,
`<= std3`). -/
theorem qParAdd20_eq_spec
    (ea eb : QExpr QType.interp QType.interpFn (.bits 20)) :
    (qParAdd20 ea eb).interp = ea.interp + eb.interp := by
  dsimp only [qParAdd20, QEExpr.interp, QExpr.interp, QBinop.interp]
  exact ksAdd_eq_spec_gen 20 (by omega) ea.interp eb.interp

/-- Exact bit-for-bit denotation of 5-stage Kogge-Stone 19-bit adder `qParAdd19` (`M17_PAR_PC_ADD`,
`<= std3`). -/
theorem qParAdd19_eq_spec
    (ea eb : QExpr QType.interp QType.interpFn (.bits 19)) :
    (qParAdd19 ea eb).interp = ea.interp + eb.interp := by
  dsimp only [qParAdd19, QEExpr.interp, QExpr.interp, QBinop.interp]
  exact ksAdd_eq_spec_gen 19 (by omega) ea.interp eb.interp

#assert_std3 qHcAdder36Cin_eq_spec
#assert_std3 qFunnelShr5Mux4_eq_spec
#assert_std3 qClz32Fast_eq_spec
#assert_std3 qCpop32Wallace_eq_spec
#assert_std3 qHcAdder32_eq_spec
#assert_std3 qReadRegBioOneHot_eq_spec
#assert_std3 qReadRegBioOneHot24_eq_spec
#assert_std3 qIsLegalRegFast_eq_spec
#assert_std3 qMux8Bit_eq_spec
#assert_std3 qParCmp32_eq_spec
#assert_std3 qParInc32_eq_spec
#assert_std3 qParAdd20_eq_spec
#assert_std3 qParAdd19_eq_spec

end

end LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.StructuralDatapath
