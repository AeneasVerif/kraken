/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod.ThreeCoreMathNtt
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Core 1/2 Inverse NTT & 3-Core ML-KEM-768 Vector Inner-Product Soundness
(`MlKem3Prod.ThreeCoreMath`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod

open Kraken.RISCV
open LeanQbe.T.Examples.BoringSsl.Ref.MlKem768
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Math

@[expose] public section


private theorem inttPreSpec_eq (ws : List (BitVec 32)) (hlen : ws.length = 128) :
    inttPreSpec ws = inttPreRed ws := by
  let f : List (BitVec 32) → Nat → List (BitVec 32) :=
    fun pa i => pa.set i (bvSwarPl (pa.getD i 0#32) 0x0013afb8#32)
  have hDef : inttPreSpec ws = (List.range 128).foldl f ws :=
    mlkem3_foldl_congr_fn (fun _ _ => rfl) _ _
  have hgo : ∀ (k : Nat), k ≤ 128 →
      ((List.range k).foldl f ws).length = 128 ∧
      ∀ i < 128, ((List.range k).foldl f ws).getD i 0#32 =
        if i < k then swarPlantard32 (ws.getD i 0#32) c0ZOne else ws.getD i 0#32 := by
    intro k hk
    induction k with
    | zero => exact ⟨hlen, fun _ _ => by simp⟩
    | succ m ih =>
      obtain ⟨hL, hG⟩ := ih (by omega)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      refine ⟨by change (((List.range m).foldl f ws).set m _).length = 128
                 rw [List.length_set, hL], fun i hi => ?_⟩
      change (((List.range m).foldl f ws).set m _).getD i 0#32 = _
      rw [mlkem3_list_getD_set _ m i _ 0#32 (by omega)]
      by_cases him : i = m
      · subst him
        rw [ite_eq_left rfl, ite_eq_left (by omega), hG i hi, ite_eq_right (by omega),
            bvSwarPl_eq_swarPlantard32]
        rfl
      · rw [ite_eq_right him, hG i hi]
        have hiff : (i < m + 1) ↔ (i < m) := by omega
        simp only [hiff]
  obtain ⟨hL, hG⟩ := hgo 128 (Nat.le_refl _)
  rw [hDef]
  refine mlkem3_list_eq_of_len_getD 0#32 (by rw [hL, inttPreRed_length]) fun i hi => ?_
  have hi128 : i < 128 := by
    rw [hL] at hi
    exact hi
  rw [hG i hi128, ite_eq_left hi128]
  simp only [inttPreRed, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hi128, Option.map_some, Option.getD_some]

private theorem inttGsBlockSpec_getD (base wLen : Nat) (bias zu : BitVec 32)
    (pa : List (BitVec 32)) (hL : pa.length = 128) (hb : base + 2 * wLen ≤ 128) :
    (inttGsBlockSpec base wLen bias zu pa).length = 128 ∧
    ∀ i < 128, (inttGsBlockSpec base wLen bias zu pa).getD i 0#32 =
      if base ≤ i ∧ i < base + wLen then
        (swarGsBfly (pa.getD i 0#32) (pa.getD (i + wLen) 0#32) bias zu).1
      else if base + wLen ≤ i ∧ i < base + 2 * wLen then
        (swarGsBfly (pa.getD (i - wLen) 0#32) (pa.getD i 0#32) bias zu).2
      else pa.getD i 0#32 := by
  let f : List (BitVec 32) → Nat → List (BitVec 32) := fun p j =>
    let a := p.getD (base + j) 0#32
    let b := p.getD (base + wLen + j) 0#32
    let (a', b') := swarGs a b bias zu
    (p.set (base + j) a').set (base + wLen + j) b'
  have hDef : inttGsBlockSpec base wLen bias zu pa = (List.range wLen).foldl f pa :=
    mlkem3_foldl_congr_fn (fun _ _ => rfl) _ _
  have hgo : ∀ (k : Nat), k ≤ wLen →
      ((List.range k).foldl f pa).length = 128 ∧
      ∀ i < 128, ((List.range k).foldl f pa).getD i 0#32 =
        if base ≤ i ∧ i < base + k then
          (swarGsBfly (pa.getD i 0#32) (pa.getD (i + wLen) 0#32) bias zu).1
        else if base + wLen ≤ i ∧ i < base + wLen + k then
          (swarGsBfly (pa.getD (i - wLen) 0#32) (pa.getD i 0#32) bias zu).2
        else pa.getD i 0#32 := by
    intro k hk
    induction k with
    | zero =>
      exact ⟨hL, fun i _ => by
        simp only [List.range_zero, List.foldl_nil, Nat.add_zero]
        rw [ite_eq_right (by omega), ite_eq_right (by omega)]⟩
    | succ m ih =>
      obtain ⟨hLr, hGr⟩ := ih (by omega)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      refine ⟨by change ((((List.range m).foldl f pa).set _ _).set _ _).length = 128
                 rw [List.length_set, List.length_set, hLr], fun i hi => ?_⟩
      change ((((List.range m).foldl f pa).set (base + m) _).set
          (base + wLen + m) _).getD i 0#32 = _
      rw [mlkem3_list_getD_set _ (base + wLen + m) i _ 0#32 (by
          rw [List.length_set, hLr]
          omega),
          mlkem3_list_getD_set _ (base + m) i _ 0#32 (by omega)]
      have hA : ((List.range m).foldl f pa).getD (base + m) 0#32 =
          pa.getD (base + m) 0#32 := by
        rw [hGr (base + m) (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      have hB : ((List.range m).foldl f pa).getD (base + wLen + m) 0#32 =
          pa.getD (base + wLen + m) 0#32 := by
        rw [hGr (base + wLen + m) (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      by_cases hhi : i = base + wLen + m
      · subst hhi
        rw [ite_eq_left rfl, ite_eq_right (by omega), ite_eq_left (by omega), hA, hB,
            show base + wLen + m - wLen = base + m by omega]
        simp only [swarGsBfly, bvSwarPl_eq_swarPlantard32]
      · rw [ite_eq_right hhi]
        by_cases hlo : i = base + m
        · subst hlo
          rw [ite_eq_left rfl, ite_eq_left (by omega), hA, hB,
              show base + m + wLen = base + wLen + m by omega]
          rfl
        · rw [ite_eq_right hlo, hGr i hi]
          have c1 : (base ≤ i ∧ i < base + (m + 1)) ↔ (base ≤ i ∧ i < base + m) := by omega
          have c2 : (base + wLen ≤ i ∧ i < base + wLen + (m + 1)) ↔
              (base + wLen ≤ i ∧ i < base + wLen + m) := by omega
          simp only [c1, c2]
  rw [hDef]
  simpa [show base + wLen + wLen = base + 2 * wLen by omega] using hgo wLen (Nat.le_refl _)

private theorem inttGsLayerSpec_eq (wLen step biasK : Nat) (bias : BitVec 32)
    (ws : List (BitVec 32)) (hlen : ws.length = 128)
    (hw : wLen > 0) (hprod : 2 * wLen * step = 128) (hstep : 2 * step ≤ 128)
    (hbias : bias = swarBiasWord biasK) :
    inttGsLayerSpec wLen step (2 * step - 1) bias ws = swarGsLayer ws step wLen biasK := by
  let f : List (BitVec 32) → Nat → List (BitVec 32) := fun pa blk =>
    inttGsBlockSpec (2 * wLen * blk) wLen bias (nttZu (2 * step - 1 - blk)) pa
  have hDef : inttGsLayerSpec wLen step (2 * step - 1) bias ws = (List.range step).foldl f ws :=
    mlkem3_foldl_congr_fn (fun _ _ => rfl) _ _
  have hgo : ∀ (k : Nat), k ≤ step →
      ((List.range k).foldl f ws).length = 128 ∧
      ∀ i < 128, ((List.range k).foldl f ws).getD i 0#32 =
        if i / (2 * wLen) < k then (swarGsLayer ws step wLen biasK).getD i 0#32
        else ws.getD i 0#32 := by
    intro k hk
    induction k with
    | zero => exact ⟨hlen, fun _ _ => by simp⟩
    | succ m ih =>
      obtain ⟨hL, hG⟩ := ih (by omega)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hBnd : 2 * wLen * m + 2 * wLen ≤ 128 := by
        have h1 : 2 * wLen * m + 2 * wLen = 2 * wLen * (m + 1) := by rw [Nat.mul_succ]
        have h2 : 2 * wLen * (m + 1) ≤ 2 * wLen * step := Nat.mul_le_mul_left _ hk
        omega
      obtain ⟨hL', hBlk⟩ := inttGsBlockSpec_getD (2 * wLen * m) wLen bias
        (nttZu (2 * step - 1 - m)) ((List.range m).foldl f ws) hL hBnd
      refine ⟨hL', fun i hi => ?_⟩
      change (inttGsBlockSpec (2 * wLen * m) wLen bias (nttZu (2 * step - 1 - m))
        ((List.range m).foldl f ws)).getD i 0#32 = _
      rw [hBlk i hi]
      by_cases hm : i / (2 * wLen) = m
      · have hdm := Nat.div_add_mod i (2 * wLen)
        rw [hm] at hdm
        have hmlt := Nat.mod_lt i (by omega : 0 < 2 * wLen)
        have hRange : 2 * wLen * m ≤ i ∧ i < 2 * wLen * m + 2 * wLen := by omega
        have hEqMod : i % (2 * wLen) = i - 2 * wLen * m := by omega
        rw [ite_eq_left (by omega : i / (2 * wLen) < m + 1),
            nttZu_eq_zZu (2 * step - 1 - m) (by omega)]
        by_cases hpos : i % (2 * wLen) < wLen
        · have hdivPlus : (i + wLen) / (2 * wLen) = m := by
            have hq : i + wLen = (2 * wLen) * m + (i % (2 * wLen) + wLen) := by omega
            rw [hq, Nat.mul_add_div (by omega : 0 < 2 * wLen),
                Nat.div_eq_of_lt (by omega), Nat.add_zero]
          rw [ite_eq_left (by omega : 2 * wLen * m ≤ i ∧ i < 2 * wLen * m + wLen),
              hG i hi, ite_eq_right (by omega),
              hG (i + wLen) (by omega), ite_eq_right (by omega)]
          simp only [swarGsLayer, List.getD_eq_getElem?_getD, List.getElem?_map,
            List.getElem?_range hi, Option.map_some, Option.getD_some, hm,
            ite_eq_left hpos, ← hbias]
        · have hdivMinus : (i - wLen) / (2 * wLen) = m := by
            have hq : i - wLen = (2 * wLen) * m + (i % (2 * wLen) - wLen) := by omega
            rw [hq, Nat.mul_add_div (by omega : 0 < 2 * wLen),
                Nat.div_eq_of_lt (by omega), Nat.add_zero]
          rw [ite_eq_right (by omega : ¬(2 * wLen * m ≤ i ∧ i < 2 * wLen * m + wLen)),
              ite_eq_left (by omega : 2 * wLen * m + wLen ≤ i ∧ i < 2 * wLen * m + 2 * wLen),
              hG (i - wLen) (by omega), ite_eq_right (by omega),
              hG i hi, ite_eq_right (by omega)]
          simp only [swarGsLayer, List.getD_eq_getElem?_getD, List.getElem?_map,
            List.getElem?_range hi, Option.map_some, Option.getD_some, hm,
            ite_eq_right hpos, ← hbias]
      · have hOut : ¬(2 * wLen * m ≤ i ∧ i < 2 * wLen * m + 2 * wLen) := by
          intro ⟨h1, h2⟩
          apply hm
          have hq : i = (2 * wLen) * m + (i - 2 * wLen * m) := by omega
          have hr : i - 2 * wLen * m < 2 * wLen := by omega
          rw [hq, Nat.mul_add_div (by omega : 0 < 2 * wLen), Nat.div_eq_of_lt hr, Nat.add_zero]
        rw [ite_eq_right (by omega), ite_eq_right (by omega), hG i hi]
        have hiff : (i / (2 * wLen) < m + 1) ↔ (i / (2 * wLen) < m) := by omega
        simp only [hiff]
  obtain ⟨hL, hG⟩ := hgo step (Nat.le_refl _)
  rw [hDef]
  refine mlkem3_list_eq_of_len_getD 0#32 (by
      rw [hL, swarGsLayer]
      simp) fun i hi => ?_
  have hi128 : i < 128 := by
    rw [hL] at hi
    exact hi
  rw [hG i hi128, ite_eq_left (Nat.div_lt_of_lt_mul (by omega))]

private theorem inttMid8Spec_eq (ws : List (BitVec 32)) (hlen : ws.length = 128) :
    inttMid8Spec ws = inttMid8 ws := by
  let f : List (BitVec 32) → Nat → List (BitVec 32) := fun pa b =>
    let pa1 := pa.set (16 * b) (bvSwarPl (pa.getD (16 * b) 0#32) 0x0013afb8#32)
    pa1.set (16 * b + 1) (bvSwarPl (pa1.getD (16 * b + 1) 0#32) 0x0013afb8#32)
  have hDef : inttMid8Spec ws = (List.range 8).foldl f ws :=
    mlkem3_foldl_congr_fn (fun _ _ => rfl) _ _
  have hgo : ∀ (k : Nat), k ≤ 8 →
      ((List.range k).foldl f ws).length = 128 ∧
      ∀ i < 128, ((List.range k).foldl f ws).getD i 0#32 =
        if i / 16 < k ∧ i % 16 < 2 then swarPlantard32 (ws.getD i 0#32) c0ZOne
        else ws.getD i 0#32 := by
    intro k hk
    induction k with
    | zero => exact ⟨hlen, fun _ _ => by simp⟩
    | succ m ih =>
      obtain ⟨hL, hG⟩ := ih (by omega)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      refine ⟨by change ((((List.range m).foldl f ws).set _ _).set _ _).length = 128
                 rw [List.length_set, List.length_set, hL], fun i hi => ?_⟩
      change ((((List.range m).foldl f ws).set (16 * m) _).set (16 * m + 1) _).getD i 0#32 = _
      rw [mlkem3_list_getD_set _ (16 * m + 1) i _ 0#32 (by
          rw [List.length_set, hL]
          omega),
          mlkem3_list_getD_set _ (16 * m) i _ 0#32 (by omega)]
      by_cases h1 : i = 16 * m + 1
      · subst h1
        rw [ite_eq_left rfl, ite_eq_left (by omega),
            mlkem3_list_getD_set_ne _ _ _ (by omega) (by omega),
            hG (16 * m + 1) hi, ite_eq_right (by omega), bvSwarPl_eq_swarPlantard32]
        rfl
      · rw [ite_eq_right h1]
        by_cases h0 : i = 16 * m
        · subst h0
          rw [ite_eq_left rfl, ite_eq_left (by omega), hG (16 * m) hi, ite_eq_right (by omega),
              bvSwarPl_eq_swarPlantard32]
          rfl
        · rw [ite_eq_right h0, hG i hi]
          have hiff : (i / 16 < m + 1 ∧ i % 16 < 2) ↔ (i / 16 < m ∧ i % 16 < 2) := by omega
          simp only [hiff]
  obtain ⟨hL, hG⟩ := hgo 8 (Nat.le_refl _)
  rw [hDef]
  refine mlkem3_list_eq_of_len_getD 0#32 (by rw [hL, inttMid8_length]) fun i hi => ?_
  have hi128 : i < 128 := by
    rw [hL] at hi
    exact hi
  rw [hG i hi128]
  have hlt8 : i / 16 < 8 := by omega
  simp only [inttMid8, hlt8, true_and, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hi128, Option.map_some, Option.getD_some]

private theorem bvPlantardU_eq_rvMulhu (a zu : BitVec 32) :
    bvPlantardU a zu = rvMulhu (a * zu) c0Q := by
  unfold bvPlantardU rvMulhu c0Q
  rfl

private theorem inttPass2Spec_eq (ws : List (BitVec 32)) (hlen : ws.length = 128) :
    inttPass2Spec ws = inttL6Words ws := by
  have hStepHalf : ∀ (u v : BitVec 16),
      ((bvPlantardU (u.zeroExtend 32 + v.zeroExtend 32) 0x912fe8a0#32).setWidth 16,
       (bvPlantardU (v.zeroExtend 32 + (BitVec.ofNat 32 mlkemQ <<< 4) - u.zeroExtend 32)
         0x94921c26#32).setWidth 16) =
      inttL6Half u v := fun u v => by
    simp only [inttL6Half, bvPlantardU_eq_rvMulhu, c0ZScale1888, c0ZZ0Scale1888, c0Q, mlkemQ]
  let f : List (BitVec 32) → Nat → List (BitVec 32) := fun pa i =>
    let a := (getPolyHalf pa i).zeroExtend 32
    let b := (getPolyHalf pa (i + 128)).zeroExtend 32
    let lo := (bvPlantardU (a + b) 0x912fe8a0#32).setWidth 16
    let hi := (bvPlantardU (b + (BitVec.ofNat 32 mlkemQ <<< 4) - a) 0x94921c26#32).setWidth 16
    setPolyHalf (setPolyHalf pa i lo) (i + 128) hi
  have hDef : inttPass2Spec ws = (List.range 128).foldl f ws :=
    mlkem3_foldl_congr_fn (fun _ _ => rfl) _ _
  have hGetSet : ∀ (pa : List (BitVec 32)) (p q : Nat) (v : BitVec 16),
      pa.length = 128 → p < 256 → q < 256 →
      getPolyHalf (setPolyHalf pa p v) q = if q = p then v else getPolyHalf pa q := by
    intro pa p q v hpaL hp hq
    unfold getPolyHalf setPolyHalf
    rw [mlkem3_list_getD_set _ (p / 2) (q / 2) _ 0#32 (by omega)]
    by_cases hdiv : q / 2 = p / 2
    · rw [ite_eq_left hdiv]
      by_cases hp0 : p % 2 = 0 <;> by_cases hq0 : q % 2 = 0
      · have hqp : q = p := by omega
        simp only [hp0, ↓reduceIte, hqp]
        wnf_omega
      · have hne : q ≠ p := by omega
        simp only [hp0, hq0, ↓reduceIte, hne, hdiv]
        wnf_omega
      · have hne : q ≠ p := by omega
        simp only [hp0, hq0, ↓reduceIte, hne, hdiv]
        wnf_omega
      · have hqp : q = p := by omega
        simp only [hp0, ↓reduceIte, hqp]
        wnf_omega
    · have hne : q ≠ p := fun he => hdiv (congrArg (· / 2) he)
      rw [ite_eq_right hdiv, ite_eq_right hne]
  have hgo : ∀ (k : Nat), k ≤ 128 →
      ((List.range k).foldl f ws).length = 128 ∧
      ∀ j < 256, getPolyHalf ((List.range k).foldl f ws) j =
        if j < k then (inttL6Half (getPolyHalf ws j) (getPolyHalf ws (j + 128))).1
        else if 128 ≤ j ∧ j < 128 + k then
          (inttL6Half (getPolyHalf ws (j - 128)) (getPolyHalf ws j)).2
        else getPolyHalf ws j := by
    intro k hk
    induction k with
    | zero =>
      exact ⟨hlen, fun _ _ => by
        simp only [List.range_zero, List.foldl_nil, Nat.add_zero]
        rw [ite_eq_right (by omega), ite_eq_right (by omega)]⟩
    | succ m ih =>
      obtain ⟨hL, hG⟩ := ih (by omega)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hL1 : ∀ x, (setPolyHalf ((List.range m).foldl f ws) m x).length = 128 :=
        fun _ => by
          unfold setPolyHalf
          rw [List.length_set, hL]
      refine ⟨by change (setPolyHalf (setPolyHalf _ m _) (m + 128) _).length = 128
                 unfold setPolyHalf
                 rw [List.length_set, List.length_set, hL], fun j hj => ?_⟩
      change getPolyHalf (setPolyHalf
          (setPolyHalf ((List.range m).foldl f ws) m _) (m + 128) _) j = _
      rw [hGetSet _ (m + 128) j _ (hL1 _) (by omega) hj, hGetSet _ m j _ hL (by omega) hj]
      have hA : getPolyHalf ((List.range m).foldl f ws) m = getPolyHalf ws m := by
        rw [hG m (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      have hB : getPolyHalf ((List.range m).foldl f ws) (m + 128) =
          getPolyHalf ws (m + 128) := by
        rw [hG (m + 128) (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      have hSH := hStepHalf (getPolyHalf ws m) (getPolyHalf ws (m + 128))
      by_cases hhi : j = m + 128
      · subst hhi
        rw [ite_eq_left rfl, ite_eq_right (by omega), ite_eq_left (by omega), hA, hB]
        simpa [show m + 128 - 128 = m by omega] using congrArg Prod.snd hSH
      · rw [ite_eq_right hhi]
        by_cases hlo : j = m
        · subst hlo
          rw [ite_eq_left rfl, ite_eq_left (by omega), hA, hB]
          exact congrArg Prod.fst hSH
        · rw [ite_eq_right hlo, hG j hj]
          have c1 : (j < m + 1) ↔ (j < m) := by omega
          have c2 : (128 ≤ j ∧ j < 128 + (m + 1)) ↔ (128 ≤ j ∧ j < 128 + m) := by omega
          simp only [c1, c2]
  obtain ⟨hL, hG⟩ := hgo 128 (Nat.le_refl _)
  rw [hDef]
  refine mlkem3_list_eq_of_len_getD 0#32 (by rw [hL, inttL6Words_length]) fun i hi => ?_
  have hi128 : i < 128 := by
    rw [hL] at hi
    exact hi
  have hLo := hG (2 * i) (by omega)
  have hHi := hG (2 * i + 1) (by omega)
  have hRec : ∀ w : BitVec 32,
      ((w.extractLsb' 16 16).zeroExtend 32 <<< 16) ||| (w.extractLsb' 0 16).zeroExtend 32 = w := by
    intro w
    wnf_omega
  have hLoEq : getPolyHalf ((List.range 128).foldl f ws) (2 * i) =
      (((List.range 128).foldl f ws).getD i 0#32).extractLsb' 0 16 := by
    unfold getPolyHalf
    simp [show 2 * i / 2 = i by omega]
  have hHiEq : getPolyHalf ((List.range 128).foldl f ws) (2 * i + 1) =
      (((List.range 128).foldl f ws).getD i 0#32).extractLsb' 16 16 := by
    unfold getPolyHalf
    simp [show (2 * i + 1) / 2 = i by omega]
  have hSetW : ∀ w : BitVec 32, w.extractLsb' 0 16 = w.setWidth 16 ∧
      w.extractLsb' 16 16 = (w >>> 16).setWidth 16 := fun w => ⟨by wnf_omega, by wnf_omega⟩
  rw [← hRec (((List.range 128).foldl f ws).getD i 0#32), ← hLoEq, ← hHiEq, hLo, hHi]
  simp only [inttL6Words, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi128,
    Option.map_some, Option.getD_some]
  have hGPEven : ∀ k, getPolyHalf ws (2 * k) = (ws.getD k 0#32).setWidth 16 := fun k => by
    unfold getPolyHalf
    rw [ite_eq_left (by omega), show 2 * k / 2 = k by omega, (hSetW _).1]
  have hGPOdd : ∀ k, getPolyHalf ws (2 * k + 1) =
      ((ws.getD k 0#32) >>> 16).setWidth 16 := fun k => by
    unfold getPolyHalf
    rw [ite_eq_right (by omega), show (2 * k + 1) / 2 = k by omega, (hSetW _).2]
  by_cases hi64 : i < 64
  · rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left hi64,
        show 2 * i + 128 = 2 * (i + 64) by omega, show 2 * i + 1 + 128 = 2 * (i + 64) + 1 by omega,
        hGPEven i, hGPEven (i + 64), hGPOdd i, hGPOdd (i + 64)]
    simp only [List.getD_eq_getElem?_getD]
  · rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega),
        ite_eq_left (by omega), ite_eq_right hi64,
        show 2 * i - 128 = 2 * (i - 64) by omega, show 2 * i + 1 - 128 = 2 * (i - 64) + 1 by omega,
        hGPEven (i - 64), hGPEven i, hGPOdd (i - 64), hGPOdd i]
    simp only [List.getD_eq_getElem?_getD]

/-- **Core 1/2 Inverse NTT = Core 0 Inverse NTT (`fwInttPolyA_eq_fwInttWords`):**
bit-exact equality on any 128-word SWAR polynomial buffer! -/
theorem fwInttPolyA_eq_fwInttWords (ws : List (BitVec 32)) (hlen : ws.length = 128) :
    fwInttPolyA ws = fwInttWords ws := by
  unfold fwInttPolyA fwInttWords
  dsimp only
  have hlenGs : ∀ (w : List (BitVec 32)) s o b, (swarGsLayer w s o b).length = 128 := by
    intros
    simp [swarGsLayer]
  rw [inttPreSpec_eq ws hlen,
      inttGsLayerSpec_eq 1 64 1 _ _ (inttPreRed_length ws) (by omega) (by omega) (by omega)
        (by decide),
      inttGsLayerSpec_eq 2 32 2 _ _ (hlenGs ..) (by omega) (by omega) (by omega) (by decide),
      inttGsLayerSpec_eq 4 16 4 _ _ (hlenGs ..) (by omega) (by omega) (by omega) (by decide),
      inttGsLayerSpec_eq 8 8 8 _ _ (hlenGs ..) (by omega) (by omega) (by omega) (by decide),
      inttMid8Spec_eq _ (hlenGs ..),
      inttGsLayerSpec_eq 16 4 4 _ _ (inttMid8_length _) (by omega) (by omega) (by omega)
        (by decide),
      inttGsLayerSpec_eq 32 2 8 _ _ (hlenGs ..) (by omega) (by omega) (by omega) (by decide),
      inttPass2Spec_eq _ (hlenGs ..)]

/-! ## 3. 3-Core ML-KEM-768 Vector Inner-Product (`vecInnerProdNTT`) & Ring-Sum Soundness -/

/-- Pack 128 per-pair `bvBmPairProd` SWAR words for two 256-coeff polynomials `a, b`. -/
noncomputable def swarBmPolyWords (a b : Poly) : List (BitVec 32) :=
  (List.range 128).map fun i =>
    bvBmPairProd i
      (BitVec.ofNat 32 (a.getD (2 * i) 0))
      (BitVec.ofNat 32 (a.getD (2 * i + 1) 0))
      (BitVec.ofNat 32 (b.getD (2 * i) 0))
      (BitVec.ofNat 32 (b.getD (2 * i + 1) 0))

theorem swarBmPolyWords_length (a b : Poly) : (swarBmPolyWords a b).length = 128 := by
  simp [swarBmPolyWords]

private theorem swarBmPolyWords_lanes (a b : Poly)
    (ha : ∀ c ∈ a, c < 4096) (hb : ∀ c ∈ b, c < 4096) (i : Nat) (hi : i < 128) :
    let w := (swarBmPolyWords a b).getD i 0#32
    let bc := baseCaseMultiply (a.getD (2 * i) 0) (a.getD (2 * i + 1) 0)
      (b.getD (2 * i) 0) (b.getD (2 * i + 1) 0) (modRoot i)
    (w.extractLsb' 0 16).toNat < mlkemQ ∧
    (w.extractLsb' 16 16).toNat < mlkemQ ∧
    (w.extractLsb' 0 16).toNat = (bc.1 * mlkemNegInvPow32) % mlkemQ ∧
    (w.extractLsb' 16 16).toNat = (bc.2 * mlkemNegInvPow32) % mlkemQ := by
  have getD_lt : ∀ (l : Poly) (k : Nat), (∀ c ∈ l, c < 4096) → l.getD k 0 < 4096 := fun l k hl => by
    by_cases hk : k < l.length
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
      exact hl _ (List.getElem_mem hk)
    · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hk)]
  have ha0 := getD_lt a (2 * i) ha
  have ha1 := getD_lt a (2 * i + 1) ha
  have hb0 := getD_lt b (2 * i) hb
  have hb1 := getD_lt b (2 * i + 1) hb
  have hn : ∀ x < 4096, (BitVec.ofNat 32 x).toNat = x := fun x hx => by
    simp only [BitVec.toNat_ofNat]
    omega
  have hsp := bvBmPairProd_spec i hi
    (BitVec.ofNat 32 (a.getD (2 * i) 0)) (BitVec.ofNat 32 (a.getD (2 * i + 1) 0))
    (BitVec.ofNat 32 (b.getD (2 * i) 0)) (BitVec.ofNat 32 (b.getD (2 * i + 1) 0))
    (by
        rw [hn _ ha0]
        exact ha0) (by
            rw [hn _ ha1]
            exact ha1)
    (by
        rw [hn _ hb0]
        omega) (by
            rw [hn _ hb1]
            omega)
  have hw : (swarBmPolyWords a b).getD i 0#32 =
      bvBmPairProd i (BitVec.ofNat 32 (a.getD (2 * i) 0))
        (BitVec.ofNat 32 (a.getD (2 * i + 1) 0))
        (BitVec.ofNat 32 (b.getD (2 * i) 0)) (BitVec.ofNat 32 (b.getD (2 * i + 1) 0)) := by
    simp only [swarBmPolyWords, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range hi, Option.map_some, Option.getD_some]
  dsimp only
  rw [hw]
  rw [hn _ ha0, hn _ ha1, hn _ hb0, hn _ hb1] at hsp
  exact ⟨hsp.2.2.1, hsp.2.2.2, hsp.1, hsp.2.1⟩

private theorem words32Add3_lanes (w0 w1 w2 : BitVec 32)
    (h0l : (w0.extractLsb' 0 16).toNat < mlkemQ) (h0h : (w0.extractLsb' 16 16).toNat < mlkemQ)
    (h1l : (w1.extractLsb' 0 16).toNat < mlkemQ) (h1h : (w1.extractLsb' 16 16).toNat < mlkemQ)
    (h2l : (w2.extractLsb' 0 16).toNat < mlkemQ) (h2h : (w2.extractLsb' 16 16).toNat < mlkemQ) :
    (((w0 + w1 + w2).extractLsb' 0 16).toNat) =
      (w0.extractLsb' 0 16).toNat + (w1.extractLsb' 0 16).toNat + (w2.extractLsb' 0 16).toNat ∧
    (((w0 + w1 + w2).extractLsb' 16 16).toNat) =
      (w0.extractLsb' 16 16).toNat + (w1.extractLsb' 16 16).toNat +
        (w2.extractLsb' 16 16).toNat := by
  unfold mlkemQ at *
  constructor <;> wnf_omega

private theorem multiplyNTTs_getD (a b : Poly) (j : Nat) (hj : j < 256) :
    (multiplyNTTs a b).getD j 0 =
      let bc := baseCaseMultiply (a.getD (2 * (j / 2)) 0) (a.getD (2 * (j / 2) + 1) 0)
        (b.getD (2 * (j / 2)) 0) (b.getD (2 * (j / 2) + 1) 0) (modRoot (j / 2))
      if j % 2 = 0 then bc.1 else bc.2 := by
  have hflat : ∀ (n : Nat) (f : Nat → Nat × Nat) (k : Nat) (_hk : k < 2 * n),
      (((List.range n).map fun i => [(f i).1, (f i).2]).flatten).getD k 0 =
        if k % 2 = 0 then (f (k / 2)).1 else (f (k / 2)).2 := by
    intro n f
    induction n with
    | zero =>
      intro _ hk
      omega
    | succ m ih =>
      intro k hk
      rw [List.range_succ, List.map_append, List.map_singleton, List.flatten_append,
          List.flatten_singleton]
      have hlen : (((List.range m).map fun i => [(f i).1, (f i).2]).flatten).length = 2 * m := by
        clear ih hk k
        induction m with
        | zero => rfl
        | succ r ihr =>
          rw [List.range_succ, List.map_append, List.map_singleton, List.flatten_append,
              List.flatten_singleton, List.length_append, ihr]
          simp
          omega
      by_cases hlt : k < 2 * m
      · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
            ← List.getD_eq_getElem?_getD]
        exact ih k hlt
      · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen]
        have hkm : k / 2 = m := by omega
        by_cases hp : k % 2 = 0
        · have hk0 : k - 2 * m = 0 := by omega
          simp [hk0, hp, hkm]
        · have hk1 : k - 2 * m = 1 := by omega
          simp [hk1, hp, hkm]
  exact hflat 128 (fun i => baseCaseMultiply (a.getD (2 * i) 0) (a.getD (2 * i + 1) 0)
    (b.getD (2 * i) 0) (b.getD (2 * i + 1) 0) (modRoot i)) j hj

private theorem vecInnerProdNTT_len_getD (u v : PolyVec) :
    (vecInnerProdNTT u v).length = 256 ∧
    ∀ j < 256, (vecInnerProdNTT u v).getD j 0 =
      ((multiplyNTTs (u.getD 0 polyZero) (v.getD 0 polyZero)).getD j 0 +
       (multiplyNTTs (u.getD 1 polyZero) (v.getD 1 polyZero)).getD j 0 +
       (multiplyNTTs (u.getD 2 polyZero) (v.getD 2 polyZero)).getD j 0) % mlkemQ := by
  have hAddLen : ∀ a b, (polyAdd a b).length = 256 := fun _ _ => by simp [polyAdd, mlkemN]
  have hAddGet : ∀ a b j, j < 256 →
      (polyAdd a b).getD j 0 = (a.getD j 0 + b.getD j 0) % mlkemQ := fun a b j hj => by
    simp only [polyAdd, mlkemN, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range hj, Option.map_some, Option.getD_some]
  have hZGet : ∀ j < 256, polyZero.getD j 0 = 0 := fun j hj => by
    simp only [polyZero, mlkemN, List.getD_eq_getElem?_getD, List.getElem?_replicate,
      ite_eq_left hj, Option.getD_some]
  have hunf : vecInnerProdNTT u v =
      polyAdd (polyAdd (polyAdd polyZero (multiplyNTTs (u.getD 0 polyZero) (v.getD 0 polyZero)))
        (multiplyNTTs (u.getD 1 polyZero) (v.getD 1 polyZero)))
        (multiplyNTTs (u.getD 2 polyZero) (v.getD 2 polyZero)) := by
    unfold vecInnerProdNTT
    rw [show List.range mlkemK = [0, 1, 2] by decide]
    rfl
  rw [hunf]
  refine ⟨hAddLen _ _, fun j hj => ?_⟩
  rw [hAddGet _ _ j hj, hAddGet _ _ j hj, hAddGet _ _ j hj, hZGet j hj, Nat.zero_add]
  have hMod3 : ∀ a b c q : Nat, ((a % q + b) % q + c) % q = (a + b + c) % q := fun a b c q => by
    simp [Nat.add_mod]
  exact hMod3 _ _ _ _

/-- **3-Core ML-KEM-768 Ring-Sum + INTT Algebraic Soundness (`mlkem3_vecInnerProd_intt_sound`):**
When Cores `0, 1, 2` compute the 3 componentwise `1400`-scaled SWAR basemul products
`p_i = swarBmPolyWords u[i] v[i]` (`i ∈ {0, 1, 2}`), and `ring_sum_intt3` (`CMD 11`) sums them
across the 3-core ring (`words32Add (words32Add p_0 p_1) p_2`) and executes `.L_intt_1c`
(`fwInttWords` = `fwInttPolyA`), the resulting 256-coeff polynomial is **propositionally equal**
to `BoringSsl.Ref.MlKem768.invNtt (vecInnerProdNTT u v)`!
AND applying `unscale_to_vec` (`CMD 9`, `bvSwarPl · 0x97f44fac#32`) cancels `1400` directly to
exact `vecInnerProdNTT u v`! -/
theorem mlkem3_vecInnerProd_intt_sound (u v : PolyVec)
    (hu : ∀ i < 3, ∀ c ∈ u.getD i polyZero, c < 4096)
    (hv : ∀ i < 3, ∀ c ∈ v.getD i polyZero, c < 4096) :
    let p0 := swarBmPolyWords (u.getD 0 polyZero) (v.getD 0 polyZero)
    let p1 := swarBmPolyWords (u.getD 1 polyZero) (v.getD 1 polyZero)
    let p2 := swarBmPolyWords (u.getD 2 polyZero) (v.getD 2 polyZero)
    let ringSum := words32Add (words32Add p0 p1) p2
    wordsToU16Poly (fwInttWords ringSum) = invNtt (vecInnerProdNTT u v) ∧
    wordsToU16Poly (ringSum.map fun w => bvSwarPl w 0x97f44fac#32) = vecInnerProdNTT u v := by
  intro p0 p1 p2 ringSum
  have hp0L : p0.length = 128 := swarBmPolyWords_length _ _
  have hp1L : p1.length = 128 := swarBmPolyWords_length _ _
  have hp2L : p2.length = 128 := swarBmPolyWords_length _ _
  have hsumL : ringSum.length = 128 :=
    words32Add_length _ _ (words32Add_length _ _ hp0L hp1L) hp2L
  have ⟨hInnerL, hInnerG⟩ := vecInnerProdNTT_len_getD u v
  have hSumAt : ∀ i < 128,
      ringSum.getD i 0#32 = p0.getD i 0#32 + p1.getD i 0#32 + p2.getD i 0#32 := fun i hi => by
    have h12 : (words32Add p0 p1).length = 128 := words32Add_length _ _ hp0L hp1L
    have he1 : ringSum[i]'(by omega) = (words32Add p0 p1)[i]'(by omega) + p2[i]'(by omega) := by
      simp [ringSum, words32Add]
    have he2 : (words32Add p0 p1)[i]'(by omega) = p0[i]'(by omega) + p1[i]'(by omega) := by
      simp [words32Add]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i < ringSum.length),
      List.getElem?_eq_getElem (by omega : i < p0.length),
      List.getElem?_eq_getElem (by omega : i < p1.length),
      List.getElem?_eq_getElem (by omega : i < p2.length), Option.getD_some, he1, he2]
  have hMulDist : ∀ a b c : Nat,
      (a * mlkemNegInvPow32 % mlkemQ + b * mlkemNegInvPow32 % mlkemQ +
        c * mlkemNegInvPow32 % mlkemQ) % mlkemQ =
      ((a + b + c) % mlkemQ * mlkemNegInvPow32) % mlkemQ := fun a b c => by
    have h1 : (a + b + c) * mlkemNegInvPow32 =
        a * mlkemNegInvPow32 + b * mlkemNegInvPow32 + c * mlkemNegInvPow32 := by
      rw [Nat.add_mul, Nat.add_mul]
    rw [Nat.mod_mul_mod, h1]
    simp [Nat.add_mod]
  have hScale : (wordsToU16Poly ringSum).map (· % mlkemQ) =
      (vecInnerProdNTT u v).map (fun c => (c * mlkemNegInvPow32) % mlkemQ) := by
    refine mlkem3_list_eq_of_len_getD 0
      (by simp [wordsToU16Poly_length, hsumL, hInnerL]) fun j hj => ?_
    have hj256 : j < 256 := by
      simp [wordsToU16Poly_length, hsumL] at hj
      omega
    have hi : j / 2 < 128 := by omega
    have hLhs : ((wordsToU16Poly ringSum).map (· % mlkemQ)).getD j 0 =
        swarLane ringSum j % mlkemQ := by
      have hlenW : (wordsToU16Poly ringSum).length = 256 := by
        rw [wordsToU16Poly_length, hsumL]
      have hG := swarLane_eq_wordsToU16Poly_getD ringSum j (by omega)
      rw [List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_eq_getElem (by omega : j < (wordsToU16Poly ringSum).length),
          Option.map_some, Option.getD_some]
      rw [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by omega : j < (wordsToU16Poly ringSum).length),
          Option.getD_some] at hG
      exact congrArg (· % mlkemQ) hG
    have hRhs : ((vecInnerProdNTT u v).map (fun c => (c * mlkemNegInvPow32) % mlkemQ)).getD j 0 =
        ((vecInnerProdNTT u v).getD j 0 * mlkemNegInvPow32) % mlkemQ := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_eq_getElem (by omega : j < (vecInnerProdNTT u v).length),
          Option.map_some, Option.getD_some, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by omega : j < (vecInnerProdNTT u v).length),
          Option.getD_some]
    rw [hLhs, hRhs, hInnerG j hj256, multiplyNTTs_getD _ _ j hj256,
        multiplyNTTs_getD _ _ j hj256, multiplyNTTs_getD _ _ j hj256]
    obtain ⟨h0l, h0h, h0e0, h0e1⟩ :=
      swarBmPolyWords_lanes _ _ (hu 0 (by decide)) (hv 0 (by decide)) (j / 2) hi
    obtain ⟨h1l, h1h, h1e0, h1e1⟩ :=
      swarBmPolyWords_lanes _ _ (hu 1 (by decide)) (hv 1 (by decide)) (j / 2) hi
    obtain ⟨h2l, h2h, h2e0, h2e1⟩ :=
      swarBmPolyWords_lanes _ _ (hu 2 (by decide)) (hv 2 (by decide)) (j / 2) hi
    obtain ⟨hSl, hSh⟩ := words32Add3_lanes (p0.getD (j / 2) 0#32) (p1.getD (j / 2) 0#32)
      (p2.getD (j / 2) 0#32) h0l h0h h1l h1h h2l h2h
    unfold swarLane swarLo16 swarHi16
    rw [hSumAt (j / 2) hi]
    have hModLo : ∀ x : BitVec 32, x.toNat % 65536 = (x.extractLsb' 0 16).toNat := by
      intro x
      wnf_omega
    have hModHi : ∀ x : BitVec 32, x.toNat / 65536 = (x.extractLsb' 16 16).toNat := by
      intro x
      wnf_omega
    by_cases hp : j % 2 = 0
    · rw [ite_eq_left hp, ite_eq_left hp, ite_eq_left hp, ite_eq_left hp,
          hModLo, hSl, h0e0, h1e0, h2e0]
      exact hMulDist _ _ _
    · rw [ite_eq_right hp, ite_eq_right hp, ite_eq_right hp, ite_eq_right hp,
          hModHi, hSh, h0e1, h1e1, h2e1]
      exact hMulDist _ _ _
  refine ⟨fwInttWords_of_basemul_scaled ringSum (vecInnerProdNTT u v) hsumL hInnerL hScale, ?_⟩
  refine mlkem3_list_eq_of_len_getD 0
      (by simp [wordsToU16Poly_length, hsumL, hInnerL]) fun j hj => ?_
  have hj256 : j < 256 := by
    simp [wordsToU16Poly_length, hsumL] at hj
    omega
  have hi : j / 2 < 128 := by omega
  rw [swarLane_eq_wordsToU16Poly_getD _ j (by
      simp [hsumL]
      omega)]
  have hMapAt : (ringSum.map fun w => bvSwarPl w 0x97f44fac#32).getD (j / 2) 0#32 =
      bvSwarPl (ringSum.getD (j / 2) 0#32) 0x97f44fac#32 := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem (by omega : j / 2 < ringSum.length)]
  have hPl := bvSwarPl_lanes (ringSum.getD (j / 2) 0#32) 0x97f44fac#32 mlkemPlantardUnscale
    zUnscale_eq_makePlantardZu
  have hLaneMod : swarLane ringSum j % mlkemQ =
      ((vecInnerProdNTT u v).getD j 0 * mlkemNegInvPow32) % mlkemQ := by
    have hEqJ := congrArg (fun l => l.getD j 0) hScale
    have hlenW : (wordsToU16Poly ringSum).length = 256 := by rw [wordsToU16Poly_length, hsumL]
    have hL : ((wordsToU16Poly ringSum).map (· % mlkemQ)).getD j 0 =
        swarLane ringSum j % mlkemQ := by
      have hG := swarLane_eq_wordsToU16Poly_getD ringSum j (by omega)
      rw [List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_eq_getElem (by omega : j < (wordsToU16Poly ringSum).length),
          Option.map_some, Option.getD_some]
      rw [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by omega : j < (wordsToU16Poly ringSum).length),
          Option.getD_some] at hG
      exact congrArg (· % mlkemQ) hG
    have hR : ((vecInnerProdNTT u v).map (fun c => (c * mlkemNegInvPow32) % mlkemQ)).getD j 0 =
        ((vecInnerProdNTT u v).getD j 0 * mlkemNegInvPow32) % mlkemQ := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_eq_getElem (by omega : j < (vecInnerProdNTT u v).length),
          Option.map_some, Option.getD_some, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by omega : j < (vecInnerProdNTT u v).length),
          Option.getD_some]
    rw [hL, hR] at hEqJ
    exact hEqJ
  have hModLo : ∀ x : BitVec 32, swarLo16 x.toNat = (x.extractLsb' 0 16).toNat := by
    intro x
    unfold swarLo16
    wnf_omega
  have hModHi : ∀ x : BitVec 32, swarHi16 x.toNat = (x.extractLsb' 16 16).toNat := by
    intro x
    unfold swarHi16
    wnf_omega
  have hCancel : ∀ x < mlkemQ,
      ((x * mlkemNegInvPow32) % mlkemQ * mlkemPlantardUnscale) % mlkemQ = x := by
    intro x hx
    rw [Nat.mod_mul_mod, Nat.mul_assoc, ← Nat.mul_mod_mod, mlkemNegInvPow32_mul_unscale,
        Nat.mul_one, Nat.mod_eq_of_lt hx]
  have hInnerLt : (vecInnerProdNTT u v).getD j 0 < mlkemQ := by
    rw [hInnerG j hj256]
    exact Nat.mod_lt _ (by decide)
  unfold swarLane at hLaneMod ⊢
  rw [hMapAt]
  by_cases hp : j % 2 = 0
  · rw [ite_eq_left hp] at hLaneMod ⊢
    rw [hModLo, hPl.1, ← hModLo, ← Nat.mod_mul_mod, hLaneMod]
    exact hCancel _ hInnerLt
  · rw [ite_eq_right hp] at hLaneMod ⊢
    rw [hModHi, hPl.2.1, ← hModHi, ← Nat.mod_mul_mod, hLaneMod]
    exact hCancel _ hInnerLt

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod
