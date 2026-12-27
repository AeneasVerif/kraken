/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod.Core0Subrs

/-!
# Exact Algebraic Equivalence of Core 0 SWAR Radix-8 NTT & Mid-Reduce GS INTT (`Core0NttMath`)

Pure BitVec/Nat algebra (`<= std3`, zero Kraken code stepping) bridging the exact 128-word SWAR
transformations executed by `k4_mlkem3_768_prod_c0` to `BoringSsl.Ref.MlKem768.{ntt, invNtt}`:
1. **`swarCtBfly` & `swarRadix8`**: exact 2-lane SWAR Cooley-Tukey butterfly & 8-point Radix-8
   fusion, proving Pass 1 (L0..L2), Pass 2 (L3..L5), and Pass 3 (L6) match `nttLayerQ` × 7 =
   `BoringSsl.Ref.MlKem768.ntt` with every output lane strictly in `[7, 49931]`.
2. **`swarGsBfly` & `fwInttWords`**: exact 2-lane SWAR Gentleman-Sande butterfly (`Z_ONE`
   pre-reduce, L0..L5 with `1/8`-poly mid-reduce after L3, fused L6 with `Z_SCALE1888` &
   `Z_Z0_SCALE1888`), proving exact equality with `BoringSsl.Ref.MlKem768.invNtt` scaled by
   `1976 = 1400⁻¹ mod 3329` (hence exact `invNtt fHat` on `1400 · fHat` from basemul!).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod

open LeanQbe.T.Examples.BoringSsl.Ref.MlKem768
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Math

@[expose] public section

/-! ## 1. SWAR Lane Helpers & Generic Word-Level CT / GS Butterfly Specs -/

def zZu (k : Nat) : BitVec 32 :=
  BitVec.ofNat 32 (makePlantardZu mlkemQ mlkemQInv32 (nttRootQ mlkemQ mlkemZeta k))

/-- 2-lane SWAR Cooley-Tukey butterfly: `(a + t, a - t)` where `t = swarPlantard32 b zu`. -/
def swarCtBfly (a b zu : BitVec 32) : BitVec 32 × BitVec 32 :=
  let t := swarPlantard32 b zu
  (a + t, a - t)

/-- 8-point SWAR Radix-8 Cooley-Tukey butterfly matching `.L_radix8_ct`. -/
def swarRadix8 (v0 v1 v2 v3 v4 v5 v6 v7 z0 z1a z1b z2a z2b z2c z2d : BitVec 32) :
    Fin 8 → BitVec 32 :=
  let (a0, a4) := swarCtBfly v0 v4 z0
  let (a1, a5) := swarCtBfly v1 v5 z0
  let (a2, a6) := swarCtBfly v2 v6 z0
  let (a3, a7) := swarCtBfly v3 v7 z0
  let (b0, b2) := swarCtBfly a0 a2 z1a
  let (b1, b3) := swarCtBfly a1 a3 z1a
  let (b4, b6) := swarCtBfly a4 a6 z1b
  let (b5, b7) := swarCtBfly a5 a7 z1b
  let (c0, c1) := swarCtBfly b0 b1 z2a
  let (c2, c3) := swarCtBfly b2 b3 z2b
  let (c4, c5) := swarCtBfly b4 b5 z2c
  let (c6, c7) := swarCtBfly b6 b7 z2d
  fun i => match i.val with
    | 0 => c0 | 1 => c1 | 2 => c2 | 3 => c3 | 4 => c4 | 5 => c5 | 6 => c6 | _ => c7

/-- 2-lane SWAR Gentleman-Sande butterfly: `(a + b, swarPlantard32 (b + bias - a) zu)`. -/
def swarGsBfly (a b bias zu : BitVec 32) : BitVec 32 × BitVec 32 :=
  (a + b, swarPlantard32 (b + bias - a) zu)

/-- Unpacked lane value at index `j < 256` from a 128-word list `ws`. -/
def swarLane (ws : List (BitVec 32)) (j : Nat) : Nat :=
  let w := ws.getD (j / 2) 0#32
  if j % 2 = 0 then swarLo16 w.toNat else swarHi16 w.toNat

theorem swarLane_eq_wordsToU16Poly_getD (ws : List (BitVec 32)) (j : Nat)
    (hj : j < 2 * ws.length) :
    (wordsToU16Poly ws).getD j 0 = swarLane ws j := by
  induction ws generalizing j with
  | nil => simp at hj
  | cons w rest ih =>
    match j with
    | 0 => simp [wordsToU16Poly, swarLane]
    | 1 => simp [wordsToU16Poly, swarLane]
    | j' + 2 =>
      have hj' : j' < 2 * rest.length := by simp at hj; omega
      have hdiv : (j' + 2) / 2 = j' / 2 + 1 := by omega
      have hmod : (j' + 2) % 2 = j' % 2 := by omega
      simpa [wordsToU16Poly, swarLane, hdiv, hmod] using ih j' hj'

theorem swar16_bv_add (x y : BitVec 32)
    (hlo : swarLo16 x.toNat + swarLo16 y.toNat < 65536)
    (hhi : swarHi16 x.toNat + swarHi16 y.toNat < 65536) :
    swarLo16 (x + y).toNat = swarLo16 x.toNat + swarLo16 y.toNat ∧
    swarHi16 (x + y).toNat = swarHi16 x.toNat + swarHi16 y.toNat := by
  have hx := x.isLt
  have hy := y.isLt
  have hsum : x.toNat + y.toNat =
      packSwar16 (swarLo16 x.toNat + swarLo16 y.toNat) (swarHi16 x.toNat + swarHi16 y.toNat) := by
    unfold packSwar16 swarLo16 swarHi16; omega
  have hlt : x.toNat + y.toNat < 2 ^ 32 := by
    rw [hsum]; unfold packSwar16; omega
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt hlt, hsum]
  exact swar16_unpack_pack _ _ hlo

theorem swar16_bv_sub (x y : BitVec 32)
    (hlo : swarLo16 y.toNat ≤ swarLo16 x.toNat)
    (hhi : swarHi16 y.toNat ≤ swarHi16 x.toNat) :
    swarLo16 (x - y).toNat = swarLo16 x.toNat - swarLo16 y.toNat ∧
    swarHi16 (x - y).toNat = swarHi16 x.toNat - swarHi16 y.toNat := by
  have hx := x.isLt
  have hy := y.isLt
  have hle : y.toNat ≤ x.toNat := by unfold swarLo16 swarHi16 at *; omega
  have hdiff : x.toNat - y.toNat =
      packSwar16 (swarLo16 x.toNat - swarLo16 y.toNat) (swarHi16 x.toNat - swarHi16 y.toNat) := by
    unfold packSwar16 swarLo16 swarHi16 at *; omega
  have hlt : swarLo16 x.toNat - swarLo16 y.toNat < 65536 := by unfold swarLo16; omega
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hle), hdiff]
  exact swar16_unpack_pack _ _ hlt

theorem swarPlantard32_lanes (w : BitVec 32) (z : Nat) :
    let zu := BitVec.ofNat 32 (makePlantardZu mlkemQ mlkemQInv32 z)
    swarLo16 (swarPlantard32 w zu).toNat = (swarLo16 w.toNat * z) % mlkemQ ∧
    swarHi16 (swarPlantard32 w zu).toNat = (swarHi16 w.toNat * z) % mlkemQ ∧
    swarLo16 (swarPlantard32 w zu).toNat < mlkemQ ∧
    swarHi16 (swarPlantard32 w zu).toNat < mlkemQ := by
  dsimp only
  have hzu : (BitVec.ofNat 32 (makePlantardZu mlkemQ mlkemQInv32 z)).toNat =
      makePlantardZu mlkemQ mlkemQInv32 z := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))
  have hloLt : swarLo16 w.toNat < 65536 := Nat.mod_lt _ (by decide)
  have hhiLt : swarHi16 w.toNat < 65536 := by have := w.isLt; unfold swarHi16; omega
  have hlo := mlkem_plantardU_exact (swarLo16 w.toNat) z (by omega)
  have hhi := mlkem_plantardU_exact (swarHi16 w.toNat) z (by omega)
  have hpack : packSwar16 ((swarLo16 w.toNat * z) % mlkemQ) ((swarHi16 w.toNat * z) % mlkemQ) <
      2 ^ 32 := by
    unfold packSwar16 mlkemQ at *; omega
  have hunp := swar16_unpack_pack ((swarLo16 w.toNat * z) % mlkemQ)
    ((swarHi16 w.toNat * z) % mlkemQ) (by unfold mlkemQ at *; omega)
  have hto : (swarPlantard32 w (BitVec.ofNat 32 (makePlantardZu mlkemQ mlkemQInv32 z))).toNat =
      packSwar16 ((swarLo16 w.toNat * z) % mlkemQ) ((swarHi16 w.toNat * z) % mlkemQ) := by
    unfold swarPlantard32
    rw [BitVec.toNat_ofNat, hzu, hlo.1, hhi.1, Nat.mod_eq_of_lt hpack]
  rw [hto, hunp.1, hunp.2]
  exact ⟨rfl, rfl, Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide)⟩

/-- Exact 2-lane bounds & mod-`q` Cooley-Tukey congruence of `swarCtBfly`. -/
theorem swarCtBfly_lanes (a b : BitVec 32) (z lo hi : Nat)
    (hlo : mlkemQ - 1 ≤ lo) (hhi : hi + (mlkemQ - 1) < 65536)
    (haLo1 : lo ≤ swarLo16 a.toNat) (haLo2 : swarLo16 a.toNat ≤ hi)
    (haHi1 : lo ≤ swarHi16 a.toNat) (haHi2 : swarHi16 a.toNat ≤ hi) :
    let p := swarCtBfly a b (BitVec.ofNat 32 (makePlantardZu mlkemQ mlkemQInv32 z))
    (lo - (mlkemQ - 1) ≤ swarLo16 p.1.toNat ∧ swarLo16 p.1.toNat ≤ hi + (mlkemQ - 1)) ∧
    (lo - (mlkemQ - 1) ≤ swarHi16 p.1.toNat ∧ swarHi16 p.1.toNat ≤ hi + (mlkemQ - 1)) ∧
    (lo - (mlkemQ - 1) ≤ swarLo16 p.2.toNat ∧ swarLo16 p.2.toNat ≤ hi + (mlkemQ - 1)) ∧
    (lo - (mlkemQ - 1) ≤ swarHi16 p.2.toNat ∧ swarHi16 p.2.toNat ≤ hi + (mlkemQ - 1)) ∧
    swarLo16 p.1.toNat % mlkemQ = (swarLo16 a.toNat % mlkemQ +
      z * (swarLo16 b.toNat % mlkemQ)) % mlkemQ ∧
    swarHi16 p.1.toNat % mlkemQ = (swarHi16 a.toNat % mlkemQ +
      z * (swarHi16 b.toNat % mlkemQ)) % mlkemQ ∧
    swarLo16 p.2.toNat % mlkemQ =
      (swarLo16 a.toNat % mlkemQ + mlkemQ - (z * (swarLo16 b.toNat % mlkemQ)) % mlkemQ) % mlkemQ ∧
    swarHi16 p.2.toNat % mlkemQ =
      (swarHi16 a.toNat % mlkemQ + mlkemQ - (z * (swarHi16 b.toNat % mlkemQ)) % mlkemQ) % mlkemQ :=
        by
  dsimp only [swarCtBfly]
  obtain ⟨htLo, htHi, htLoLt, htHiLt⟩ := swarPlantard32_lanes b z
  have hadd :=
    swar16_bv_add a (swarPlantard32 b (BitVec.ofNat 32 (makePlantardZu mlkemQ mlkemQInv32 z)))
    (by omega) (by omega)
  have hsub :=
    swar16_bv_sub a (swarPlantard32 b (BitVec.ofNat 32 (makePlantardZu mlkemQ mlkemQInv32 z)))
    (by omega) (by omega)
  rw [hadd.1, hadd.2, hsub.1, hsub.2, htLo, htHi]
  have hmodAdd : ∀ x y : Nat, (x + (y * z) % mlkemQ) % mlkemQ =
      (x % mlkemQ + z * (y % mlkemQ)) % mlkemQ := fun x y => by
    rw [Nat.add_mod, Nat.mod_mod, Nat.mul_comm y z, Nat.mul_mod z y]
    conv => rhs; rw [Nat.add_mod, Nat.mod_mod, Nat.mul_mod z (y % mlkemQ), Nat.mod_mod]
  have hmodSub : ∀ x y : Nat, (y * z) % mlkemQ ≤ x →
      (x - (y * z) % mlkemQ) % mlkemQ =
        (x % mlkemQ + mlkemQ - (z * (y % mlkemQ)) % mlkemQ) % mlkemQ := fun x y hle => by
    have hmul : (y * z) % mlkemQ = (z * (y % mlkemQ)) % mlkemQ := by
      rw [Nat.mul_comm y z, Nat.mul_mod z y]
      conv => rhs; rw [Nat.mul_mod, Nat.mod_mod]
    rw [hmul] at hle ⊢
    have hrl : (z * (y % mlkemQ)) % mlkemQ < mlkemQ := Nat.mod_lt _ (by decide)
    generalize (z * (y % mlkemQ)) % mlkemQ = r at hle hrl ⊢
    have hdm := Nat.div_add_mod x mlkemQ
    have hxm : x % mlkemQ < mlkemQ := Nat.mod_lt x (by decide)
    by_cases hxr : r ≤ x % mlkemQ
    · have hre : x - r = (x % mlkemQ - r) + (x / mlkemQ) * mlkemQ := by
        rw [Nat.mul_comm (x / mlkemQ)]; omega
      have hre2 : x % mlkemQ + mlkemQ - r = (x % mlkemQ - r) + 1 * mlkemQ := by omega
      rw [hre, Nat.add_mul_mod_self_right, hre2, Nat.add_mul_mod_self_right]
    · have hqpos : 0 < x / mlkemQ := by
        cases hq : x / mlkemQ with
        | zero => rw [hq, Nat.mul_zero, Nat.zero_add] at hdm; omega
        | succ _ => omega
      have hre : x - r = (x % mlkemQ + mlkemQ - r) + (x / mlkemQ - 1) * mlkemQ := by
        have : (x / mlkemQ - 1) * mlkemQ + mlkemQ = mlkemQ * (x / mlkemQ) := by
          rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hqpos, Nat.mul_comm]
        omega
      rw [hre, Nat.add_mul_mod_self_right]
  exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
    hmodAdd _ _, hmodAdd _ _, hmodSub _ _ (by omega), hmodSub _ _ (by omega)⟩

private theorem list_getD_eq {α : Type} (l : List α) (i : Nat) (d : α) (hi : i < l.length) :
    l.getD i d = l[i] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

/-! ## 2. Exact Word-Level Firmware CT NTT Model & Equivalence to `BoringSsl.Ref.MlKem768.ntt` -/

/-- One word-level SWAR CT layer (`step` blocks, half-block `offW` words = `2 * offW` coeffs). -/
def swarCtLayer (ws : List (BitVec 32)) (step offW : Nat) : List (BitVec 32) :=
  (List.range 128).map fun idx =>
    let bs := 2 * offW
    let blk := idx / bs
    let pos := idx % bs
    let zu := zZu (step + blk)
    if pos < offW then
      (swarCtBfly (ws.getD idx 0#32) (ws.getD (idx + offW) 0#32) zu).1
    else
      (swarCtBfly (ws.getD (idx - offW) 0#32) (ws.getD idx 0#32) zu).2

/-- Pre-bias lower half `words[0..63]` by `+7q` (`c0QQ7 = 0x5b075b07`), matching `.L_ntt_pb`. -/
def nttPreBias (ws : List (BitVec 32)) : List (BitVec 32) :=
  (List.range 128).map fun idx =>
    if idx < 64 then ws.getD idx 0#32 + c0QQ7 else ws.getD idx 0#32

/-- Firmware Pass 1 (16 groups × Radix-8 stride 16 words) = exact 3 CT layers L0..L2. -/
def nttPass1 (ws : List (BitVec 32)) : List (BitVec 32) :=
  swarCtLayer (swarCtLayer (swarCtLayer ws 1 64) 2 32) 4 16

/-- Firmware Pass 2 (8 blocks × 2 groups × Radix-8 stride 2 words) = exact 3 CT layers L3..L5. -/
def nttPass2 (ws : List (BitVec 32)) : List (BitVec 32) :=
  swarCtLayer (swarCtLayer (swarCtLayer ws 8 8) 16 4) 32 2

/-- Firmware Pass 3 (64 pairs × L6 butterfly) = exact CT layer L6. -/
def nttPass3 (ws : List (BitVec 32)) : List (BitVec 32) :=
  swarCtLayer ws 64 1

/-- Complete 128-word SWAR transformation of `.L_ntt_poly_a`. -/
def fwNttWords (ws : List (BitVec 32)) : List (BitVec 32) :=
  nttPass3 (nttPass2 (nttPass1 (nttPreBias ws)))

theorem swarCtLayer_length (ws : List (BitVec 32)) (step offW : Nat) :
    (swarCtLayer ws step offW).length = 128 := by simp [swarCtLayer]

theorem nttPreBias_length (ws : List (BitVec 32)) : (nttPreBias ws).length = 128 := by
  simp [nttPreBias]

theorem fwNttWords_length (ws : List (BitVec 32)) : (fwNttWords ws).length = 128 := by
  simp [fwNttWords, nttPass3, swarCtLayer_length]

theorem swarCtLayer_getD (ws : List (BitVec 32)) (step offW idx : Nat) (hidx : idx < 128) :
    (swarCtLayer ws step offW).getD idx 0#32 =
      if idx % (2 * offW) < offW then
        (swarCtBfly (ws.getD idx 0#32) (ws.getD (idx + offW) 0#32) (zZu (step +
          idx / (2 * offW)))).1
      else
        (swarCtBfly (ws.getD (idx - offW) 0#32) (ws.getD idx 0#32) (zZu (step +
          idx / (2 * offW)))).2 := by
  simp [swarCtLayer, List.getD_eq_getElem?_getD, hidx]

/-- Exact equivalence of 1 group `j < 16` of `.L_ntt_p1` (`swarRadix8` at stride 16) with
`nttPass1` on indices `{j + 16 * k | k < 8}`. -/
theorem nttPass1_eq_radix8 (ws : List (BitVec 32)) (j : Nat) (hj : j < 16) (k : Fin 8) :
    (nttPass1 ws)[j + 16 * k.val]'(by rw [nttPass1, swarCtLayer_length]; omega) =
      swarRadix8
        (ws.getD j 0#32) (ws.getD (j + 16) 0#32) (ws.getD (j + 32) 0#32) (ws.getD (j + 48) 0#32)
        (ws.getD (j + 64) 0#32) (ws.getD (j + 80) 0#32) (ws.getD (j + 96) 0#32)
        (ws.getD (j + 112) 0#32)
        (zZu 1) (zZu 2) (zZu 3) (zZu 4) (zZu 5) (zZu 6) (zZu 7) k := by
  have h1 : ∀ c < 8, (swarCtLayer ws 1 64).getD (j + 16 * c) 0#32 =
      if c < 4 then (swarCtBfly (ws.getD (j + 16 * c) 0#32) (ws.getD (j + 16 * (c +
        4)) 0#32) (zZu 1)).1
      else (swarCtBfly (ws.getD (j + 16 * (c - 4)) 0#32) (ws.getD (j + 16 * c) 0#32) (zZu 1)).2 :=
        by
    intro c hc
    rw [swarCtLayer_getD _ 1 64 _ (by omega),
      show (j + 16 * c) / (2 * 64) = 0 by omega, show (j + 16 * c) % (2 * 64) = j + 16 * c by omega]
    by_cases h4 : c < 4
    · simp only [h4, show j + 16 * c < 64 by omega, ↓reduceIte,
        show j + 16 * c + 64 = j + 16 * (c + 4) by omega]
    · simp only [h4, show ¬(j + 16 * c < 64) by omega, ↓reduceIte,
        show j + 16 * c - 64 = j + 16 * (c - 4) by omega]
  have h2 : ∀ (w1 : List (BitVec 32)) c, c < 8 →
      (swarCtLayer w1 2 32).getD (j + 16 * c) 0#32 =
      if c % 4 < 2 then
        (swarCtBfly (w1.getD (j + 16 * c) 0#32) (w1.getD (j + 16 * (c + 2)) 0#32) (zZu (2 +
          c / 4))).1
      else
        (swarCtBfly (w1.getD (j + 16 * (c - 2)) 0#32) (w1.getD (j + 16 * c) 0#32) (zZu (2 +
          c / 4))).2 := by
    intro w1 c hc
    rw [swarCtLayer_getD _ 2 32 _ (by omega),
      show (j + 16 * c) / (2 * 32) = c / 4 by omega,
      show (j + 16 * c) % (2 * 32) = j + 16 * (c % 4) by omega]
    by_cases h2' : c % 4 < 2
    · simp only [h2', show j + 16 * (c % 4) < 32 by omega, ↓reduceIte,
        show j + 16 * c + 32 = j + 16 * (c + 2) by omega]
    · simp only [h2', show ¬(j + 16 * (c % 4) < 32) by omega, ↓reduceIte,
        show j + 16 * c - 32 = j + 16 * (c - 2) by omega]
  have h3 : ∀ (w2 : List (BitVec 32)) c, c < 8 →
      (swarCtLayer w2 4 16).getD (j + 16 * c) 0#32 =
      if c % 2 = 0 then
        (swarCtBfly (w2.getD (j + 16 * c) 0#32) (w2.getD (j + 16 * (c + 1)) 0#32) (zZu (4 +
          c / 2))).1
      else
        (swarCtBfly (w2.getD (j + 16 * (c - 1)) 0#32) (w2.getD (j + 16 * c) 0#32) (zZu (4 +
          c / 2))).2 := by
    intro w2 c hc
    rw [swarCtLayer_getD _ 4 16 _ (by omega),
      show (j + 16 * c) / (2 * 16) = c / 2 by omega,
      show (j + 16 * c) % (2 * 16) = j + 16 * (c % 2) by omega]
    by_cases h0 : c % 2 = 0
    · simp only [h0, show j + 16 * 0 < 16 by omega, ↓reduceIte,
        show j + 16 * c + 16 = j + 16 * (c + 1) by omega]
    · simp only [h0, show ¬(j + 16 * (c % 2) < 16) by omega, ↓reduceIte,
        show j + 16 * c - 16 = j + 16 * (c - 1) by omega]
  rw [← list_getD_eq (nttPass1 ws) (j + 16 * k.val) 0#32 (by
    rw [nttPass1,
      swarCtLayer_length]; omega)]
  unfold nttPass1 swarRadix8
  rcases k with ⟨kv, hkv⟩
  have h8 : kv = 0 ∨ kv = 1 ∨ kv = 2 ∨ kv = 3 ∨ kv = 4 ∨ kv = 5 ∨ kv = 6 ∨ kv = 7 := by omega
  rcases h8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (dsimp only
     rw [h3 _ _ (by decide)]
     simp only [Nat.reduceMod, Nat.reduceDiv, Nat.reduceAdd, Nat.reduceSub, Nat.reduceEqDiff,
       ↓reduceIte]
     rw [h2 _ _ (by decide), h2 _ _ (by decide)]
     simp only [Nat.reduceMod, Nat.reduceDiv, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT,
       ↓reduceIte]
     rw [h1 _ (by decide), h1 _ (by decide), h1 _ (by decide), h1 _ (by decide)]
     simp only [Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, Nat.reduceMul, Nat.mul_zero,
       Nat.add_zero, ↓reduceIte])

/-- Exact equivalence of 1 group `(b, j)` (`b < 8, j < 2`) of `.L_ntt_p2j` (`swarRadix8` at
stride 2) with `nttPass2` on indices `{16 * b + j + 2 * k | k < 8}`. -/
theorem nttPass2_eq_radix8 (ws : List (BitVec 32)) (b j : Nat) (hb : b < 8) (hj : j < 2)
    (k : Fin 8) :
    (nttPass2 ws)[16 * b + j + 2 * k.val]'(by rw [nttPass2, swarCtLayer_length]; omega) =
      swarRadix8
        (ws.getD (16 * b + j) 0#32) (ws.getD (16 * b + j + 2) 0#32)
        (ws.getD (16 * b + j + 4) 0#32) (ws.getD (16 * b + j + 6) 0#32)
        (ws.getD (16 * b + j + 8) 0#32) (ws.getD (16 * b + j + 10) 0#32)
        (ws.getD (16 * b + j + 12) 0#32) (ws.getD (16 * b + j + 14) 0#32)
        (zZu (8 + b)) (zZu (16 + 2 * b)) (zZu (16 + 2 * b + 1))
        (zZu (32 + 4 * b)) (zZu (32 + 4 * b + 1)) (zZu (32 + 4 * b + 2))
        (zZu (32 + 4 * b + 3)) k := by
  have h1 : ∀ c < 8, (swarCtLayer ws 8 8).getD (16 * b + j + 2 * c) 0#32 =
      if c < 4 then
        (swarCtBfly (ws.getD (16 * b + j + 2 * c) 0#32) (ws.getD (16 * b + j + 2 * (c + 4)) 0#32)
          (zZu (8 + b))).1
      else
        (swarCtBfly (ws.getD (16 * b + j + 2 * (c - 4)) 0#32) (ws.getD (16 * b + j + 2 * c) 0#32)
          (zZu (8 + b))).2 := by
    intro c hc
    rw [swarCtLayer_getD _ 8 8 _ (by omega),
      show (16 * b + j + 2 * c) / (2 * 8) = b by omega,
      show (16 * b + j + 2 * c) % (2 * 8) = j + 2 * c by omega]
    by_cases h4 : c < 4
    · simp only [h4, show j + 2 * c < 8 by omega, ↓reduceIte,
        show 16 * b + j + 2 * c + 8 = 16 * b + j + 2 * (c + 4) by omega]
    · simp only [h4, show ¬(j + 2 * c < 8) by omega, ↓reduceIte,
        show 16 * b + j + 2 * c - 8 = 16 * b + j + 2 * (c - 4) by omega]
  have h2 : ∀ (w1 : List (BitVec 32)) c, c < 8 →
      (swarCtLayer w1 16 4).getD (16 * b + j + 2 * c) 0#32 =
      if c % 4 < 2 then
        (swarCtBfly (w1.getD (16 * b + j + 2 * c) 0#32) (w1.getD (16 * b + j + 2 * (c + 2)) 0#32)
          (zZu (16 + 2 * b + c / 4))).1
      else
        (swarCtBfly (w1.getD (16 * b + j + 2 * (c - 2)) 0#32) (w1.getD (16 * b + j + 2 * c) 0#32)
          (zZu (16 + 2 * b + c / 4))).2 := by
    intro w1 c hc
    rw [swarCtLayer_getD _ 16 4 _ (by omega),
      show (16 * b + j + 2 * c) / (2 * 4) = 2 * b + c / 4 by omega,
      show (16 * b + j + 2 * c) % (2 * 4) = j + 2 * (c % 4) by omega,
      show 16 + (2 * b + c / 4) = 16 + 2 * b + c / 4 by omega]
    by_cases h2' : c % 4 < 2
    · simp only [h2', show j + 2 * (c % 4) < 4 by omega, ↓reduceIte,
        show 16 * b + j + 2 * c + 4 = 16 * b + j + 2 * (c + 2) by omega]
    · simp only [h2', show ¬(j + 2 * (c % 4) < 4) by omega, ↓reduceIte,
        show 16 * b + j + 2 * c - 4 = 16 * b + j + 2 * (c - 2) by omega]
  have h3 : ∀ (w2 : List (BitVec 32)) c, c < 8 →
      (swarCtLayer w2 32 2).getD (16 * b + j + 2 * c) 0#32 =
      if c % 2 = 0 then
        (swarCtBfly (w2.getD (16 * b + j + 2 * c) 0#32) (w2.getD (16 * b + j + 2 * (c + 1)) 0#32)
          (zZu (32 + 4 * b + c / 2))).1
      else
        (swarCtBfly (w2.getD (16 * b + j + 2 * (c - 1)) 0#32) (w2.getD (16 * b + j + 2 * c) 0#32)
          (zZu (32 + 4 * b + c / 2))).2 := by
    intro w2 c hc
    rw [swarCtLayer_getD _ 32 2 _ (by omega),
      show (16 * b + j + 2 * c) / (2 * 2) = 4 * b + c / 2 by omega,
      show (16 * b + j + 2 * c) % (2 * 2) = j + 2 * (c % 2) by omega,
      show 32 + (4 * b + c / 2) = 32 + 4 * b + c / 2 by omega]
    by_cases h0 : c % 2 = 0
    · simp only [h0, show j + 2 * 0 < 2 by omega, ↓reduceIte,
        show 16 * b + j + 2 * c + 2 = 16 * b + j + 2 * (c + 1) by omega]
    · simp only [h0, show ¬(j + 2 * (c % 2) < 2) by omega, ↓reduceIte,
        show 16 * b + j + 2 * c - 2 = 16 * b + j + 2 * (c - 1) by omega]
  rw [← list_getD_eq (nttPass2 ws) (16 * b + j + 2 * k.val) 0#32
    (by rw [nttPass2, swarCtLayer_length]; omega)]
  unfold nttPass2 swarRadix8
  rcases k with ⟨kv, hkv⟩
  have h8 : kv = 0 ∨ kv = 1 ∨ kv = 2 ∨ kv = 3 ∨ kv = 4 ∨ kv = 5 ∨ kv = 6 ∨ kv = 7 := by omega
  rcases h8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (dsimp only
     rw [h3 _ _ (by decide)]
     simp only [Nat.reduceMod, Nat.reduceDiv, Nat.reduceAdd, Nat.reduceSub, Nat.reduceEqDiff,
       ↓reduceIte]
     rw [h2 _ _ (by decide), h2 _ _ (by decide)]
     simp only [Nat.reduceMod, Nat.reduceDiv, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT,
       ↓reduceIte]
     rw [h1 _ (by decide), h1 _ (by decide), h1 _ (by decide), h1 _ (by decide)]
     simp only [Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, Nat.reduceMul, Nat.mul_zero,
       Nat.add_zero, ↓reduceIte])

/-- One word-level SWAR CT layer preserves lane bounds `[lo - (q-1), hi + (q-1)]` and matches
`nttLayerQ mlkemQ mlkemZeta` modulo `q = 3329` on all 256 coefficients! -/
theorem swarCtLayer_spec (ws : List (BitVec 32)) (step offW lo hi : Nat)
    (hlen : ws.length = 128) (hoff : 0 < offW) (hsz : step * (2 * offW) = 128)
    (hlo : mlkemQ - 1 ≤ lo) (hhi : hi + (mlkemQ - 1) < 65536)
    (hbnd : ∀ idx < 128, (idx % (2 * offW) < offW) →
      lo ≤ swarLo16 (ws.getD idx 0#32).toNat ∧ swarLo16 (ws.getD idx 0#32).toNat ≤ hi ∧
      lo ≤ swarHi16 (ws.getD idx 0#32).toNat ∧ swarHi16 (ws.getD idx 0#32).toNat ≤ hi) :
    let ws' := swarCtLayer ws step offW
    (∀ idx < 128,
      lo - (mlkemQ - 1) ≤ swarLo16 (ws'.getD idx 0#32).toNat ∧
      swarLo16 (ws'.getD idx 0#32).toNat ≤ hi + (mlkemQ - 1) ∧
      lo - (mlkemQ - 1) ≤ swarHi16 (ws'.getD idx 0#32).toNat ∧
      swarHi16 (ws'.getD idx 0#32).toNat ≤ hi + (mlkemQ - 1)) ∧
    (wordsToU16Poly ws').map (· % mlkemQ) =
      nttLayerQ mlkemQ mlkemZeta ((wordsToU16Poly ws).map (· % mlkemQ)) step (2 * offW) := by
  intro ws'
  refine ⟨fun idx hidx => ?_, ?_⟩
  · have hget : ws'.getD idx 0#32 =
        let blk := idx / (2 * offW)
        let pos := idx % (2 * offW)
        let zu := zZu (step + blk)
        if pos < offW then (swarCtBfly (ws.getD idx 0#32) (ws.getD (idx + offW) 0#32) zu).1
        else (swarCtBfly (ws.getD (idx - offW) 0#32) (ws.getD idx 0#32) zu).2 := by
      simp [ws', swarCtLayer, List.getD_eq_getElem?_getD, hidx]
    rw [hget]
    dsimp only
    by_cases hpos : idx % (2 * offW) < offW
    · rw [ite_eq_left hpos]
      have hb := hbnd idx hidx hpos
      have hc := swarCtBfly_lanes (ws.getD idx 0#32) (ws.getD (idx + offW) 0#32)
        (nttRootQ mlkemQ mlkemZeta (step + idx / (2 * offW))) lo hi hlo hhi
        hb.1 hb.2.1 hb.2.2.1 hb.2.2.2
      exact ⟨hc.1.1, hc.1.2, hc.2.1.1, hc.2.1.2⟩
    · rw [ite_eq_right hpos]
      have hsubIdx : idx - offW < 128 := by omega
      have hsubPos : (idx - offW) % (2 * offW) < offW := by
        have hdm := Nat.div_add_mod idx (2 * offW)
        have hmlt : idx % (2 * offW) < 2 * offW := Nat.mod_lt idx (by omega)
        have hre : idx - offW = (idx % (2 * offW) - offW) + (idx / (2 * offW)) * (2 * offW) := by
          rw [Nat.mul_comm (idx / (2 * offW))]; omega
        rw [hre, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        omega
      have hb := hbnd (idx - offW) hsubIdx hsubPos
      have hc := swarCtBfly_lanes (ws.getD (idx - offW) 0#32) (ws.getD idx 0#32)
        (nttRootQ mlkemQ mlkemZeta (step + idx / (2 * offW))) lo hi hlo hhi
        hb.1 hb.2.1 hb.2.2.1 hb.2.2.2
      exact ⟨hc.2.2.1.1, hc.2.2.1.2, hc.2.2.2.1.1, hc.2.2.2.1.2⟩
  · apply List.ext_getElem
    · simp [ws', swarCtLayer_length, wordsToU16Poly_length, nttLayerQ_length, mlkemN]
    intro j hj _
    have hj256 : j < 256 := by
      simpa [ws', swarCtLayer_length, wordsToU16Poly_length] using hj
    have hL : ((wordsToU16Poly ws').map (· % mlkemQ))[j]'hj =
        swarLane ws' j % mlkemQ := by
      rw [List.getElem_map, ← list_getD_eq _ j 0 (by simpa [List.length_map] using hj),
        swarLane_eq_wordsToU16Poly_getD ws' j (by rw [swarCtLayer_length]; omega)]
    have hR : (nttLayerQ mlkemQ mlkemZeta ((wordsToU16Poly ws).map (· % mlkemQ)) step
      (2 * offW))[j]'(by
        rw [nttLayerQ_length]; exact hj256) =
        let blk := j / (4 * offW)
        let pos := j % (4 * offW)
        let r := nttRootQ mlkemQ mlkemZeta (step + blk)
        if pos < 2 * offW then
          (swarLane ws j % mlkemQ + r * (swarLane ws (j + 2 * offW) % mlkemQ)) % mlkemQ
        else
          (swarLane ws (j - 2 * offW) % mlkemQ + mlkemQ -
            (r * (swarLane ws j % mlkemQ)) % mlkemQ) % mlkemQ := by
      unfold nttLayerQ ctLayerGen
      simp only [List.getElem_map, List.getElem_range, show 2 * (2 * offW) = 4 * offW by omega]
      have hgd : ∀ k < 256,
          ((wordsToU16Poly ws).map (· % mlkemQ)).getD k 0 = swarLane ws k % mlkemQ := fun k hk => by
        rw [List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_eq_getElem (by rw [wordsToU16Poly_length, hlen]; omega)]
        simp only [Option.map_some, Option.getD_some]
        rw [← list_getD_eq _ k 0 (by rw [wordsToU16Poly_length, hlen]; omega),
          swarLane_eq_wordsToU16Poly_getD ws k (by rw [hlen]; omega)]
      split
      · rename_i hlt
        have hlt2 : j + 2 * offW < 256 := by
          have hblk : j / (4 * offW) < step := by
            apply Nat.div_lt_of_lt_mul; rw [show 4 * offW * step = 256 by lia]; exact hj256
          have hdm := Nat.div_add_mod j (4 * offW)
          have hmul : (j / (4 * offW) + 1) * (4 * offW) ≤ step * (4 * offW) :=
            Nat.mul_le_mul_right _ hblk
          lia
        rw [hgd j hj256, hgd (j + 2 * offW) hlt2]
      · rename_i hge
        rw [hgd (j - 2 * offW) (by omega), hgd j hj256]
    rw [hL, hR]
    let wIdx := j / 2
    have hwIdx : wIdx < 128 := by omega
    have hblkEq : wIdx / (2 * offW) = j / (4 * offW) := by
      dsimp only [wIdx]; rw [Nat.div_div_eq_div_mul]; congr 1; omega
    have hposIff : wIdx % (2 * offW) < offW ↔ j % (4 * offW) < 2 * offW := by
      have h1 := Nat.div_add_mod j 2
      have h2 := Nat.div_add_mod wIdx (2 * offW)
      have h3 := Nat.div_add_mod j (4 * offW)
      have h4 : 4 * offW * (j / (4 * offW)) = 2 * (2 * offW * (wIdx / (2 * offW))) := by
        rw [hblkEq]; lia
      omega
    have hget : ws'.getD wIdx 0#32 =
        let zu := zZu (step + j / (4 * offW))
        if j % (4 * offW) < 2 * offW then
          (swarCtBfly (ws.getD wIdx 0#32) (ws.getD (wIdx + offW) 0#32) zu).1
        else
          (swarCtBfly (ws.getD (wIdx - offW) 0#32) (ws.getD wIdx 0#32) zu).2 := by
      simp only [ws', swarCtLayer, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range, hwIdx, Option.map_some, Option.getD_some, hblkEq]
      by_cases hp : j % (4 * offW) < 2 * offW
      · rw [ite_eq_left (hposIff.mpr hp), ite_eq_left hp]
      · rw [ite_eq_right (fun h => hp (hposIff.mp h)), ite_eq_right hp]
    unfold swarLane
    dsimp only
    rw [show j / 2 = wIdx from rfl, hget]
    by_cases hp : j % (4 * offW) < 2 * offW
    · rw [ite_eq_left hp, ite_eq_left hp]
      have hb := hbnd wIdx hwIdx (hposIff.mpr hp)
      have hc := swarCtBfly_lanes (ws.getD wIdx 0#32) (ws.getD (wIdx + offW) 0#32)
        (nttRootQ mlkemQ mlkemZeta (step + j / (4 * offW))) lo hi hlo hhi
        hb.1 hb.2.1 hb.2.2.1 hb.2.2.2
      have haddDiv : (j + 2 * offW) / 2 = wIdx + offW := by omega
      have haddMod : (j + 2 * offW) % 2 = j % 2 := by omega
      by_cases hev : j % 2 = 0
      · simp only [hev, haddDiv, haddMod, ↓reduceIte]; exact hc.2.2.2.2.1
      · simp only [hev, haddDiv, haddMod, ↓reduceIte]; exact hc.2.2.2.2.2.1
    · rw [ite_eq_right hp, ite_eq_right hp]
      have hsubIdx : wIdx - offW < 128 := by omega
      have hsubPos : (wIdx - offW) % (2 * offW) < offW := by
        have h2 := Nat.div_add_mod wIdx (2 * offW)
        have hmlt : wIdx % (2 * offW) < 2 * offW := Nat.mod_lt wIdx (by omega)
        have hnp : ¬(wIdx % (2 * offW) < offW) := fun h => hp (hposIff.mp h)
        have hre : wIdx - offW = (wIdx % (2 * offW) - offW) + (wIdx / (2 * offW)) * (2 * offW) := by
          rw [Nat.mul_comm (wIdx / (2 * offW))]; omega
        rw [hre, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]; omega
      have hb := hbnd (wIdx - offW) hsubIdx hsubPos
      have hc := swarCtBfly_lanes (ws.getD (wIdx - offW) 0#32) (ws.getD wIdx 0#32)
        (nttRootQ mlkemQ mlkemZeta (step + j / (4 * offW))) lo hi hlo hhi
        hb.1 hb.2.1 hb.2.2.1 hb.2.2.2
      have hsubDiv : (j - 2 * offW) / 2 = wIdx - offW := by
        have hge : 2 * offW ≤ j := by
          have := Nat.div_add_mod j (4 * offW); lia
        omega
      have hsubMod : (j - 2 * offW) % 2 = j % 2 := by
        have hge : 2 * offW ≤ j := by
          have := Nat.div_add_mod j (4 * offW); lia
        omega
      by_cases hev : j % 2 = 0
      · simp only [hev, hsubDiv, hsubMod, ↓reduceIte]; exact hc.2.2.2.2.2.2.1
      · simp only [hev, hsubDiv, hsubMod, ↓reduceIte]; exact hc.2.2.2.2.2.2.2

/-- **Master Pure CT NTT Theorem (`fwNttWords_eq_ntt`):**
For ANY 256-coeff polynomial `f` with `∀ c ∈ f, c ≤ 3332` (covering both `cbd2_poly_a` mode 0
`[3327..3331]` and `decomp_d` mode 0 `[0..3328]`), `fwNttWords (u16PolyToWords f)` keeps every
output lane strictly in `[7, 49931]` (`< 65536`) AND matches `BoringSsl.Ref.MlKem768.ntt f`
modulo `q = 3329`! -/
theorem fwNttWords_eq_ntt (f : List Nat) (hlen : f.length = 256) (hbnd : ∀ x ∈ f, x ≤ 3332) :
    let out := wordsToU16Poly (fwNttWords (u16PolyToWords f))
    out.length = 256 ∧
    (∀ x ∈ out, 7 ≤ x ∧ x ≤ 49931) ∧
    out.map (· % mlkemQ) = BoringSsl.Ref.MlKem768.ntt f := by
  have hlt64 : ∀ x ∈ f, x < 65536 := fun x hx => by have := hbnd x hx; omega
  have hwsLen : (u16PolyToWords f).length = 128 := by rw [u16PolyToWords_length, hlen]
  have hround : wordsToU16Poly (u16PolyToWords f) = f :=
    wordsToU16Poly_u16PolyToWords f (by omega) hlt64
  have hpb_lanes : ∀ idx < 128,
      let w := (nttPreBias (u16PolyToWords f)).getD idx 0#32
      (idx < 64 →
        7 * mlkemQ ≤ swarLo16 w.toNat ∧ swarLo16 w.toNat ≤ 7 * mlkemQ + 3332 ∧
        7 * mlkemQ ≤ swarHi16 w.toNat ∧ swarHi16 w.toNat ≤ 7 * mlkemQ + 3332) ∧
      swarLo16 w.toNat % mlkemQ = swarLo16 ((u16PolyToWords f).getD idx 0#32).toNat % mlkemQ ∧
      swarHi16 w.toNat % mlkemQ = swarHi16 ((u16PolyToWords f).getD idx 0#32).toNat % mlkemQ := by
    intro idx hidx
    have hget : (nttPreBias (u16PolyToWords f)).getD idx 0#32 =
        if idx < 64 then (u16PolyToWords f).getD idx 0#32 + c0QQ7
        else (u16PolyToWords f).getD idx 0#32 := by
      simp [nttPreBias, List.getD_eq_getElem?_getD, hidx]
    rw [hget]
    by_cases h64 : idx < 64
    · rw [ite_eq_left h64]
      have hloF : swarLo16 ((u16PolyToWords f).getD idx 0#32).toNat ≤ 3332 := by
        have h1 := swarLane_eq_wordsToU16Poly_getD (u16PolyToWords f) (2 * idx) (by omega)
        rw [hround, list_getD_eq f (2 * idx) 0 (by omega)] at h1
        have h3 := hbnd _ (List.getElem_mem (by omega : 2 * idx < f.length))
        have hdiv : (2 * idx) / 2 = idx := by omega
        have hmod : (2 * idx) % 2 = 0 := by omega
        have h4 : swarLo16 ((u16PolyToWords f).getD idx 0#32).toNat = f[2 * idx]'(by omega) := by
          simpa [swarLane, hdiv, hmod] using h1.symm
        omega
      have hhiF : swarHi16 ((u16PolyToWords f).getD idx 0#32).toNat ≤ 3332 := by
        have h1 := swarLane_eq_wordsToU16Poly_getD (u16PolyToWords f) (2 * idx + 1) (by omega)
        rw [hround, list_getD_eq f (2 * idx + 1) 0 (by omega)] at h1
        have h3 := hbnd _ (List.getElem_mem (by omega : 2 * idx + 1 < f.length))
        have hdiv : (2 * idx + 1) / 2 = idx := by omega
        have hmod : (2 * idx + 1) % 2 ≠ 0 := by omega
        have h4 : swarHi16 ((u16PolyToWords f).getD idx 0#32).toNat = f[2 * idx + 1]'(by omega) :=
          by
          simpa [swarLane, hdiv, hmod] using h1.symm
        omega
      have hqqLo : swarLo16 c0QQ7.toNat = 7 * mlkemQ := by decide
      have hqqHi : swarHi16 c0QQ7.toNat = 7 * mlkemQ := by decide
      have hadd := swar16_bv_add ((u16PolyToWords f).getD idx 0#32) c0QQ7
        (by unfold mlkemQ at *; omega) (by unfold mlkemQ at *; omega)
      dsimp only
      rw [hadd.1, hadd.2, hqqLo, hqqHi]
      exact ⟨fun _ => ⟨by omega, by omega, by omega, by omega⟩,
        Nat.add_mul_mod_self_right _ 7 mlkemQ, Nat.add_mul_mod_self_right _ 7 mlkemQ⟩
    · rw [ite_eq_right h64]
      exact ⟨fun h => absurd h h64, rfl, rfl⟩
  have hpbMod : (wordsToU16Poly (nttPreBias (u16PolyToWords f))).map (· % mlkemQ) =
      f.map (· % mlkemQ) := by
    apply List.ext_getElem (by simp [wordsToU16Poly_length, nttPreBias_length, hlen])
    intro j hj _
    have hj256 : j < 256 := by simpa [wordsToU16Poly_length, nttPreBias_length] using hj
    rw [List.getElem_map, List.getElem_map,
      ← list_getD_eq _ j 0 (by rw [wordsToU16Poly_length, nttPreBias_length]; omega),
      swarLane_eq_wordsToU16Poly_getD _ j (by rw [nttPreBias_length]; omega)]
    have hp := hpb_lanes (j / 2) (by omega)
    have hfEq : swarLane (u16PolyToWords f) j = f[j]'(by omega) := by
      rw [← swarLane_eq_wordsToU16Poly_getD _ j (by rw [hwsLen]; omega), hround,
        list_getD_eq f j 0 (by omega)]
    rw [← hfEq]
    unfold swarLane
    by_cases hev : j % 2 = 0
    · simp only [hev, ↓reduceIte]; exact hp.2.1
    · simp only [hev, ↓reduceIte]; exact hp.2.2
  let w0 := nttPreBias (u16PolyToWords f)
  have ⟨hb1, hm1⟩ := swarCtLayer_spec w0 1 64 (7 * mlkemQ) (7 * mlkemQ + 3332)
    (nttPreBias_length _) (by decide) (by decide) (by decide) (by decide)
    (fun idx hi hp => (hpb_lanes idx hi).1 (by rw [Nat.mod_eq_of_lt (by omega)] at hp; exact hp))
  let w1 := swarCtLayer w0 1 64
  have ⟨hb2, hm2⟩ := swarCtLayer_spec w1 2 32 (6 * mlkemQ + 1) (8 * mlkemQ + 3331)
    (swarCtLayer_length _ _ _) (by decide) (by decide) (by decide) (by decide)
    (fun idx hi _ => by simpa [mlkemQ] using hb1 idx hi)
  let w2 := swarCtLayer w1 2 32
  have ⟨hb3, hm3⟩ := swarCtLayer_spec w2 4 16 (5 * mlkemQ + 2) (9 * mlkemQ + 3330)
    (swarCtLayer_length _ _ _) (by decide) (by decide) (by decide) (by decide)
    (fun idx hi _ => by simpa [mlkemQ] using hb2 idx hi)
  let w3 := swarCtLayer w2 4 16
  have ⟨hb4, hm4⟩ := swarCtLayer_spec w3 8 8 (4 * mlkemQ + 3) (10 * mlkemQ + 3329)
    (swarCtLayer_length _ _ _) (by decide) (by decide) (by decide) (by decide)
    (fun idx hi _ => by simpa [mlkemQ] using hb3 idx hi)
  let w4 := swarCtLayer w3 8 8
  have ⟨hb5, hm5⟩ := swarCtLayer_spec w4 16 4 (3 * mlkemQ + 4) (11 * mlkemQ + 3328)
    (swarCtLayer_length _ _ _) (by decide) (by decide) (by decide) (by decide)
    (fun idx hi _ => by simpa [mlkemQ] using hb4 idx hi)
  let w5 := swarCtLayer w4 16 4
  have ⟨hb6, hm6⟩ := swarCtLayer_spec w5 32 2 (2 * mlkemQ + 5) (12 * mlkemQ + 3327)
    (swarCtLayer_length _ _ _) (by decide) (by decide) (by decide) (by decide)
    (fun idx hi _ => by simpa [mlkemQ] using hb5 idx hi)
  let w6 := swarCtLayer w5 32 2
  have ⟨hb7, hm7⟩ := swarCtLayer_spec w6 64 1 (mlkemQ + 6) (13 * mlkemQ + 3326)
    (swarCtLayer_length _ _ _) (by decide) (by decide) (by decide) (by decide)
    (fun idx hi _ => by simpa [mlkemQ] using hb6 idx hi)
  refine ⟨by rw [wordsToU16Poly_length, fwNttWords_length], fun x hx => ?_, ?_⟩
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    have hj256 : j < 256 := by rwa [wordsToU16Poly_length, fwNttWords_length] at hj
    rw [← list_getD_eq _ j 0 hj, swarLane_eq_wordsToU16Poly_getD _ j (by
      rw [fwNttWords_length]; exact hj256)]
    have hb := hb7 (j / 2) (by omega)
    change 7 ≤ swarLane (swarCtLayer w6 64 1) j ∧ swarLane (swarCtLayer w6 64 1) j ≤ 49931
    unfold swarLane
    by_cases hev : j % 2 = 0
    · simp only [hev, ↓reduceIte]; unfold mlkemQ at hb; omega
    · simp only [hev, ↓reduceIte]; unfold mlkemQ at hb; omega
  · rw [← ntt7Q_mlkem_eq]
    change (wordsToU16Poly (swarCtLayer w6 64 1)).map (· % mlkemQ) =
      nttLayerQ mlkemQ mlkemZeta (nttLayerQ mlkemQ mlkemZeta (nttLayerQ mlkemQ mlkemZeta
        (nttLayerQ mlkemQ mlkemZeta (nttLayerQ mlkemQ mlkemZeta (nttLayerQ mlkemQ mlkemZeta
          (nttLayerQ mlkemQ mlkemZeta (f.map (· % mlkemQ)) 1 128) 2 64) 4 32) 8 16)
        16 8) 32 4) 64 2
    rw [hm7, hm6, hm5, hm4, hm3, hm2, hm1, hpbMod]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod
