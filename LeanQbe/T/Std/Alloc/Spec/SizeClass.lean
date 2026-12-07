/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/-!
# Verified 23-Class `mallocng`-Style Single-Page Slab Size Classes (`SizeClass`)

Pure `<= std3` specification and mathematical properties of the 23 16-byte-aligned single-page
slab size classes (`16..2048 B`) for `C0Alloc`:

* `classSlotSize : Fin 23 → Nat` — exact 16-byte-aligned strides (`16, 32, ..., 2048`).
* `classSlotsPerPage : Fin 23 → Nat` — exact slot counts per 4 KiB page (`256, 128, ..., 2`).
* `classPageOrder : Fin 23 → Nat` — buddy page order (`0`, i.e. single 4 KiB page per slab).
* `classRecip : Fin 23 → Nat` — exact 16-bit magic reciprocals `ceil(65536 / (stride / 16))`
  enabling division-free `O(1)` slot recovery in `c0_try_free`.
* `c0SizeToClass : Nat → Nat` — exact depth-4 C0 decision tree for `1 ≤ n ≤ 2048`.
* `sizeToClass : Nat → Option (Fin 23)` — total mapping with `sizeToClass n = some c` iff
  `1 ≤ n ≤ 2048` and `c` is the smallest class with `n ≤ classSlotSize c`.

Key theorems proved (`<= std3`, `0` sorry):
1. Table invariants: 16-byte alignment, strict monotonicity of slot sizes, strict
   anti-monotonicity of slot counts, `classSlotsPerPage c ≤ 256`,
   `classSlotsPerPage c * classSlotSize c ≤ 4096 * 2 ^ (classPageOrder c)`, and
   `>= 97.65%` page packing density (`>= 4000 / 4096` bytes usable per page).
2. Bijection / Galois characterization: `sizeToClass n = some c ↔ classMinSize c ≤ n ∧
   n ≤ classSlotSize c`, minimality, monotonicity, and canonical retraction
   `sizeToClass (classSlotSize c) = some c`.
3. Exact internal fragmentation bounds:
   - `1 ≤ n ≤ 128`: `< 16 B` slack (`0%` waste on 16-byte-aligned requests).
   - `64 ≤ n ≤ 1360` (classes `3..21`): worst-case `< 25%` (`4 * (slot - n) < slot`) and
     per-class & aggregate uniform average `< 12.5%` (`8 * waste < slot` and `8 * waste < req`).
   - `64 ≤ n ≤ 816` (classes `3..19`): worst-case `< 20%` of slot and `< 25%` over request.
   - `64 ≤ n ≤ 2048`: aggregate uniform average `< 14%` (`< 25%`), worst-case `< 34%` of slot.
4. Division-free reciprocal slot recovery (`classRecip_exact`, `classRecip_slot_iff`).
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.Std.Alloc.Spec

/-! ## 1. Core Constants and Size-Class Tables -/

/-- Number of small slab size classes (`0..22`). -/
abbrev numClasses : Nat := 23

/-- Slab page size in bytes (`4 KiB`). -/
abbrev pageSize : Nat := 4096

/-- Maximum byte request served by the small slab front-end (`2 KiB`). -/
abbrev maxSmallSize : Nat := 2048

/-- Mandatory pointer and stride alignment in bytes (`16 B`, SysV LP64 / SIMD). -/
abbrev minSlotAlign : Nat := 16

/-- Maximum number of slots per 4 KiB slab page (`256`, fitting in `u64 bm[4]`). -/
abbrev maxSlotsPerPage : Nat := 256

/-- Byte stride (usable slot capacity) of slab size class `c ∈ Fin 23`. -/
def classSlotSize (c : Fin 23) : Nat :=
  match c.val with
  | 0  => 16
  | 1  => 32
  | 2  => 48
  | 3  => 64
  | 4  => 80
  | 5  => 96
  | 6  => 112
  | 7  => 128
  | 8  => 160
  | 9  => 192
  | 10 => 224
  | 11 => 256
  | 12 => 288
  | 13 => 336
  | 14 => 400
  | 15 => 448
  | 16 => 512
  | 17 => 576
  | 18 => 672
  | 19 => 816
  | 20 => 1024
  | 21 => 1360
  | _  => 2048

/-- Number of homogeneous slots fitting in one `4 KiB` slab page for class `c`. -/
def classSlotsPerPage (c : Fin 23) : Nat :=
  match c.val with
  | 0  => 256
  | 1  => 128
  | 2  => 85
  | 3  => 64
  | 4  => 51
  | 5  => 42
  | 6  => 36
  | 7  => 32
  | 8  => 25
  | 9  => 21
  | 10 => 18
  | 11 => 16
  | 12 => 14
  | 13 => 12
  | 14 => 10
  | 15 => 9
  | 16 => 8
  | 17 => 7
  | 18 => 6
  | 19 => 5
  | 20 => 4
  | 21 => 3
  | _  => 2

/-- Backing buddy page order for slab class `c` (`0` = single 4 KiB page for all 23 classes). -/
def classPageOrder (_ : Fin 23) : Nat := 0

/-- 16-bit magic reciprocal `ceil(65536 / (classSlotSize c / 16))` for division-free `free`. -/
def classRecip (c : Fin 23) : Nat :=
  match c.val with
  | 0  => 65536
  | 1  => 32768
  | 2  => 21846
  | 3  => 16384
  | 4  => 13108
  | 5  => 10923
  | 6  => 9363
  | 7  => 8192
  | 8  => 6554
  | 9  => 5462
  | 10 => 4682
  | 11 => 4096
  | 12 => 3641
  | 13 => 3121
  | 14 => 2622
  | 15 => 2341
  | 16 => 2048
  | 17 => 1821
  | 18 => 1561
  | 19 => 1286
  | 20 => 1024
  | 21 => 772
  | _  => 512

/-- Minimum positive byte request mapped to class `c`. -/
def classMinSize (c : Fin 23) : Nat :=
  match h : c.val with
  | 0 => 1
  | k + 1 => classSlotSize ⟨k, by omega⟩ + 1

/-- Pure arithmetic decision tree matching `c0_size_to_class(u64 sz)` for `1 ≤ sz ≤ 2048`. -/
def c0SizeToClass (sz : Nat) : Nat :=
  if sz ≤ 128 then
    (sz - 1) >>> 4
  else if sz ≤ 448 then
    if sz ≤ 256 then
      if sz ≤ 192 then (if sz ≤ 160 then 8 else 9)
      else (if sz ≤ 224 then 10 else 11)
    else
      if sz ≤ 336 then (if sz ≤ 288 then 12 else 13)
      else (if sz ≤ 400 then 14 else 15)
  else if sz ≤ 816 then
    if sz ≤ 576 then (if sz ≤ 512 then 16 else 17)
    else (if sz ≤ 672 then 18 else 19)
  else if sz ≤ 1360 then
    if sz ≤ 1024 then 20 else 21
  else
    22

theorem c0SizeToClass_lt (sz : Nat) : c0SizeToClass sz < 23 := by
  unfold c0SizeToClass
  split
  · rw [Nat.shiftRight_eq_div_pow]; omega
  · repeat (split <;> try omega)

/-- Total mapping from byte request `n` to its smallest covering slab class (`1 ≤ n ≤ 2048`). -/
def sizeToClass (n : Nat) : Option (Fin 23) :=
  if 1 ≤ n ∧ n ≤ maxSmallSize then
    some ⟨c0SizeToClass n, c0SizeToClass_lt n⟩
  else
    none

/-! ## 2. Table Structural Invariants -/

theorem classSlotSize_ge_16 (c : Fin 23) : 16 ≤ classSlotSize c := by
  revert c; decide

theorem classSlotSize_le_2048 (c : Fin 23) : classSlotSize c ≤ 2048 := by
  revert c; decide

theorem classSlotSize_pos (c : Fin 23) : 0 < classSlotSize c := by
  have := classSlotSize_ge_16 c; omega

theorem classSlotSize_aligned16 (c : Fin 23) : classSlotSize c % 16 = 0 := by
  revert c; decide

theorem classSlotSize_strictMono : ∀ c₁ c₂ : Fin 23, c₁ < c₂ →
    classSlotSize c₁ < classSlotSize c₂ := by
  decide

theorem classSlotSize_mono : ∀ c₁ c₂ : Fin 23, c₁ ≤ c₂ →
    classSlotSize c₁ ≤ classSlotSize c₂ := by
  decide

theorem classSlotSize_lt_iff (c₁ c₂ : Fin 23) :
    classSlotSize c₁ < classSlotSize c₂ ↔ c₁ < c₂ := by
  revert c₁ c₂; decide

theorem classSlotSize_inj {c₁ c₂ : Fin 23} (h : classSlotSize c₁ = classSlotSize c₂) :
    c₁ = c₂ := by
  have h1 : ∀ a b : Fin 23, classSlotSize a = classSlotSize b → a = b := by decide
  exact h1 c₁ c₂ h

theorem classSlotsPerPage_ge_2 (c : Fin 23) : 2 ≤ classSlotsPerPage c := by
  revert c; decide

theorem classSlotsPerPage_pos (c : Fin 23) : 0 < classSlotsPerPage c := by
  have := classSlotsPerPage_ge_2 c; omega

theorem classSlotsPerPage_le_256 (c : Fin 23) : classSlotsPerPage c ≤ 256 := by
  revert c; decide

theorem classSlotsPerPage_eq_div (c : Fin 23) :
    classSlotsPerPage c = pageSize / classSlotSize c := by
  revert c; decide

theorem classSlotsPerPage_strictAnti : ∀ c₁ c₂ : Fin 23, c₁ < c₂ →
    classSlotsPerPage c₂ < classSlotsPerPage c₁ := by
  decide

theorem classPageOrder_eq_zero (c : Fin 23) : classPageOrder c = 0 := rfl

theorem classSlotsPerPage_mul_le_page (c : Fin 23) :
    classSlotsPerPage c * classSlotSize c ≤ 4096 * 2 ^ (classPageOrder c) := by
  revert c; decide

theorem classSlotsPerPage_mul_le_4096 (c : Fin 23) :
    classSlotsPerPage c * classSlotSize c ≤ 4096 := by
  revert c; decide

/-- Every slab class uses at least `4000 / 4096` bytes (`>= 97.65%` page packing density). -/
theorem classPageUtil_ge_4000 (c : Fin 23) :
    4000 ≤ classSlotsPerPage c * classSlotSize c := by
  revert c; decide

/-- Every slab class achieves `>= 97.6%` page utilization (`<= 96` unused tail bytes per page). -/
theorem classPageUtil_ge_976_permille (c : Fin 23) :
    976 * (4096 * 2 ^ (classPageOrder c)) ≤ 1000 * (classSlotsPerPage c * classSlotSize c) := by
  revert c; decide

theorem classPageSlack_le_96 (c : Fin 23) :
    4096 - classSlotsPerPage c * classSlotSize c ≤ 96 := by
  revert c; decide

theorem classMinSize_pos (c : Fin 23) : 1 ≤ classMinSize c := by
  revert c; decide

theorem classMinSize_le_slot (c : Fin 23) : classMinSize c ≤ classSlotSize c := by
  revert c; decide

theorem classSlotSize_lt_classMinSize {a b : Fin 23} (h : a < b) :
    classSlotSize a < classMinSize b := by
  have hall : ∀ x y : Fin 23, x < y → classSlotSize x < classMinSize y := by decide
  exact hall a b h

/-! ## 3. `sizeToClass` Exact Specification & Bijection Properties -/

@[simp] theorem sizeToClass_zero : sizeToClass 0 = none := by
  simp [sizeToClass]

theorem sizeToClass_of_gt {n : Nat} (h : 2048 < n) : sizeToClass n = none := by
  simp [sizeToClass, maxSmallSize, Nat.not_le_of_gt h]

theorem sizeToClass_isSome_iff (n : Nat) :
    (sizeToClass n).isSome ↔ 1 ≤ n ∧ n ≤ 2048 := by
  unfold sizeToClass maxSmallSize
  split <;> simp_all

theorem sizeToClass_eq_c0SizeToClass {n : Nat} (hlo : 1 ≤ n) (hhi : n ≤ 2048) :
    sizeToClass n = some ⟨c0SizeToClass n, c0SizeToClass_lt n⟩ := by
  simp [sizeToClass, maxSmallSize, hlo, hhi]

private theorem classMinSize_small_fin :
    ∀ x : Fin 8, classMinSize ⟨x.val, Nat.lt_trans x.isLt (by decide)⟩ = 16 * x.val + 1 := by
  decide

private theorem classSlotSize_small_fin :
    ∀ x : Fin 8, classSlotSize ⟨x.val, Nat.lt_trans x.isLt (by decide)⟩ = 16 * (x.val + 1) := by
  decide

private theorem classMinSize_small {k : Nat} (hk : k < 8) :
    classMinSize ⟨k, by omega⟩ = 16 * k + 1 :=
  classMinSize_small_fin ⟨k, hk⟩

private theorem classSlotSize_small {k : Nat} (hk : k < 8) :
    classSlotSize ⟨k, by omega⟩ = 16 * (k + 1) :=
  classSlotSize_small_fin ⟨k, hk⟩

private theorem c0SizeToClass_bounds {n : Nat} (hlo : 1 ≤ n) (hhi : n ≤ 2048) :
    let c : Fin 23 := ⟨c0SizeToClass n, c0SizeToClass_lt n⟩
    classMinSize c ≤ n ∧ n ≤ classSlotSize c := by
  dsimp only
  by_cases h128 : n ≤ 128
  · have heq : c0SizeToClass n = (n - 1) >>> 4 := by simp [c0SizeToClass, h128]
    have hk : (n - 1) >>> 4 < 8 := by rw [Nat.shiftRight_eq_div_pow]; omega
    have hfin : (⟨c0SizeToClass n, c0SizeToClass_lt n⟩ : Fin 23) = ⟨(n - 1) >>> 4, by omega⟩ :=
      Fin.ext heq
    rw [hfin, classMinSize_small hk, classSlotSize_small hk, Nat.shiftRight_eq_div_pow]
    omega
  · have hcases : ∀ k : Nat, (hk : k < 23) → c0SizeToClass n = k →
        classMinSize ⟨k, hk⟩ ≤ n → n ≤ classSlotSize ⟨k, hk⟩ →
        classMinSize ⟨c0SizeToClass n, c0SizeToClass_lt n⟩ ≤ n ∧
        n ≤ classSlotSize ⟨c0SizeToClass n, c0SizeToClass_lt n⟩ := by
      intro k hk heq h1 h2
      have hfin : (⟨c0SizeToClass n, c0SizeToClass_lt n⟩ : Fin 23) = ⟨k, hk⟩ := Fin.ext heq
      rw [hfin]; exact ⟨h1, h2⟩
    by_cases h448 : n ≤ 448
    · by_cases h256 : n ≤ 256
      · by_cases h192 : n ≤ 192
        · by_cases h160 : n ≤ 160
          · exact hcases 8 (by decide) (by simp [c0SizeToClass, h128, h448, h256, h192, h160])
              (by simp [classMinSize, classSlotSize]; omega)
              (by simp [classSlotSize]; omega)
          · exact hcases 9 (by decide) (by simp [c0SizeToClass, h128, h448, h256, h192, h160])
              (by simp [classMinSize, classSlotSize]; omega)
              (by simp [classSlotSize]; omega)
        · by_cases h224 : n ≤ 224
          · exact hcases 10 (by decide) (by simp [c0SizeToClass, h128, h448, h256, h192, h224])
              (by simp [classMinSize, classSlotSize]; omega)
              (by simp [classSlotSize]; omega)
          · exact hcases 11 (by decide) (by simp [c0SizeToClass, h128, h448, h256, h192, h224])
              (by simp [classMinSize, classSlotSize]; omega)
              (by simp [classSlotSize]; omega)
      · by_cases h336 : n ≤ 336
        · by_cases h288 : n ≤ 288
          · exact hcases 12 (by decide) (by simp [c0SizeToClass, h128, h448, h256, h336, h288])
              (by simp [classMinSize, classSlotSize]; omega)
              (by simp [classSlotSize]; omega)
          · exact hcases 13 (by decide) (by simp [c0SizeToClass, h128, h448, h256, h336, h288])
              (by simp [classMinSize, classSlotSize]; omega)
              (by simp [classSlotSize]; omega)
        · by_cases h400 : n ≤ 400
          · exact hcases 14 (by decide) (by simp [c0SizeToClass, h128, h448, h256, h336, h400])
              (by simp [classMinSize, classSlotSize]; omega)
              (by simp [classSlotSize]; omega)
          · exact hcases 15 (by decide) (by simp [c0SizeToClass, h128, h448, h256, h336, h400])
              (by simp [classMinSize, classSlotSize]; omega)
              (by simp [classSlotSize]; omega)
    · by_cases h816 : n ≤ 816
      · by_cases h576 : n ≤ 576
        · by_cases h512 : n ≤ 512
          · exact hcases 16 (by decide) (by simp [c0SizeToClass, h128, h448, h816, h576, h512])
              (by simp [classMinSize, classSlotSize]; omega)
              (by simp [classSlotSize]; omega)
          · exact hcases 17 (by decide) (by simp [c0SizeToClass, h128, h448, h816, h576, h512])
              (by simp [classMinSize, classSlotSize]; omega)
              (by simp [classSlotSize]; omega)
        · by_cases h672 : n ≤ 672
          · exact hcases 18 (by decide) (by simp [c0SizeToClass, h128, h448, h816, h576, h672])
              (by simp [classMinSize, classSlotSize]; omega)
              (by simp [classSlotSize]; omega)
          · exact hcases 19 (by decide) (by simp [c0SizeToClass, h128, h448, h816, h576, h672])
              (by simp [classMinSize, classSlotSize]; omega)
              (by simp [classSlotSize]; omega)
      · by_cases h1360 : n ≤ 1360
        · by_cases h1024 : n ≤ 1024
          · exact hcases 20 (by decide) (by simp [c0SizeToClass, h128, h448, h816, h1360, h1024])
              (by simp [classMinSize, classSlotSize]; omega)
              (by simp [classSlotSize]; omega)
          · exact hcases 21 (by decide) (by simp [c0SizeToClass, h128, h448, h816, h1360, h1024])
              (by simp [classMinSize, classSlotSize]; omega)
              (by simp [classSlotSize]; omega)
        · exact hcases 22 (by decide) (by simp [c0SizeToClass, h128, h448, h816, h1360])
            (by simp [classMinSize, classSlotSize]; omega)
            (by simp [classSlotSize]; omega)

/-- Exact interval characterization: `sizeToClass n = some c` iff `n ∈ [classMinSize c, slot c]`. -/
theorem sizeToClass_eq_some_iff (n : Nat) (c : Fin 23) :
    sizeToClass n = some c ↔ classMinSize c ≤ n ∧ n ≤ classSlotSize c := by
  constructor
  · intro h
    unfold sizeToClass maxSmallSize at h
    split at h
    · rename_i hr
      have hc : (⟨c0SizeToClass n, c0SizeToClass_lt n⟩ : Fin 23) = c := Option.some.inj h
      subst hc
      exact c0SizeToClass_bounds hr.1 hr.2
    · cases h
  · rintro ⟨hlo, hhi⟩
    have hmin := classMinSize_pos c
    have hmax := classSlotSize_le_2048 c
    have hlo1 : 1 ≤ n := by omega
    have hhi1 : n ≤ 2048 := by omega
    rw [sizeToClass_eq_c0SizeToClass hlo1 hhi1]
    congr 1
    have ⟨hlo₀, hhi₀⟩ := c0SizeToClass_bounds hlo1 hhi1
    by_cases hlt : (⟨c0SizeToClass n, c0SizeToClass_lt n⟩ : Fin 23) < c
    · have := classSlotSize_lt_classMinSize hlt; omega
    · by_cases hgt : c < (⟨c0SizeToClass n, c0SizeToClass_lt n⟩ : Fin 23)
      · have := classSlotSize_lt_classMinSize hgt; omega
      · exact Fin.ext (by omega)

/-- Every request `1 ≤ n ≤ 2048` maps to a valid class `c` with `n ≤ classSlotSize c`. -/
theorem sizeToClass_of_range {n : Nat} (hlo : 1 ≤ n) (hhi : n ≤ 2048) :
    ∃ c : Fin 23, sizeToClass n = some c ∧ n ≤ classSlotSize c := by
  refine ⟨⟨c0SizeToClass n, c0SizeToClass_lt n⟩, sizeToClass_eq_c0SizeToClass hlo hhi, ?_⟩
  exact ((sizeToClass_eq_some_iff n _).mp (sizeToClass_eq_c0SizeToClass hlo hhi)).2

theorem sizeToClass_le_slot {n : Nat} {c : Fin 23} (h : sizeToClass n = some c) :
    n ≤ classSlotSize c :=
  ((sizeToClass_eq_some_iff n c).mp h).2

theorem sizeToClass_ge_min {n : Nat} {c : Fin 23} (h : sizeToClass n = some c) :
    classMinSize c ≤ n :=
  ((sizeToClass_eq_some_iff n c).mp h).1

/-- `sizeToClass n = some c` picks the smallest class whose slot size covers `n`. -/
theorem sizeToClass_minimal {n : Nat} {c c' : Fin 23}
    (h : sizeToClass n = some c) (hfit : n ≤ classSlotSize c') : c ≤ c' := by
  have hlo := sizeToClass_ge_min h
  by_cases hlt : c' < c
  · have := classSlotSize_lt_classMinSize hlt
    omega
  · exact Nat.le_of_not_lt hlt

/-- Canonical retraction (bijection on canonical slot sizes): `sizeToClass (slot c) = some c`. -/
theorem sizeToClass_classSlotSize (c : Fin 23) :
    sizeToClass (classSlotSize c) = some c :=
  (sizeToClass_eq_some_iff (classSlotSize c) c).mpr ⟨classMinSize_le_slot c, Nat.le_refl _⟩

theorem sizeToClass_mono {n₁ n₂ : Nat} {c₁ c₂ : Fin 23}
    (h₁ : sizeToClass n₁ = some c₁) (h₂ : sizeToClass n₂ = some c₂) (hle : n₁ ≤ n₂) :
    c₁ ≤ c₂ :=
  sizeToClass_minimal h₁ (Nat.le_trans hle (sizeToClass_le_slot h₂))

/-- Exact closed form for tiny requests `1 ≤ n ≤ 128`: `(n - 1) >>> 4`. -/
theorem sizeToClass_small_formula {n : Nat} (hlo : 1 ≤ n) (hhi : n ≤ 128) :
    sizeToClass n = some ⟨(n - 1) >>> 4, by rw [Nat.shiftRight_eq_div_pow]; omega⟩ := by
  rw [sizeToClass_eq_c0SizeToClass hlo (by omega)]
  congr 1
  apply Fin.ext
  simp [c0SizeToClass, hhi]

/-! ## 4. Internal Fragmentation Bounds -/

/-- For `1 ≤ n ≤ 128`, every slot is within `< 16` bytes of the requested size. -/
theorem sizeToClass_small_waste_lt_16 {n : Nat} {c : Fin 23}
    (hlo : 1 ≤ n) (hhi : n ≤ 128) (h : sizeToClass n = some c) :
    classSlotSize c - n < 16 := by
  have hs := sizeToClass_small_formula hlo hhi
  rw [hs] at h
  have hc := Option.some.inj h
  subst hc
  have hk : (n - 1) >>> 4 < 8 := by rw [Nat.shiftRight_eq_div_pow]; omega
  rw [classSlotSize_small hk, Nat.shiftRight_eq_div_pow]
  omega

/-- Zero internal fragmentation for every 16-byte-aligned request `16, 32, ..., 128`. -/
theorem sizeToClass_aligned16_small_zero_waste {n : Nat} {c : Fin 23}
    (hlo : 1 ≤ n) (hhi : n ≤ 128) (hal : n % 16 = 0) (h : sizeToClass n = some c) :
    classSlotSize c = n := by
  have hle := sizeToClass_le_slot h
  have hw := sizeToClass_small_waste_lt_16 hlo hhi h
  have hca := classSlotSize_aligned16 c
  omega

/-- Strict `< 25%` worst-case slot waste for all `64 ≤ n ≤ 1360` (classes `3..21`). -/
theorem sizeToClass_frag_lt_25pct_le_1360 {n : Nat} {c : Fin 23}
    (hlo : 64 ≤ n) (hhi : n ≤ 1360) (h : sizeToClass n = some c) :
    4 * (classSlotSize c - n) < classSlotSize c := by
  have hge := sizeToClass_ge_min h
  have hle := sizeToClass_le_slot h
  have hc : 3 ≤ c.val ∧ c.val ≤ 21 := by
    have h1 : ∀ x : Fin 23, 64 ≤ classSlotSize x → 3 ≤ x.val := by decide
    have h2 : ∀ x : Fin 23, classMinSize x ≤ 1360 → x.val ≤ 21 := by decide
    exact ⟨h1 c (by omega), h2 c (by omega)⟩
  have hworst : ∀ x : Fin 23, 3 ≤ x.val → x.val ≤ 21 →
      4 * (classSlotSize x - classMinSize x) < classSlotSize x := by
    decide
  have := hworst c hc.1 hc.2
  omega

/-- Strict `< 20%` slot waste and `< 25%` request overhead for `64 ≤ n ≤ 816` (`c ∈ 3..19`). -/
theorem sizeToClass_frag_lt_20pct_le_816 {n : Nat} {c : Fin 23}
    (hlo : 64 ≤ n) (hhi : n ≤ 816) (h : sizeToClass n = some c) :
    5 * (classSlotSize c - n) < classSlotSize c ∧ 4 * (classSlotSize c - n) < n := by
  have hge := sizeToClass_ge_min h
  have hle := sizeToClass_le_slot h
  by_cases hn64 : n = 64
  · subst hn64
    have h3 : sizeToClass 64 = some ⟨3, by decide⟩ := by decide
    rw [h3] at h
    have hc := Option.some.inj h
    subst hc
    decide
  · have hc : 4 ≤ c.val ∧ c.val ≤ 19 := by
      have h1 : ∀ x : Fin 23, 65 ≤ classSlotSize x → 4 ≤ x.val := by decide
      have h2 : ∀ x : Fin 23, classMinSize x ≤ 816 → x.val ≤ 19 := by decide
      exact ⟨h1 c (by omega), h2 c (by omega)⟩
    have hworst : ∀ x : Fin 23, 4 ≤ x.val → x.val ≤ 19 →
        5 * (classSlotSize x - classMinSize x) < classSlotSize x ∧
        4 * (classSlotSize x - classMinSize x) < classMinSize x := by
      decide
    have ⟨hw1, hw2⟩ := hworst c hc.1 hc.2
    omega

/-- For all `17 ≤ n ≤ 2048`, the allocated slot is strictly `< 2 * n` (`< 50%` slot waste). -/
theorem sizeToClass_slot_lt_two_mul {n : Nat} {c : Fin 23}
    (hlo : 17 ≤ n) (hhi : n ≤ 2048) (h : sizeToClass n = some c) :
    classSlotSize c < 2 * n := by
  have hge := sizeToClass_ge_min h
  have hle := sizeToClass_le_slot h
  have hc : 1 ≤ c.val := by
    have h1 : ∀ x : Fin 23, 17 ≤ classSlotSize x → 1 ≤ x.val := by decide
    exact h1 c (by omega)
  have hworst : ∀ x : Fin 23, 1 ≤ x.val → classSlotSize x < 2 * classMinSize x := by
    decide
  have := hworst c hc
  omega

/-- Across the entire `64 ≤ n ≤ 2048` slab range, worst-case slot waste is `<= 687 / 2048 < 34%`. -/
theorem sizeToClass_frag_le_34pct_ge_64 {n : Nat} {c : Fin 23}
    (hlo : 64 ≤ n) (hhi : n ≤ 2048) (h : sizeToClass n = some c) :
    2048 * (classSlotSize c - n) ≤ 687 * classSlotSize c ∧
    100 * (classSlotSize c - n) ≤ 34 * classSlotSize c := by
  have hge := sizeToClass_ge_min h
  have hle := sizeToClass_le_slot h
  have hc : 3 ≤ c.val := by
    have h1 : ∀ x : Fin 23, 64 ≤ classSlotSize x → 3 ≤ x.val := by decide
    exact h1 c (by omega)
  have hworst : ∀ x : Fin 23, 3 ≤ x.val →
      2048 * (classSlotSize x - classMinSize x) ≤ 687 * classSlotSize x ∧
      100 * (classSlotSize x - classMinSize x) ≤ 34 * classSlotSize x := by
    decide
  have ⟨hw1, hw2⟩ := hworst c hc
  omega

/-- Sum of `classSlotSize c - n` over all `n ∈ [classMinSize c, classSlotSize c]`. -/
def classWasteSum (c : Fin 23) : Nat :=
  let d := classSlotSize c - classMinSize c
  d * (d + 1) / 2

/-- Sum of `classSlotSize c` over all `n ∈ [classMinSize c, classSlotSize c]`. -/
def classSlotSum (c : Fin 23) : Nat :=
  (classSlotSize c - classMinSize c + 1) * classSlotSize c

/-- Sum of `n` over all `n ∈ [classMinSize c, classSlotSize c]`. -/
def classReqSum (c : Fin 23) : Nat :=
  classSlotSum c - classWasteSum c

/-- Every class `c ∈ [3..21]` (`49..1360 B`, covering `>= 64 B` up to `1360 B`) has uniform average
    internal fragmentation strictly `< 12.5%` (`8 * classWasteSum c < classSlotSum c`). -/
theorem classAvgFrag_lt_12_5pct (c : Fin 23) (hlo : 3 ≤ c.val) (hhi : c.val ≤ 21) :
    8 * classWasteSum c < classSlotSum c := by
  revert c hlo hhi; decide

/-- Every class `c ∈ [1..22]` (`17..2048 B`) has uniform average internal fragmentation
    strictly `< 25%` (`4 * classWasteSum c < classSlotSum c`). -/
theorem classAvgFrag_lt_25pct_all_ge_1 (c : Fin 23) (hlo : 1 ≤ c.val) :
    4 * classWasteSum c < classSlotSum c := by
  revert c hlo; decide

/-- Sum of `f c` across classes `lo ≤ c.val ≤ hi` (`lo, hi < 23`). -/
def classesSum (lo hi : Nat) (f : Fin 23 → Nat) : Nat :=
  (List.finRange 23).foldl (fun acc c => if lo ≤ c.val ∧ c.val ≤ hi then acc + f c else acc) 0

/-- Aggregate uniform average internal fragmentation over `65..1360 B` (classes `4..21`, and
    equivalently `64..1360 B` since `64` has 0 waste) is strictly `< 12.5%`! -/
theorem classesAvgFrag_64_1360_lt_12_5pct :
    8 * classesSum 4 21 classWasteSum < 64 + classesSum 4 21 classSlotSum ∧
    8 * classesSum 4 21 classWasteSum < 64 + classesSum 4 21 classReqSum := by
  decide

/-- Aggregate uniform average internal fragmentation over `64..2048 B` (classes `4..22` plus `64`)
    is `< 14%` of allocated bytes and `< 25%` of requested bytes. -/
theorem classesAvgFrag_64_2048_lt_14pct :
    100 * classesSum 4 22 classWasteSum < 14 * (64 + classesSum 4 22 classSlotSum) ∧
    4 * classesSum 4 22 classWasteSum < 64 + classesSum 4 22 classReqSum := by
  decide

/-! ## 5. Division-Free Reciprocal Slot Recovery (`classRecip`) -/

/-- `classRecip c` equals exact `ceil(65536 / (classSlotSize c / 16))`. -/
theorem classRecip_spec (c : Fin 23) :
    let k := classSlotSize c / 16
    classRecip c = (65536 + k - 1) / k := by
  revert c; decide

/-- Reciprocal product `q * classRecip c` never overflows `u32` for `q < 256`. -/
theorem classRecip_mul_lt_u32 (c : Fin 23) {q : Nat} (hq : q < 256) :
    q * classRecip c < 2 ^ 32 := by
  have hr : classRecip c ≤ 65536 := by revert c; decide
  have : q * classRecip c ≤ 255 * 65536 := Nat.mul_le_mul (by omega) hr
  omega

private theorem classRecip_error_bound (c : Fin 23) :
    let k := classSlotSize c / 16
    let r := classRecip c
    65536 ≤ k * r ∧ (classSlotsPerPage c - 1) * (k * r - 65536) < 65536 := by
  revert c; decide

/-- Exact completeness of reciprocal slot recovery across all 23 classes and every valid slot. -/
theorem classRecip_exact (c : Fin 23) {s : Nat} (hs : s < classSlotsPerPage c) :
    ((s * (classSlotSize c / 16)) * classRecip c) >>> 16 = s := by
  have ⟨hge, herr⟩ := classRecip_error_bound c
  have hrem_bound : s * (classSlotSize c / 16 * classRecip c - 65536) < 65536 := by
    have hle : s ≤ classSlotsPerPage c - 1 := by omega
    have hmul := Nat.mul_le_mul_right (classSlotSize c / 16 * classRecip c - 65536) hle
    omega
  have hexpand : (s * (classSlotSize c / 16)) * classRecip c =
      s * 65536 + s * (classSlotSize c / 16 * classRecip c - 65536) := by
    have hkr : classSlotSize c / 16 * classRecip c =
        65536 + (classSlotSize c / 16 * classRecip c - 65536) := by omega
    calc
      (s * (classSlotSize c / 16)) * classRecip c
          = s * (classSlotSize c / 16 * classRecip c) := Nat.mul_assoc _ _ _
      _ = s * (65536 + (classSlotSize c / 16 * classRecip c - 65536)) := congrArg (s * ·) hkr
      _ = s * 65536 + s * (classSlotSize c / 16 * classRecip c - 65536) := Nat.mul_add _ _ _
  rw [Nat.shiftRight_eq_div_pow, hexpand]
  have hpow : (2 : Nat) ^ 16 = 65536 := by decide
  rw [hpow, Nat.mul_comm s 65536, Nat.mul_add_div (by decide),
    Nat.div_eq_of_lt hrem_bound, Nat.add_zero]

/-- Reciprocal slot index recovery from a page offset `po < 4096`. -/
def recipSlotOfOffset (c : Fin 23) (po : Nat) : Nat :=
  ((po >>> 4) * classRecip c) >>> 16

/-- Completeness: every valid slot `s < classSlotsPerPage c` at offset `po = s * stride`
    satisfies `po < 4096`, `po % 16 = 0`, and `recipSlotOfOffset c po = s`. -/
theorem classRecip_slot_complete (c : Fin 23) {s : Nat} (hs : s < classSlotsPerPage c) :
    let po := s * classSlotSize c
    po < 4096 ∧ po % 16 = 0 ∧ recipSlotOfOffset c po = s := by
  have hfit := classSlotsPerPage_mul_le_4096 c
  have hal := classSlotSize_aligned16 c
  have hpos := classSlotSize_pos c
  have hpo_lt : s * classSlotSize c < 4096 := by
    have hmul : (s + 1) * classSlotSize c ≤ classSlotsPerPage c * classSlotSize c :=
      Nat.mul_le_mul_right _ hs
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega
  have hpo_mod : (s * classSlotSize c) % 16 = 0 := by
    rw [Nat.mul_mod, hal, Nat.mul_zero, Nat.zero_mod]
  have hdiv : (s * classSlotSize c) >>> 4 = s * (classSlotSize c / 16) := by
    rw [Nat.shiftRight_eq_div_pow]
    have h16 : classSlotSize c = 16 * (classSlotSize c / 16) := by omega
    have heq : s * classSlotSize c = 16 * (s * (classSlotSize c / 16)) := by
      calc
        s * classSlotSize c = s * (16 * (classSlotSize c / 16)) := by rw [← h16]
        _ = (s * 16) * (classSlotSize c / 16) := by rw [Nat.mul_assoc]
        _ = (16 * s) * (classSlotSize c / 16) := by rw [Nat.mul_comm s 16]
        _ = 16 * (s * (classSlotSize c / 16)) := by rw [Nat.mul_assoc]
    rw [heq]
    exact Nat.mul_div_cancel_left _ (by decide)
  refine ⟨hpo_lt, hpo_mod, ?_⟩
  unfold recipSlotOfOffset
  rw [hdiv]
  exact classRecip_exact c hs

/-- Soundness: if the C0 fast-check `(po & 15) == 0 ∧ s < slots ∧ s * stride == po` succeeds,
    then `po` is indeed exact slot `s = po / stride` with zero remainder. -/
theorem classRecip_slot_sound (c : Fin 23) {po : Nat}
    (_hs_lt : recipSlotOfOffset c po < classSlotsPerPage c)
    (heq : recipSlotOfOffset c po * classSlotSize c = po) :
    po / classSlotSize c = recipSlotOfOffset c po ∧ po % classSlotSize c = 0 := by
  have hpos := classSlotSize_pos c
  constructor
  · have h1 := Nat.mul_div_cancel (recipSlotOfOffset c po) hpos
    rwa [heq] at h1
  · have h2 := Nat.mul_mod_left (recipSlotOfOffset c po) (classSlotSize c)
    rwa [heq] at h2

/-- Exact bidirectional characterization of valid slab slot offsets `po < 4096`. -/
theorem classRecip_slot_iff (c : Fin 23) (po : Nat) :
    (po % 16 = 0 ∧ recipSlotOfOffset c po < classSlotsPerPage c ∧
      recipSlotOfOffset c po * classSlotSize c = po) ↔
    (∃ s : Nat, s < classSlotsPerPage c ∧ po = s * classSlotSize c) := by
  constructor
  · rintro ⟨_, hlt, heq⟩
    exact ⟨recipSlotOfOffset c po, hlt, heq.symm⟩
  · rintro ⟨s, hs, rfl⟩
    have ⟨_, hmod, hrec⟩ := classRecip_slot_complete c hs
    exact ⟨hmod, by simpa [hrec] using hs, by simp [hrec]⟩

end LeanQbe.T.Std.Alloc.Spec

end
