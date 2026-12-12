/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/-!
# Verified 256-Bit Slab Bitmap Theory (`Bitmap256`)

Pure `<= std3` mathematical library for 256-bit bitmaps stored as `Vector (BitVec 64) 4`
(matching `C0PageMeta.bm[4]` in `C0Alloc`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Std.Alloc.Proofs.Lib

/-! ## 1. 64-Bit Word Primitives (`ctz64`, `popcnt64`, `lowMask64`) -/

/-- Count trailing zeros of a 64-bit word (`0..63` if nonzero, `64` if zero),
    matching `LeanQbe.T.OpCode.ctz 64` (`w.reverse.clz`). -/
@[expose] def ctz64 (w : BitVec 64) : Nat :=
  w.reverse.clz.toNat

/-- Population count of a 64-bit word (`0..64`),
    matching `LeanQbe.T.OpCode.popcnt 64` (`w.cpop`). -/
@[expose] def popcnt64 (w : BitVec 64) : Nat :=
  w.cpop.toNat

/-- 64-bit mask with the lowest `min k 64` bits set to `1` and all higher bits `0`. -/
@[expose] def lowMask64 (k : Nat) : BitVec 64 :=
  if k ≥ 64 then BitVec.allOnes 64 else (1#64 <<< k) - 1#64

private theorem ctz64_eq_ctz (w : BitVec 64) : ctz64 w = w.ctz.toNat := by
  unfold ctz64; rw [BitVec.ctz_eq_reverse_clz]

@[simp] private theorem ctz64_zero : ctz64 0#64 = 64 := by
  rw [ctz64_eq_ctz]; simp

theorem ctz64_lt_64_iff (w : BitVec 64) : ctz64 w < 64 ↔ w ≠ 0#64 := by
  rw [ctz64_eq_ctz]; simpa [BitVec.lt_def] using BitVec.ctz_lt_iff_ne_zero (x := w)

theorem ctz64_le_64 (w : BitVec 64) : ctz64 w ≤ 64 := by
  by_cases h : w = 0#64
  · subst h; simp
  · have := (ctz64_lt_64_iff w).mpr h; omega

theorem getLsbD_ctz64 {w : BitVec 64} (hne : w ≠ 0#64) :
    w.getLsbD (ctz64 w) = true := by
  rw [ctz64_eq_ctz]; exact BitVec.getLsbD_true_ctz_of_ne_zero hne

private theorem getLsbD_false_of_lt_ctz64 {w : BitVec 64} {j : Nat} (hj : j < ctz64 w) :
    w.getLsbD j = false := by
  rw [ctz64_eq_ctz] at hj; exact BitVec.getLsbD_false_of_lt_ctz hj

private theorem ctz64_eq_iff (w : BitVec 64) {k : Nat} (hk : k < 64) :
    ctz64 w = k ↔ w.getLsbD k = true ∧ ∀ j < k, w.getLsbD j = false := by
  constructor
  · intro heq
    have hne : w ≠ 0#64 := (ctz64_lt_64_iff w).mp (by omega)
    exact ⟨heq ▸ getLsbD_ctz64 hne, fun j hj => getLsbD_false_of_lt_ctz64 (by omega)⟩
  · rintro ⟨hk1, hlt0⟩
    have hne : w ≠ 0#64 := fun hz => by subst hz; simp at hk1
    have hctz_lt := (ctz64_lt_64_iff w).mp
    have hctz1 := getLsbD_ctz64 hne
    by_cases h1 : ctz64 w < k
    · have := hlt0 (ctz64 w) h1; rw [hctz1] at this; cases this
    · by_cases h2 : k < ctz64 w
      · have := getLsbD_false_of_lt_ctz64 h2; rw [hk1] at this; cases this
      · omega

theorem lowMask64_getLsbD (k i : Nat) :
    (lowMask64 k).getLsbD i = decide (i < min k 64) := by
  unfold lowMask64
  by_cases hk : k ≥ 64
  · simp only [hk, ↓reduceIte, Nat.min_eq_right hk, BitVec.getLsbD_allOnes]
  · simp only [hk, ↓reduceIte, Nat.min_eq_left (by omega : k ≤ 64)]
    have hklt : k < 64 := by omega
    by_cases hi : i < 64
    · have hpow : 2 ^ k < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hklt
      have hsub : ((1#64 <<< k) - 1#64).toNat = 2 ^ k - 1 := by
        rw [BitVec.toNat_sub, BitVec.toNat_shiftLeft, show (1#64).toNat = 1 from rfl,
          Nat.one_shiftLeft, Nat.mod_eq_of_lt hpow]
        have := Nat.one_le_two_pow (n := k); omega
      rw [BitVec.getLsbD_eq_getElem hi, BitVec.getElem_eq_testBit_toNat, hsub,
        Nat.testBit_two_pow_sub_one]
    · rw [decide_eq_false (by omega), BitVec.getLsbD_of_ge _ _ (by omega : 64 ≤ i)]

/-! ### Recursive bit-count specification of `popcnt64` -/

/-- Sum of the lowest `n` bits of `w` (`0..n`). -/
@[expose] def bitCount {m : Nat} (w : BitVec m) : Nat → Nat
  | 0 => 0
  | n + 1 => bitCount w n + (w.getLsbD n).toNat

theorem bitCount_le {m : Nat} (w : BitVec m) (n : Nat) : bitCount w n ≤ n := by
  induction n with
  | zero => exact Nat.zero_le 0
  | succ n ih => dsimp only [bitCount]; cases w.getLsbD n <;> simp <;> omega

private theorem bitCount_eq_of_eq {m₁ m₂ : Nat} {w₁ : BitVec m₁} {w₂ : BitVec m₂} {n : Nat}
    (h : ∀ i < n, w₁.getLsbD i = w₂.getLsbD i) :
    bitCount w₁ n = bitCount w₂ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp only [bitCount]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

private theorem bitCount_zero {m : Nat} (n : Nat) : bitCount (0#m) n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => dsimp only [bitCount]; rw [ih]; simp

private theorem bitCount_allOnes {m : Nat} {n : Nat} (hn : n ≤ m) :
    bitCount (BitVec.allOnes m) n = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp only [bitCount]
    rw [ih (by omega)]; simp [show n < m by omega]

private theorem bitCount_not {m : Nat} (w : BitVec m) {n : Nat} (hn : n ≤ m) :
    bitCount (~~~w) n + bitCount w n = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have ih' := ih (by omega)
    dsimp only [bitCount]
    simp only [BitVec.getLsbD_not, show n < m by omega, decide_true, Bool.true_and]
    cases w.getLsbD n <;> simp <;> omega

private theorem bitCount_eq_zero_iff {m : Nat} (w : BitVec m) (n : Nat) :
    bitCount w n = 0 ↔ ∀ i < n, w.getLsbD i = false := by
  induction n with
  | zero => exact Iff.intro (fun _ _ hi => nomatch hi) (fun _ => rfl)
  | succ n ih =>
    dsimp only [bitCount]
    constructor
    · intro h i hi
      by_cases hin : i < n
      · exact ih.mp (by omega) i hin
      · have hin' : i = n := by omega
        subst hin'; cases hb : w.getLsbD i <;> simp_all
    · intro h
      rw [ih.mpr (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]; rfl

private theorem bitCount_update {m : Nat} {w₁ w₂ : BitVec m} {k n : Nat}
    (hk : k < n) (hother : ∀ i < n, i ≠ k → w₁.getLsbD i = w₂.getLsbD i) :
    bitCount w₁ n + (w₂.getLsbD k).toNat = bitCount w₂ n + (w₁.getLsbD k).toNat := by
  induction n with
  | zero => omega
  | succ n ih =>
    dsimp only [bitCount]
    by_cases hkn : k = n
    · subst hkn
      have := bitCount_eq_of_eq (w₁ := w₁) (w₂ := w₂) (n := k)
        (fun i hi => hother i (Nat.lt_succ_of_lt hi) (by omega))
      omega
    · have ih' := ih (by omega) (fun i hi hne => hother i (Nat.lt_succ_of_lt hi) hne)
      rw [hother n (Nat.lt_succ_self n) (by omega)]; omega

/-- Bridge from `BitVec.cpop` (`popcnt64`) to `bitCount w 64`. -/
private theorem cpop_toNat_eq_bitCount :
    ∀ {m : Nat} (w : BitVec m), w.cpop.toNat = bitCount w m := by
  intro m w
  induction m with
  | zero => have hw : w = 0#0 := Subsingleton.elim _ _; subst hw; rfl
  | succ m ih =>
    have hsplit : w = BitVec.cons w.msb (w.setWidth m) := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      by_cases him : i = m
      · subst him
        rw [BitVec.getLsbD_cons, ite_eq_left rfl, BitVec.msb_eq_getLsbD_last]; simp
      · rw [BitVec.getLsbD_cons, ite_eq_right him, BitVec.getLsbD_setWidth,
          decide_eq_true (by omega : i < m), Bool.true_and]
    have htrunc := ih (w.setWidth m)
    have hle := bitCount_le (w.setWidth m) m
    have hpow : m + 1 < 2 ^ (m + 1) := Nat.lt_two_pow_self
    have hbc : bitCount w (m + 1) = bitCount (w.setWidth m) m + (w.getLsbD m).toNat := by
      dsimp only [bitCount]; congr 1
      exact bitCount_eq_of_eq (fun j hj => by rw [BitVec.getLsbD_setWidth]; simp [hj])
    have hcpop : w.cpop = BitVec.setWidth (m + 1) (w.setWidth m).cpop +
        BitVec.ofNat (m + 1) w.msb.toNat := by
      calc w.cpop = (BitVec.cons w.msb (w.setWidth m)).cpop := congrArg BitVec.cpop hsplit
        _ = BitVec.setWidth (m + 1) (w.setWidth m).cpop + BitVec.ofNat (m + 1) w.msb.toNat := by
          rw [BitVec.cpop_cons, BitVec.add_comm]; simp
    rw [hcpop, hbc, show w.getLsbD m = w.msb by rw [BitVec.msb_eq_getLsbD_last]; simp,
      BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat, htrunc]
    have h1 : bitCount (w.setWidth m) m < 2 ^ (m + 1) := by omega
    have h2 : w.msb.toNat < 2 ^ (m + 1) := by cases w.msb <;> simp <;> omega
    have h3 : bitCount (w.setWidth m) m + w.msb.toNat < 2 ^ (m + 1) := by
      cases w.msb <;> simp <;> omega
    rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt h3]

theorem popcnt64_eq_bitCount (w : BitVec 64) : popcnt64 w = bitCount w 64 :=
  cpop_toNat_eq_bitCount w

@[simp] private theorem popcnt64_zero : popcnt64 0#64 = 0 := by
  rw [popcnt64_eq_bitCount, bitCount_zero]

@[simp] private theorem popcnt64_allOnes : popcnt64 (BitVec.allOnes 64) = 64 := by
  rw [popcnt64_eq_bitCount, bitCount_allOnes (Nat.le_refl 64)]

theorem popcnt64_le_64 (w : BitVec 64) : popcnt64 w ≤ 64 := by
  rw [popcnt64_eq_bitCount]; exact bitCount_le w 64

private theorem popcnt64_eq_zero_iff (w : BitVec 64) : popcnt64 w = 0 ↔ w = 0#64 := by
  rw [popcnt64_eq_bitCount, bitCount_eq_zero_iff]
  exact ⟨fun h => BitVec.eq_of_getLsbD_eq fun i hi => by simp [h i hi],
         fun h i _ => by subst h; simp⟩

private theorem popcnt64_not (w : BitVec 64) : popcnt64 (~~~w) = 64 - popcnt64 w := by
  rw [popcnt64_eq_bitCount, popcnt64_eq_bitCount]
  have := bitCount_not w (Nat.le_refl 64); omega

private theorem getLsbD_one_shiftLeft {w i j : Nat} (hi : i < w) (hj : j < w) :
    ((1#w) <<< i).getLsbD j = decide (j = i) := by
  rw [BitVec.getLsbD_shiftLeft]
  by_cases hji : j = i
  · subst hji; simp [hi]; omega
  · by_cases hlt : j < i
    · simp [hj, hlt, hji]
    · simp [hj, show ¬(j < i) by omega, hji, BitVec.getLsbD_one, show j - i ≠ 0 by omega]

private theorem popcnt64_set_of_false {w : BitVec 64} {i : Nat} (hi : i < 64)
    (hf : w.getLsbD i = false) :
    popcnt64 (w ||| (1#64 <<< i)) = popcnt64 w + 1 := by
  rw [popcnt64_eq_bitCount, popcnt64_eq_bitCount]
  have hupd := bitCount_update (w₁ := w ||| (1#64 <<< i)) (w₂ := w) (k := i) (n := 64) hi
    (fun j hj hne => by rw [BitVec.getLsbD_or, getLsbD_one_shiftLeft hi hj]; simp [hne])
  have hself : (w ||| (1#64 <<< i)).getLsbD i = true := by
    rw [BitVec.getLsbD_or, getLsbD_one_shiftLeft hi hi]; simp
  rw [hself, hf] at hupd; simp at hupd; omega

private theorem popcnt64_clear_of_true {w : BitVec 64} {i : Nat} (hi : i < 64)
    (ht : w.getLsbD i = true) :
    popcnt64 (w &&& ~~~(1#64 <<< i)) + 1 = popcnt64 w := by
  rw [popcnt64_eq_bitCount, popcnt64_eq_bitCount]
  have hupd := bitCount_update (w₁ := w &&& ~~~(1#64 <<< i)) (w₂ := w) (k := i) (n := 64) hi
    (fun j hj hne => by
      rw [BitVec.getLsbD_and, BitVec.getLsbD_not, getLsbD_one_shiftLeft hi hj]; simp [hj, hne])
  have hself : (w &&& ~~~(1#64 <<< i)).getLsbD i = false := by
    rw [BitVec.getLsbD_and, BitVec.getLsbD_not, getLsbD_one_shiftLeft hi hi]; simp [hi]
  rw [hself, ht] at hupd; simp at hupd; omega

private theorem popcnt64_lowMask64 {k : Nat} (hk : k ≤ 64) : popcnt64 (lowMask64 k) = k := by
  rw [popcnt64_eq_bitCount]
  suffices ∀ n, n ≤ 64 → bitCount (lowMask64 k) n = min n k by
    simpa [Nat.min_eq_right hk] using this 64 (Nat.le_refl 64)
  intro n hn
  induction n with
  | zero => exact (Nat.zero_min k).symm
  | succ n ih =>
    dsimp only [bitCount]
    rw [ih (by omega), lowMask64_getLsbD, Nat.min_eq_left hk]
    by_cases hnk : n < k <;> simp [hnk] <;> omega

/-! ## 2. 256-Bit Bitmap Representation (`Vector (BitVec 64) 4`) -/

/-- 256-bit slab bitmap stored as four 64-bit words `bm[0..3]`. -/
abbrev Bitmap256 := Vector (BitVec 64) 4

/-- Construct a `Bitmap256` from four explicit 64-bit words `bm0..bm3`. -/
@[expose] def Bitmap256.ofWords (bm0 bm1 bm2 bm3 : BitVec 64) : Bitmap256 :=
  #v[bm0, bm1, bm2, bm3]

/-- All-zero 256-bit bitmap. -/
@[expose] def bmZero : Bitmap256 :=
  Bitmap256.ofWords 0#64 0#64 0#64 0#64

/-- All-ones 256-bit bitmap. -/
@[expose] def bmAllOnes : Bitmap256 :=
  Bitmap256.ofWords (BitVec.allOnes 64) (BitVec.allOnes 64)
    (BitVec.allOnes 64) (BitVec.allOnes 64)

/-- Bitwise complement across all 4 words. -/
private def bmNot (bm : Bitmap256) : Bitmap256 :=
  Bitmap256.ofWords (~~~bm[0]) (~~~bm[1]) (~~~bm[2]) (~~~bm[3])

/-- Initial bitmap with the lowest `min slots 256` bits set to `1` and all higher bits `0`. -/
@[expose] def bmInitLow (slots : Nat) : Bitmap256 :=
  Bitmap256.ofWords
    (lowMask64 slots) (lowMask64 (slots - 64))
    (lowMask64 (slots - 128)) (lowMask64 (slots - 192))

/-- Bit membership test: `true` iff `idx < 256` and bit `idx % 64` of `bm[idx / 64]` is `1`. -/
@[expose] def bmIsSet (bm : Bitmap256) (idx : Nat) : Bool :=
  if h : idx < 256 then (bm[idx / 64]'(by omega)).getLsbD (idx % 64) else false

/-- Set bit `idx` to `1` (no-op if `idx ≥ 256`). -/
@[expose] def bmSet (bm : Bitmap256) (idx : Nat) : Bitmap256 :=
  if h : idx < 256 then
    bm.set (idx / 64) ((bm[idx / 64]'(by omega)) ||| (1#64 <<< (idx % 64))) (by omega)
  else bm

/-- Clear bit `idx` to `0` (no-op if `idx ≥ 256`). -/
@[expose] def bmClear (bm : Bitmap256) (idx : Nat) : Bitmap256 :=
  if h : idx < 256 then
    bm.set (idx / 64) ((bm[idx / 64]'(by omega)) &&& ~~~(1#64 <<< (idx % 64))) (by omega)
  else bm

/-- Total number of `1` bits in `bm` (`0..256`). -/
@[expose] def bmPopcount (bm : Bitmap256) : Nat :=
  popcnt64 bm[0] + popcnt64 bm[1] + popcnt64 bm[2] + popcnt64 bm[3]

/-- Unrolled 4-word 0-word fast-skip search for the least set (`1`) bit in `0..255`. -/
def bmFindFirstSetRaw (bm : Bitmap256) : Option Nat :=
  if bm[0] != 0#64 then some (ctz64 bm[0])
  else if bm[1] != 0#64 then some (64 + ctz64 bm[1])
  else if bm[2] != 0#64 then some (128 + ctz64 bm[2])
  else if bm[3] != 0#64 then some (192 + ctz64 bm[3])
  else none

/-- Find the least set (`1`) bit strictly below `slots` using 0-word fast-skip + `ctz64`. -/
def bmFindFirstSet (bm : Bitmap256) (slots : Nat) : Option Nat :=
  match bmFindFirstSetRaw bm with
  | some idx => if idx < slots then some idx else none
  | none => none

/-- Find the least clear (`0` / free) bit strictly below `slots` using fast-skip + `ctz64`. -/
def bmFindFirstFree (bm : Bitmap256) (slots : Nat) : Option Nat :=
  bmFindFirstSet (bmNot bm) slots

/-- Reference linear bit-by-bit scan for the least set (`1`) bit `< min slots 256`. -/
def bmScanFirstSet (bm : Bitmap256) (slots : Nat) : Option Nat :=
  (List.range (min slots 256)).find? (bmIsSet bm)

/-- Reference linear bit-by-bit scan for the least clear (`0`) bit `< min slots 256`. -/
def bmScanFirstFree (bm : Bitmap256) (slots : Nat) : Option Nat :=
  (List.range (min slots 256)).find? (fun i => !bmIsSet bm i)

/-- Exact unrolled 4-word sequential-`if` selector matching `c0_slab_alloc` (`wi`, `w`). -/
private def c0SlabPickWord (bm : Bitmap256) : Nat × BitVec 64 :=
  let (wi, w) := (0, bm[0])
  let (wi, w) := if w == 0#64 then (1, bm[1]) else (wi, w)
  let (wi, w) := if w == 0#64 then (2, bm[2]) else (wi, w)
  let (wi, w) := if w == 0#64 then (3, bm[3]) else (wi, w)
  (wi, w)

/-- Slot index computed by `c0_slab_alloc`: `(wi <<< 6) ||| ctz64 w`. -/
def c0SlabPickSlot (bm : Bitmap256) : Nat :=
  let (wi, w) := c0SlabPickWord bm
  (wi <<< 6) ||| ctz64 w

/-! ## 3. Extensionality, Set Membership & Non-Interference -/

theorem bm_ext {bm₁ bm₂ : Bitmap256}
    (h : ∀ idx < 256, bmIsSet bm₁ idx = bmIsSet bm₂ idx) : bm₁ = bm₂ := by
  apply Vector.ext; intro w hw; apply BitVec.eq_of_getLsbD_eq; intro b hb
  have hi : w * 64 + b < 256 := by omega
  have h1 := h (w * 64 + b) hi
  simp only [bmIsSet, hi, ↓reduceDIte, show (w * 64 + b) / 64 = w by omega,
    show (w * 64 + b) % 64 = b by omega] at h1
  exact h1

private theorem bmIsSet_of_ge (bm : Bitmap256) {idx : Nat} (h : 256 ≤ idx) :
    bmIsSet bm idx = false := by
  unfold bmIsSet; simp [show ¬(idx < 256) by omega]

private theorem word_cases {idx : Nat} (h : idx < 256) :
    idx / 64 = 0 ∨ idx / 64 = 1 ∨ idx / 64 = 2 ∨ idx / 64 = 3 := by omega

@[simp] theorem bmIsSet_bmZero (idx : Nat) : bmIsSet bmZero idx = false := by
  unfold bmIsSet bmZero Bitmap256.ofWords
  split
  · rcases word_cases ‹_› with hw | hw | hw | hw <;> simp [hw]
  · rfl

private theorem bmIsSet_bmAllOnes {idx : Nat} (h : idx < 256) : bmIsSet bmAllOnes idx = true := by
  unfold bmIsSet bmAllOnes Bitmap256.ofWords
  simp only [h, ↓reduceDIte]
  rcases word_cases h with hw | hw | hw | hw <;>
    (simp only [hw, Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_zero,
      List.getElem_cons_succ, BitVec.getLsbD_allOnes]; simp [show idx % 64 < 64 by omega])

private theorem bmIsSet_bmNot (bm : Bitmap256) {idx : Nat} (h : idx < 256) :
    bmIsSet (bmNot bm) idx = !bmIsSet bm idx := by
  unfold bmIsSet bmNot Bitmap256.ofWords
  simp only [h, ↓reduceDIte]
  rcases word_cases h with hw | hw | hw | hw <;> simp [hw, show idx % 64 < 64 by omega]

@[simp] private theorem bmNot_bmNot (bm : Bitmap256) : bmNot (bmNot bm) = bm :=
  bm_ext fun idx h => by simp [bmIsSet_bmNot, h]

private theorem mod64_lt_min_iff {slots idx w : Nat} (hw : idx / 64 = w) :
    (idx % 64 < min (slots - 64 * w) 64) ↔ idx < slots := by
  rw [Nat.lt_min]
  exact ⟨fun ⟨h1, _⟩ => by omega, fun h1 => ⟨by omega, by omega⟩⟩

theorem bmIsSet_bmInitLow (slots idx : Nat) :
    bmIsSet (bmInitLow slots) idx = decide (idx < min slots 256) := by
  by_cases h : idx < 256
  · have hm : decide (idx < min slots 256) = decide (idx < slots) := by
      rw [decide_eq_decide, Nat.lt_min]; exact ⟨fun ⟨h1, _⟩ => h1, fun h1 => ⟨h1, h⟩⟩
    rw [hm]
    unfold bmIsSet bmInitLow Bitmap256.ofWords
    simp only [h, ↓reduceDIte]
    rcases word_cases h with hw | hw | hw | hw
    · simp only [hw, Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_zero,
        lowMask64_getLsbD, decide_eq_decide]
      simpa using mod64_lt_min_iff hw
    · simp only [hw, Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_succ,
        List.getElem_cons_zero, lowMask64_getLsbD, decide_eq_decide]
      simpa using mod64_lt_min_iff hw
    · simp only [hw, Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_succ,
        List.getElem_cons_zero, lowMask64_getLsbD, decide_eq_decide]
      simpa using mod64_lt_min_iff hw
    · simp only [hw, Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_succ,
        List.getElem_cons_zero, lowMask64_getLsbD, decide_eq_decide]
      simpa using mod64_lt_min_iff hw
  · rw [bmIsSet_of_ge _ (by omega),
      decide_eq_false (fun hc => h (Nat.lt_of_lt_of_le hc (Nat.min_le_right _ _)))]

/-- Exact set-membership after `bmSet` at the updated index. -/
theorem bmIsSet_bmSet_self (bm : Bitmap256) {idx : Nat} (h : idx < 256) :
    bmIsSet (bmSet bm idx) idx = true := by
  unfold bmIsSet bmSet
  simp only [h, ↓reduceDIte, Vector.getElem_set_self, BitVec.getLsbD_or,
    getLsbD_one_shiftLeft (by omega : idx % 64 < 64) (by omega : idx % 64 < 64),
    decide_true, Bool.or_true]

/-- Non-interference of `bmSet` across distinct indices `idx1 ≠ idx2`. -/
theorem bmIsSet_bmSet_ne (bm : Bitmap256) {idx1 idx2 : Nat} (hne : idx1 ≠ idx2) :
    bmIsSet (bmSet bm idx1) idx2 = bmIsSet bm idx2 := by
  by_cases h1 : idx1 < 256
  · by_cases h2 : idx2 < 256
    · unfold bmIsSet bmSet; simp only [h1, h2, ↓reduceDIte]
      by_cases hw : idx1 / 64 = idx2 / 64
      · simp only [hw, Vector.getElem_set_self, BitVec.getLsbD_or,
          getLsbD_one_shiftLeft (by omega : idx1 % 64 < 64) (by omega : idx2 % 64 < 64),
          show idx2 % 64 ≠ idx1 % 64 by omega, decide_false, Bool.or_false]
      · simp [hw]
    · rw [bmIsSet_of_ge _ (by omega), bmIsSet_of_ge _ (by omega)]
  · unfold bmSet; simp [h1]

/-- Exact set-membership after `bmClear` at the updated index. -/
theorem bmIsSet_bmClear_self (bm : Bitmap256) (idx : Nat) :
    bmIsSet (bmClear bm idx) idx = false := by
  by_cases h : idx < 256
  · unfold bmIsSet bmClear
    simp only [h, ↓reduceDIte, Vector.getElem_set_self, BitVec.getLsbD_and, BitVec.getLsbD_not,
      getLsbD_one_shiftLeft (by omega : idx % 64 < 64) (by omega : idx % 64 < 64),
      decide_true, Bool.not_true, Bool.and_false]
  · exact bmIsSet_of_ge _ (by omega)

/-- Non-interference of `bmClear` across distinct indices `idx1 ≠ idx2`. -/
theorem bmIsSet_bmClear_ne (bm : Bitmap256) {idx1 idx2 : Nat} (hne : idx1 ≠ idx2) :
    bmIsSet (bmClear bm idx1) idx2 = bmIsSet bm idx2 := by
  by_cases h1 : idx1 < 256
  · by_cases h2 : idx2 < 256
    · unfold bmIsSet bmClear; simp only [h1, h2, ↓reduceDIte]
      by_cases hw : idx1 / 64 = idx2 / 64
      · simp only [hw, Vector.getElem_set_self, BitVec.getLsbD_and, BitVec.getLsbD_not,
          getLsbD_one_shiftLeft (by omega : idx1 % 64 < 64) (by omega : idx2 % 64 < 64),
          show idx2 % 64 < 64 by omega, show idx2 % 64 ≠ idx1 % 64 by omega,
          decide_true, decide_false, Bool.not_false, Bool.and_true]
      · simp [hw]
    · rw [bmIsSet_of_ge _ (by omega), bmIsSet_of_ge _ (by omega)]
  · unfold bmClear; simp [h1]

private theorem bmSet_of_isSet {bm : Bitmap256} {idx : Nat} (ht : bmIsSet bm idx = true) :
    bmSet bm idx = bm :=
  bm_ext fun j hj => by
    by_cases h : j = idx
    · subst h; rw [bmIsSet_bmSet_self _ hj, ht]
    · exact bmIsSet_bmSet_ne bm (Ne.symm h)

private theorem bmClear_of_not_isSet {bm : Bitmap256} {idx : Nat} (hf : bmIsSet bm idx = false) :
    bmClear bm idx = bm :=
  bm_ext fun j _ => by
    by_cases h : j = idx
    · subst h; rw [bmIsSet_bmClear_self, hf]
    · exact bmIsSet_bmClear_ne bm (Ne.symm h)

private theorem bmSet_comm (bm : Bitmap256) (i j : Nat) :
    bmSet (bmSet bm i) j = bmSet (bmSet bm j) i :=
  bm_ext fun k hk => by
    by_cases hki : k = i <;> by_cases hkj : k = j
    · subst hki hkj; rfl
    · subst hki
      rw [bmIsSet_bmSet_ne _ (Ne.symm hkj), bmIsSet_bmSet_self _ hk, bmIsSet_bmSet_self _ hk]
    · subst hkj
      rw [bmIsSet_bmSet_self _ hk, bmIsSet_bmSet_ne _ (Ne.symm hki), bmIsSet_bmSet_self _ hk]
    · rw [bmIsSet_bmSet_ne _ (Ne.symm hkj), bmIsSet_bmSet_ne _ (Ne.symm hki),
        bmIsSet_bmSet_ne _ (Ne.symm hki), bmIsSet_bmSet_ne _ (Ne.symm hkj)]

theorem bmClear_comm (bm : Bitmap256) (i j : Nat) :
    bmClear (bmClear bm i) j = bmClear (bmClear bm j) i :=
  bm_ext fun k _ => by
    by_cases hki : k = i <;> by_cases hkj : k = j
    · subst hki hkj; rfl
    · subst hki; rw [bmIsSet_bmClear_ne _ (Ne.symm hkj), bmIsSet_bmClear_self, bmIsSet_bmClear_self]
    · subst hkj; rw [bmIsSet_bmClear_self, bmIsSet_bmClear_ne _ (Ne.symm hki), bmIsSet_bmClear_self]
    · rw [bmIsSet_bmClear_ne _ (Ne.symm hkj), bmIsSet_bmClear_ne _ (Ne.symm hki),
        bmIsSet_bmClear_ne _ (Ne.symm hki), bmIsSet_bmClear_ne _ (Ne.symm hkj)]

theorem bmSet_bmClear_comm (bm : Bitmap256) {i j : Nat} (hne : i ≠ j) :
    bmSet (bmClear bm i) j = bmClear (bmSet bm j) i :=
  bm_ext fun k hk => by
    by_cases hki : k = i
    · subst hki; rw [bmIsSet_bmSet_ne _ (Ne.symm hne), bmIsSet_bmClear_self, bmIsSet_bmClear_self]
    · by_cases hkj : k = j
      · subst hkj; rw [bmIsSet_bmSet_self _ hk, bmIsSet_bmClear_ne _ hne, bmIsSet_bmSet_self _ hk]
      · rw [bmIsSet_bmSet_ne _ (Ne.symm hkj), bmIsSet_bmClear_ne _ (Ne.symm hki),
          bmIsSet_bmClear_ne _ (Ne.symm hki), bmIsSet_bmSet_ne _ (Ne.symm hkj)]

private theorem bmClear_bmSet_of_false {bm : Bitmap256} {idx : Nat} (hf : bmIsSet bm idx = false) :
    bmClear (bmSet bm idx) idx = bm :=
  bm_ext fun k _ => by
    by_cases hk : k = idx
    · subst hk; rw [bmIsSet_bmClear_self, hf]
    · rw [bmIsSet_bmClear_ne _ (Ne.symm hk), bmIsSet_bmSet_ne _ (Ne.symm hk)]

private theorem bmSet_bmClear_of_true {bm : Bitmap256} {idx : Nat} (ht : bmIsSet bm idx = true) :
    bmSet (bmClear bm idx) idx = bm :=
  bm_ext fun k hk => by
    by_cases hk' : k = idx
    · subst hk'; rw [bmIsSet_bmSet_self _ hk, ht]
    · rw [bmIsSet_bmSet_ne _ (Ne.symm hk'), bmIsSet_bmClear_ne _ (Ne.symm hk')]

/-! ## 4. Popcount Exactness Theorems -/

@[simp] theorem bmPopcount_zero : bmPopcount bmZero = 0 := by
  simp [bmPopcount, bmZero, Bitmap256.ofWords]

@[simp] private theorem bmPopcount_allOnes : bmPopcount bmAllOnes = 256 := by
  unfold bmPopcount bmAllOnes Bitmap256.ofWords
  simp only [Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_zero,
    List.getElem_cons_succ,
    popcnt64_allOnes]

private theorem bmPopcount_le_256 (bm : Bitmap256) : bmPopcount bm ≤ 256 := by
  unfold bmPopcount
  have := popcnt64_le_64 bm[0]; have := popcnt64_le_64 bm[1]
  have := popcnt64_le_64 bm[2]; have := popcnt64_le_64 bm[3]; omega

theorem bmPopcount_eq_zero_iff (bm : Bitmap256) : bmPopcount bm = 0 ↔ bm = bmZero := by
  unfold bmPopcount
  constructor
  · intro h
    apply Vector.ext; intro i hi
    match i, hi with
    | 0, _ => exact (popcnt64_eq_zero_iff bm[0]).mp (by omega)
    | 1, _ => exact (popcnt64_eq_zero_iff bm[1]).mp (by omega)
    | 2, _ => exact (popcnt64_eq_zero_iff bm[2]).mp (by omega)
    | 3, _ => exact (popcnt64_eq_zero_iff bm[3]).mp (by omega)
  · intro h; subst h; simp [bmZero, Bitmap256.ofWords]

private theorem sub64_sum4 {a b c d : Nat}
    (ha : a ≤ 64) (hb : b ≤ 64) (hc : c ≤ 64) (hd : d ≤ 64) :
    (64 - a) + (64 - b) + (64 - c) + (64 - d) = 256 - (a + b + c + d) := by
  have h1 : (64 - a) + (64 - b) = 128 - (a + b) := by omega
  have h2 : (64 - c) + (64 - d) = 128 - (c + d) := by omega
  have hab : a + b ≤ 128 := by omega
  have hcd : c + d ≤ 128 := by omega
  rw [Nat.add_assoc ((64 - a) + (64 - b)), Nat.add_assoc (a + b) c d, h1, h2]
  generalize a + b = ab at hab ⊢; generalize c + d = cd at hcd ⊢; omega

private theorem bmPopcount_bmNot (bm : Bitmap256) :
    bmPopcount (bmNot bm) = 256 - bmPopcount bm := by
  unfold bmPopcount bmNot Bitmap256.ofWords
  simp only [Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_zero,
    List.getElem_cons_succ, popcnt64_not]
  exact sub64_sum4 (popcnt64_le_64 _) (popcnt64_le_64 _) (popcnt64_le_64 _) (popcnt64_le_64 _)

private theorem min64_split (k : Nat) : min k 64 + (k - 64) = k := by
  by_cases h : k ≤ 64
  · rw [Nat.min_eq_left h, Nat.sub_eq_zero_of_le h, Nat.add_zero]
  · have hge : 64 ≤ k := Nat.le_of_not_le h
    rw [Nat.min_eq_right hge, Nat.add_sub_of_le hge]

theorem bmPopcount_bmInitLow {slots : Nat} (hs : slots ≤ 256) :
    bmPopcount (bmInitLow slots) = slots := by
  unfold bmPopcount bmInitLow Bitmap256.ofWords
  simp only [Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_zero,
    List.getElem_cons_succ]
  have hlm : ∀ k, popcnt64 (lowMask64 k) = min k 64 := fun k => by
    by_cases hk : k ≤ 64
    · rw [popcnt64_lowMask64 hk, Nat.min_eq_left hk]
    · have : lowMask64 k = BitVec.allOnes 64 := by unfold lowMask64; simp [show k ≥ 64 by omega]
      rw [this, popcnt64_allOnes, Nat.min_eq_right (by omega)]
  rw [hlm, hlm, hlm, hlm,
    Nat.min_eq_left (show slots - 192 ≤ 64 by omega),
    show slots - 192 = (slots - 128) - 64 by omega,
    Nat.add_assoc (min slots 64 + min (slots - 64) 64), min64_split (slots - 128),
    show slots - 128 = (slots - 64) - 64 by omega,
    Nat.add_assoc (min slots 64), min64_split (slots - 64), min64_split slots]

/-- `bmSet` increments `bmPopcount` by `1` whenever bit `idx < 256` was previously unset (`0`). -/
theorem bmPopcount_bmSet_of_false (bm : Bitmap256) {idx : Nat}
    (hi : idx < 256) (hf : bmIsSet bm idx = false) :
    bmPopcount (bmSet bm idx) = bmPopcount bm + 1 := by
  unfold bmIsSet at hf; simp only [hi, ↓reduceDIte] at hf
  unfold bmPopcount bmSet; simp only [hi, ↓reduceDIte]
  have hb : idx % 64 < 64 := by omega
  rcases word_cases hi with hwi | hwi | hwi | hwi <;>
    (simp only [hwi] at hf ⊢; simp [popcnt64_set_of_false hb hf]; omega)

/-- `bmClear` decrements `bmPopcount` by `1` whenever bit `idx < 256` was previously set (`1`). -/
theorem bmPopcount_bmClear_of_true (bm : Bitmap256) {idx : Nat}
    (hi : idx < 256) (ht : bmIsSet bm idx = true) :
    bmPopcount (bmClear bm idx) + 1 = bmPopcount bm := by
  unfold bmIsSet at ht; simp only [hi, ↓reduceDIte] at ht
  unfold bmPopcount bmClear; simp only [hi, ↓reduceDIte]
  have hb : idx % 64 < 64 := by omega
  rcases word_cases hi with hwi | hwi | hwi | hwi <;>
    (simp only [hwi] at ht ⊢; have := popcnt64_clear_of_true hb ht; simp; omega)

private theorem bmPopcount_bmClear_sub_one (bm : Bitmap256) {idx : Nat}
    (hi : idx < 256) (ht : bmIsSet bm idx = true) :
    bmPopcount (bmClear bm idx) = bmPopcount bm - 1 := by
  have := bmPopcount_bmClear_of_true bm hi ht; omega

/-! ## 5. `bmFindFirstSet`, `bmFindFirstFree` & 0-Word Fast-Skip Equivalence -/

private theorem bmFindFirstSet_word_spec {bm : Bitmap256} {w : Nat} (hw : w < 4)
    (hne : bm[w] ≠ 0#64) (hprev : ∀ u, (hu : u < w) → bm[u]'(by omega) = 0#64) :
    let idx := 64 * w + ctz64 bm[w]
    idx < 256 ∧ bmIsSet bm idx = true ∧ ∀ j < idx, bmIsSet bm j = false := by
  have hlt := (ctz64_lt_64_iff bm[w]).mpr hne
  refine ⟨by omega, ?_, fun j hj => ?_⟩
  · unfold bmIsSet
    simp [show 64 * w + ctz64 bm[w] < 256 by omega, show (64 * w + ctz64 bm[w]) / 64 = w by omega,
      show (64 * w + ctz64 bm[w]) % 64 = ctz64 bm[w] by omega, getLsbD_ctz64 hne]
  · unfold bmIsSet; simp only [show j < 256 by omega, ↓reduceDIte]
    by_cases hjw : j / 64 < w
    · simp [hprev (j / 64) hjw]
    · have heq : j / 64 = w := by omega
      simp only [heq]; exact getLsbD_false_of_lt_ctz64 (by omega)

private theorem bmFindFirstSetRaw_eq_some_iff (bm : Bitmap256) (idx : Nat) :
    bmFindFirstSetRaw bm = some idx ↔
      idx < 256 ∧ bmIsSet bm idx = true ∧ ∀ j < idx, bmIsSet bm j = false := by
  constructor
  · intro h; unfold bmFindFirstSetRaw at h
    by_cases h0 : bm[0] = 0#64
    · by_cases h1 : bm[1] = 0#64
      · by_cases h2 : bm[2] = 0#64
        · by_cases h3 : bm[3] = 0#64
          · simp [h0, h1, h2, h3] at h
          · simp only [h0, h1, h2, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
              bne_iff_ne, ne_eq, h3, not_false_eq_true, Option.some.injEq] at h
            subst h; exact bmFindFirstSet_word_spec (w := 3) (by decide) h3 fun u hu => by
              match u with | 0 => exact h0 | 1 => exact h1 | 2 => exact h2 | _ + 3 => omega
        · simp only [h0, h1, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
            bne_iff_ne, ne_eq, h2, not_false_eq_true, Option.some.injEq] at h
          subst h; exact bmFindFirstSet_word_spec (w := 2) (by decide) h2 fun u hu => by
            match u with | 0 => exact h0 | 1 => exact h1 | _ + 2 => omega
      · simp only [h0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
          bne_iff_ne, ne_eq, h1, not_false_eq_true, Option.some.injEq] at h
        subst h; exact bmFindFirstSet_word_spec (w := 1) (by decide) h1 fun u hu => by
          match u with | 0 => exact h0 | _ + 1 => omega
    · simp only [bne_iff_ne, ne_eq, h0, not_false_eq_true, ↓reduceIte, Option.some.injEq] at h
      subst h; simpa using bmFindFirstSet_word_spec (w := 0) (by decide) h0 fun _ hu => by omega
  · rintro ⟨hidx, hset, hmin⟩
    have hword_zero : ∀ w : Nat, (hw : w < 4) → w < idx / 64 → bm[w] = 0#64 := fun w hw hlt => by
      apply BitVec.eq_of_getLsbD_eq; intro b hb
      have h0 := hmin (w * 64 + b) (by omega)
      unfold bmIsSet at h0
      simp only [show w * 64 + b < 256 by omega, ↓reduceDIte,
        show (w * 64 + b) / 64 = w by omega, show (w * 64 + b) % 64 = b by omega] at h0
      simp [h0]
    have hctz : ctz64 (bm[idx / 64]'(by omega)) = idx % 64 := by
      apply (ctz64_eq_iff _ (by omega)).mpr
      refine ⟨by unfold bmIsSet at hset; simpa [hidx] using hset, fun b hb => ?_⟩
      have h0 := hmin ((idx / 64) * 64 + b) (by omega)
      unfold bmIsSet at h0
      simpa [show (idx / 64) * 64 + b < 256 by omega,
        show ((idx / 64) * 64 + b) / 64 = idx / 64 by omega,
        show ((idx / 64) * 64 + b) % 64 = b by omega] using h0
    have hne : bm[idx / 64]'(by omega) ≠ 0#64 := (ctz64_lt_64_iff _).mp (by omega)
    unfold bmFindFirstSetRaw
    rcases word_cases hidx with hwi | hwi | hwi | hwi
    · simp only [hwi] at hne hctz; simp [hne, hctz]; omega
    · simp only [hwi] at hne hctz; simp [hword_zero 0 (by decide) (by omega), hne, hctz]; omega
    · simp only [hwi] at hne hctz
      simp [hword_zero 0 (by decide) (by omega), hword_zero 1 (by decide) (by omega), hne, hctz]
      omega
    · simp only [hwi] at hne hctz
      simp [hword_zero 0 (by decide) (by omega), hword_zero 1 (by decide) (by omega),
        hword_zero 2 (by decide) (by omega), hne, hctz]
      omega

private theorem range_find?_minimal {n idx : Nat} {p : Nat → Bool}
    (h : (List.range n).find? p = some idx) : ∀ j < idx, p j = false := by
  intro j hj
  obtain ⟨_, as, bs, hcat, hall⟩ := List.find?_eq_some_iff_append.mp h
  have hmemj : j ∈ as := by
    have hjr : j ∈ List.range n := List.mem_range.mpr
      (by have := List.mem_range.mp (List.mem_of_find?_eq_some h); omega)
    rw [hcat] at hjr; simp only [List.mem_append, List.mem_cons] at hjr
    rcases hjr with ha | rfl | hb
    · exact ha
    · omega
    · have hpw : (List.range n).Pairwise (· < ·) := List.pairwise_lt_range
      rw [hcat, List.pairwise_append] at hpw
      have := (List.pairwise_cons.mp hpw.2.1).1 j hb; omega
  have := hall j hmemj; cases hpj : p j <;> simp_all

private theorem range_find?_eq_some_iff (n : Nat) (p : Nat → Bool) (idx : Nat) :
    (List.range n).find? p = some idx ↔
      idx < n ∧ p idx = true ∧ ∀ j < idx, p j = false := by
  constructor
  · intro h
    exact ⟨List.mem_range.mp (List.mem_of_find?_eq_some h), List.find?_some h,
      range_find?_minimal h⟩
  · rintro ⟨hlt, hp, hmin⟩
    have hex : ((List.range n).find? p).isSome :=
      List.find?_isSome.mpr ⟨idx, List.mem_range.mpr hlt, hp⟩
    cases hf : (List.range n).find? p with
    | none => rw [hf] at hex; cases hex
    | some k =>
      have hkp := List.find?_some hf
      have hkmin := range_find?_minimal hf
      by_cases h1 : k < idx
      · have := hmin k h1; rw [hkp] at this; cases this
      · by_cases h2 : idx < k
        · have := hkmin idx h2; rw [hp] at this; cases this
        · congr 1; omega

private theorem bmFindFirstSetRaw_none_iff (bm : Bitmap256) :
    bmFindFirstSetRaw bm = none ↔ bm = bmZero := by
  constructor
  · intro h
    apply bm_ext; intro i hi; rw [bmIsSet_bmZero]
    by_cases hs : bmIsSet bm i = true
    · exfalso
      have hfind := List.find?_isSome.mpr ⟨i, List.mem_range.mpr hi, hs⟩
      cases hf : (List.range 256).find? (bmIsSet bm) with
      | none => rw [hf] at hfind; cases hfind
      | some k =>
        have hraw :=
          (bmFindFirstSetRaw_eq_some_iff bm k).mpr ((range_find?_eq_some_iff 256 _ k).mp hf)
        rw [h] at hraw; cases hraw
    · cases hbi : bmIsSet bm i <;> simp_all
  · intro h; subst h; decide

/-- Exact specification of `bmFindFirstSet` (free-mask / `1 = available` polarity). -/
private theorem bmFindFirstSet_eq_some_iff (bm : Bitmap256) (slots idx : Nat) :
    bmFindFirstSet bm slots = some idx ↔
      idx < min slots 256 ∧ bmIsSet bm idx = true ∧ ∀ j < idx, bmIsSet bm j = false := by
  unfold bmFindFirstSet
  constructor
  · intro h
    cases hraw : bmFindFirstSetRaw bm with
    | none => rw [hraw] at h; cases h
    | some k =>
      rw [hraw] at h; dsimp only at h
      by_cases hks : k < slots
      · simp only [hks, ↓reduceIte, Option.some.injEq] at h; subst h
        have ⟨_, h1, h2⟩ := (bmFindFirstSetRaw_eq_some_iff bm k).mp hraw
        exact ⟨by omega, h1, h2⟩
      · simp only [hks, ↓reduceIte] at h; cases h
  · rintro ⟨hidx, hset, hmin⟩
    rw [(bmFindFirstSetRaw_eq_some_iff bm idx).mpr ⟨by omega, hset, hmin⟩]
    simp [show idx < slots by omega]

theorem bmFindFirstSet_eq_scan (bm : Bitmap256) (slots : Nat) :
    bmFindFirstSet bm slots = bmScanFirstSet bm slots := by
  unfold bmScanFirstSet
  cases h : bmFindFirstSet bm slots with
  | some idx =>
    exact ((range_find?_eq_some_iff _ _ _).mpr
      ((bmFindFirstSet_eq_some_iff bm slots idx).mp h)).symm
  | none =>
    symm
    cases hf : (List.range (min slots 256)).find? (bmIsSet bm) with
    | none => rfl
    | some idx =>
      have hsome :=
        (bmFindFirstSet_eq_some_iff bm slots idx).mpr ((range_find?_eq_some_iff _ _ _).mp hf)
      rw [h] at hsome; cases hsome

theorem bmFindFirstFree_eq_scan (bm : Bitmap256) (slots : Nat) :
    bmFindFirstFree bm slots = bmScanFirstFree bm slots := by
  unfold bmFindFirstFree bmScanFirstFree
  rw [bmFindFirstSet_eq_scan]; unfold bmScanFirstSet
  have hiff : ∀ idx, (List.range (min slots 256)).find? (bmIsSet (bmNot bm)) = some idx ↔
      (List.range (min slots 256)).find? (fun i => !bmIsSet bm i) = some idx := fun idx => by
    rw [range_find?_eq_some_iff, range_find?_eq_some_iff]
    constructor <;> rintro ⟨hlt, h1, h2⟩
    · exact ⟨hlt, by rwa [bmIsSet_bmNot bm (by omega)] at h1,
        fun j hj => by have := h2 j hj; rwa [bmIsSet_bmNot bm (by omega)] at this⟩
    · exact ⟨hlt, by rwa [bmIsSet_bmNot bm (by omega)],
        fun j hj => by rw [bmIsSet_bmNot bm (by omega)]; exact h2 j hj⟩
  cases hf : (List.range (min slots 256)).find? (bmIsSet (bmNot bm)) with
  | some idx => exact ((hiff idx).mp hf).symm
  | none =>
    symm
    cases hg : (List.range (min slots 256)).find? (fun i => !bmIsSet bm i) with
    | none => rfl
    | some idx => have := (hiff idx).mpr hg; rw [hf] at this; cases this

theorem bmFindFirstFree_eq_some_iff (bm : Bitmap256) {slots : Nat} (hs : slots ≤ 256)
    (idx : Nat) :
    bmFindFirstFree bm slots = some idx ↔
      idx < slots ∧ !bmIsSet bm idx = true ∧ ∀ j < idx, bmIsSet bm j = true := by
  rw [bmFindFirstFree_eq_scan]; unfold bmScanFirstFree
  rw [Nat.min_eq_left hs, range_find?_eq_some_iff]
  constructor
  · rintro ⟨hlt, hfree, hmin⟩
    exact ⟨hlt, hfree, fun j hj => by have := hmin j hj; cases hbj : bmIsSet bm j <;> simp_all⟩
  · rintro ⟨hlt, hfree, hmin⟩
    exact ⟨hlt, hfree, fun j hj => by simp [hmin j hj]⟩

private theorem bmFindFirstFree_some_spec (bm : Bitmap256) {slots idx : Nat}
    (h : bmFindFirstFree bm slots = some idx) :
    idx < slots ∧ idx < 256 ∧ !bmIsSet bm idx = true := by
  rw [bmFindFirstFree_eq_scan] at h; unfold bmScanFirstFree at h
  have ⟨hlt, hfree, _⟩ := (range_find?_eq_some_iff _ _ _).mp h
  exact ⟨by omega, by omega, hfree⟩

theorem bmFindFirstFree_isSome_iff (bm : Bitmap256) {slots : Nat} (hs : slots ≤ 256) :
    (bmFindFirstFree bm slots).isSome ↔ ∃ idx < slots, !bmIsSet bm idx = true := by
  rw [bmFindFirstFree_eq_scan]; unfold bmScanFirstFree
  rw [Nat.min_eq_left hs, List.find?_isSome]
  exact ⟨fun ⟨i, hm, hf⟩ => ⟨i, List.mem_range.mp hm, hf⟩,
         fun ⟨i, hl, hf⟩ => ⟨i, List.mem_range.mpr hl, hf⟩⟩

private theorem bmFindFirstFree_none_iff (bm : Bitmap256) {slots : Nat} (hs : slots ≤ 256) :
    bmFindFirstFree bm slots = none ↔ ∀ idx < slots, bmIsSet bm idx = true := by
  constructor
  · intro h idx hlt
    by_cases hb : bmIsSet bm idx = true
    · exact hb
    · exfalso
      have hsome := (bmFindFirstFree_isSome_iff bm hs).mpr
        ⟨idx, hlt, by cases hbi : bmIsSet bm idx <;> simp_all⟩
      rw [h] at hsome; cases hsome
  · intro h
    cases hf : bmFindFirstFree bm slots with
    | none => rfl
    | some idx =>
      have ⟨hlt, _, hfree⟩ := bmFindFirstFree_some_spec bm hf
      rw [h idx hlt] at hfree; cases hfree

private theorem bmFindFirstSet_isSome_iff (bm : Bitmap256) {slots : Nat} (hs : slots ≤ 256) :
    (bmFindFirstSet bm slots).isSome ↔ ∃ idx < slots, bmIsSet bm idx = true := by
  rw [bmFindFirstSet_eq_scan]; unfold bmScanFirstSet
  rw [Nat.min_eq_left hs, List.find?_isSome]
  exact ⟨fun ⟨i, hm, hs'⟩ => ⟨i, List.mem_range.mp hm, hs'⟩,
         fun ⟨i, hl, hs'⟩ => ⟨i, List.mem_range.mpr hl, hs'⟩⟩

private theorem bmFindFirstSetRaw_skip0 {bm : Bitmap256} (h0 : bm[0] = 0#64) (h1 : bm[1] ≠ 0#64) :
    bmFindFirstSetRaw bm = some (64 + ctz64 bm[1]) := by
  unfold bmFindFirstSetRaw; simp [h0, h1]

private theorem bmFindFirstSetRaw_skip01 {bm : Bitmap256} (h0 : bm[0] = 0#64) (h1 : bm[1] = 0#64)
    (h2 : bm[2] ≠ 0#64) :
    bmFindFirstSetRaw bm = some (128 + ctz64 bm[2]) := by
  unfold bmFindFirstSetRaw; simp [h0, h1, h2]

private theorem bmFindFirstSetRaw_skip012 {bm : Bitmap256} (h0 : bm[0] = 0#64) (h1 : bm[1] = 0#64)
    (h2 : bm[2] = 0#64) (h3 : bm[3] ≠ 0#64) :
    bmFindFirstSetRaw bm = some (192 + ctz64 bm[3]) := by
  unfold bmFindFirstSetRaw; simp [h0, h1, h2, h3]

private theorem mul64_or_eq_add (wi bit : Nat) (hbit : bit < 64) :
    (wi * 64) ||| bit = wi * 64 + bit := by
  have := Nat.shiftLeft_add_eq_or_of_lt (a := wi) (b := bit) (i := 6) hbit
  rw [Nat.shiftLeft_eq] at this; exact this.symm

theorem c0SlabPickSlot_eq_bmFindFirstSetRaw {bm : Bitmap256} (hne : bm ≠ bmZero) :
    bmFindFirstSetRaw bm = some (c0SlabPickSlot bm) := by
  have hnot : ¬(bm[0] = 0#64 ∧ bm[1] = 0#64 ∧ bm[2] = 0#64 ∧ bm[3] = 0#64) := by
    rintro ⟨h0, h1, h2, h3⟩; apply hne; apply Vector.ext; intro i hi
    match i, hi with | 0, _ => exact h0 | 1, _ => exact h1 | 2, _ => exact h2 | 3, _ => exact h3
  unfold bmFindFirstSetRaw c0SlabPickSlot c0SlabPickWord
  by_cases h0 : bm[0] = 0#64
  · by_cases h1 : bm[1] = 0#64
    · by_cases h2 : bm[2] = 0#64
      · have h3 : bm[3] ≠ 0#64 := fun h3 => hnot ⟨h0, h1, h2, h3⟩
        simp [h0, h1, h2, h3]; exact (mul64_or_eq_add 3 _ ((ctz64_lt_64_iff bm[3]).mpr h3)).symm
      · simp [h0, h1, h2]; exact (mul64_or_eq_add 2 _ ((ctz64_lt_64_iff bm[2]).mpr h2)).symm
    · simp [h0, h1]; exact (mul64_or_eq_add 1 _ ((ctz64_lt_64_iff bm[1]).mpr h1)).symm
  · simp [h0]

/-! ## 6. Exact `BitVec 256` Bridge (for `slabSlots` in `PR-M1b`) -/

/-- Pack 4 × 64-bit words `bm[0..3]` (little-endian word order) into a `BitVec 256`. -/
@[expose] def toBitVec256 (bm : Bitmap256) : BitVec 256 :=
  bm[0].setWidth 256 |||
  (bm[1].setWidth 256 <<< 64) |||
  (bm[2].setWidth 256 <<< 128) |||
  (bm[3].setWidth 256 <<< 192)

/-- Unpack a `BitVec 256` into 4 × 64-bit words `bm[0..3]`. -/
@[expose] def ofBitVec256 (bv : BitVec 256) : Bitmap256 :=
  Bitmap256.ofWords
    (bv.extractLsb' 0 64) (bv.extractLsb' 64 64)
    (bv.extractLsb' 128 64) (bv.extractLsb' 192 64)

private theorem sw256_shl_getLsbD (w : BitVec 64) (off idx : Nat) (h : idx < 256) :
    (w.setWidth 256 <<< off).getLsbD idx =
      if idx < off then false else if idx - off < 64 then w.getLsbD (idx - off) else false := by
  rw [BitVec.getLsbD_shiftLeft, decide_eq_true h, Bool.true_and]
  by_cases h1 : idx < off
  · simp [h1]
  · simp only [h1, ↓reduceIte, BitVec.getLsbD_setWidth]
    by_cases h2 : idx - off < 64
    · rw [ite_eq_left h2, decide_eq_true (show idx - off < 256 by omega)]; simp
    · rw [ite_eq_right h2, BitVec.getLsbD_of_ge w _ (by omega)]; simp

theorem toBitVec256_getLsbD (bm : Bitmap256) (idx : Nat) :
    (toBitVec256 bm).getLsbD idx = bmIsSet bm idx := by
  by_cases h : idx < 256
  · unfold toBitVec256 bmIsSet
    rw [dite_eq_left h, BitVec.getLsbD_or, BitVec.getLsbD_or, BitVec.getLsbD_or,
      BitVec.getLsbD_setWidth, decide_eq_true h, Bool.true_and,
      sw256_shl_getLsbD bm[1] 64 idx h,
      sw256_shl_getLsbD bm[2] 128 idx h, sw256_shl_getLsbD bm[3] 192 idx h]
    rcases word_cases h with hw | hw | hw | hw
    · rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]
      simp only [hw, Bool.or_false, show idx % 64 = idx by omega]
    · rw [BitVec.getLsbD_of_ge bm[0] idx (by omega),
        ite_eq_right (by omega), ite_eq_left (by omega),
        ite_eq_left (by omega), ite_eq_left (by omega)]
      simp only [hw, Bool.false_or, Bool.or_false, show idx % 64 = idx - 64 by omega]
    · rw [BitVec.getLsbD_of_ge bm[0] idx (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]
      simp only [hw, Bool.false_or, Bool.or_false, show idx % 64 = idx - 128 by omega]
    · rw [BitVec.getLsbD_of_ge bm[0] idx (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_left (by omega)]
      simp only [hw, Bool.false_or, show idx % 64 = idx - 192 by omega]
  · rw [bmIsSet_of_ge bm (by omega)]; exact BitVec.getLsbD_of_ge _ _ (by omega)

theorem ofBitVec256_toBitVec256 (bm : Bitmap256) : ofBitVec256 (toBitVec256 bm) = bm :=
  bm_ext fun idx h => by
    unfold ofBitVec256 Bitmap256.ofWords bmIsSet; simp only [h, ↓reduceDIte]
    have hb : idx % 64 < 64 := by omega
    rcases word_cases h with hw | hw | hw | hw <;>
      (simp only [hw, Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_zero,
        List.getElem_cons_succ, BitVec.getLsbD_extractLsb', hb, decide_true, Bool.true_and,
        toBitVec256_getLsbD]; rw [show _ + idx % 64 = idx by omega] <;>
        simp [bmIsSet, h, hw])

theorem toBitVec256_ofBitVec256 (bv : BitVec 256) : toBitVec256 (ofBitVec256 bv) = bv := by
  apply BitVec.eq_of_getLsbD_eq; intro idx h
  rw [toBitVec256_getLsbD]
  unfold ofBitVec256 Bitmap256.ofWords bmIsSet; simp only [h, ↓reduceDIte]
  have hb : idx % 64 < 64 := by omega
  rcases word_cases h with hw | hw | hw | hw <;>
    (simp [hw, hb]; congr 1; omega)

theorem toBitVec256_bmSet (bm : Bitmap256) {idx : Nat} (h : idx < 256) :
    toBitVec256 (bmSet bm idx) = toBitVec256 bm ||| (1#256 <<< idx) := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  rw [toBitVec256_getLsbD, BitVec.getLsbD_or, toBitVec256_getLsbD, getLsbD_one_shiftLeft h hj]
  by_cases hji : j = idx
  · subst hji; simp [bmIsSet_bmSet_self bm h]
  · simp [bmIsSet_bmSet_ne bm (Ne.symm hji), hji]

theorem toBitVec256_bmClear (bm : Bitmap256) {idx : Nat} (h : idx < 256) :
    toBitVec256 (bmClear bm idx) = toBitVec256 bm &&& ~~~(1#256 <<< idx) := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  rw [toBitVec256_getLsbD, BitVec.getLsbD_and, BitVec.getLsbD_not, toBitVec256_getLsbD,
    getLsbD_one_shiftLeft h hj]
  by_cases hji : j = idx
  · subst hji; simp [bmIsSet_bmClear_self, hj]
  · simp [bmIsSet_bmClear_ne bm (Ne.symm hji), hji, hj]

private theorem toBitVec256_bmInitLow_getLsbD (slots idx : Nat) :
    (toBitVec256 (bmInitLow slots)).getLsbD idx = decide (idx < min slots 256) := by
  rw [toBitVec256_getLsbD, bmIsSet_bmInitLow]

end LeanQbe.T.Std.Alloc.Proofs.Lib

end
