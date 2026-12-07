/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/-!
# Verified 256-Bit Slab Bitmap Theory (`Bitmap256`)

Pure `<= std3` mathematical library for 256-bit bitmaps stored as `Vector (BitVec 64) 4`
(matching `C0PageMeta.bm[4]` in `C0Alloc`).

Core operations (aligned with `LeanQbe.T.OpCode.ctz 64` and `OpCode.popcnt 64`):
* `ctz64 w := w.reverse.clz.toNat` and `popcnt64 w := w.cpop.toNat`.
* `bmIsSet bm idx` — exact bit membership for `idx < 256`.
* `bmSet bm idx` / `bmClear bm idx` — single-bit set/clear updating only word `idx / 64`.
* `bmPopcount bm` — total number of set (`1`) bits across all 4 words (`0..256`).
* `bmFindFirstSet bm slots` — 4-word 0-word fast-skip search for the least set (`1`) bit
  `< slots` via `ctz64` (matching `c0_slab_alloc`'s free-mask polarity).
* `bmFindFirstFree bm slots` — 4-word fast-skip search for the least clear (`0`) bit
  `< slots` via `ctz64 (~~~w)` (occupancy-mask polarity, dual via `bmNot`).
* `toBitVec256` / `ofBitVec256` — exact bijection with `BitVec 256` for `slabSlots` proofs.

Key theorems proved (`<= std3`, `0` sorry):
1. Exact set-membership and non-interference (`idx1 ≠ idx2`), plus commutativity & roundtrips.
2. Exact popcount updates: `bmSet` increments by `1` when unset; `bmClear` decrements by `1`
   when set; `bmPopcount bm = 0 ↔ bm = bmZero`; `bmPopcount (bmInitLow slots) = slots`.
3. `bmFindFirstFree` / `bmFindFirstSet` exactness & minimality, plus 0-word fast-skip
   equivalence against bit-by-bit linear scan and against `c0_slab_alloc`'s unrolled 4-word loop.
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.Std.Alloc.Proofs.Lib

/-! ## 1. 64-Bit Word Primitives (`ctz64`, `popcnt64`, `lowMask64`) -/

/-- Count trailing zeros of a 64-bit word (`0..63` if nonzero, `64` if zero),
    matching `LeanQbe.T.OpCode.ctz 64` (`w.reverse.clz`). -/
def ctz64 (w : BitVec 64) : Nat :=
  w.reverse.clz.toNat

/-- Population count of a 64-bit word (`0..64`),
    matching `LeanQbe.T.OpCode.popcnt 64` (`w.cpop`). -/
def popcnt64 (w : BitVec 64) : Nat :=
  w.cpop.toNat

/-- 64-bit mask with the lowest `min k 64` bits set to `1` and all higher bits `0`. -/
def lowMask64 (k : Nat) : BitVec 64 :=
  if k ≥ 64 then BitVec.allOnes 64 else (1#64 <<< k) - 1#64

theorem ctz64_eq_ctz (w : BitVec 64) : ctz64 w = w.ctz.toNat := by
  unfold ctz64
  rw [BitVec.ctz_eq_reverse_clz]

@[simp] theorem ctz64_zero : ctz64 0#64 = 64 := by
  rw [ctz64_eq_ctz]
  simp

theorem ctz64_lt_64_iff (w : BitVec 64) : ctz64 w < 64 ↔ w ≠ 0#64 := by
  rw [ctz64_eq_ctz]
  have h := BitVec.ctz_lt_iff_ne_zero (x := w)
  simpa [BitVec.lt_def] using h

theorem ctz64_le_64 (w : BitVec 64) : ctz64 w ≤ 64 := by
  by_cases h : w = 0#64
  · subst h; simp
  · have := (ctz64_lt_64_iff w).mpr h; omega

theorem getLsbD_ctz64 {w : BitVec 64} (hne : w ≠ 0#64) :
    w.getLsbD (ctz64 w) = true := by
  rw [ctz64_eq_ctz]
  exact BitVec.getLsbD_true_ctz_of_ne_zero hne

theorem getLsbD_false_of_lt_ctz64 {w : BitVec 64} {j : Nat} (hj : j < ctz64 w) :
    w.getLsbD j = false := by
  rw [ctz64_eq_ctz] at hj
  exact BitVec.getLsbD_false_of_lt_ctz hj

theorem ctz64_eq_iff (w : BitVec 64) {k : Nat} (hk : k < 64) :
    ctz64 w = k ↔ w.getLsbD k = true ∧ ∀ j < k, w.getLsbD j = false := by
  constructor
  · intro heq
    have hlt : ctz64 w < 64 := by omega
    have hne : w ≠ 0#64 := (ctz64_lt_64_iff w).mp hlt
    refine ⟨heq ▸ getLsbD_ctz64 hne, fun j hj => getLsbD_false_of_lt_ctz64 (by omega)⟩
  · rintro ⟨hk1, hlt0⟩
    have hne : w ≠ 0#64 := by
      intro hz; subst hz; simp at hk1
    have hctz_lt := (ctz64_lt_64_iff w).mpr hne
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
    · have hsub : ((1#64 <<< k) - 1#64).toNat = 2 ^ k - 1 := by
        rw [BitVec.toNat_sub, BitVec.toNat_shiftLeft]
        have hp : 2 ^ k < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hklt
        have hp1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
        have h1 : (1#64).toNat = 1 := rfl
        rw [h1, Nat.one_shiftLeft, Nat.mod_eq_of_lt hp]
        omega
      rw [BitVec.getLsbD_eq_getElem hi, BitVec.getElem_eq_testBit_toNat, hsub]
      by_cases hik : i < k
      · rw [decide_eq_true hik, Nat.testBit_eq_decide_div_mod_eq]
        have hd : (2 ^ k - 1) / 2 ^ i = 2 ^ (k - i) - 1 := by
          have hk' : k = (k - i) + i := by omega
          have hpow : 2 ^ k = 2 ^ (k - i) * 2 ^ i := by rw [← Nat.pow_add, ← hk']
          have hpos : 0 < 2 ^ i := Nat.two_pow_pos i
          have hpos2 : 1 ≤ 2 ^ (k - i) := Nat.one_le_two_pow
          have hle1 : 2 ^ i ≤ 2 ^ (k - i) * 2 ^ i := Nat.le_mul_of_pos_left _ hpos2
          have h1 : 2 ^ k - 1 = (2 ^ (k - i) - 1) * 2 ^ i + (2 ^ i - 1) := by
            rw [Nat.sub_mul, Nat.one_mul, ← hpow]; omega
          rw [h1, Nat.mul_comm, Nat.mul_add_div hpos,
            Nat.div_eq_of_lt (by omega : 2 ^ i - 1 < 2 ^ i), Nat.add_zero]
        rw [hd]
        have hki : 1 ≤ k - i := by omega
        have heven : 2 ∣ 2 ^ (k - i) := by
          have : k - i = (k - i - 1) + 1 := by omega
          rw [this, Nat.pow_succ]; exact Nat.dvd_mul_left 2 _
        have hpos : 2 ≤ 2 ^ (k - i) := by
          have := Nat.pow_le_pow_right (by decide : 0 < 2) hki; omega
        obtain ⟨m, hm⟩ := heven
        have hodd : (2 ^ (k - i) - 1) % 2 = 1 := by omega
        simp [hodd]
      · rw [decide_eq_false hik, Nat.testBit_eq_decide_div_mod_eq]
        have hlt : 2 ^ k - 1 < 2 ^ i := by
          have hle : 2 ^ k ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
          have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
          omega
        rw [Nat.div_eq_of_lt hlt]
        decide
    · have hnik : ¬(i < k) := by omega
      rw [decide_eq_false hnik, BitVec.getLsbD_of_ge _ _ (by omega : 64 ≤ i)]

/-! ### Recursive bit-count specification of `popcnt64` -/

/-- Sum of the lowest `n` bits of `w` (`0..n`). -/
def bitCount {m : Nat} (w : BitVec m) : Nat → Nat
  | 0 => 0
  | n + 1 => bitCount w n + (w.getLsbD n).toNat

theorem bitCount_le {m : Nat} (w : BitVec m) (n : Nat) : bitCount w n ≤ n := by
  induction n with
  | zero => simp [bitCount]
  | succ n ih =>
    simp only [bitCount]
    cases w.getLsbD n <;> simp <;> omega

theorem bitCount_eq_of_eq {m₁ m₂ : Nat} {w₁ : BitVec m₁} {w₂ : BitVec m₂} {n : Nat}
    (h : ∀ i < n, w₁.getLsbD i = w₂.getLsbD i) :
    bitCount w₁ n = bitCount w₂ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [bitCount]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

theorem bitCount_zero {m : Nat} (n : Nat) : bitCount (0#m) n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [bitCount, ih]

theorem bitCount_allOnes {m : Nat} {n : Nat} (hn : n ≤ m) :
    bitCount (BitVec.allOnes m) n = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [bitCount, ih (by omega), show n < m by omega]

theorem bitCount_not {m : Nat} (w : BitVec m) {n : Nat} (hn : n ≤ m) :
    bitCount (~~~w) n + bitCount w n = n := by
  induction n with
  | zero => simp [bitCount]
  | succ n ih =>
    have ih' := ih (by omega)
    simp only [bitCount, BitVec.getLsbD_not, show n < m by omega, decide_true, Bool.true_and]
    cases w.getLsbD n <;> simp <;> omega

theorem bitCount_eq_zero_iff {m : Nat} (w : BitVec m) (n : Nat) :
    bitCount w n = 0 ↔ ∀ i < n, w.getLsbD i = false := by
  induction n with
  | zero => simp [bitCount]
  | succ n ih =>
    simp only [bitCount]
    constructor
    · intro h i hi
      have h1 : bitCount w n = 0 := by omega
      have h2 : (w.getLsbD n).toNat = 0 := by omega
      by_cases hin : i < n
      · exact ih.mp h1 i hin
      · have heq : i = n := by omega
        subst heq
        cases hb : w.getLsbD i
        · rfl
        · rw [hb] at h2; simp at h2
    · intro h
      have h1 := ih.mpr (fun i hi => h i (Nat.lt_succ_of_lt hi))
      have h2 := h n (Nat.lt_succ_self n)
      simp [h1, h2]

theorem bitCount_update {m : Nat} {w₁ w₂ : BitVec m} {k n : Nat}
    (hk : k < n)
    (hother : ∀ i < n, i ≠ k → w₁.getLsbD i = w₂.getLsbD i) :
    bitCount w₁ n + (w₂.getLsbD k).toNat = bitCount w₂ n + (w₁.getLsbD k).toNat := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [bitCount]
    by_cases hkn : k = n
    · subst hkn
      have heq := bitCount_eq_of_eq (w₁ := w₁) (w₂ := w₂) (n := k)
        (fun i hi => hother i (Nat.lt_succ_of_lt hi) (by omega))
      omega
    · have ih' := ih (by omega) (fun i hi hne => hother i (Nat.lt_succ_of_lt hi) hne)
      have hn := hother n (Nat.lt_succ_self n) (by omega)
      rw [hn]; omega

/-- Bridge from `BitVec.cpop` (`popcnt64`) to `bitCount w 64`. -/
private theorem cpop_toNat_eq_bitCount :
    ∀ {m : Nat} (w : BitVec m), w.cpop.toNat = bitCount w m := by
  intro m w
  induction m with
  | zero =>
    have hw : w = 0#0 := Subsingleton.elim _ _
    subst hw; rfl
  | succ m ih =>
    have hsplit : w = BitVec.cons w.msb (w.setWidth m) := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      by_cases him : i = m
      · subst him
        simp only [BitVec.getLsbD_cons, ↓reduceIte, BitVec.msb_eq_getLsbD_last,
          Nat.add_sub_cancel]
      · simp only [BitVec.getLsbD_cons, him, ↓reduceIte, BitVec.getLsbD_setWidth,
          show i < m by omega, decide_true, Bool.true_and]
    have htrunc : (w.setWidth m).cpop.toNat = bitCount (w.setWidth m) m := ih (w.setWidth m)
    have hle : bitCount (w.setWidth m) m ≤ m := bitCount_le _ _
    have hpow : m + 1 < 2 ^ (m + 1) := Nat.lt_two_pow_self
    have hbc : bitCount w (m + 1) = bitCount (w.setWidth m) m + (w.getLsbD m).toNat := by
      simp only [bitCount]
      congr 1
      exact bitCount_eq_of_eq (fun j hj => by rw [BitVec.getLsbD_setWidth]; simp [hj])
    have hmsb : w.getLsbD m = w.msb := by
      rw [BitVec.msb_eq_getLsbD_last]; simp
    have hcpop : w.cpop = BitVec.ofNat (m + 1) w.msb.toNat +
        BitVec.setWidth (m + 1) (w.setWidth m).cpop := by
      have h0 := congrArg BitVec.cpop hsplit
      rw [BitVec.cpop_cons] at h0
      exact h0
    rw [hcpop, hbc, hmsb, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_setWidth, htrunc]
    have hlt1 : w.msb.toNat < 2 ^ (m + 1) := by cases w.msb <;> simp <;> omega
    have hlt2 : bitCount (w.setWidth m) m < 2 ^ (m + 1) := by omega
    have hlt3 : w.msb.toNat + bitCount (w.setWidth m) m < 2 ^ (m + 1) := by
      cases w.msb <;> simp <;> omega
    rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2, Nat.mod_eq_of_lt hlt3]
    omega

theorem popcnt64_eq_bitCount (w : BitVec 64) : popcnt64 w = bitCount w 64 :=
  cpop_toNat_eq_bitCount w

@[simp] theorem popcnt64_zero : popcnt64 0#64 = 0 := by
  rw [popcnt64_eq_bitCount, bitCount_zero]

@[simp] theorem popcnt64_allOnes : popcnt64 (BitVec.allOnes 64) = 64 := by
  rw [popcnt64_eq_bitCount, bitCount_allOnes (Nat.le_refl 64)]

theorem popcnt64_le_64 (w : BitVec 64) : popcnt64 w ≤ 64 := by
  rw [popcnt64_eq_bitCount]; exact bitCount_le w 64

theorem popcnt64_eq_zero_iff (w : BitVec 64) : popcnt64 w = 0 ↔ w = 0#64 := by
  rw [popcnt64_eq_bitCount, bitCount_eq_zero_iff]
  constructor
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [h i hi]
  · intro h i hi; subst h; simp

theorem popcnt64_not (w : BitVec 64) : popcnt64 (~~~w) = 64 - popcnt64 w := by
  rw [popcnt64_eq_bitCount, popcnt64_eq_bitCount]
  have := bitCount_not w (Nat.le_refl 64)
  omega

private theorem getLsbD_one_shiftLeft64 {i j : Nat} (hi : i < 64) (hj : j < 64) :
    (1#64 <<< i).getLsbD j = decide (j = i) := by
  rw [BitVec.getLsbD_shiftLeft]
  by_cases hji : j = i
  · subst hji; simp [hi]
  · by_cases hlt : j < i
    · simp [hj, hlt, hji]
    · have hsub : j - i ≠ 0 := by omega
      simp [hj, show ¬(j < i) by omega, hji, BitVec.getLsbD_one, hsub]

theorem popcnt64_set_of_false {w : BitVec 64} {i : Nat} (hi : i < 64)
    (hf : w.getLsbD i = false) :
    popcnt64 (w ||| (1#64 <<< i)) = popcnt64 w + 1 := by
  rw [popcnt64_eq_bitCount, popcnt64_eq_bitCount]
  have hupd := bitCount_update (w₁ := w ||| (1#64 <<< i)) (w₂ := w) (k := i) (n := 64) hi
    (fun j hj hne => by
      rw [BitVec.getLsbD_or, getLsbD_one_shiftLeft64 hi hj]
      simp [hne])
  have hself : (w ||| (1#64 <<< i)).getLsbD i = true := by
    rw [BitVec.getLsbD_or, getLsbD_one_shiftLeft64 hi hi]
    simp
  rw [hself, hf] at hupd
  simp at hupd
  omega

theorem popcnt64_clear_of_true {w : BitVec 64} {i : Nat} (hi : i < 64)
    (ht : w.getLsbD i = true) :
    popcnt64 (w &&& ~~~(1#64 <<< i)) + 1 = popcnt64 w := by
  rw [popcnt64_eq_bitCount, popcnt64_eq_bitCount]
  have hupd := bitCount_update (w₁ := w &&& ~~~(1#64 <<< i)) (w₂ := w) (k := i) (n := 64) hi
    (fun j hj hne => by
      rw [BitVec.getLsbD_and, BitVec.getLsbD_not, getLsbD_one_shiftLeft64 hi hj]
      simp [hj, hne])
  have hself : (w &&& ~~~(1#64 <<< i)).getLsbD i = false := by
    rw [BitVec.getLsbD_and, BitVec.getLsbD_not, getLsbD_one_shiftLeft64 hi hi]
    simp [hi]
  rw [hself, ht] at hupd
  simp at hupd
  omega

theorem popcnt64_lowMask64 {k : Nat} (hk : k ≤ 64) : popcnt64 (lowMask64 k) = k := by
  rw [popcnt64_eq_bitCount]
  suffices ∀ n, n ≤ 64 → bitCount (lowMask64 k) n = min n k by
    simpa [Nat.min_eq_right hk] using this 64 (Nat.le_refl 64)
  intro n hn
  induction n with
  | zero => simp [bitCount]
  | succ n ih =>
    simp only [bitCount, ih (by omega), lowMask64_getLsbD, Nat.min_eq_left hk]
    by_cases hnk : n < k <;> simp [hnk] <;> omega

/-! ## 2. 256-Bit Bitmap Representation (`Vector (BitVec 64) 4`) -/

/-- 256-bit slab bitmap stored as four 64-bit words `bm[0..3]`. -/
abbrev Bitmap256 := Vector (BitVec 64) 4

/-- Construct a `Bitmap256` from four explicit 64-bit words `bm0..bm3`. -/
def Bitmap256.ofWords (bm0 bm1 bm2 bm3 : BitVec 64) : Bitmap256 :=
  #v[bm0, bm1, bm2, bm3]

/-- All-zero 256-bit bitmap. -/
def bmZero : Bitmap256 :=
  Bitmap256.ofWords 0#64 0#64 0#64 0#64

/-- All-ones 256-bit bitmap. -/
def bmAllOnes : Bitmap256 :=
  Bitmap256.ofWords (BitVec.allOnes 64) (BitVec.allOnes 64)
    (BitVec.allOnes 64) (BitVec.allOnes 64)

/-- Bitwise complement across all 4 words. -/
def bmNot (bm : Bitmap256) : Bitmap256 :=
  Bitmap256.ofWords (~~~bm[0]) (~~~bm[1]) (~~~bm[2]) (~~~bm[3])

/-- Initial bitmap with the lowest `min slots 256` bits set to `1` and all higher bits `0`. -/
def bmInitLow (slots : Nat) : Bitmap256 :=
  Bitmap256.ofWords
    (lowMask64 slots)
    (lowMask64 (slots - 64))
    (lowMask64 (slots - 128))
    (lowMask64 (slots - 192))

/-- Bit membership test: `true` iff `idx < 256` and bit `idx % 64` of `bm[idx / 64]` is `1`. -/
def bmIsSet (bm : Bitmap256) (idx : Nat) : Bool :=
  if h : idx < 256 then
    (bm[idx / 64]'(by omega)).getLsbD (idx % 64)
  else
    false

/-- Set bit `idx` to `1` (no-op if `idx ≥ 256`). -/
def bmSet (bm : Bitmap256) (idx : Nat) : Bitmap256 :=
  if h : idx < 256 then
    let wi := idx / 64
    let bi := idx % 64
    bm.set wi ((bm[wi]'(by omega)) ||| (1#64 <<< bi)) (by omega)
  else
    bm

/-- Clear bit `idx` to `0` (no-op if `idx ≥ 256`). -/
def bmClear (bm : Bitmap256) (idx : Nat) : Bitmap256 :=
  if h : idx < 256 then
    let wi := idx / 64
    let bi := idx % 64
    bm.set wi ((bm[wi]'(by omega)) &&& ~~~(1#64 <<< bi)) (by omega)
  else
    bm

/-- Total number of `1` bits in `bm` (`0..256`). -/
def bmPopcount (bm : Bitmap256) : Nat :=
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
def c0SlabPickWord (bm : Bitmap256) : Nat × BitVec 64 :=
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
  apply Vector.ext
  intro w hw
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  have hi : w * 64 + b < 256 := by omega
  have h1 := h (w * 64 + b) hi
  simp only [bmIsSet, hi, ↓reduceDIte] at h1
  have hdiv : (w * 64 + b) / 64 = w := by omega
  have hmod : (w * 64 + b) % 64 = b := by omega
  simpa [hdiv, hmod] using h1

theorem bmIsSet_of_ge (bm : Bitmap256) {idx : Nat} (h : 256 ≤ idx) :
    bmIsSet bm idx = false := by
  unfold bmIsSet
  simp [show ¬(idx < 256) by omega]

private theorem word_cases {idx : Nat} (h : idx < 256) :
    idx / 64 = 0 ∨ idx / 64 = 1 ∨ idx / 64 = 2 ∨ idx / 64 = 3 := by
  omega

@[simp] theorem bmIsSet_bmZero (idx : Nat) : bmIsSet bmZero idx = false := by
  unfold bmIsSet bmZero Bitmap256.ofWords
  split
  · rename_i h
    rcases word_cases h with hw | hw | hw | hw <;> simp [hw]
  · rfl

theorem bmIsSet_bmAllOnes {idx : Nat} (h : idx < 256) : bmIsSet bmAllOnes idx = true := by
  unfold bmIsSet bmAllOnes Bitmap256.ofWords
  simp only [h, ↓reduceDIte]
  have hb : idx % 64 < 64 := by omega
  rcases word_cases h with hw | hw | hw | hw <;>
    simp only [hw, Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_zero,
      List.getElem_cons_succ, BitVec.getLsbD_allOnes, hb, decide_true]

theorem bmIsSet_bmNot (bm : Bitmap256) {idx : Nat} (h : idx < 256) :
    bmIsSet (bmNot bm) idx = !bmIsSet bm idx := by
  unfold bmIsSet bmNot Bitmap256.ofWords
  simp only [h, ↓reduceDIte]
  have hb : idx % 64 < 64 := by omega
  rcases word_cases h with hw | hw | hw | hw <;> simp [hw, hb]

@[simp] theorem bmNot_bmNot (bm : Bitmap256) : bmNot (bmNot bm) = bm := by
  apply bm_ext
  intro idx h
  simp [bmIsSet_bmNot, h]

theorem bmIsSet_bmInitLow (slots idx : Nat) :
    bmIsSet (bmInitLow slots) idx = decide (idx < min slots 256) := by
  by_cases h : idx < 256
  · unfold bmIsSet bmInitLow Bitmap256.ofWords
    simp only [h, ↓reduceDIte]
    rcases word_cases h with hw | hw | hw | hw <;>
      simp [hw, lowMask64_getLsbD] <;> omega
  · rw [bmIsSet_of_ge _ (by omega)]
    have : ¬(idx < min slots 256) := by omega
    simp [this]

/-- Exact set-membership after `bmSet` at the updated index. -/
theorem bmIsSet_bmSet_self (bm : Bitmap256) {idx : Nat} (h : idx < 256) :
    bmIsSet (bmSet bm idx) idx = true := by
  unfold bmIsSet bmSet
  simp only [h, ↓reduceDIte, Vector.getElem_set_self]
  have hb : idx % 64 < 64 := by omega
  rw [BitVec.getLsbD_or, getLsbD_one_shiftLeft64 hb hb]
  simp

/-- Non-interference of `bmSet` across distinct indices `idx1 ≠ idx2`. -/
theorem bmIsSet_bmSet_ne (bm : Bitmap256) {idx1 idx2 : Nat} (hne : idx1 ≠ idx2) :
    bmIsSet (bmSet bm idx1) idx2 = bmIsSet bm idx2 := by
  by_cases h1 : idx1 < 256
  · by_cases h2 : idx2 < 256
    · unfold bmIsSet bmSet
      simp only [h1, h2, ↓reduceDIte]
      by_cases hw : idx1 / 64 = idx2 / 64
      · have hmod : idx2 % 64 ≠ idx1 % 64 := by omega
        have hb1 : idx1 % 64 < 64 := by omega
        have hb2 : idx2 % 64 < 64 := by omega
        simp only [hw, Vector.getElem_set_self]
        rw [BitVec.getLsbD_or, getLsbD_one_shiftLeft64 hb1 hb2]
        simp [hmod]
      · simp [hw]
    · rw [bmIsSet_of_ge _ (by omega), bmIsSet_of_ge _ (by omega)]
  · unfold bmSet; simp [h1]

/-- Exact set-membership after `bmClear` at the updated index. -/
theorem bmIsSet_bmClear_self (bm : Bitmap256) (idx : Nat) :
    bmIsSet (bmClear bm idx) idx = false := by
  by_cases h : idx < 256
  · unfold bmIsSet bmClear
    simp only [h, ↓reduceDIte, Vector.getElem_set_self]
    have hb : idx % 64 < 64 := by omega
    rw [BitVec.getLsbD_and, BitVec.getLsbD_not, getLsbD_one_shiftLeft64 hb hb]
    simp [hb]
  · exact bmIsSet_of_ge _ (by omega)

/-- Non-interference of `bmClear` across distinct indices `idx1 ≠ idx2`. -/
theorem bmIsSet_bmClear_ne (bm : Bitmap256) {idx1 idx2 : Nat} (hne : idx1 ≠ idx2) :
    bmIsSet (bmClear bm idx1) idx2 = bmIsSet bm idx2 := by
  by_cases h1 : idx1 < 256
  · by_cases h2 : idx2 < 256
    · unfold bmIsSet bmClear
      simp only [h1, h2, ↓reduceDIte]
      by_cases hw : idx1 / 64 = idx2 / 64
      · have hmod : idx2 % 64 ≠ idx1 % 64 := by omega
        have hb1 : idx1 % 64 < 64 := by omega
        have hb2 : idx2 % 64 < 64 := by omega
        simp only [hw, Vector.getElem_set_self]
        rw [BitVec.getLsbD_and, BitVec.getLsbD_not, getLsbD_one_shiftLeft64 hb1 hb2]
        simp [hb2, hmod]
      · simp [hw]
    · rw [bmIsSet_of_ge _ (by omega), bmIsSet_of_ge _ (by omega)]
  · unfold bmClear; simp [h1]

theorem bmSet_of_isSet {bm : Bitmap256} {idx : Nat} (ht : bmIsSet bm idx = true) :
    bmSet bm idx = bm := by
  apply bm_ext
  intro j hj
  by_cases hjeq : j = idx
  · subst hjeq; rw [bmIsSet_bmSet_self _ hj, ht]
  · exact bmIsSet_bmSet_ne bm (Ne.symm hjeq)

theorem bmClear_of_not_isSet {bm : Bitmap256} {idx : Nat} (hf : bmIsSet bm idx = false) :
    bmClear bm idx = bm := by
  apply bm_ext
  intro j _
  by_cases hjeq : j = idx
  · subst hjeq; rw [bmIsSet_bmClear_self, hf]
  · exact bmIsSet_bmClear_ne bm (Ne.symm hjeq)

theorem bmSet_comm (bm : Bitmap256) (i j : Nat) :
    bmSet (bmSet bm i) j = bmSet (bmSet bm j) i := by
  apply bm_ext
  intro k hk
  by_cases hki : k = i
  · subst hki
    by_cases hkj : k = j
    · subst hkj; rfl
    · rw [bmIsSet_bmSet_ne _ (Ne.symm hkj), bmIsSet_bmSet_self _ hk, bmIsSet_bmSet_self _ hk]
  · by_cases hkj : k = j
    · subst hkj
      rw [bmIsSet_bmSet_self _ hk, bmIsSet_bmSet_ne _ (Ne.symm hki), bmIsSet_bmSet_self _ hk]
    · rw [bmIsSet_bmSet_ne _ (Ne.symm hkj), bmIsSet_bmSet_ne _ (Ne.symm hki),
        bmIsSet_bmSet_ne _ (Ne.symm hki), bmIsSet_bmSet_ne _ (Ne.symm hkj)]

theorem bmClear_comm (bm : Bitmap256) (i j : Nat) :
    bmClear (bmClear bm i) j = bmClear (bmClear bm j) i := by
  apply bm_ext
  intro k _
  by_cases hki : k = i
  · subst hki
    by_cases hkj : k = j
    · subst hkj; rfl
    · rw [bmIsSet_bmClear_ne _ (Ne.symm hkj), bmIsSet_bmClear_self, bmIsSet_bmClear_self]
  · by_cases hkj : k = j
    · subst hkj
      rw [bmIsSet_bmClear_self, bmIsSet_bmClear_ne _ (Ne.symm hki), bmIsSet_bmClear_self]
    · rw [bmIsSet_bmClear_ne _ (Ne.symm hkj), bmIsSet_bmClear_ne _ (Ne.symm hki),
        bmIsSet_bmClear_ne _ (Ne.symm hki), bmIsSet_bmClear_ne _ (Ne.symm hkj)]

theorem bmSet_bmClear_comm (bm : Bitmap256) {i j : Nat} (hne : i ≠ j) :
    bmSet (bmClear bm i) j = bmClear (bmSet bm j) i := by
  apply bm_ext
  intro k hk
  by_cases hki : k = i
  · subst hki
    rw [bmIsSet_bmSet_ne _ (Ne.symm hne), bmIsSet_bmClear_self, bmIsSet_bmClear_self]
  · by_cases hkj : k = j
    · subst hkj
      rw [bmIsSet_bmSet_self _ hk, bmIsSet_bmClear_ne _ hne, bmIsSet_bmSet_self _ hk]
    · rw [bmIsSet_bmSet_ne _ (Ne.symm hkj), bmIsSet_bmClear_ne _ (Ne.symm hki),
        bmIsSet_bmClear_ne _ (Ne.symm hki), bmIsSet_bmSet_ne _ (Ne.symm hkj)]

theorem bmClear_bmSet_of_false {bm : Bitmap256} {idx : Nat} (hf : bmIsSet bm idx = false) :
    bmClear (bmSet bm idx) idx = bm := by
  apply bm_ext
  intro k _
  by_cases hk : k = idx
  · subst hk; rw [bmIsSet_bmClear_self, hf]
  · rw [bmIsSet_bmClear_ne _ (Ne.symm hk), bmIsSet_bmSet_ne _ (Ne.symm hk)]

theorem bmSet_bmClear_of_true {bm : Bitmap256} {idx : Nat} (ht : bmIsSet bm idx = true) :
    bmSet (bmClear bm idx) idx = bm := by
  apply bm_ext
  intro k hk
  by_cases hkeq : k = idx
  · subst hkeq; rw [bmIsSet_bmSet_self _ hk, ht]
  · rw [bmIsSet_bmSet_ne _ (Ne.symm hkeq), bmIsSet_bmClear_ne _ (Ne.symm hkeq)]

/-! ## 4. Popcount Exactness Theorems -/

@[simp] theorem bmPopcount_zero : bmPopcount bmZero = 0 := by
  simp [bmPopcount, bmZero, Bitmap256.ofWords]

@[simp] theorem bmPopcount_allOnes : bmPopcount bmAllOnes = 256 := by
  unfold bmPopcount bmAllOnes Bitmap256.ofWords
  simp only [Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_zero,
    List.getElem_cons_succ, popcnt64_allOnes]

theorem bmPopcount_le_256 (bm : Bitmap256) : bmPopcount bm ≤ 256 := by
  unfold bmPopcount
  have h0 := popcnt64_le_64 bm[0]
  have h1 := popcnt64_le_64 bm[1]
  have h2 := popcnt64_le_64 bm[2]
  have h3 := popcnt64_le_64 bm[3]
  omega

theorem bmPopcount_eq_zero_iff (bm : Bitmap256) : bmPopcount bm = 0 ↔ bm = bmZero := by
  unfold bmPopcount
  constructor
  · intro h
    have h0 : bm[0] = 0#64 := (popcnt64_eq_zero_iff bm[0]).mp (by omega)
    have h1 : bm[1] = 0#64 := (popcnt64_eq_zero_iff bm[1]).mp (by omega)
    have h2 : bm[2] = 0#64 := (popcnt64_eq_zero_iff bm[2]).mp (by omega)
    have h3 : bm[3] = 0#64 := (popcnt64_eq_zero_iff bm[3]).mp (by omega)
    apply Vector.ext
    intro i hi
    match i, hi with
    | 0, _ => exact h0
    | 1, _ => exact h1
    | 2, _ => exact h2
    | 3, _ => exact h3
  · intro h; subst h; simp [bmZero, Bitmap256.ofWords]

theorem bmPopcount_bmNot (bm : Bitmap256) : bmPopcount (bmNot bm) = 256 - bmPopcount bm := by
  unfold bmPopcount bmNot Bitmap256.ofWords
  simp only [Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_zero,
    List.getElem_cons_succ, popcnt64_not]
  have h0 := popcnt64_le_64 bm[0]
  have h1 := popcnt64_le_64 bm[1]
  have h2 := popcnt64_le_64 bm[2]
  have h3 := popcnt64_le_64 bm[3]
  omega

theorem bmPopcount_bmInitLow {slots : Nat} (hs : slots ≤ 256) :
    bmPopcount (bmInitLow slots) = slots := by
  unfold bmPopcount bmInitLow Bitmap256.ofWords
  simp only [Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_zero,
    List.getElem_cons_succ]
  have hlm : ∀ k, popcnt64 (lowMask64 k) = min k 64 := by
    intro k
    by_cases hk : k ≤ 64
    · rw [popcnt64_lowMask64 hk, Nat.min_eq_left hk]
    · have : lowMask64 k = BitVec.allOnes 64 := by unfold lowMask64; simp [show k ≥ 64 by omega]
      rw [this, popcnt64_allOnes, Nat.min_eq_right (by omega)]
  rw [hlm, hlm, hlm, hlm]
  omega

/-- `bmSet` increments `bmPopcount` by `1` whenever bit `idx < 256` was previously unset (`0`). -/
theorem bmPopcount_bmSet_of_false (bm : Bitmap256) {idx : Nat}
    (hi : idx < 256) (hf : bmIsSet bm idx = false) :
    bmPopcount (bmSet bm idx) = bmPopcount bm + 1 := by
  unfold bmIsSet at hf
  simp only [hi, ↓reduceDIte] at hf
  unfold bmPopcount bmSet
  simp only [hi, ↓reduceDIte]
  have hb : idx % 64 < 64 := by omega
  rcases word_cases hi with hwi | hwi | hwi | hwi
  · simp only [hwi] at hf ⊢
    simp [popcnt64_set_of_false hb hf]; omega
  · simp only [hwi] at hf ⊢
    simp [popcnt64_set_of_false hb hf]; omega
  · simp only [hwi] at hf ⊢
    simp [popcnt64_set_of_false hb hf]; omega
  · simp only [hwi] at hf ⊢
    simp [popcnt64_set_of_false hb hf]; omega

/-- `bmClear` decrements `bmPopcount` by `1` whenever bit `idx < 256` was previously set (`1`). -/
theorem bmPopcount_bmClear_of_true (bm : Bitmap256) {idx : Nat}
    (hi : idx < 256) (ht : bmIsSet bm idx = true) :
    bmPopcount (bmClear bm idx) + 1 = bmPopcount bm := by
  unfold bmIsSet at ht
  simp only [hi, ↓reduceDIte] at ht
  unfold bmPopcount bmClear
  simp only [hi, ↓reduceDIte]
  have hb : idx % 64 < 64 := by omega
  rcases word_cases hi with hwi | hwi | hwi | hwi
  · simp only [hwi] at ht ⊢
    have hc := popcnt64_clear_of_true hb ht
    simp; omega
  · simp only [hwi] at ht ⊢
    have hc := popcnt64_clear_of_true hb ht
    simp; omega
  · simp only [hwi] at ht ⊢
    have hc := popcnt64_clear_of_true hb ht
    simp; omega
  · simp only [hwi] at ht ⊢
    have hc := popcnt64_clear_of_true hb ht
    simp; omega

theorem bmPopcount_bmClear_sub_one (bm : Bitmap256) {idx : Nat}
    (hi : idx < 256) (ht : bmIsSet bm idx = true) :
    bmPopcount (bmClear bm idx) = bmPopcount bm - 1 := by
  have := bmPopcount_bmClear_of_true bm hi ht
  omega

/-! ## 5. `bmFindFirstSet`, `bmFindFirstFree` & 0-Word Fast-Skip Equivalence -/

private theorem word_zero_bmIsSet {bm : Bitmap256} {w : Nat} (hw : w < 4)
    (hz : bm[w] = 0#64) {j : Nat} (hj : j / 64 = w) : bmIsSet bm j = false := by
  by_cases h256 : j < 256
  · unfold bmIsSet; simp [h256, hj, hz]
  · exact bmIsSet_of_ge bm (by omega)

theorem bmFindFirstSetRaw_eq_some_iff (bm : Bitmap256) (idx : Nat) :
    bmFindFirstSetRaw bm = some idx ↔
      idx < 256 ∧ bmIsSet bm idx = true ∧ ∀ j < idx, bmIsSet bm j = false := by
  constructor
  · intro h
    unfold bmFindFirstSetRaw at h
    by_cases h0 : bm[0] = 0#64
    · by_cases h1 : bm[1] = 0#64
      · by_cases h2 : bm[2] = 0#64
        · by_cases h3 : bm[3] = 0#64
          · simp [h0, h1, h2, h3] at h
          · simp only [h0, h1, h2, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
              bne_iff_ne, ne_eq, h3, not_false_eq_true, Option.some.injEq] at h
            subst h
            have hlt := (ctz64_lt_64_iff bm[3]).mpr h3
            refine ⟨by omega, ?_, ?_⟩
            · unfold bmIsSet
              have hd : (192 + ctz64 bm[3]) / 64 = 3 := by omega
              have hm : (192 + ctz64 bm[3]) % 64 = ctz64 bm[3] := by omega
              simp [show 192 + ctz64 bm[3] < 256 by omega, hd, hm, getLsbD_ctz64 h3]
            · intro j hj
              by_cases hj0 : j < 64
              · exact word_zero_bmIsSet (w := 0) (by decide) h0 (by omega)
              · by_cases hj1 : j < 128
                · exact word_zero_bmIsSet (w := 1) (by decide) h1 (by omega)
                · by_cases hj2 : j < 192
                  · exact word_zero_bmIsSet (w := 2) (by decide) h2 (by omega)
                  · unfold bmIsSet
                    have hd : j / 64 = 3 := by omega
                    have hm : j % 64 = j - 192 := by omega
                    simp only [show j < 256 by omega, ↓reduceDIte, hd, hm]
                    exact getLsbD_false_of_lt_ctz64 (w := bm[3]) (j := j - 192) (by omega)
        · simp only [h0, h1, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
            bne_iff_ne, ne_eq, h2, not_false_eq_true, Option.some.injEq] at h
          subst h
          have hlt := (ctz64_lt_64_iff bm[2]).mpr h2
          refine ⟨by omega, ?_, ?_⟩
          · unfold bmIsSet
            have hd : (128 + ctz64 bm[2]) / 64 = 2 := by omega
            have hm : (128 + ctz64 bm[2]) % 64 = ctz64 bm[2] := by omega
            simp [show 128 + ctz64 bm[2] < 256 by omega, hd, hm, getLsbD_ctz64 h2]
          · intro j hj
            by_cases hj0 : j < 64
            · exact word_zero_bmIsSet (w := 0) (by decide) h0 (by omega)
            · by_cases hj1 : j < 128
              · exact word_zero_bmIsSet (w := 1) (by decide) h1 (by omega)
              · unfold bmIsSet
                have hd : j / 64 = 2 := by omega
                have hm : j % 64 = j - 128 := by omega
                simp only [show j < 256 by omega, ↓reduceDIte, hd, hm]
                exact getLsbD_false_of_lt_ctz64 (w := bm[2]) (j := j - 128) (by omega)
      · simp only [h0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
          bne_iff_ne, ne_eq, h1, not_false_eq_true, Option.some.injEq] at h
        subst h
        have hlt := (ctz64_lt_64_iff bm[1]).mpr h1
        refine ⟨by omega, ?_, ?_⟩
        · unfold bmIsSet
          have hd : (64 + ctz64 bm[1]) / 64 = 1 := by omega
          have hm : (64 + ctz64 bm[1]) % 64 = ctz64 bm[1] := by omega
          simp [show 64 + ctz64 bm[1] < 256 by omega, hd, hm, getLsbD_ctz64 h1]
        · intro j hj
          by_cases hj0 : j < 64
          · exact word_zero_bmIsSet (w := 0) (by decide) h0 (by omega)
          · unfold bmIsSet
            have hd : j / 64 = 1 := by omega
            have hm : j % 64 = j - 64 := by omega
            simp only [show j < 256 by omega, ↓reduceDIte, hd, hm]
            exact getLsbD_false_of_lt_ctz64 (w := bm[1]) (j := j - 64) (by omega)
    · simp only [bne_iff_ne, ne_eq, h0, not_false_eq_true, ↓reduceIte, Option.some.injEq] at h
      subst h
      have hlt := (ctz64_lt_64_iff bm[0]).mpr h0
      refine ⟨by omega, ?_, ?_⟩
      · unfold bmIsSet
        simp [show ctz64 bm[0] < 256 by omega, Nat.div_eq_of_lt hlt,
          Nat.mod_eq_of_lt hlt, getLsbD_ctz64 h0]
      · intro j hj
        unfold bmIsSet
        simp [show j < 256 by omega, Nat.div_eq_of_lt (by omega : j < 64),
          Nat.mod_eq_of_lt (by omega : j < 64), getLsbD_false_of_lt_ctz64 hj]
  · rintro ⟨hidx, hset, hmin⟩
    have hword_zero : ∀ w : Nat, (hw : w < 4) → w < idx / 64 → bm[w] = 0#64 := by
      intro w hw hlt
      apply BitVec.eq_of_getLsbD_eq
      intro b hb
      have hj : w * 64 + b < idx := by omega
      have h0 := hmin (w * 64 + b) hj
      unfold bmIsSet at h0
      simp only [show w * 64 + b < 256 by omega, ↓reduceDIte] at h0
      have hd : (w * 64 + b) / 64 = w := by omega
      have hm : (w * 64 + b) % 64 = b := by omega
      simp [hd, hm] at h0
      simp [h0]
    have hctz : ctz64 (bm[idx / 64]'(by omega)) = idx % 64 := by
      apply (ctz64_eq_iff _ (by omega)).mpr
      constructor
      · unfold bmIsSet at hset; simpa [hidx] using hset
      · intro b hb
        have hj : (idx / 64) * 64 + b < idx := by omega
        have h0 := hmin ((idx / 64) * 64 + b) hj
        unfold bmIsSet at h0
        simp only [show (idx / 64) * 64 + b < 256 by omega, ↓reduceDIte] at h0
        have hd : ((idx / 64) * 64 + b) / 64 = idx / 64 := by omega
        have hm : ((idx / 64) * 64 + b) % 64 = b := by omega
        simpa [hd, hm] using h0
    have hne : bm[idx / 64]'(by omega) ≠ 0#64 :=
      (ctz64_lt_64_iff _).mp (by omega)
    unfold bmFindFirstSetRaw
    rcases word_cases hidx with hwi | hwi | hwi | hwi
    · simp only [hwi] at hne hctz
      simp [hne, hctz]; omega
    · simp only [hwi] at hne hctz
      have hz0 := hword_zero 0 (by decide) (by omega)
      simp [hz0, hne, hctz]; omega
    · simp only [hwi] at hne hctz
      have hz0 := hword_zero 0 (by decide) (by omega)
      have hz1 := hword_zero 1 (by decide) (by omega)
      simp [hz0, hz1, hne, hctz]; omega
    · simp only [hwi] at hne hctz
      have hz0 := hword_zero 0 (by decide) (by omega)
      have hz1 := hword_zero 1 (by decide) (by omega)
      have hz2 := hword_zero 2 (by decide) (by omega)
      simp [hz0, hz1, hz2, hne, hctz]; omega

/-- Helper: `(List.range n).find? p = some idx` iff `idx < n`, `p idx = true`, minimal `idx`. -/
private theorem range_find?_eq_some_iff (n : Nat) (p : Nat → Bool) (idx : Nat) :
    (List.range n).find? p = some idx ↔
      idx < n ∧ p idx = true ∧ ∀ j < idx, p j = false := by
  constructor
  · intro h
    have hmem : idx ∈ List.range n := List.mem_of_find?_eq_some h
    have hlt : idx < n := List.mem_range.mp hmem
    have hp : p idx = true := List.find?_some h
    refine ⟨hlt, hp, ?_⟩
    intro j hj
    obtain ⟨_, as, bs, hcat, hall⟩ := List.find?_eq_some_iff_append.mp h
    have hmemj : j ∈ as := by
      have hjr : j ∈ List.range n := List.mem_range.mpr (by omega)
      rw [hcat] at hjr
      simp only [List.mem_append, List.mem_cons] at hjr
      rcases hjr with ha | rfl | hb
      · exact ha
      · omega
      · have hpw : (List.range n).Pairwise (· < ·) := List.pairwise_lt_range
        rw [hcat, List.pairwise_append] at hpw
        have := (List.pairwise_cons.mp hpw.2.1).1 j hb
        omega
    have hne := hall j hmemj
    cases hpj : p j <;> simp_all
  · rintro ⟨hlt, hp, hmin⟩
    have hex : ((List.range n).find? p).isSome := by
      rw [List.find?_isSome]
      exact ⟨idx, List.mem_range.mpr hlt, hp⟩
    cases hf : (List.range n).find? p with
    | none => rw [hf] at hex; cases hex
    | some k =>
      have hklt : k < n := List.mem_range.mp (List.mem_of_find?_eq_some hf)
      have hkp : p k = true := List.find?_some hf
      have hkmin : ∀ j < k, p j = false := by
        intro j hj
        obtain ⟨_, as, bs, hcat, hall⟩ := List.find?_eq_some_iff_append.mp hf
        have hmemj : j ∈ as := by
          have hjr : j ∈ List.range n := List.mem_range.mpr (by omega)
          rw [hcat] at hjr
          simp only [List.mem_append, List.mem_cons] at hjr
          rcases hjr with ha | rfl | hb
          · exact ha
          · omega
          · have hpw : (List.range n).Pairwise (· < ·) := List.pairwise_lt_range
            rw [hcat, List.pairwise_append] at hpw
            have := (List.pairwise_cons.mp hpw.2.1).1 j hb
            omega
        have hne := hall j hmemj
        cases hpj : p j <;> simp_all
      have hkeq : k = idx := by
        by_cases h1 : k < idx
        · have := hmin k h1; rw [hkp] at this; cases this
        · by_cases h2 : idx < k
          · have := hkmin idx h2; rw [hp] at this; cases this
          · omega
      rw [hkeq]

theorem bmFindFirstSetRaw_none_iff (bm : Bitmap256) :
    bmFindFirstSetRaw bm = none ↔ bm = bmZero := by
  constructor
  · intro h
    apply bm_ext
    intro i hi
    rw [bmIsSet_bmZero]
    by_cases hs : bmIsSet bm i = true
    · exfalso
      have hfind : ((List.range 256).find? (bmIsSet bm)).isSome := by
        rw [List.find?_isSome]
        exact ⟨i, List.mem_range.mpr hi, hs⟩
      cases hf : (List.range 256).find? (bmIsSet bm) with
      | none => rw [hf] at hfind; cases hfind
      | some k =>
        have hspec := (range_find?_eq_some_iff 256 (bmIsSet bm) k).mp hf
        have hraw := (bmFindFirstSetRaw_eq_some_iff bm k).mpr hspec
        rw [h] at hraw; cases hraw
    · cases hbi : bmIsSet bm i <;> simp_all
  · intro h; subst h; decide

/-- Exact specification of `bmFindFirstSet` (free-mask / `1 = available` polarity). -/
theorem bmFindFirstSet_eq_some_iff (bm : Bitmap256) (slots idx : Nat) :
    bmFindFirstSet bm slots = some idx ↔
      idx < min slots 256 ∧ bmIsSet bm idx = true ∧ ∀ j < idx, bmIsSet bm j = false := by
  unfold bmFindFirstSet
  constructor
  · intro h
    cases hraw : bmFindFirstSetRaw bm with
    | none => rw [hraw] at h; cases h
    | some k =>
      rw [hraw] at h
      dsimp only at h
      by_cases hks : k < slots
      · simp only [hks, ↓reduceIte, Option.some.injEq] at h
        subst h
        have ⟨hk256, hkset, hkmin⟩ := (bmFindFirstSetRaw_eq_some_iff bm k).mp hraw
        exact ⟨by omega, hkset, hkmin⟩
      · simp only [hks, ↓reduceIte] at h; cases h
  · rintro ⟨hidx, hset, hmin⟩
    have hraw := (bmFindFirstSetRaw_eq_some_iff bm idx).mpr ⟨by omega, hset, hmin⟩
    rw [hraw]
    simp [show idx < slots by omega]

/-- **0-word fast-skip equivalence (`bmFindFirstSet`):** skipping zero 64-bit words and using
    `ctz64` produces the exact same result as bit-by-bit linear scanning `0..min slots 256 - 1`. -/
theorem bmFindFirstSet_eq_scan (bm : Bitmap256) (slots : Nat) :
    bmFindFirstSet bm slots = bmScanFirstSet bm slots := by
  unfold bmScanFirstSet
  cases h : bmFindFirstSet bm slots with
  | some idx =>
    have hspec := (bmFindFirstSet_eq_some_iff bm slots idx).mp h
    exact ((range_find?_eq_some_iff _ _ _).mpr hspec).symm
  | none =>
    symm
    cases hf : (List.range (min slots 256)).find? (bmIsSet bm) with
    | none => rfl
    | some idx =>
      have hspec := (range_find?_eq_some_iff _ _ _).mp hf
      have hsome := (bmFindFirstSet_eq_some_iff bm slots idx).mpr hspec
      rw [h] at hsome; cases hsome

/-- **Fast-skip equivalence (`bmFindFirstFree`):** skipping full 64-bit words (`~~~w = 0#64`) and
    using `ctz64 (~~~w)` matches bit-by-bit linear scanning for the first clear (`0`) bit. -/
theorem bmFindFirstFree_eq_scan (bm : Bitmap256) (slots : Nat) :
    bmFindFirstFree bm slots = bmScanFirstFree bm slots := by
  unfold bmFindFirstFree bmScanFirstFree
  rw [bmFindFirstSet_eq_scan]
  unfold bmScanFirstSet
  cases hf : (List.range (min slots 256)).find? (bmIsSet (bmNot bm)) with
  | some idx =>
    have ⟨hlt, hset, hmin⟩ := (range_find?_eq_some_iff _ _ _).mp hf
    symm
    apply (range_find?_eq_some_iff _ _ _).mpr
    refine ⟨hlt, ?_, ?_⟩
    · rwa [bmIsSet_bmNot bm (by omega)] at hset
    · intro j hj
      have := hmin j hj
      rwa [bmIsSet_bmNot bm (by omega)] at this
  | none =>
    symm
    cases hg : (List.range (min slots 256)).find? (fun i => !bmIsSet bm i) with
    | none => rfl
    | some idx =>
      have ⟨hlt, hfree, hmin⟩ := (range_find?_eq_some_iff _ _ _).mp hg
      have hsome : (List.range (min slots 256)).find? (bmIsSet (bmNot bm)) = some idx := by
        apply (range_find?_eq_some_iff _ _ _).mpr
        refine ⟨hlt, ?_, ?_⟩
        · rwa [bmIsSet_bmNot bm (by omega)]
        · intro j hj
          have := hmin j hj
          rwa [bmIsSet_bmNot bm (by omega)]
      rw [hf] at hsome; cases hsome

/-- Exact specification of `bmFindFirstFree`: returns `some idx` iff `idx < slots`, bit `idx` is
    clear (`!bmIsSet bm idx`), and every lower bit `j < idx` is set (`true`). -/
theorem bmFindFirstFree_eq_some_iff (bm : Bitmap256) {slots : Nat} (hs : slots ≤ 256)
    (idx : Nat) :
    bmFindFirstFree bm slots = some idx ↔
      idx < slots ∧ !bmIsSet bm idx = true ∧ ∀ j < idx, bmIsSet bm j = true := by
  rw [bmFindFirstFree_eq_scan]
  unfold bmScanFirstFree
  rw [Nat.min_eq_left hs, range_find?_eq_some_iff]
  constructor
  · rintro ⟨hlt, hfree, hmin⟩
    refine ⟨hlt, hfree, fun j hj => ?_⟩
    have := hmin j hj
    cases hbj : bmIsSet bm j <;> simp_all
  · rintro ⟨hlt, hfree, hmin⟩
    refine ⟨hlt, hfree, fun j hj => by simp [hmin j hj]⟩

theorem bmFindFirstFree_some_spec (bm : Bitmap256) {slots idx : Nat}
    (h : bmFindFirstFree bm slots = some idx) :
    idx < slots ∧ idx < 256 ∧ !bmIsSet bm idx = true := by
  rw [bmFindFirstFree_eq_scan] at h
  unfold bmScanFirstFree at h
  have ⟨hlt, hfree, _⟩ := (range_find?_eq_some_iff _ _ _).mp h
  exact ⟨by omega, by omega, hfree⟩

/-- Existence biconditional: `bmFindFirstFree bm slots` succeeds iff some `idx < slots` is free. -/
theorem bmFindFirstFree_isSome_iff (bm : Bitmap256) {slots : Nat} (hs : slots ≤ 256) :
    (bmFindFirstFree bm slots).isSome ↔ ∃ idx < slots, !bmIsSet bm idx = true := by
  rw [bmFindFirstFree_eq_scan]
  unfold bmScanFirstFree
  rw [Nat.min_eq_left hs, List.find?_isSome]
  constructor
  · rintro ⟨idx, hmem, hfree⟩
    exact ⟨idx, List.mem_range.mp hmem, hfree⟩
  · rintro ⟨idx, hlt, hfree⟩
    exact ⟨idx, List.mem_range.mpr hlt, hfree⟩

theorem bmFindFirstFree_none_iff (bm : Bitmap256) {slots : Nat} (hs : slots ≤ 256) :
    bmFindFirstFree bm slots = none ↔ ∀ idx < slots, bmIsSet bm idx = true := by
  constructor
  · intro h idx hlt
    by_cases hb : bmIsSet bm idx = true
    · exact hb
    · exfalso
      have hfree : !bmIsSet bm idx = true := by cases hbi : bmIsSet bm idx <;> simp_all
      have hsome := (bmFindFirstFree_isSome_iff bm hs).mpr ⟨idx, hlt, hfree⟩
      rw [h] at hsome; cases hsome
  · intro h
    cases hf : bmFindFirstFree bm slots with
    | none => rfl
    | some idx =>
      have ⟨hlt, _, hfree⟩ := bmFindFirstFree_some_spec bm hf
      have ht := h idx hlt
      rw [ht] at hfree; cases hfree

/-- Existence biconditional for `bmFindFirstSet` (free-mask polarity). -/
theorem bmFindFirstSet_isSome_iff (bm : Bitmap256) {slots : Nat} (hs : slots ≤ 256) :
    (bmFindFirstSet bm slots).isSome ↔ ∃ idx < slots, bmIsSet bm idx = true := by
  rw [bmFindFirstSet_eq_scan]
  unfold bmScanFirstSet
  rw [Nat.min_eq_left hs, List.find?_isSome]
  constructor
  · rintro ⟨idx, hmem, hset⟩
    exact ⟨idx, List.mem_range.mp hmem, hset⟩
  · rintro ⟨idx, hlt, hset⟩
    exact ⟨idx, List.mem_range.mpr hlt, hset⟩

/-- Explicit 0-word fast-skip lemmas for `bmFindFirstSetRaw`. -/
theorem bmFindFirstSetRaw_skip0 {bm : Bitmap256} (h0 : bm[0] = 0#64) (h1 : bm[1] ≠ 0#64) :
    bmFindFirstSetRaw bm = some (64 + ctz64 bm[1]) := by
  unfold bmFindFirstSetRaw; simp [h0, h1]

theorem bmFindFirstSetRaw_skip01 {bm : Bitmap256} (h0 : bm[0] = 0#64) (h1 : bm[1] = 0#64)
    (h2 : bm[2] ≠ 0#64) :
    bmFindFirstSetRaw bm = some (128 + ctz64 bm[2]) := by
  unfold bmFindFirstSetRaw; simp [h0, h1, h2]

theorem bmFindFirstSetRaw_skip012 {bm : Bitmap256} (h0 : bm[0] = 0#64) (h1 : bm[1] = 0#64)
    (h2 : bm[2] = 0#64) (h3 : bm[3] ≠ 0#64) :
    bmFindFirstSetRaw bm = some (192 + ctz64 bm[3]) := by
  unfold bmFindFirstSetRaw; simp [h0, h1, h2, h3]

private theorem div_pow2_lt6_even : ∀ x : Fin 6, (64 / 2 ^ x.val) % 2 = 0 := by
  decide

private theorem shl6_or_eq_add (wi bit : Nat) (hbit : bit < 64) :
    (wi <<< 6) ||| bit = wi * 64 + bit := by
  have hsh : wi <<< 6 = wi * 64 := by rw [Nat.shiftLeft_eq]
  rw [hsh]
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_or]
  by_cases hk : k < 6
  · have h2k : 2 ^ k ∣ 64 := by
      have : 64 = 2 ^ 6 := by decide
      rw [this]; exact Nat.pow_dvd_pow 2 (by omega)
    have heven : (64 / 2 ^ k) % 2 = 0 := div_pow2_lt6_even ⟨k, hk⟩
    have hmul : (wi * 64).testBit k = false := by
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.mul_div_assoc wi h2k, Nat.mul_mod, heven,
        Nat.mul_zero, Nat.zero_mod]
      rfl
    have hadd : (wi * 64 + bit).testBit k = bit.testBit k := by
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
      obtain ⟨q, hq⟩ := h2k
      have hqeq : q = 64 / 2 ^ k := by
        rw [hq, Nat.mul_div_cancel_left _ (Nat.two_pow_pos k)]
      have hqeven : q % 2 = 0 := hqeq ▸ heven
      have hsum : (wi * 64 + bit) / 2 ^ k = wi * q + bit / 2 ^ k := by
        have h1 : wi * 64 = (wi * q) * 2 ^ k := by
          calc wi * 64 = wi * (2 ^ k * q) := by rw [hq]
            _ = (wi * 2 ^ k) * q := (Nat.mul_assoc _ _ _).symm
            _ = (2 ^ k * wi) * q := by rw [Nat.mul_comm wi (2 ^ k)]
            _ = 2 ^ k * (wi * q) := Nat.mul_assoc _ _ _
            _ = (wi * q) * 2 ^ k := Nat.mul_comm _ _
        rw [h1, Nat.mul_comm (wi * q) (2 ^ k), Nat.mul_add_div (Nat.two_pow_pos k)]
      rw [hsum, Nat.add_mod, Nat.mul_mod, hqeven, Nat.mul_zero, Nat.zero_mod,
        Nat.zero_add, Nat.mod_mod]
    simp [hmul, hadd]
  · have hbit0 : bit.testBit k = false := by
      rw [Nat.testBit_eq_decide_div_mod_eq]
      have hge : 64 ≤ 2 ^ k := by
        have : 64 = 2 ^ 6 := by decide
        rw [this]; exact Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.div_eq_of_lt (by omega : bit < 2 ^ k)]; rfl
    have hadd : (wi * 64 + bit).testBit k = (wi * 64).testBit k := by
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
      have hpow : 2 ^ k = 64 * 2 ^ (k - 6) := by
        have : 64 = 2 ^ 6 := by decide
        rw [this, ← Nat.pow_add]; congr 1; omega
      rw [hpow]
      have hpos : 0 < 64 := by decide
      have hd1 : (wi * 64 + bit) / (64 * 2 ^ (k - 6)) = (wi * 64 + bit) / 64 / 2 ^ (k - 6) :=
        (Nat.div_div_eq_div_mul _ _ _).symm
      have hd2 : (wi * 64) / (64 * 2 ^ (k - 6)) = (wi * 64) / 64 / 2 ^ (k - 6) :=
        (Nat.div_div_eq_div_mul _ _ _).symm
      have hq1 : (wi * 64 + bit) / 64 = wi := by
        rw [Nat.mul_comm wi 64, Nat.mul_add_div hpos, Nat.div_eq_of_lt hbit, Nat.add_zero]
      have hq2 : (wi * 64) / 64 = wi := Nat.mul_div_cancel wi hpos
      rw [hd1, hd2, hq1, hq2]
    simp [hbit0, hadd]

/-- Exact equivalence between `c0_slab_alloc`'s sequential `if (w == 0ULL)` word picker
    and `bmFindFirstSetRaw` whenever `bm ≠ bmZero` (equivalently `bmPopcount bm > 0`). -/
theorem c0SlabPickSlot_eq_bmFindFirstSetRaw {bm : Bitmap256} (hne : bm ≠ bmZero) :
    bmFindFirstSetRaw bm = some (c0SlabPickSlot bm) := by
  have hnot_all_zero : ¬(bm[0] = 0#64 ∧ bm[1] = 0#64 ∧ bm[2] = 0#64 ∧ bm[3] = 0#64) := by
    rintro ⟨h0, h1, h2, h3⟩
    apply hne
    apply Vector.ext
    intro i hi
    match i, hi with
    | 0, _ => exact h0
    | 1, _ => exact h1
    | 2, _ => exact h2
    | 3, _ => exact h3
  unfold bmFindFirstSetRaw c0SlabPickSlot c0SlabPickWord
  by_cases h0 : bm[0] = 0#64
  · by_cases h1 : bm[1] = 0#64
    · by_cases h2 : bm[2] = 0#64
      · have h3 : bm[3] ≠ 0#64 := fun h3 => hnot_all_zero ⟨h0, h1, h2, h3⟩
        have hlt := (ctz64_lt_64_iff bm[3]).mpr h3
        have hor := shl6_or_eq_add 3 (ctz64 bm[3]) hlt
        simp only [h0, h1, h2, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
          bne_iff_ne, ne_eq, h3, not_false_eq_true, beq_self_eq_true, Option.some.injEq]
        rw [hor]
      · have hlt := (ctz64_lt_64_iff bm[2]).mpr h2
        have hor := shl6_or_eq_add 2 (ctz64 bm[2]) hlt
        simp only [h0, h1, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
          bne_iff_ne, ne_eq, h2, not_false_eq_true, beq_self_eq_true,
          beq_iff_eq, Option.some.injEq]
        rw [hor]
    · have hlt := (ctz64_lt_64_iff bm[1]).mpr h1
      have hor := shl6_or_eq_add 1 (ctz64 bm[1]) hlt
      simp only [h0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
        bne_iff_ne, ne_eq, h1, not_false_eq_true, beq_self_eq_true,
        beq_iff_eq, Option.some.injEq]
      rw [hor]
  · have hlt := (ctz64_lt_64_iff bm[0]).mpr h0
    have hor := shl6_or_eq_add 0 (ctz64 bm[0]) hlt
    simp only [bne_iff_ne, ne_eq, h0, not_false_eq_true, ↓reduceIte,
      beq_iff_eq, Option.some.injEq]
    rw [hor]; omega

/-! ## 6. Exact `BitVec 256` Bridge (for `slabSlots` in `PR-M1b`) -/

/-- Pack 4 × 64-bit words `bm[0..3]` (little-endian word order) into a `BitVec 256`. -/
def toBitVec256 (bm : Bitmap256) : BitVec 256 :=
  bm[0].setWidth 256 |||
  (bm[1].setWidth 256 <<< 64) |||
  (bm[2].setWidth 256 <<< 128) |||
  (bm[3].setWidth 256 <<< 192)

/-- Unpack a `BitVec 256` into 4 × 64-bit words `bm[0..3]`. -/
def ofBitVec256 (bv : BitVec 256) : Bitmap256 :=
  Bitmap256.ofWords
    (bv.extractLsb' 0 64)
    (bv.extractLsb' 64 64)
    (bv.extractLsb' 128 64)
    (bv.extractLsb' 192 64)

theorem toBitVec256_getLsbD (bm : Bitmap256) (idx : Nat) :
    (toBitVec256 bm).getLsbD idx = bmIsSet bm idx := by
  by_cases h : idx < 256
  · unfold toBitVec256 bmIsSet
    simp only [h, ↓reduceDIte, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_setWidth]
    rcases word_cases h with hw | hw | hw | hw
    · have hmod : idx % 64 = idx := by omega
      simp only [hw, hmod, show idx < 64 by omega, show idx < 128 by omega,
        show idx < 192 by omega, decide_true, Bool.not_true,
        Bool.false_and, Bool.true_and, Bool.or_false]
    · have hmod : idx % 64 = idx - 64 := by omega
      have h0 : bm[0].getLsbD idx = false := BitVec.getLsbD_of_ge _ _ (by omega)
      simp only [hw, hmod, h0, show ¬(idx < 64) by omega, show idx < 128 by omega,
        show idx < 192 by omega, show idx - 64 < 256 by omega,
        decide_true, decide_false, Bool.not_false, Bool.not_true, Bool.true_and,
        Bool.false_and, Bool.false_or, Bool.or_false]
    · have hmod : idx % 64 = idx - 128 := by omega
      have h0 : bm[0].getLsbD idx = false := BitVec.getLsbD_of_ge _ _ (by omega)
      have h1 : bm[1].getLsbD (idx - 64) = false := BitVec.getLsbD_of_ge _ _ (by omega)
      simp only [hw, hmod, h0, h1, show ¬(idx < 64) by omega, show ¬(idx < 128) by omega,
        show idx < 192 by omega, show idx - 64 < 256 by omega,
        show idx - 128 < 256 by omega, decide_true, decide_false, Bool.not_false, Bool.not_true,
        Bool.true_and, Bool.false_and, Bool.and_false, Bool.false_or, Bool.or_false]
    · have hmod : idx % 64 = idx - 192 := by omega
      have h0 : bm[0].getLsbD idx = false := BitVec.getLsbD_of_ge _ _ (by omega)
      have h1 : bm[1].getLsbD (idx - 64) = false := BitVec.getLsbD_of_ge _ _ (by omega)
      have h2 : bm[2].getLsbD (idx - 128) = false := BitVec.getLsbD_of_ge _ _ (by omega)
      simp only [hw, hmod, h0, h1, h2, show ¬(idx < 64) by omega, show ¬(idx < 128) by omega,
        show ¬(idx < 192) by omega, show idx - 64 < 256 by omega,
        show idx - 128 < 256 by omega, show idx - 192 < 256 by omega, decide_true, decide_false,
        Bool.not_false, Bool.true_and, Bool.and_false, Bool.false_or]
  · rw [bmIsSet_of_ge bm (by omega)]
    exact BitVec.getLsbD_of_ge _ _ (by omega)

theorem ofBitVec256_toBitVec256 (bm : Bitmap256) : ofBitVec256 (toBitVec256 bm) = bm := by
  apply bm_ext
  intro idx h
  unfold ofBitVec256 Bitmap256.ofWords bmIsSet
  simp only [h, ↓reduceDIte]
  have hb : idx % 64 < 64 := by omega
  rcases word_cases h with hw | hw | hw | hw
  · have hidx : 0 + idx % 64 = idx := by omega
    simp only [hw, Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_zero,
      BitVec.getLsbD_extractLsb', hb, decide_true, Bool.true_and, hidx,
      toBitVec256_getLsbD, bmIsSet, h, ↓reduceDIte]
  · have hidx : 64 + idx % 64 = idx := by omega
    simp only [hw, Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_zero,
      List.getElem_cons_succ, BitVec.getLsbD_extractLsb', hb, decide_true, Bool.true_and, hidx,
      toBitVec256_getLsbD, bmIsSet, h, ↓reduceDIte]
  · have hidx : 128 + idx % 64 = idx := by omega
    simp only [hw, Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_zero,
      List.getElem_cons_succ, BitVec.getLsbD_extractLsb', hb, decide_true, Bool.true_and, hidx,
      toBitVec256_getLsbD, bmIsSet, h, ↓reduceDIte]
  · have hidx : 192 + idx % 64 = idx := by omega
    simp only [hw, Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_zero,
      List.getElem_cons_succ, BitVec.getLsbD_extractLsb', hb, decide_true, Bool.true_and, hidx,
      toBitVec256_getLsbD, bmIsSet, h, ↓reduceDIte]

theorem toBitVec256_ofBitVec256 (bv : BitVec 256) : toBitVec256 (ofBitVec256 bv) = bv := by
  apply BitVec.eq_of_getLsbD_eq
  intro idx h
  rw [toBitVec256_getLsbD]
  unfold ofBitVec256 Bitmap256.ofWords bmIsSet
  simp only [h, ↓reduceDIte]
  have hb : idx % 64 < 64 := by omega
  rcases word_cases h with hw | hw | hw | hw
  · have hidx : 0 + idx % 64 = idx := by omega
    simp [hw, hb, hidx]
  · have hidx : 64 + idx % 64 = idx := by omega
    simp [hw, hb, hidx]
  · have hidx : 128 + idx % 64 = idx := by omega
    simp [hw, hb, hidx]
  · have hidx : 192 + idx % 64 = idx := by omega
    simp [hw, hb, hidx]

private theorem getLsbD_one_shiftLeft256 {i j : Nat} (hi : i < 256) (hj : j < 256) :
    (1#256 <<< i).getLsbD j = decide (j = i) := by
  rw [BitVec.getLsbD_shiftLeft]
  by_cases hji : j = i
  · subst hji; simp [hi]
  · by_cases hlt : j < i
    · simp [hj, hlt, hji]
    · have hsub : j - i ≠ 0 := by omega
      simp [hj, show ¬(j < i) by omega, hji, BitVec.getLsbD_one, hsub]

theorem toBitVec256_bmSet (bm : Bitmap256) {idx : Nat} (h : idx < 256) :
    toBitVec256 (bmSet bm idx) = toBitVec256 bm ||| (1#256 <<< idx) := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [toBitVec256_getLsbD, BitVec.getLsbD_or, toBitVec256_getLsbD,
    getLsbD_one_shiftLeft256 h hj]
  by_cases hji : j = idx
  · subst hji; simp [bmIsSet_bmSet_self bm h]
  · simp [bmIsSet_bmSet_ne bm (Ne.symm hji), hji]

theorem toBitVec256_bmClear (bm : Bitmap256) {idx : Nat} (h : idx < 256) :
    toBitVec256 (bmClear bm idx) = toBitVec256 bm &&& ~~~(1#256 <<< idx) := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [toBitVec256_getLsbD, BitVec.getLsbD_and, BitVec.getLsbD_not, toBitVec256_getLsbD,
    getLsbD_one_shiftLeft256 h hj]
  by_cases hji : j = idx
  · subst hji; simp [bmIsSet_bmClear_self, hj]
  · simp [bmIsSet_bmClear_ne bm (Ne.symm hji), hji, hj]

theorem toBitVec256_bmInitLow_getLsbD (slots idx : Nat) :
    (toBitVec256 (bmInitLow slots)).getLsbD idx = decide (idx < min slots 256) := by
  rw [toBitVec256_getLsbD, bmIsSet_bmInitLow]

end LeanQbe.T.Std.Alloc.Proofs.Lib

end
