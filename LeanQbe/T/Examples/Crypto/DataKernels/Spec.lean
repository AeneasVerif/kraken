/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.Bare.Utf8

/-!
# Pure Mathematical Specifications for High-Speed SWAR Data Kernels (`DataKernels.Spec`)

Pure, architecture-free (`0` ISA/compiler imports, `<= std3`) functional specifications for:
1. `memchrSpec bs needle`: index of the first occurrence of `needle` in `bs` (or `bs.length` if
   absent), proved equal to `bs.findIdx (· == needle)` with soundness, minimality, and miss lemmas.
2. `popcntBufSpec bs`: total number of set `1`-bits across all bytes of `bs`.
3. `utf8ValidSpec bs` & `Utf8Valid bs`: strict RFC 3629 §3–§4 / Unicode Standard Table 3-7 UTF-8
   validation re-exported from `LeanQbe.T.Frontend.Bare.Utf8`, with `utf8ValidSpec_iff_utf8Valid`
   and `utf8ValidSpec_ascii_prefix`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Crypto.DataKernels

@[expose] public section

/-! ## 1. `memchrSpec`: First Byte Match Index -/

/-- Pure specification of `memchr_swar(buf, len, needle)`: returns the index `i < bs.length` of the
first occurrence of `needle` in `bs`, or `bs.length` when `needle ∉ bs`. -/
def memchrSpec : List UInt8 → UInt8 → Nat
  | [], _ => 0
  | b :: rest, needle => if b == needle then 0 else memchrSpec rest needle + 1

/-! ## 2. `popcntBufSpec`: Population Count Over Byte Slices -/

/-- Number of set `1`-bits (`0..8`) in a single byte `b`. -/
def bytePopcnt (b : UInt8) : Nat :=
  b.toBitVec.cpop.toNat

/-- Pure specification of `popcnt_buf(buf, len)`: sum of set `1`-bits across all bytes in `bs`. -/
def popcntBufSpec : List UInt8 → Nat
  | [] => 0
  | b :: rest => bytePopcnt b + popcntBufSpec rest

/-! ## 3. RFC 3629 §3–§4 UTF-8 Specification (`utf8ValidSpec` & `Utf8Valid`) -/

/-- Valid Unicode scalar value per RFC 3629 §3 (`0x0000..0xD7FF` or `0xE000..0x10FFFF`). -/
abbrev isUnicodeScalar := Frontend.Bare.isUnicodeScalar

/-- Canonical shortest-form RFC 3629 §3 UTF-8 encoder for a Unicode scalar value `cp`. -/
abbrev utf8EncodeScalar := Frontend.Bare.utf8EncodeScalar

/-- Generative RFC 3629 UTF-8 validity predicate: `bs` is the concatenation of canonical
shortest-form UTF-8 encodings of a sequence of valid Unicode scalar values. -/
abbrev Utf8Valid := Frontend.Bare.Utf8ValidList

/-- Continuation byte test `0x80..0xBF` (`(b & 0xC0) == 0x80`). -/
abbrev isUtf8Cont := Frontend.Bare.isUtf8Cont

/-- Computable RFC 3629 §4 / Unicode Standard Table 3-7 UTF-8 byte-stream validator. -/
abbrev utf8ValidSpec := Frontend.Bare.utf8ValidList

end

public section

/-! ## 4. `memchrSpec` Characterization Theorems -/

theorem memchrSpec_le_length :
    ∀ (bs : List UInt8) (needle : UInt8), memchrSpec bs needle ≤ bs.length
  | [], _ => Nat.le_refl 0
  | b :: rest, needle => by
    simp only [memchrSpec, List.length_cons]
    split
    · exact Nat.zero_le _
    · have ih := memchrSpec_le_length rest needle
      omega

theorem memchrSpec_eq_findIdx :
    ∀ (bs : List UInt8) (needle : UInt8), memchrSpec bs needle = bs.findIdx (· == needle)
  | [], _ => rfl
  | b :: rest, needle => by
    rw [List.findIdx_cons]
    simp only [memchrSpec]
    cases b == needle <;> simp [memchrSpec_eq_findIdx rest needle]

theorem memchrSpec_getElem :
    ∀ {bs : List UInt8} {needle : UInt8} (h : memchrSpec bs needle < bs.length),
      bs[memchrSpec bs needle] = needle
  | [], _, h => by simp [memchrSpec] at h
  | b :: rest, needle, h => by
    by_cases hbn : (b == needle) = true
    · have hb : b = needle := beq_iff_eq.mp hbn
      subst hb
      simp [memchrSpec]
    · have hbnf : (b == needle) = false := Bool.eq_false_iff.mpr hbn
      have hs : memchrSpec (b :: rest) needle = memchrSpec rest needle + 1 := by
        simp [memchrSpec, hbnf]
      have hlt : memchrSpec rest needle < rest.length := by
        rw [hs, List.length_cons] at h; omega
      simpa [hs] using memchrSpec_getElem hlt

theorem memchrSpec_minimal :
    ∀ {bs : List UInt8} {needle : UInt8} {j : Nat},
      j < memchrSpec bs needle → (hjb : j < bs.length) → bs[j] ≠ needle
  | [], _, _, hj, _ => by simp [memchrSpec] at hj
  | b :: rest, needle, j, hj, hjb => by
    by_cases hbn : (b == needle) = true
    · simp [memchrSpec, hbn] at hj
    · have hbnf : (b == needle) = false := Bool.eq_false_iff.mpr hbn
      have hs : memchrSpec (b :: rest) needle = memchrSpec rest needle + 1 := by
        simp [memchrSpec, hbnf]
      rw [hs] at hj
      cases j with
      | zero =>
        exact beq_eq_false_iff_ne.mp hbnf
      | succ j' =>
        have hjb' : j' < rest.length := by rw [List.length_cons] at hjb; omega
        exact memchrSpec_minimal (by omega) hjb'

theorem memchrSpec_eq_length_iff :
    ∀ (bs : List UInt8) (needle : UInt8),
      memchrSpec bs needle = bs.length ↔ ∀ b ∈ bs, b ≠ needle
  | [], _ => by simp [memchrSpec]
  | b :: rest, needle => by
    by_cases hbn : b = needle
    · subst hbn
      simp [memchrSpec]
    · have hbnf : (b == needle) = false := beq_false_of_ne hbn
      simp only [memchrSpec, hbnf, Bool.false_eq_true, ↓reduceIte, List.length_cons,
        List.mem_cons, forall_eq_or_imp]
      constructor
      · intro h
        exact ⟨hbn, (memchrSpec_eq_length_iff rest needle).mp (by omega)⟩
      · rintro ⟨_, hrest⟩
        rw [(memchrSpec_eq_length_iff rest needle).mpr hrest]

theorem memchrSpec_lt_iff (bs : List UInt8) (needle : UInt8) :
    memchrSpec bs needle < bs.length ↔ needle ∈ bs := by
  have hle := memchrSpec_le_length bs needle
  constructor
  · intro hlt
    rw [← memchrSpec_getElem hlt]
    exact List.getElem_mem hlt
  · intro hmem
    cases Nat.lt_or_ge (memchrSpec bs needle) bs.length with
    | inl hlt => exact hlt
    | inr hge =>
      have heq : memchrSpec bs needle = bs.length := by omega
      exact False.elim ((memchrSpec_eq_length_iff bs needle).mp heq needle hmem rfl)

theorem memchrSpec_append_miss :
    ∀ {pre : List UInt8} (suf : List UInt8) {needle : UInt8},
      (∀ b ∈ pre, b ≠ needle) →
      memchrSpec (pre ++ suf) needle = pre.length + memchrSpec suf needle
  | [], suf, _, _ => by simp
  | b :: pre, suf, needle, hmiss => by
    have hb : (b == needle) = false := beq_false_of_ne (hmiss b List.mem_cons_self)
    have hrest : ∀ x ∈ pre, x ≠ needle := fun x hx => hmiss x (List.mem_cons_of_mem _ hx)
    simp only [List.cons_append, memchrSpec, hb, Bool.false_eq_true, ↓reduceIte,
      List.length_cons, memchrSpec_append_miss suf hrest]
    omega

theorem memchrSpec_append_hit :
    ∀ {pre : List UInt8} (suf : List UInt8) {needle : UInt8},
      memchrSpec pre needle < pre.length →
      memchrSpec (pre ++ suf) needle = memchrSpec pre needle
  | [], _, _, h => by simp [memchrSpec] at h
  | b :: pre, suf, needle, h => by
    simp only [List.cons_append, memchrSpec] at h ⊢
    by_cases hbn : (b == needle) = true
    · simp [hbn]
    · have hbnf : (b == needle) = false := Bool.eq_false_iff.mpr hbn
      simp only [hbnf, Bool.false_eq_true, ↓reduceIte, List.length_cons] at h ⊢
      rw [memchrSpec_append_hit suf (by omega)]

/-! ## 5. `popcntBufSpec` Characterization Theorems -/

private theorem cpopNatRec_le :
    ∀ (x : BitVec 8) (k acc : Nat), x.cpopNatRec k acc ≤ acc + k
  | _, 0, acc => by simp [BitVec.cpopNatRec]
  | x, k + 1, acc => by
    simp only [BitVec.cpopNatRec]
    have ih := cpopNatRec_le x k (acc + (x.getLsbD k).toNat)
    have hb : (x.getLsbD k).toNat ≤ 1 := by cases x.getLsbD k <;> decide
    omega

private theorem cpopNatRec_shift :
    ∀ (x : BitVec 8) (k acc : Nat), x.cpopNatRec k acc = acc + x.cpopNatRec k 0
  | _, 0, acc => by simp [BitVec.cpopNatRec]
  | x, k + 1, acc => by
    simp only [BitVec.cpopNatRec]
    rw [cpopNatRec_shift x k (acc + (x.getLsbD k).toNat),
        cpopNatRec_shift x k (0 + (x.getLsbD k).toNat)]
    omega

theorem bytePopcnt_le (b : UInt8) : bytePopcnt b ≤ 8 := by
  dsimp only [bytePopcnt, BitVec.cpop]
  have hle := cpopNatRec_le b.toBitVec 8 0
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : b.toBitVec.cpopNatRec 8 0 < 2 ^ 8)]
  omega

theorem bytePopcnt_eq_sum_bits (b : UInt8) :
    bytePopcnt b =
      (b.toNat % 2) + ((b.toNat / 2) % 2) + ((b.toNat / 4) % 2) + ((b.toNat / 8) % 2) +
      ((b.toNat / 16) % 2) + ((b.toNat / 32) % 2) + ((b.toNat / 64) % 2) +
      ((b.toNat / 128) % 2) := by
  have hle := cpopNatRec_le b.toBitVec 8 0
  dsimp only [bytePopcnt, BitVec.cpop]
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : b.toBitVec.cpopNatRec 8 0 < 2 ^ 8)]
  have hbit : ∀ k < 8, (b.toBitVec.getLsbD k).toNat = (b.toNat / 2 ^ k) % 2 := by
    intro k _
    simp only [BitVec.getLsbD, UInt8.toNat_toBitVec, Nat.testBit, Nat.shiftRight_eq_div_pow]
    rw [Nat.and_comm 1, Nat.and_one_is_mod]
    cases Nat.mod_two_eq_zero_or_one (b.toNat / 2 ^ k) with
    | inl h0 => simp [h0]
    | inr h1 => simp [h1]
  simp only [BitVec.cpopNatRec]
  repeat rw [cpopNatRec_shift _ _ (_ + _)]
  simp only [hbit 0 (by decide), hbit 1 (by decide), hbit 2 (by decide),
    hbit 3 (by decide), hbit 4 (by decide), hbit 5 (by decide), hbit 6 (by decide),
    hbit 7 (by decide), Nat.pow_zero, Nat.div_one, Nat.pow_one,
    show (2 : Nat) ^ 2 = 4 by decide, show (2 : Nat) ^ 3 = 8 by decide,
    show (2 : Nat) ^ 4 = 16 by decide, show (2 : Nat) ^ 5 = 32 by decide,
    show (2 : Nat) ^ 6 = 64 by decide, show (2 : Nat) ^ 7 = 128 by decide]
  omega

theorem popcntBufSpec_append :
    ∀ (xs ys : List UInt8), popcntBufSpec (xs ++ ys) = popcntBufSpec xs + popcntBufSpec ys
  | [], ys => by simp [popcntBufSpec]
  | b :: xs, ys => by
    simp only [List.cons_append, popcntBufSpec, popcntBufSpec_append xs ys]
    omega

theorem popcntBufSpec_le :
    ∀ (bs : List UInt8), popcntBufSpec bs ≤ 8 * bs.length
  | [] => by simp [popcntBufSpec]
  | b :: rest => by
    simp only [popcntBufSpec, List.length_cons]
    have hb := bytePopcnt_le b
    have hr := popcntBufSpec_le rest
    omega

/-! ## 6. RFC 3629 UTF-8 Equivalence (`utf8ValidSpec bs = true ↔ Utf8Valid bs`) -/

/-- **Main RFC 3629 UTF-8 Specification Equivalence (`<= std3`)**:
`utf8ValidSpec bs = true` holds if and only if `bs` is the concatenation of canonical
shortest-form RFC 3629 §3 encodings of valid Unicode scalar values (`cp ≤ 0x10FFFF`,
non-surrogate `∉ [0xD800, 0xDFFF]`). -/
theorem utf8ValidSpec_iff_utf8Valid (bs : List UInt8) :
    utf8ValidSpec bs = true ↔ Utf8Valid bs :=
  Frontend.Bare.utf8ValidList_iff_Utf8ValidList bs

theorem utf8ValidSpec_ascii_prefix :
    ∀ {pre : List UInt8} (suf : List UInt8),
      (∀ b ∈ pre, b.toNat < 0x80) →
      utf8ValidSpec (pre ++ suf) = utf8ValidSpec suf
  | [], _, _ => rfl
  | b :: pre, suf, hasc => by
    have hb : b.toNat < 0x80 := hasc b List.mem_cons_self
    have hrest : ∀ x ∈ pre, x.toNat < 0x80 := fun x hx => hasc x (List.mem_cons_of_mem _ hx)
    rw [List.cons_append]
    conv => lhs; unfold Frontend.Bare.utf8ValidList
    simp only [hb, ↓reduceIte]
    exact utf8ValidSpec_ascii_prefix suf hrest

end

end LeanQbe.T.Examples.Crypto.DataKernels
