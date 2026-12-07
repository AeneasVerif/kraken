/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/-!
# Pure Mathematical Specifications for High-Speed SWAR Data Kernels (`DataKernels.Spec`)

Pure, architecture-free (`0` ISA/compiler imports, `<= std3`) functional specifications for:
1. `memchrSpec bs needle`: index of the first occurrence of `needle` in `bs` (or `bs.length` if
   absent), proved equal to `bs.findIdx (· == needle)` with soundness, minimality, and miss lemmas.
2. `popcntBufSpec bs`: total number of set `1`-bits across all bytes of `bs`.
3. `utf8ValidSpec bs` & `Utf8Valid bs`: exact RFC 3629 §3–§4 / Unicode Standard Table 3-7 UTF-8
   validation (rejecting bare continuations, overlong 2/3/4-byte encodings, UTF-16 surrogates
   `U+D800..U+DFFF`, codepoints `> U+10FFFF`, and truncated tails), with proved equivalence
   `utf8ValidSpec bs = true ↔ Utf8Valid bs` against canonical shortest-form scalar encoding.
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
def isUnicodeScalar (cp : Nat) : Bool :=
  decide (cp ≤ 0x10FFFF) && !(decide (0xD800 ≤ cp) && decide (cp ≤ 0xDFFF))

/-- Canonical shortest-form RFC 3629 §3 UTF-8 encoder for a Unicode scalar value `cp`. -/
def utf8EncodeScalar (cp : Nat) : List UInt8 :=
  if cp ≤ 0x7F then
    [UInt8.ofNat cp]
  else if cp ≤ 0x7FF then
    [UInt8.ofNat (0xC0 + cp / 64),
     UInt8.ofNat (0x80 + cp % 64)]
  else if cp ≤ 0xFFFF then
    [UInt8.ofNat (0xE0 + cp / 4096),
     UInt8.ofNat (0x80 + (cp / 64) % 64),
     UInt8.ofNat (0x80 + cp % 64)]
  else
    [UInt8.ofNat (0xF0 + cp / 262144),
     UInt8.ofNat (0x80 + (cp / 4096) % 64),
     UInt8.ofNat (0x80 + (cp / 64) % 64),
     UInt8.ofNat (0x80 + cp % 64)]

/-- Generative RFC 3629 UTF-8 validity predicate: `bs` is the concatenation of canonical
shortest-form UTF-8 encodings of a sequence of valid Unicode scalar values. -/
def Utf8Valid (bs : List UInt8) : Prop :=
  ∃ cps : List Nat,
    (∀ cp ∈ cps, isUnicodeScalar cp = true) ∧
    cps.flatMap utf8EncodeScalar = bs

/-- Continuation byte test `0x80..0xBF` (`(b & 0xC0) == 0x80`). -/
def isUtf8Cont (b : UInt8) : Bool :=
  (b &&& 0xC0) == 0x80

/-- Computable RFC 3629 §4 / Unicode Standard Table 3-7 UTF-8 byte-stream validator. -/
def utf8ValidSpec : List UInt8 → Bool
  | [] => true
  | b0 :: rest =>
    if b0.toNat < 0x80 then
      utf8ValidSpec rest
    else if 0xC2 ≤ b0.toNat ∧ b0.toNat ≤ 0xDF then
      match rest with
      | b1 :: rest' => isUtf8Cont b1 && utf8ValidSpec rest'
      | _ => false
    else if 0xE0 ≤ b0.toNat ∧ b0.toNat ≤ 0xEF then
      match rest with
      | b1 :: b2 :: rest' =>
        isUtf8Cont b1 && isUtf8Cont b2 &&
          !decide (b0.toNat = 0xE0 ∧ b1.toNat < 0xA0) &&
          !decide (b0.toNat = 0xED ∧ 0xA0 ≤ b1.toNat) &&
          utf8ValidSpec rest'
      | _ => false
    else if 0xF0 ≤ b0.toNat ∧ b0.toNat ≤ 0xF4 then
      match rest with
      | b1 :: b2 :: b3 :: rest' =>
        isUtf8Cont b1 && isUtf8Cont b2 && isUtf8Cont b3 &&
          !decide (b0.toNat = 0xF0 ∧ b1.toNat < 0x90) &&
          !decide (b0.toNat = 0xF4 ∧ 0x90 ≤ b1.toNat) &&
          utf8ValidSpec rest'
      | _ => false
    else
      false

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

private theorem isUtf8Cont_chk0 :
    ((List.range 64).all fun n => isUtf8Cont (UInt8.ofNat n) == false) = true := by decide
private theorem isUtf8Cont_chk1 :
    ((List.range 64).all fun n => isUtf8Cont (UInt8.ofNat (64 + n)) == false) = true := by decide
private theorem isUtf8Cont_chk2 :
    ((List.range 64).all fun n => isUtf8Cont (UInt8.ofNat (128 + n)) == true) = true := by decide
private theorem isUtf8Cont_chk3 :
    ((List.range 64).all fun n => isUtf8Cont (UInt8.ofNat (192 + n)) == false) = true := by decide

theorem isUtf8Cont_iff (b : UInt8) :
    isUtf8Cont b = true ↔ 0x80 ≤ b.toNat ∧ b.toNat ≤ 0xBF := by
  have hb := b.toNat_lt
  by_cases h64 : b.toNat < 64
  · have hm := List.all_eq_true.mp isUtf8Cont_chk0 b.toNat (List.mem_range.mpr h64)
    simp only [UInt8.ofNat_toNat, beq_iff_eq] at hm
    rw [hm]; simp; omega
  · by_cases h128 : b.toNat < 128
    · have hm := List.all_eq_true.mp isUtf8Cont_chk1 (b.toNat - 64) (List.mem_range.mpr (by omega))
      rw [show 64 + (b.toNat - 64) = b.toNat by omega, UInt8.ofNat_toNat, beq_iff_eq] at hm
      rw [hm]; simp; omega
    · by_cases h192 : b.toNat < 192
      · have hm := List.all_eq_true.mp isUtf8Cont_chk2 (b.toNat - 128)
          (List.mem_range.mpr (by omega))
        rw [show 128 + (b.toNat - 128) = b.toNat by omega, UInt8.ofNat_toNat, beq_iff_eq] at hm
        rw [hm]; simp; omega
      · have hm := List.all_eq_true.mp isUtf8Cont_chk3 (b.toNat - 192)
          (List.mem_range.mpr (by omega))
        rw [show 192 + (b.toNat - 192) = b.toNat by omega, UInt8.ofNat_toNat, beq_iff_eq] at hm
        rw [hm]; simp; omega

private theorem isUtf8Cont_of_range {n : Nat} (hlo : 0x80 ≤ n) (hhi : n ≤ 0xBF) :
    isUtf8Cont (UInt8.ofNat n) = true := by
  rw [isUtf8Cont_iff, UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega : n < 256)]
  exact ⟨hlo, hhi⟩

theorem utf8ValidSpec_encodeScalar_append {cp : Nat} (hcp : isUnicodeScalar cp = true)
    (rest : List UInt8) :
    utf8ValidSpec (utf8EncodeScalar cp ++ rest) = utf8ValidSpec rest := by
  simp only [isUnicodeScalar, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    decide_eq_true_eq, decide_eq_false_iff_not] at hcp
  rcases hcp with ⟨hleMax, hnsurr⟩
  unfold utf8EncodeScalar
  by_cases h1 : cp ≤ 0x7F
  · simp only [h1, ↓reduceIte, List.singleton_append]
    conv => lhs; unfold utf8ValidSpec
    have hlt : (UInt8.ofNat cp).toNat < 0x80 := by
      rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; omega
    simp only [hlt, ↓reduceIte]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : cp ≤ 0x7FF
    · simp only [h2, ↓reduceIte, List.cons_append, List.nil_append]
      let b0 := UInt8.ofNat (0xC0 + cp / 64)
      let b1 := UInt8.ofNat (0x80 + cp % 64)
      have hb0_nat : b0.toNat = 0xC0 + cp / 64 := by
        dsimp only [b0]; rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      have hb1_cont : isUtf8Cont b1 = true := isUtf8Cont_of_range (by omega) (by omega)
      change utf8ValidSpec (b0 :: b1 :: rest) = utf8ValidSpec rest
      conv => lhs; unfold utf8ValidSpec
      have c1 : ¬ (b0.toNat < 0x80) := by rw [hb0_nat]; omega
      have c2 : 0xC2 ≤ b0.toNat ∧ b0.toNat ≤ 0xDF := by rw [hb0_nat]; omega
      simp only [c1, c2, and_self, ↓reduceIte, hb1_cont, Bool.true_and]
    · simp only [h2, ↓reduceIte]
      by_cases h3 : cp ≤ 0xFFFF
      · simp only [h3, ↓reduceIte, List.cons_append, List.nil_append]
        let b0 := UInt8.ofNat (0xE0 + cp / 4096)
        let b1 := UInt8.ofNat (0x80 + (cp / 64) % 64)
        let b2 := UInt8.ofNat (0x80 + cp % 64)
        have hb0_nat : b0.toNat = 0xE0 + cp / 4096 := by
          dsimp only [b0]; rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        have hb1_nat : b1.toNat = 0x80 + (cp / 64) % 64 := by
          dsimp only [b1]; rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        have hb1_cont : isUtf8Cont b1 = true := isUtf8Cont_of_range (by omega) (by omega)
        have hb2_cont : isUtf8Cont b2 = true := isUtf8Cont_of_range (by omega) (by omega)
        change utf8ValidSpec (b0 :: b1 :: b2 :: rest) = utf8ValidSpec rest
        conv => lhs; unfold utf8ValidSpec
        have c1 : ¬ (b0.toNat < 0x80) := by rw [hb0_nat]; omega
        have c2 : ¬ (0xC2 ≤ b0.toNat ∧ b0.toNat ≤ 0xDF) := by rw [hb0_nat]; omega
        have c3 : 0xE0 ≤ b0.toNat ∧ b0.toNat ≤ 0xEF := by rw [hb0_nat]; omega
        have c4 : decide (b0.toNat = 0xE0 ∧ b1.toNat < 0xA0) = false :=
          decide_eq_false (by rw [hb0_nat, hb1_nat]; omega)
        have c5 : decide (b0.toNat = 0xED ∧ 0xA0 ≤ b1.toNat) = false :=
          decide_eq_false (by rw [hb0_nat, hb1_nat]; rcases hnsurr with hlo | hhi <;> omega)
        simp only [c1, c2, c3, and_self, ↓reduceIte, hb1_cont, hb2_cont, c4, c5, Bool.not_false,
          Bool.true_and]
      · simp only [h3, ↓reduceIte, List.cons_append, List.nil_append]
        let b0 := UInt8.ofNat (0xF0 + cp / 262144)
        let b1 := UInt8.ofNat (0x80 + (cp / 4096) % 64)
        let b2 := UInt8.ofNat (0x80 + (cp / 64) % 64)
        let b3 := UInt8.ofNat (0x80 + cp % 64)
        have hb0_nat : b0.toNat = 0xF0 + cp / 262144 := by
          dsimp only [b0]; rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        have hb1_nat : b1.toNat = 0x80 + (cp / 4096) % 64 := by
          dsimp only [b1]; rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        have hb1_cont : isUtf8Cont b1 = true := isUtf8Cont_of_range (by omega) (by omega)
        have hb2_cont : isUtf8Cont b2 = true := isUtf8Cont_of_range (by omega) (by omega)
        have hb3_cont : isUtf8Cont b3 = true := isUtf8Cont_of_range (by omega) (by omega)
        change utf8ValidSpec (b0 :: b1 :: b2 :: b3 :: rest) = utf8ValidSpec rest
        conv => lhs; unfold utf8ValidSpec
        have c1 : ¬ (b0.toNat < 0x80) := by rw [hb0_nat]; omega
        have c2 : ¬ (0xC2 ≤ b0.toNat ∧ b0.toNat ≤ 0xDF) := by rw [hb0_nat]; omega
        have c3 : ¬ (0xE0 ≤ b0.toNat ∧ b0.toNat ≤ 0xEF) := by rw [hb0_nat]; omega
        have c4 : 0xF0 ≤ b0.toNat ∧ b0.toNat ≤ 0xF4 := by rw [hb0_nat]; omega
        have c5 : decide (b0.toNat = 0xF0 ∧ b1.toNat < 0x90) = false :=
          decide_eq_false (by rw [hb0_nat, hb1_nat]; omega)
        have c6 : decide (b0.toNat = 0xF4 ∧ 0x90 ≤ b1.toNat) = false :=
          decide_eq_false (by rw [hb0_nat, hb1_nat]; omega)
        simp only [c1, c2, c3, c4, and_self, ↓reduceIte, hb1_cont, hb2_cont, hb3_cont, c5, c6,
          Bool.not_false, Bool.true_and]

private theorem utf8Valid_of_spec_aux :
    ∀ (n : Nat) (bs : List UInt8), bs.length ≤ n → utf8ValidSpec bs = true → Utf8Valid bs
  | 0, bs, hlen, _ => by
    have hnil : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil
    exact ⟨[], by simp, rfl⟩
  | n + 1, [], _, _ => ⟨[], by simp, rfl⟩
  | n + 1, b0 :: rest, hlen, hok => by
    unfold utf8ValidSpec at hok
    by_cases h1 : b0.toNat < 0x80
    · simp only [h1, ↓reduceIte] at hok
      have hlen' : rest.length ≤ n := by rw [List.length_cons] at hlen; omega
      obtain ⟨cps, hcps, henc⟩ := utf8Valid_of_spec_aux n rest hlen' hok
      refine ⟨b0.toNat :: cps, ?_, ?_⟩
      · intro cp hmem
        rcases List.mem_cons.mp hmem with rfl | hm
        · simp only [isUnicodeScalar, Bool.and_eq_true, Bool.not_eq_true',
            Bool.and_eq_false_iff, decide_eq_true_eq, decide_eq_false_iff_not]
          omega
        · exact hcps cp hm
      · have hcp_hi : b0.toNat ≤ 0x7F := by omega
        simp only [List.flatMap_cons, utf8EncodeScalar, hcp_hi, ↓reduceIte,
          UInt8.ofNat_toNat, List.singleton_append, henc]
    · simp only [h1, ↓reduceIte] at hok
      by_cases h2 : 0xC2 ≤ b0.toNat ∧ b0.toNat ≤ 0xDF
      · simp only [h2, and_self, ↓reduceIte] at hok
        rcases rest with _ | ⟨b1, rest'⟩
        · cases hok
        · dsimp only at hok
          rw [Bool.and_eq_true] at hok
          have hb1 := (isUtf8Cont_iff b1).mp hok.1
          have hlen' : rest'.length ≤ n := by simp only [List.length_cons] at hlen; omega
          obtain ⟨cps, hcps, henc⟩ := utf8Valid_of_spec_aux n rest' hlen' hok.2
          obtain ⟨cp, hcp_eq⟩ : ∃ cp, cp = 64 * (b0.toNat - 0xC0) + (b1.toNat - 0x80) := ⟨_, rfl⟩
          refine ⟨cp :: cps, ?_, ?_⟩
          · intro x hx
            rcases List.mem_cons.mp hx with rfl | hm
            · simp only [isUnicodeScalar, Bool.and_eq_true, Bool.not_eq_true',
                Bool.and_eq_false_iff, decide_eq_true_eq, decide_eq_false_iff_not]
              omega
            · exact hcps x hm
          · have hcp_lo : ¬ (cp ≤ 0x7F) := by omega
            have hcp_hi : cp ≤ 0x7FF := by omega
            have he0 : UInt8.ofNat (0xC0 + cp / 64) = b0 := by
              apply UInt8.toNat.inj
              rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; omega
            have he1 : UInt8.ofNat (0x80 + cp % 64) = b1 := by
              apply UInt8.toNat.inj
              rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; omega
            simp only [List.flatMap_cons, utf8EncodeScalar, hcp_lo, hcp_hi, ↓reduceIte,
              he0, he1, henc, List.cons_append, List.nil_append]
      · simp only [h2, ↓reduceIte] at hok
        by_cases h3 : 0xE0 ≤ b0.toNat ∧ b0.toNat ≤ 0xEF
        · simp only [h3, and_self, ↓reduceIte] at hok
          rcases rest with _ | ⟨b1, _ | ⟨b2, rest'⟩⟩
          · cases hok
          · cases hok
          · dsimp only at hok
            simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hok
            rcases hok with ⟨⟨⟨⟨hc1, hc2⟩, hover⟩, hsurr⟩, hrest⟩
            have hb1 := (isUtf8Cont_iff b1).mp hc1
            have hb2 := (isUtf8Cont_iff b2).mp hc2
            have hlen' : rest'.length ≤ n := by simp only [List.length_cons] at hlen; omega
            obtain ⟨cps, hcps, henc⟩ := utf8Valid_of_spec_aux n rest' hlen' hrest
            obtain ⟨cp, hcp_eq⟩ :
                ∃ cp, cp = 4096 * (b0.toNat - 0xE0) + 64 * (b1.toNat - 0x80) + (b2.toNat - 0x80) :=
              ⟨_, rfl⟩
            refine ⟨cp :: cps, ?_, ?_⟩
            · intro x hx
              rcases List.mem_cons.mp hx with rfl | hm
              · simp only [isUnicodeScalar, Bool.and_eq_true, Bool.not_eq_true',
                  Bool.and_eq_false_iff, decide_eq_true_eq, decide_eq_false_iff_not]
                refine ⟨by omega, ?_⟩
                by_cases hlo : x < 0xD800
                · left; omega
                · right; omega
              · exact hcps x hm
            · have hcp1 : ¬ (cp ≤ 0x7F) := by omega
              have hcp2 : ¬ (cp ≤ 0x7FF) := by omega
              have hcp3 : cp ≤ 0xFFFF := by omega
              have he0 : UInt8.ofNat (0xE0 + cp / 4096) = b0 := by
                apply UInt8.toNat.inj
                rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; omega
              have he1 : UInt8.ofNat (0x80 + (cp / 64) % 64) = b1 := by
                apply UInt8.toNat.inj
                rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; omega
              have he2 : UInt8.ofNat (0x80 + cp % 64) = b2 := by
                apply UInt8.toNat.inj
                rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; omega
              simp only [List.flatMap_cons, utf8EncodeScalar, hcp1, hcp2, hcp3, ↓reduceIte,
                he0, he1, he2, henc, List.cons_append, List.nil_append]
        · simp only [h3, ↓reduceIte] at hok
          by_cases h4 : 0xF0 ≤ b0.toNat ∧ b0.toNat ≤ 0xF4
          · simp only [h4, and_self, ↓reduceIte] at hok
            rcases rest with _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, rest'⟩⟩⟩
            · cases hok
            · cases hok
            · cases hok
            · dsimp only at hok
              simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hok
              rcases hok with ⟨⟨⟨⟨⟨hc1, hc2⟩, hc3⟩, hover⟩, hmax⟩, hrest⟩
              have hb1 := (isUtf8Cont_iff b1).mp hc1
              have hb2 := (isUtf8Cont_iff b2).mp hc2
              have hb3 := (isUtf8Cont_iff b3).mp hc3
              have hlen' : rest'.length ≤ n := by simp only [List.length_cons] at hlen; omega
              obtain ⟨cps, hcps, henc⟩ := utf8Valid_of_spec_aux n rest' hlen' hrest
              obtain ⟨cp, hcp_eq⟩ :
                  ∃ cp, cp = 262144 * (b0.toNat - 0xF0) + 4096 * (b1.toNat - 0x80) +
                    64 * (b2.toNat - 0x80) + (b3.toNat - 0x80) :=
                ⟨_, rfl⟩
              refine ⟨cp :: cps, ?_, ?_⟩
              · intro x hx
                rcases List.mem_cons.mp hx with rfl | hm
                · simp only [isUnicodeScalar, Bool.and_eq_true, Bool.not_eq_true',
                    Bool.and_eq_false_iff, decide_eq_true_eq, decide_eq_false_iff_not]
                  omega
                · exact hcps x hm
              · have hcp1 : ¬ (cp ≤ 0x7F) := by omega
                have hcp2 : ¬ (cp ≤ 0x7FF) := by omega
                have hcp3 : ¬ (cp ≤ 0xFFFF) := by omega
                have he0 : UInt8.ofNat (0xF0 + cp / 262144) = b0 := by
                  apply UInt8.toNat.inj
                  rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; omega
                have he1 : UInt8.ofNat (0x80 + (cp / 4096) % 64) = b1 := by
                  apply UInt8.toNat.inj
                  rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; omega
                have he2 : UInt8.ofNat (0x80 + (cp / 64) % 64) = b2 := by
                  apply UInt8.toNat.inj
                  rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; omega
                have he3 : UInt8.ofNat (0x80 + cp % 64) = b3 := by
                  apply UInt8.toNat.inj
                  rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; omega
                simp only [List.flatMap_cons, utf8EncodeScalar, hcp1, hcp2, hcp3, ↓reduceIte,
                  he0, he1, he2, he3, henc, List.cons_append, List.nil_append]
          · simp only [h4, ↓reduceIte] at hok
            cases hok

/-- **Main RFC 3629 UTF-8 Specification Equivalence (`<= std3`)**:
`utf8ValidSpec bs = true` holds if and only if `bs` is the concatenation of canonical
shortest-form RFC 3629 §3 encodings of valid Unicode scalar values (`cp ≤ 0x10FFFF`,
non-surrogate `∉ [0xD800, 0xDFFF]`). -/
theorem utf8ValidSpec_iff_utf8Valid (bs : List UInt8) :
    utf8ValidSpec bs = true ↔ Utf8Valid bs := by
  constructor
  · exact utf8Valid_of_spec_aux bs.length bs (Nat.le_refl _)
  · rintro ⟨cps, hcps, rfl⟩
    induction cps with
    | nil => rfl
    | cons cp rest ih =>
      rw [List.flatMap_cons, utf8ValidSpec_encodeScalar_append (hcps cp List.mem_cons_self)]
      exact ih fun x hx => hcps x (List.mem_cons_of_mem _ hx)

theorem utf8ValidSpec_ascii_prefix :
    ∀ {pre : List UInt8} (suf : List UInt8),
      (∀ b ∈ pre, b.toNat < 0x80) →
      utf8ValidSpec (pre ++ suf) = utf8ValidSpec suf
  | [], _, _ => rfl
  | b :: pre, suf, hasc => by
    have hb : b.toNat < 0x80 := hasc b List.mem_cons_self
    have hrest : ∀ x ∈ pre, x.toNat < 0x80 := fun x hx => hasc x (List.mem_cons_of_mem _ hx)
    rw [List.cons_append]
    conv => lhs; unfold utf8ValidSpec
    simp only [hb, ↓reduceIte]
    exact utf8ValidSpec_ascii_prefix suf hrest

end

end LeanQbe.T.Examples.Crypto.DataKernels
