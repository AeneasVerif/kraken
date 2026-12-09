/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/-!
# BARE (`draft-devault-bare-15`) Strict RFC 3629 UTF-8 Spec (`Frontend.Bare.Utf8`)

Pure `Init`-only strict RFC 3629 §3–§4 / Unicode Standard Table 3-7 UTF-8 validation and
character-slice bijection lemmas for BARE `str`:
* `utf8ValidList`, `utf8ValidBytes`, `utf8ValidSlice`: explicitly reject overlong encodings
  (`C0..C1`, `E0 80..9F`, `F0 80..8F`), UTF-16 surrogates (`ED A0..BF`), code points
  `> U+10FFFF` (`F4 90..BF`, `F5..FF`), stray continuation bytes (`80..BF`), and truncated tails.
* `utf8ValidBytes_iff_isValidUTF8`: proves `utf8ValidBytes bs = true ↔ bs.IsValidUTF8` (`<= std3`).
* `fromUTF8?_toUTF8`, `toUTF8_of_fromUTF8?`: exact `String` codec inverse theorems (`<= std3`).
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.Frontend.Bare

/-- Valid Unicode scalar value per RFC 3629 §3 (`0x0000..0xD7FF` or `0xE000..0x10FFFF`). -/
def isUnicodeScalar (cp : Nat) : Bool :=
  decide (cp ≤ 0x10FFFF) && !(decide (0xD800 ≤ cp) && decide (cp ≤ 0xDFFF))

/-- Canonical shortest-form RFC 3629 §3 UTF-8 encoder for a scalar code point `cp`. -/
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

/-- Generative RFC 3629 UTF-8 validity over byte lists. -/
def Utf8ValidList (bs : List UInt8) : Prop :=
  ∃ cps : List Nat,
    (∀ cp ∈ cps, isUnicodeScalar cp = true) ∧
    cps.flatMap utf8EncodeScalar = bs

/-- Continuation byte predicate `0x80..0xBF` (`(b &&& 0xC0) == 0x80`). -/
def isUtf8Cont (b : UInt8) : Bool :=
  (b &&& 0xC0) == 0x80

/-- Computable strict RFC 3629 §4 / Unicode Standard Table 3-7 UTF-8 validator. -/
def utf8ValidList : List UInt8 → Bool
  | [] => true
  | b0 :: rest =>
    if b0.toNat < 0x80 then
      utf8ValidList rest
    else if 0xC2 ≤ b0.toNat ∧ b0.toNat ≤ 0xDF then
      match rest with
      | b1 :: rest' => isUtf8Cont b1 && utf8ValidList rest'
      | _ => false
    else if 0xE0 ≤ b0.toNat ∧ b0.toNat ≤ 0xEF then
      match rest with
      | b1 :: b2 :: rest' =>
        isUtf8Cont b1 && isUtf8Cont b2 &&
          !decide (b0.toNat = 0xE0 ∧ b1.toNat < 0xA0) &&
          !decide (b0.toNat = 0xED ∧ 0xA0 ≤ b1.toNat) &&
          utf8ValidList rest'
      | _ => false
    else if 0xF0 ≤ b0.toNat ∧ b0.toNat ≤ 0xF4 then
      match rest with
      | b1 :: b2 :: b3 :: rest' =>
        isUtf8Cont b1 && isUtf8Cont b2 && isUtf8Cont b3 &&
          !decide (b0.toNat = 0xF0 ∧ b1.toNat < 0x90) &&
          !decide (b0.toNat = 0xF4 ∧ 0x90 ≤ b1.toNat) &&
          utf8ValidList rest'
      | _ => false
    else
      false

/-- Strict RFC 3629 UTF-8 check on a `ByteArray`. -/
def utf8ValidBytes (bs : ByteArray) : Bool :=
  utf8ValidList bs.data.toList

/-- Strict RFC 3629 UTF-8 check on `bs[pos ..< pos + len]`. -/
def utf8ValidSlice (bs : ByteArray) (pos len : Nat) : Bool :=
  decide (pos + len ≤ bs.size) && utf8ValidBytes (bs.extract pos (pos + len))

end LeanQbe.T.Frontend.Bare

end

public section

namespace LeanQbe.T.Frontend.Bare

private theorem isUtf8Cont_chk0 :
    ((List.range 64).all fun n => isUtf8Cont (UInt8.ofNat n) == false) = true := by decide
private theorem isUtf8Cont_chk1 :
    ((List.range 64).all fun n => isUtf8Cont (UInt8.ofNat (64 + n)) == false) = true := by decide
private theorem isUtf8Cont_chk2 :
    ((List.range 64).all fun n => isUtf8Cont (UInt8.ofNat (128 + n)) == true) = true := by decide
private theorem isUtf8Cont_chk3 :
    ((List.range 64).all fun n => isUtf8Cont (UInt8.ofNat (192 + n)) == false) = true := by decide

private theorem isUtf8Cont_chk_range (off : Nat) (v : Bool)
    (h : ((List.range 64).all fun n => isUtf8Cont (UInt8.ofNat (off + n)) == v) = true)
    (b : UInt8) (hlo : off ≤ b.toNat) (hhi : b.toNat < off + 64) :
    isUtf8Cont b = v := by
  have hm := List.all_eq_true.mp h (b.toNat - off) (List.mem_range.mpr (by omega))
  rw [show off + (b.toNat - off) = b.toNat by omega, UInt8.ofNat_toNat] at hm
  exact beq_iff_eq.mp hm

theorem isUtf8Cont_iff (b : UInt8) :
    isUtf8Cont b = true ↔ 0x80 ≤ b.toNat ∧ b.toNat ≤ 0xBF := by
  have hb := b.toNat_lt
  by_cases h64 : b.toNat < 64
  · rw [isUtf8Cont_chk_range 0 false isUtf8Cont_chk0 b (Nat.zero_le _) h64]
    exact ⟨Bool.false_ne_true.elim, fun h => by omega⟩
  · by_cases h128 : b.toNat < 128
    · rw [isUtf8Cont_chk_range 64 false isUtf8Cont_chk1 b (by omega) h128]
      exact ⟨Bool.false_ne_true.elim, fun h => by omega⟩
    · by_cases h192 : b.toNat < 192
      · rw [isUtf8Cont_chk_range 128 true isUtf8Cont_chk2 b (by omega) h192]
        exact ⟨fun _ => ⟨by omega, by omega⟩, fun _ => rfl⟩
      · rw [isUtf8Cont_chk_range 192 false isUtf8Cont_chk3 b (by omega) hb]
        exact ⟨Bool.false_ne_true.elim, fun h => by omega⟩

private theorem ui8_toNat_ofNat_lt {n : Nat} (hn : n < 256) :
    (UInt8.ofNat n).toNat = n := by
  rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt hn]

private theorem ui8_ofNat_toNat_eq {n : Nat} {b : UInt8} (h : n = b.toNat) :
    UInt8.ofNat n = b := by
  rw [h, UInt8.ofNat_toNat]

private theorem isUtf8Cont_of_range {n : Nat} (hlo : 0x80 ≤ n) (hhi : n ≤ 0xBF) :
    isUtf8Cont (UInt8.ofNat n) = true := by
  rw [isUtf8Cont_iff, ui8_toNat_ofNat_lt (Nat.lt_of_le_of_lt hhi (by decide : 0xBF < 256))]
  exact ⟨hlo, hhi⟩

private theorem isUtf8Cont_mod64 (x : Nat) :
    isUtf8Cont (UInt8.ofNat (0x80 + x % 64)) = true :=
  isUtf8Cont_of_range (Nat.le_add_right _ _)
    (by have := Nat.mod_lt x (by decide : 0 < 64); omega)

private theorem isUnicodeScalar_iff {cp : Nat} :
    isUnicodeScalar cp = true ↔ cp ≤ 0x10FFFF ∧ (cp < 0xD800 ∨ 0xDFFF < cp) := by
  simp only [isUnicodeScalar, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    decide_eq_true_eq, decide_eq_false_iff_not, Nat.not_le]

private theorem utf8ValidList_encodeScalar_append {cp : Nat} (hcp : isUnicodeScalar cp = true)
    (rest : List UInt8) :
    utf8ValidList (utf8EncodeScalar cp ++ rest) = utf8ValidList rest := by
  rcases isUnicodeScalar_iff.mp hcp with ⟨hleMax, hnsurr⟩
  unfold utf8EncodeScalar
  by_cases h1 : cp ≤ 0x7F
  · simp only [h1, ↓reduceIte, List.singleton_append]
    conv => lhs; unfold utf8ValidList
    have hlt : (UInt8.ofNat cp).toNat < 0x80 := by
      rw [ui8_toNat_ofNat_lt (by omega)]; omega
    simp only [hlt, ↓reduceIte]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : cp ≤ 0x7FF
    · simp only [h2, ↓reduceIte, List.cons_append, List.nil_append]
      let b0 := UInt8.ofNat (0xC0 + cp / 64)
      have hb0_nat : b0.toNat = 0xC0 + cp / 64 := ui8_toNat_ofNat_lt (by omega)
      have hb1_cont : isUtf8Cont (UInt8.ofNat (0x80 + cp % 64)) = true := isUtf8Cont_mod64 cp
      change utf8ValidList (b0 :: UInt8.ofNat (0x80 + cp % 64) :: rest) = utf8ValidList rest
      conv => lhs; unfold utf8ValidList
      have c1 : ¬ (b0.toNat < 0x80) := by omega
      have c2 : 0xC2 ≤ b0.toNat ∧ b0.toNat ≤ 0xDF := by omega
      simp only [c1, c2, and_self, ↓reduceIte, hb1_cont, Bool.true_and]
    · simp only [h2, ↓reduceIte]
      by_cases h3 : cp ≤ 0xFFFF
      · simp only [h3, ↓reduceIte, List.cons_append, List.nil_append]
        let b0 := UInt8.ofNat (0xE0 + cp / 4096)
        let b1 := UInt8.ofNat (0x80 + (cp / 64) % 64)
        have hb0_nat : b0.toNat = 0xE0 + cp / 4096 := ui8_toNat_ofNat_lt (by omega)
        have hb1_nat : b1.toNat = 0x80 + (cp / 64) % 64 := ui8_toNat_ofNat_lt (by omega)
        have hb1_cont : isUtf8Cont b1 = true := isUtf8Cont_mod64 (cp / 64)
        have hb2_cont : isUtf8Cont (UInt8.ofNat (0x80 + cp % 64)) = true := isUtf8Cont_mod64 cp
        change utf8ValidList (b0 :: b1 :: UInt8.ofNat (0x80 + cp % 64) :: rest) =
          utf8ValidList rest
        conv => lhs; unfold utf8ValidList
        have c1 : ¬ (b0.toNat < 0x80) := by omega
        have c2 : ¬ (0xC2 ≤ b0.toNat ∧ b0.toNat ≤ 0xDF) := by omega
        have c3 : 0xE0 ≤ b0.toNat ∧ b0.toNat ≤ 0xEF := by omega
        have c4 : decide (b0.toNat = 0xE0 ∧ b1.toNat < 0xA0) = false :=
          decide_eq_false (by omega)
        have c5 : decide (b0.toNat = 0xED ∧ 0xA0 ≤ b1.toNat) = false :=
          decide_eq_false (by rcases hnsurr with hlo | hhi <;> omega)
        simp only [c1, c2, c3, and_self, ↓reduceIte, hb1_cont, hb2_cont, c4, c5, Bool.not_false,
          Bool.true_and]
      · simp only [h3, ↓reduceIte, List.cons_append, List.nil_append]
        let b0 := UInt8.ofNat (0xF0 + cp / 262144)
        let b1 := UInt8.ofNat (0x80 + (cp / 4096) % 64)
        have hb0_nat : b0.toNat = 0xF0 + cp / 262144 := ui8_toNat_ofNat_lt (by omega)
        have hb1_nat : b1.toNat = 0x80 + (cp / 4096) % 64 := ui8_toNat_ofNat_lt (by omega)
        have hb1_cont : isUtf8Cont b1 = true := isUtf8Cont_mod64 (cp / 4096)
        have hb2_cont : isUtf8Cont (UInt8.ofNat (0x80 + (cp / 64) % 64)) = true :=
          isUtf8Cont_mod64 (cp / 64)
        have hb3_cont : isUtf8Cont (UInt8.ofNat (0x80 + cp % 64)) = true := isUtf8Cont_mod64 cp
        change utf8ValidList
          (b0 :: b1 :: UInt8.ofNat (0x80 + (cp / 64) % 64) ::
            UInt8.ofNat (0x80 + cp % 64) :: rest) = utf8ValidList rest
        conv => lhs; unfold utf8ValidList
        have c1 : ¬ (b0.toNat < 0x80) := by omega
        have c2 : ¬ (0xC2 ≤ b0.toNat ∧ b0.toNat ≤ 0xDF) := by omega
        have c3 : ¬ (0xE0 ≤ b0.toNat ∧ b0.toNat ≤ 0xEF) := by omega
        have c4 : 0xF0 ≤ b0.toNat ∧ b0.toNat ≤ 0xF4 := by omega
        have c5 : decide (b0.toNat = 0xF0 ∧ b1.toNat < 0x90) = false :=
          decide_eq_false (by omega)
        have c6 : decide (b0.toNat = 0xF4 ∧ 0x90 ≤ b1.toNat) = false :=
          decide_eq_false (by omega)
        simp only [c1, c2, c3, c4, and_self, ↓reduceIte, hb1_cont, hb2_cont, hb3_cont, c5, c6,
          Bool.not_false, Bool.true_and]

private theorem div_mod_64 {q r : Nat} (hr : r < 64) :
    (64 * q + r) / 64 = q ∧ (64 * q + r) % 64 = r :=
  ⟨by rw [Nat.mul_add_div (by decide : 0 < 64), Nat.div_eq_of_lt hr, Nat.add_zero],
   by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]⟩

private theorem div_mod_4096 {a b c : Nat} (hb : b < 64) (hc : c < 64) :
    (4096 * a + 64 * b + c) / 4096 = a ∧
    ((4096 * a + 64 * b + c) / 64) % 64 = b ∧
    (4096 * a + 64 * b + c) % 64 = c := by
  have heq : 4096 * a + 64 * b + c = 64 * (64 * a + b) + c := by omega
  have h1 := div_mod_64 (q := 64 * a + b) hc
  have h2 := div_mod_64 (q := a) hb
  rw [heq]
  exact ⟨by rw [← Nat.div_div_eq_div_mul _ 64 64, h1.1, h2.1],
    by rw [h1.1, h2.2], h1.2⟩

private theorem utf8_step2 {b0 b1 : UInt8} (hb0 : 0xC2 ≤ b0.toNat ∧ b0.toNat ≤ 0xDF)
    (hb1 : isUtf8Cont b1 = true) :
    ∃ cp, isUnicodeScalar cp = true ∧ utf8EncodeScalar cp = [b0, b1] := by
  obtain ⟨hb1_lo, hb1_hi⟩ := (isUtf8Cont_iff b1).mp hb1
  let d0 := b0.toNat - 0xC0
  let d1 := b1.toNat - 0x80
  let cp := 64 * d0 + d1
  have hd : cp / 64 = d0 ∧ cp % 64 = d1 := div_mod_64 (by omega : d1 < 64)
  have hbnd : ¬ (cp ≤ 0x7F) ∧ cp ≤ 0x7FF := by omega
  have he0 : UInt8.ofNat (0xC0 + cp / 64) = b0 :=
    ui8_ofNat_toNat_eq (by rw [hd.1]; exact Nat.add_sub_of_le (Nat.le_trans (by decide) hb0.1))
  have he1 : UInt8.ofNat (0x80 + cp % 64) = b1 :=
    ui8_ofNat_toNat_eq (by rw [hd.2]; exact Nat.add_sub_of_le hb1_lo)
  exact ⟨cp, isUnicodeScalar_iff.mpr ⟨by omega, Or.inl (by omega)⟩,
    by simp only [utf8EncodeScalar, hbnd.1, hbnd.2, ↓reduceIte, he0, he1]⟩

private theorem utf8_step3 {b0 b1 b2 : UInt8} (hb0 : 0xE0 ≤ b0.toNat ∧ b0.toNat ≤ 0xEF)
    (hb1 : isUtf8Cont b1 = true) (hb2 : isUtf8Cont b2 = true)
    (hover : ¬ (b0.toNat = 0xE0 ∧ b1.toNat < 0xA0))
    (hsurr : ¬ (b0.toNat = 0xED ∧ 0xA0 ≤ b1.toNat)) :
    ∃ cp, isUnicodeScalar cp = true ∧ utf8EncodeScalar cp = [b0, b1, b2] := by
  obtain ⟨hb1_lo, hb1_hi⟩ := (isUtf8Cont_iff b1).mp hb1
  obtain ⟨hb2_lo, hb2_hi⟩ := (isUtf8Cont_iff b2).mp hb2
  let d0 := b0.toNat - 0xE0
  let d1 := b1.toNat - 0x80
  let d2 := b2.toNat - 0x80
  let cp := 4096 * d0 + 64 * d1 + d2
  have hd := div_mod_4096 (a := d0) (by omega : d1 < 64) (by omega : d2 < 64)
  have hbnd : ¬ (cp ≤ 0x7F) ∧ ¬ (cp ≤ 0x7FF) ∧ cp ≤ 0xFFFF ∧ (cp < 0xD800 ∨ 0xDFFF < cp) := by
    by_cases hlt : b0.toNat < 0xED
    · exact ⟨by omega, by omega, by omega, Or.inl (by omega)⟩
    · by_cases hgt : 0xED < b0.toNat
      · exact ⟨by omega, by omega, by omega, Or.inr (by omega)⟩
      · exact ⟨by omega, by omega, by omega, Or.inl (by omega)⟩
  have he0 : UInt8.ofNat (0xE0 + cp / 4096) = b0 :=
    ui8_ofNat_toNat_eq (by rw [hd.1]; exact Nat.add_sub_of_le hb0.1)
  have he1 : UInt8.ofNat (0x80 + (cp / 64) % 64) = b1 :=
    ui8_ofNat_toNat_eq (by rw [hd.2.1]; exact Nat.add_sub_of_le hb1_lo)
  have he2 : UInt8.ofNat (0x80 + cp % 64) = b2 :=
    ui8_ofNat_toNat_eq (by rw [hd.2.2]; exact Nat.add_sub_of_le hb2_lo)
  exact ⟨cp, isUnicodeScalar_iff.mpr ⟨Nat.le_trans hbnd.2.2.1 (by decide), hbnd.2.2.2⟩,
    by simp only [utf8EncodeScalar, hbnd.1, hbnd.2.1, hbnd.2.2.1, ↓reduceIte, he0, he1, he2]⟩

private theorem utf8_step4 {b0 b1 b2 b3 : UInt8} (hb0 : 0xF0 ≤ b0.toNat ∧ b0.toNat ≤ 0xF4)
    (hb1 : isUtf8Cont b1 = true) (hb2 : isUtf8Cont b2 = true) (hb3 : isUtf8Cont b3 = true)
    (hover : ¬ (b0.toNat = 0xF0 ∧ b1.toNat < 0x90))
    (hmax : ¬ (b0.toNat = 0xF4 ∧ 0x90 ≤ b1.toNat)) :
    ∃ cp, isUnicodeScalar cp = true ∧ utf8EncodeScalar cp = [b0, b1, b2, b3] := by
  obtain ⟨hb1_lo, hb1_hi⟩ := (isUtf8Cont_iff b1).mp hb1
  obtain ⟨hb2_lo, hb2_hi⟩ := (isUtf8Cont_iff b2).mp hb2
  obtain ⟨hb3_lo, hb3_hi⟩ := (isUtf8Cont_iff b3).mp hb3
  let d0 := b0.toNat - 0xF0
  let d1 := b1.toNat - 0x80
  let d2 := b2.toNat - 0x80
  let d3 := b3.toNat - 0x80
  let cp := 262144 * d0 + 4096 * d1 + 64 * d2 + d3
  have hd0 := div_mod_64 (q := 4096 * d0 + 64 * d1 + d2) (by omega : d3 < 64)
  have hd1 := div_mod_4096 (a := d0) (by omega : d1 < 64) (by omega : d2 < 64)
  have heq : cp = 64 * (4096 * d0 + 64 * d1 + d2) + d3 := by omega
  have hdiv64 : cp / 64 = 4096 * d0 + 64 * d1 + d2 := by rw [heq, hd0.1]
  have hd4 : cp / 262144 = d0 ∧ (cp / 4096) % 64 = d1 ∧ (cp / 64) % 64 = d2 ∧ cp % 64 = d3 := by
    have hmod : cp % 64 = d3 := by rw [heq, hd0.2]
    have h64 : (cp / 64) % 64 = d2 := by rw [hdiv64, hd1.2.2]
    have hd2 := div_mod_64 (q := d0) (by omega : d1 < 64)
    have h4096 : cp / 4096 = 64 * d0 + d1 := by
      have hm := (div_mod_64 (q := 64 * d0 + d1) (by omega : d2 < 64)).1
      have hre : 4096 * d0 + 64 * d1 + d2 = 64 * (64 * d0 + d1) + d2 := by omega
      rw [← Nat.div_div_eq_div_mul cp 64 64, hdiv64, hre, hm]
    have h262 : cp / 262144 = d0 := by
      rw [← Nat.div_div_eq_div_mul cp 4096 64, h4096, hd2.1]
    have h4k_mod : (cp / 4096) % 64 = d1 := by rw [h4096, hd2.2]
    exact ⟨h262, h4k_mod, h64, hmod⟩
  have hbnd : ¬ (cp ≤ 0x7F) ∧ ¬ (cp ≤ 0x7FF) ∧ ¬ (cp ≤ 0xFFFF) ∧
      cp ≤ 0x10FFFF ∧ 0xDFFF < cp := ⟨by omega, by omega, by omega, by omega, by omega⟩
  have he0 : UInt8.ofNat (0xF0 + cp / 262144) = b0 :=
    ui8_ofNat_toNat_eq (by rw [hd4.1]; exact Nat.add_sub_of_le hb0.1)
  have he1 : UInt8.ofNat (0x80 + (cp / 4096) % 64) = b1 :=
    ui8_ofNat_toNat_eq (by rw [hd4.2.1]; exact Nat.add_sub_of_le hb1_lo)
  have he2 : UInt8.ofNat (0x80 + (cp / 64) % 64) = b2 :=
    ui8_ofNat_toNat_eq (by rw [hd4.2.2.1]; exact Nat.add_sub_of_le hb2_lo)
  have he3 : UInt8.ofNat (0x80 + cp % 64) = b3 :=
    ui8_ofNat_toNat_eq (by rw [hd4.2.2.2]; exact Nat.add_sub_of_le hb3_lo)
  exact ⟨cp, isUnicodeScalar_iff.mpr ⟨hbnd.2.2.2.1, Or.inr hbnd.2.2.2.2⟩,
    by simp only [utf8EncodeScalar, hbnd.1, hbnd.2.1, hbnd.2.2.1, ↓reduceIte,
      he0, he1, he2, he3]⟩

private theorem utf8_prepend_step {cp : Nat} {pre rest : List UInt8}
    (hcp : isUnicodeScalar cp = true) (henc_pre : utf8EncodeScalar cp = pre)
    (hrest : Utf8ValidList rest) : Utf8ValidList (pre ++ rest) := by
  obtain ⟨cps, hcps, henc⟩ := hrest
  exact ⟨cp :: cps, fun x hx => by
    rcases List.mem_cons.mp hx with rfl | hm
    · exact hcp
    · exact hcps x hm,
    by rw [List.flatMap_cons, henc_pre, henc]⟩

private theorem utf8ValidList_of_valid_aux :
    ∀ (n : Nat) (bs : List UInt8), bs.length ≤ n → utf8ValidList bs = true → Utf8ValidList bs
  | 0, bs, hlen, _ => by
    have hnil : bs = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    subst hnil
    exact ⟨[], fun _ h => False.elim (List.not_mem_nil h), rfl⟩
  | n + 1, [], _, _ => ⟨[], fun _ h => False.elim (List.not_mem_nil h), rfl⟩
  | n + 1, b0 :: rest, hlen, hok => by
    unfold utf8ValidList at hok
    by_cases h1 : b0.toNat < 0x80
    · simp only [h1, ↓reduceIte] at hok
      have hlen' : rest.length ≤ n :=
        Nat.le_of_lt_succ (by rw [List.length_cons] at hlen; exact hlen)
      have hsc : isUnicodeScalar b0.toNat = true :=
        isUnicodeScalar_iff.mpr ⟨by omega, Or.inl (by omega)⟩
      have henc : utf8EncodeScalar b0.toNat = [b0] := by
        simp only [utf8EncodeScalar, Nat.le_of_lt_succ h1, ↓reduceIte, UInt8.ofNat_toNat]
      exact utf8_prepend_step hsc henc (utf8ValidList_of_valid_aux n rest hlen' hok)
    · simp only [h1, ↓reduceIte] at hok
      by_cases h2 : 0xC2 ≤ b0.toNat ∧ b0.toNat ≤ 0xDF
      · simp only [h2, and_self, ↓reduceIte] at hok
        rcases rest with _ | ⟨b1, rest'⟩
        · cases hok
        · dsimp only at hok
          rw [Bool.and_eq_true] at hok
          have hlen' : rest'.length ≤ n := by simp only [List.length_cons] at hlen; omega
          obtain ⟨cp, hcp, henc⟩ := utf8_step2 h2 hok.1
          exact utf8_prepend_step hcp henc (utf8ValidList_of_valid_aux n rest' hlen' hok.2)
      · simp only [h2, ↓reduceIte] at hok
        by_cases h3 : 0xE0 ≤ b0.toNat ∧ b0.toNat ≤ 0xEF
        · simp only [h3, and_self, ↓reduceIte] at hok
          rcases rest with _ | ⟨b1, _ | ⟨b2, rest'⟩⟩
          · cases hok
          · cases hok
          · dsimp only at hok
            simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hok
            rcases hok with ⟨⟨⟨⟨hc1, hc2⟩, hover⟩, hsurr⟩, hrest⟩
            have hlen' : rest'.length ≤ n := by simp only [List.length_cons] at hlen; omega
            obtain ⟨cp, hcp, henc⟩ := utf8_step3 h3 hc1 hc2 hover hsurr
            exact utf8_prepend_step hcp henc (utf8ValidList_of_valid_aux n rest' hlen' hrest)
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
              have hlen' : rest'.length ≤ n := by simp only [List.length_cons] at hlen; omega
              obtain ⟨cp, hcp, henc⟩ := utf8_step4 h4 hc1 hc2 hc3 hover hmax
              exact utf8_prepend_step hcp henc (utf8ValidList_of_valid_aux n rest' hlen' hrest)
          · simp only [h4, ↓reduceIte] at hok
            cases hok

/-- Strict RFC 3629 validator equivalence (`<= std3`):
`utf8ValidList bs = true ↔ Utf8ValidList bs`. -/
theorem utf8ValidList_iff_Utf8ValidList (bs : List UInt8) :
    utf8ValidList bs = true ↔ Utf8ValidList bs := by
  constructor
  · exact utf8ValidList_of_valid_aux bs.length bs (Nat.le_refl _)
  · rintro ⟨cps, hcps, rfl⟩
    induction cps with
    | nil => rfl
    | cons cp rest ih =>
      rw [List.flatMap_cons, utf8ValidList_encodeScalar_append (hcps cp List.mem_cons_self)]
      exact ih fun x hx => hcps x (List.mem_cons_of_mem _ hx)

private theorem char_isUnicodeScalar (c : Char) : isUnicodeScalar c.val.toNat = true :=
  isUnicodeScalar_iff.mpr <| by
    have hvalid := c.valid
    simp only [UInt32.isValidChar, Nat.isValidChar] at hvalid
    rcases hvalid with h1 | ⟨h2, h3⟩
    · exact ⟨by omega, Or.inl h1⟩
    · exact ⟨by omega, Or.inr h2⟩

private theorem ui8_div_mod_add {x d m k : Nat} (hx : x / d < m) :
    UInt8.ofNat (x / d % m + k) = UInt8.ofNat (k + x / d) := by
  rw [Nat.mod_eq_of_lt hx, Nat.add_comm]

private theorem utf8EncodeChar_eq_utf8EncodeScalar (c : Char) :
    String.utf8EncodeChar c = utf8EncodeScalar c.val.toNat := by
  have hmax : c.val.toNat ≤ 0x10FFFF :=
    (isUnicodeScalar_iff.mp (char_isUnicodeScalar c)).1
  unfold String.utf8EncodeChar utf8EncodeScalar
  by_cases h1 : c.val.toNat ≤ 0x7F
  · simp only [h1, ↓reduceIte]
  · simp only [h1, ↓reduceIte]
    have h64 : ∀ n, UInt8.ofNat (n % 64 + 0x80) = UInt8.ofNat (0x80 + n % 64) :=
      fun n => congrArg UInt8.ofNat (Nat.add_comm _ _)
    by_cases h2 : c.val.toNat ≤ 0x7FF
    · simp only [h2, ↓reduceIte, List.cons.injEq, and_true]
      have hd : c.val.toNat / 64 < 32 := Nat.div_lt_of_lt_mul (Nat.lt_of_le_of_lt h2 (by decide))
      exact ⟨ui8_div_mod_add hd, h64 _⟩
    · simp only [h2, ↓reduceIte]
      by_cases h3 : c.val.toNat ≤ 0xFFFF
      · simp only [h3, ↓reduceIte, List.cons.injEq, and_true]
        have hd : c.val.toNat / 4096 < 16 :=
          Nat.div_lt_of_lt_mul (Nat.lt_of_le_of_lt h3 (by decide))
        exact ⟨ui8_div_mod_add hd, h64 _, h64 _⟩
      · simp only [h3, ↓reduceIte, List.cons.injEq, and_true]
        have hd : c.val.toNat / 262144 < 8 :=
          Nat.div_lt_of_lt_mul (Nat.lt_of_le_of_lt hmax (by decide))
        exact ⟨ui8_div_mod_add hd, h64 _, h64 _, h64 _⟩

private theorem charOfUnicodeScalar (cp : Nat) (h : isUnicodeScalar cp = true) :
    ∃ c : Char, c.val.toNat = cp := by
  rcases isUnicodeScalar_iff.mp h with ⟨hmax, hsurr⟩
  have hcp32 : cp < 2 ^ 32 := Nat.lt_of_le_of_lt hmax (by decide)
  have hvalid : (UInt32.ofNat cp).isValidChar := by
    simp only [UInt32.isValidChar, Nat.isValidChar, UInt32.toNat_ofNat',
      Nat.mod_eq_of_lt hcp32]
    rcases hsurr with hlo | hhi
    · left; exact hlo
    · right; exact ⟨hhi, Nat.lt_succ_of_le hmax⟩
  refine ⟨⟨UInt32.ofNat cp, hvalid⟩, ?_⟩
  simp only [UInt32.toNat_ofNat', Nat.mod_eq_of_lt hcp32]

/-- Equivalence between explicit RFC 3629 validator and `ByteArray.IsValidUTF8` (`<= std3`). -/
theorem utf8ValidBytes_iff_isValidUTF8 (bs : ByteArray) :
    utf8ValidBytes bs = true ↔ bs.IsValidUTF8 := by
  rw [utf8ValidBytes, utf8ValidList_iff_Utf8ValidList]
  constructor
  · rintro ⟨cps, hcps, henc⟩
    have hex : ∀ (xs : List Nat), (∀ cp ∈ xs, isUnicodeScalar cp = true) →
        ∃ cs : List Char, cs.flatMap String.utf8EncodeChar = xs.flatMap utf8EncodeScalar := by
      intro xs hxs
      induction xs with
      | nil => exact ⟨[], rfl⟩
      | cons cp tl ih =>
        obtain ⟨c, hcv⟩ := charOfUnicodeScalar cp (hxs cp List.mem_cons_self)
        obtain ⟨cs, hcs⟩ := ih (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
        refine ⟨c :: cs, ?_⟩
        rw [List.flatMap_cons, List.flatMap_cons, utf8EncodeChar_eq_utf8EncodeScalar, hcv, hcs]
    obtain ⟨cs, hcs⟩ := hex cps hcps
    refine ⟨cs, ?_⟩
    apply ByteArray.ext
    apply Array.ext'
    simp only [List.utf8Encode_eq_toByteArray, List.toList_data_toByteArray, hcs, henc]
  · rintro ⟨cs, rfl⟩
    refine ⟨cs.map fun c => c.val.toNat, ?_, ?_⟩
    · intro cp hmem
      obtain ⟨c, _, rfl⟩ := List.mem_map.mp hmem
      exact char_isUnicodeScalar c
    · simp only [List.utf8Encode_eq_toByteArray, List.toList_data_toByteArray, List.flatMap_map]
      congr 1
      funext c
      exact (utf8EncodeChar_eq_utf8EncodeScalar c).symm

/-- `String.fromUTF8?` round-trips every `String` via `.toUTF8` (`<= std3`). -/
theorem fromUTF8?_toUTF8 (s : String) : String.fromUTF8? s.toUTF8 = some s := by
  simp only [String.fromUTF8?, String.toUTF8_eq_toByteArray, s.isValidUTF8, ↓reduceDIte]
  rfl

/-- Canonicality of `String.fromUTF8?`: decoded string re-encodes identically (`<= std3`). -/
theorem toUTF8_of_fromUTF8? {bs : ByteArray} {s : String}
    (h : String.fromUTF8? bs = some s) : s.toUTF8 = bs := by
  simp only [String.fromUTF8?] at h
  split at h
  · simp only [Option.some.injEq] at h
    subst h
    rfl
  · cases h

/-- Strict RFC 3629 slice check agrees with `String.fromUTF8?` succeeding on the slice. -/
theorem utf8ValidBytes_eq_isSome_fromUTF8? (bs : ByteArray) :
    utf8ValidBytes bs = (String.fromUTF8? bs).isSome := by
  cases h : utf8ValidBytes bs
  · symm
    cases h2 : String.fromUTF8? bs with
    | none => rfl
    | some s =>
      have hv : bs.IsValidUTF8 := (toUTF8_of_fromUTF8? h2) ▸ s.isValidUTF8
      have ht := (utf8ValidBytes_iff_isValidUTF8 bs).mpr hv
      rw [h] at ht
      cases ht
  · have hv : bs.IsValidUTF8 := (utf8ValidBytes_iff_isValidUTF8 bs).mp h
    simp only [String.fromUTF8?, hv, ↓reduceDIte, Option.isSome_some]

end LeanQbe.T.Frontend.Bare

end
