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
* `fromUTF8?_toUTF8`, `toUTF8_of_fromUTF8?`, `fromUTF8?_eq_some_iff`: exact `String` codec inverse
  theorems (`<= std3`).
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

theorem isUtf8Cont_iff (b : UInt8) :
    isUtf8Cont b = true ↔ 0x80 ≤ b.toNat ∧ b.toNat ≤ 0xBF := by
  have hb := b.toNat_lt
  by_cases h64 : b.toNat < 64
  · have hm := List.all_eq_true.mp isUtf8Cont_chk0 b.toNat (List.mem_range.mpr h64)
    simp only [UInt8.ofNat_toNat, beq_iff_eq] at hm
    rw [hm]; simp; omega
  · by_cases h128 : b.toNat < 128
    · have hm := List.all_eq_true.mp isUtf8Cont_chk1 (b.toNat - 64)
        (List.mem_range.mpr (by omega))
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

private theorem utf8ValidList_encodeScalar_append {cp : Nat} (hcp : isUnicodeScalar cp = true)
    (rest : List UInt8) :
    utf8ValidList (utf8EncodeScalar cp ++ rest) = utf8ValidList rest := by
  simp only [isUnicodeScalar, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    decide_eq_true_eq, decide_eq_false_iff_not] at hcp
  rcases hcp with ⟨hleMax, hnsurr⟩
  unfold utf8EncodeScalar
  by_cases h1 : cp ≤ 0x7F
  · simp only [h1, ↓reduceIte, List.singleton_append]
    conv => lhs; unfold utf8ValidList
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
      change utf8ValidList (b0 :: b1 :: rest) = utf8ValidList rest
      conv => lhs; unfold utf8ValidList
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
        change utf8ValidList (b0 :: b1 :: b2 :: rest) = utf8ValidList rest
        conv => lhs; unfold utf8ValidList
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
        change utf8ValidList (b0 :: b1 :: b2 :: b3 :: rest) = utf8ValidList rest
        conv => lhs; unfold utf8ValidList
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

private theorem utf8ValidList_of_valid_aux :
    ∀ (n : Nat) (bs : List UInt8), bs.length ≤ n → utf8ValidList bs = true → Utf8ValidList bs
  | 0, bs, hlen, _ => by
    have hnil : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil
    exact ⟨[], by simp, rfl⟩
  | n + 1, [], _, _ => ⟨[], by simp, rfl⟩
  | n + 1, b0 :: rest, hlen, hok => by
    unfold utf8ValidList at hok
    by_cases h1 : b0.toNat < 0x80
    · simp only [h1, ↓reduceIte] at hok
      have hlen' : rest.length ≤ n := by rw [List.length_cons] at hlen; omega
      obtain ⟨cps, hcps, henc⟩ := utf8ValidList_of_valid_aux n rest hlen' hok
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
          obtain ⟨cps, hcps, henc⟩ := utf8ValidList_of_valid_aux n rest' hlen' hok.2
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
            obtain ⟨cps, hcps, henc⟩ := utf8ValidList_of_valid_aux n rest' hlen' hrest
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
              obtain ⟨cps, hcps, henc⟩ := utf8ValidList_of_valid_aux n rest' hlen' hrest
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

private theorem char_isUnicodeScalar (c : Char) : isUnicodeScalar c.val.toNat = true := by
  have hvalid := c.valid
  simp only [UInt32.isValidChar, Nat.isValidChar] at hvalid
  simp only [isUnicodeScalar, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    decide_eq_true_eq, decide_eq_false_iff_not]
  rcases hvalid with h1 | ⟨h2, h3⟩
  · exact ⟨by omega, Or.inl (by omega)⟩
  · exact ⟨by omega, Or.inr (by omega)⟩

private theorem utf8EncodeChar_eq_utf8EncodeScalar (c : Char) :
    String.utf8EncodeChar c = utf8EncodeScalar c.val.toNat := by
  have hmax : c.val.toNat ≤ 0x10FFFF := by
    have := char_isUnicodeScalar c
    simp only [isUnicodeScalar, Bool.and_eq_true, decide_eq_true_eq] at this
    exact this.1
  unfold String.utf8EncodeChar utf8EncodeScalar
  by_cases h1 : c.val.toNat ≤ 0x7F
  · simp only [h1, ↓reduceIte]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : c.val.toNat ≤ 0x7FF
    · simp only [h2, ↓reduceIte, List.cons.injEq, and_true]
      constructor <;> apply UInt8.toNat.inj <;>
        simp only [UInt8.toNat_ofNat'] <;> omega
    · simp only [h2, ↓reduceIte]
      by_cases h3 : c.val.toNat ≤ 0xFFFF
      · simp only [h3, ↓reduceIte, List.cons.injEq, and_true]
        refine ⟨?_, ?_, ?_⟩ <;> apply UInt8.toNat.inj <;>
          simp only [UInt8.toNat_ofNat'] <;> omega
      · simp only [h3, ↓reduceIte, List.cons.injEq, and_true]
        refine ⟨?_, ?_, ?_, ?_⟩ <;> apply UInt8.toNat.inj <;>
          simp only [UInt8.toNat_ofNat'] <;> omega

private theorem charOfUnicodeScalar (cp : Nat) (h : isUnicodeScalar cp = true) :
    ∃ c : Char, c.val.toNat = cp := by
  simp only [isUnicodeScalar, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    decide_eq_true_eq, decide_eq_false_iff_not] at h
  have hvalid : (UInt32.ofNat cp).isValidChar := by
    simp only [UInt32.isValidChar, Nat.isValidChar, UInt32.toNat_ofNat',
      Nat.mod_eq_of_lt (by omega : cp < 2 ^ 32)]
    rcases h.2 with hlo | hhi
    · left; omega
    · right; exact ⟨by omega, by omega⟩
  refine ⟨⟨UInt32.ofNat cp, hvalid⟩, ?_⟩
  simp [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega : cp < 2 ^ 32)]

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
    simp [List.utf8Encode_eq_toByteArray, hcs, henc]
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

/-- Complete two-way equivalence for `String.fromUTF8?` (`<= std3`). -/
theorem fromUTF8?_eq_some_iff {bs : ByteArray} {s : String} :
    String.fromUTF8? bs = some s ↔ s.toUTF8 = bs :=
  ⟨toUTF8_of_fromUTF8?, fun h => h ▸ fromUTF8?_toUTF8 s⟩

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
    simp [String.fromUTF8?, hv]

end LeanQbe.T.Frontend.Bare

end
