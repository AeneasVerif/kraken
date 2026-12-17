/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Ref.Base
public import LeanQbe.T.Examples.BoringSsl.Ref.Der
public import LeanQbe.T.Examples.BoringSsl.Ref.WebPki
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Division-Free POSIX-to-Gregorian UTC Proofs (`Proofs.Ref.WebPkiTime`)

Zero-axiom (`<= std3`, `#assert_std3`, `0` sorry, `0` `public section`) proofs for
`BoringSsl.Ref.WebPki`:
- `udivremBits_eq_div_mod`: binary shift-subtract division-free `(q, r)` soundness.
- `utcTime14FromPosix_valid`: valid 14-byte Gregorian timestamp over `[-62167219200, 253402300799]`.
- `utcTime14FromPosix_roundtrip`: exact `posixFromTime14` inverse across the full 10,000-year range.
- `utcTime14FromPosix_mono`: lexicographic monotonicity across the full 10,000-year range.
- `utcTime14FromPosix_kats`: concrete epoch & leap-year KATs (`1970-01-01`, `2000-02-29`,
  `2026-12-16`, `2100-03-01`, `0000-01-01`, `9999-12-31`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BoringSsl.Ref.WebPki

open LeanQbe.T.Examples.BoringSsl.Ref

@[expose] public def strBytes (s : String) : List UInt8 :=
  s.toList.map (fun c => UInt8.ofNat c.toNat)

/-! ## 5. Division-Free POSIX-to-Gregorian UTC Roundtrip, Monotonicity, & KATs -/

private theorem udivremBitsAux_spec :
    ∀ b d q0 r0, 0 < d → r0 < d * 2 ^ b →
      udivremBitsAux b d q0 r0 = (q0 + r0 / d, r0 % d)
  | 0, d, q0, r0, _, hlt => by
    simp only [Nat.pow_zero, Nat.mul_one] at hlt
    simp [udivremBitsAux, Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt]
  | b + 1, d, q0, r0, hd, hlt => by
    unfold udivremBitsAux
    have hpow : d * 2 ^ (b + 1) = d * 2 ^ b + d * 2 ^ b := by
      rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_two]
    by_cases hge : r0 ≥ d * 2 ^ b
    · simp only [hge, decide_true, ↓reduceIte]
      have hlt' : r0 - d * 2 ^ b < d * 2 ^ b := by omega
      rw [udivremBitsAux_spec b d (q0 + 2 ^ b) (r0 - d * 2 ^ b) hd hlt']
      have hmul : 2 ^ b * d = d * 2 ^ b := Nat.mul_comm (2 ^ b) d
      have h1 : r0 = (r0 - d * 2 ^ b) + 2 ^ b * d := by rw [hmul]; omega
      have hdiv : r0 / d = 2 ^ b + (r0 - d * 2 ^ b) / d := by
        conv => lhs; rw [h1]
        rw [Nat.add_mul_div_right _ _ hd]; omega
      have hmod : r0 % d = (r0 - d * 2 ^ b) % d := by
        conv => lhs; rw [h1]
        rw [Nat.add_mul_mod_self_right]
      exact Prod.ext (by omega) hmod.symm
    · simp only [hge, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact udivremBitsAux_spec b d q0 r0 hd (by omega)

/-- Division-free binary shift-subtract (`asym_udivrem_bits`) computes exact `(x / d, x % d)`
whenever `0 < d` and `x < d * 2 ^ bits`. -/
public theorem udivremBits_eq_div_mod (x d bits : Nat) (hd : 0 < d) (hlt : x < d * 2 ^ bits) :
    udivremBits x d bits = (x / d, x % d) := by
  simpa [udivremBits] using udivremBitsAux_spec bits d 0 x hd hlt

private theorem enc2Ascii_props (n : Nat) (hn : n < 100) :
    (enc2Ascii n).length = 2 ∧
    (enc2Ascii n).all isAsciiDigit = true ∧
    dec2At (enc2Ascii n) 0 = n := by
  have hq : n / 10 < 10 := by omega
  have hr : n % 10 < 10 := by omega
  have hd0 : (UInt8.ofNat (0x30 + (n / 10) % 10)).toNat = 0x30 + n / 10 := by
    simp only [UInt8.toNat_ofNat']; rw [Nat.mod_eq_of_lt hq, Nat.mod_eq_of_lt (by omega)]
  have hd1 : (UInt8.ofNat (0x30 + n % 10)).toNat = 0x30 + n % 10 := by
    simp only [UInt8.toNat_ofNat']; rw [Nat.mod_eq_of_lt (by omega)]
  refine ⟨rfl, ?_, ?_⟩
  · simp only [enc2Ascii, List.all_cons, List.all_nil, Bool.and_true, isAsciiDigit, hd0, hd1,
      Bool.and_eq_true, decide_eq_true_eq]
    omega
  · simp only [enc2Ascii, dec2At, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some, hd0, hd1]
    omega

private theorem dec2At_append_left (a b : List UInt8) (off : Nat) (h : off + 1 < a.length) :
    dec2At (a ++ b) off = dec2At a off := by
  simp only [dec2At, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by omega : off < a.length),
    List.getElem?_append_left h]

private theorem dec2At_append_right (a b : List UInt8) (off : Nat) (h : a.length ≤ off) :
    dec2At (a ++ b) off = dec2At b (off - a.length) := by
  have h1 : off + 1 - a.length = off - a.length + 1 := by omega
  simp only [dec2At, List.getD_eq_getElem?_getD,
    List.getElem?_append_right h, List.getElem?_append_right (by omega : a.length ≤ off + 1), h1]

private theorem findMarchMonthAux_spec (doy : Nat) (hdoy : doy ≤ 365) :
    let r := findMarchMonthAux marchMonthTable 0 doy
    r.1 ≤ 11 ∧
    r.2 < marchMonthTable.getD r.1 0 ∧
    marchMonthCumDays r.1 + r.2 = doy ∧
    (r.1 = 11 → r.2 = 28 → doy = 365) := by
  dsimp only [marchMonthTable]
  unfold findMarchMonthAux
  by_cases h0 : doy ≥ 31
  · simp only [h0, decide_true, List.isEmpty_cons, Bool.not_false, Bool.and_self, ↓reduceIte]
    unfold findMarchMonthAux
    by_cases h1 : doy - 31 ≥ 30
    · simp only [h1, decide_true, List.isEmpty_cons, Bool.not_false, Bool.and_self, ↓reduceIte]
      unfold findMarchMonthAux
      by_cases h2 : doy - 31 - 30 ≥ 31
      · simp only [h2, decide_true, List.isEmpty_cons, Bool.not_false, Bool.and_self, ↓reduceIte]
        unfold findMarchMonthAux
        by_cases h3 : doy - 31 - 30 - 31 ≥ 30
        · simp only [h3, decide_true, List.isEmpty_cons, Bool.not_false, Bool.and_self, ↓reduceIte]
          unfold findMarchMonthAux
          by_cases h4 : doy - 31 - 30 - 31 - 30 ≥ 31
          · simp only [h4, decide_true, List.isEmpty_cons, Bool.not_false, Bool.and_self,
              ↓reduceIte]
            unfold findMarchMonthAux
            by_cases h5 : doy - 31 - 30 - 31 - 30 - 31 ≥ 31
            · simp only [h5, decide_true, List.isEmpty_cons, Bool.not_false, Bool.and_self,
                ↓reduceIte]
              unfold findMarchMonthAux
              by_cases h6 : doy - 31 - 30 - 31 - 30 - 31 - 31 ≥ 30
              · simp only [h6, decide_true, List.isEmpty_cons, Bool.not_false, Bool.and_self,
                  ↓reduceIte]
                unfold findMarchMonthAux
                by_cases h7 : doy - 31 - 30 - 31 - 30 - 31 - 31 - 30 ≥ 31
                · simp only [h7, decide_true, List.isEmpty_cons, Bool.not_false, Bool.and_self,
                    ↓reduceIte]
                  unfold findMarchMonthAux
                  by_cases h8 : doy - 31 - 30 - 31 - 30 - 31 - 31 - 30 - 31 ≥ 30
                  · simp only [h8, decide_true, List.isEmpty_cons, Bool.not_false, Bool.and_self,
                      ↓reduceIte]
                    unfold findMarchMonthAux
                    by_cases h9 : doy - 31 - 30 - 31 - 30 - 31 - 31 - 30 - 31 - 30 ≥ 31
                    · simp only [h9, decide_true, List.isEmpty_cons, Bool.not_false, Bool.and_self,
                        ↓reduceIte]
                      unfold findMarchMonthAux
                      by_cases h10 : doy - 31 - 30 - 31 - 30 - 31 - 31 - 30 - 31 - 30 - 31 ≥ 31
                      · simp only [h10, decide_true, List.isEmpty_cons, Bool.not_false,
                          Bool.and_self, ↓reduceIte]
                        unfold findMarchMonthAux
                        simp [marchMonthCumDays]; omega
                      · simp only [h10, decide_false, Bool.false_and, Bool.false_eq_true,
                          ↓reduceIte]
                        simp [marchMonthCumDays]; omega
                    · simp only [h9, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
                      simp [marchMonthCumDays]; omega
                  · simp only [h8, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
                    simp [marchMonthCumDays]; omega
                · simp only [h7, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
                  simp [marchMonthCumDays]; omega
              · simp only [h6, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
                simp [marchMonthCumDays]; omega
            · simp only [h5, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
              simp [marchMonthCumDays]; omega
          · simp only [h4, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
            simp [marchMonthCumDays]; omega
        · simp only [h3, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          simp [marchMonthCumDays]; omega
      · simp only [h2, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        simp [marchMonthCumDays]; omega
    · simp only [h1, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      simp [marchMonthCumDays]; omega
  · simp only [h0, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    simp [marchMonthCumDays]; omega

private theorem findMarchMonthAux_mono (d1 d2 : Nat) (h1 : d1 ≤ 365) (h2 : d2 ≤ 365)
    (hle : d1 ≤ d2) :
    let r1 := findMarchMonthAux marchMonthTable 0 d1
    let r2 := findMarchMonthAux marchMonthTable 0 d2
    r1.1 < r2.1 ∨ (r1.1 = r2.1 ∧ r1.2 ≤ r2.2) := by
  have hsp1 := findMarchMonthAux_spec d1 h1
  have hsp2 := findMarchMonthAux_spec d2 h2
  have hcm : ∀ m1 m2 : Fin 12, m1.1 < m2.1 →
      marchMonthCumDays m1.1 + marchMonthTable.getD m1.1 0 ≤ marchMonthCumDays m2.1 := by
    decide
  let r1 := findMarchMonthAux marchMonthTable 0 d1
  let r2 := findMarchMonthAux marchMonthTable 0 d2
  change r1.1 < r2.1 ∨ (r1.1 = r2.1 ∧ r1.2 ≤ r2.2)
  change r1.1 ≤ 11 ∧ r1.2 < marchMonthTable.getD r1.1 0 ∧
    marchMonthCumDays r1.1 + r1.2 = d1 ∧ (r1.1 = 11 → r1.2 = 28 → d1 = 365) at hsp1
  change r2.1 ≤ 11 ∧ r2.2 < marchMonthTable.getD r2.1 0 ∧
    marchMonthCumDays r2.1 + r2.2 = d2 ∧ (r2.1 = 11 → r2.2 = 28 → d2 = 365) at hsp2
  by_cases hlt : r1.1 < r2.1
  · exact Or.inl hlt
  · by_cases heq : r1.1 = r2.1
    · exact Or.inr ⟨heq, by rw [heq] at hsp1; omega⟩
    · have hgt : r2.1 < r1.1 := by omega
      have hbd := hcm ⟨r2.1, by omega⟩ ⟨r1.1, by omega⟩ hgt
      dsimp only at hbd; omega

private theorem daysInMonth_le_31 (y mon : Nat) : daysInMonth y mon ≤ 31 := by
  unfold daysInMonth
  split
  · omega
  · split
    · split <;> omega
    · omega

private theorem div_mod_400_100_4 (q400 q100 q4 r : Nat)
    (h1 : q100 < 4) (h2 : q4 < 25) (h3 : r < 4) :
    let n := q400 * 400 + q100 * 100 + q4 * 4 + r
    n / 400 = q400 ∧ n % 400 / 100 = q100 ∧ n % 400 % 100 / 4 = q4 ∧ n % 400 % 100 % 4 = r := by
  have h400 : q100 * 100 + q4 * 4 + r < 400 := by omega
  have h100 : q4 * 4 + r < 100 := by omega
  have hdiv400 : (q400 * 400 + (q100 * 100 + q4 * 4 + r)) / 400 = q400 := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt h400, Nat.zero_add]
  have hmod400 : (q400 * 400 + (q100 * 100 + q4 * 4 + r)) % 400 = q100 * 100 + q4 * 4 + r := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h400]
  have hdiv100 : (q100 * 100 + (q4 * 4 + r)) / 100 = q100 := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt h100, Nat.zero_add]
  have hmod100 : (q100 * 100 + (q4 * 4 + r)) % 100 = q4 * 4 + r := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h100]
  have hdiv4 : (q4 * 4 + r) / 4 = q4 := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt h3, Nat.zero_add]
  have hmod4 : (q4 * 4 + r) % 4 = r := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h3]
  have heq1 : q400 * 400 + q100 * 100 + q4 * 4 + r = q400 * 400 + (q100 * 100 + q4 * 4 + r) := by
    omega
  have heq2 : q100 * 100 + q4 * 4 + r = q100 * 100 + (q4 * 4 + r) := by omega
  dsimp only; rw [heq1, hdiv400, hmod400, heq2, hdiv100, hmod100, hdiv4, hmod4]
  exact ⟨rfl, rfl, rfl, rfl⟩

private def civilFromDays (days : Nat) : Nat × Nat × Nat :=
  if days < 60 then
    if days < 31 then (0, 1, days + 1) else (0, 2, days - 30)
  else
    let dMar := days - 60
    let c400 := dMar / 146097
    let r400 := dMar % 146097
    let c100 := min 3 (r400 / 36524)
    let r100 := r400 - c100 * 36524
    let c4 := r100 / 1461
    let r4 := r100 % 1461
    let c1 := min 3 (r4 / 365)
    let doy := r4 - c1 * 365
    let baseYear := c400 * 400 + c100 * 100 + c4 * 4 + c1
    let (m, dm) := findMarchMonthAux marchMonthTable 0 doy
    if m < 10 then (baseYear, m + 3, dm + 1)
    else (baseYear + 1, m - 9, dm + 1)

private theorem civilFromMarchCoords_valid (days c400 c100 c4 c1 doy : Nat)
    (hdays : days ≤ 3652424) (hge60 : 60 ≤ days)
    (hc100 : c100 ≤ 3) (hc4 : c4 ≤ 24) (hc1 : c1 ≤ 3)
    (hdoy : doy ≤ 365) (hdoy_lt : c1 < 3 → doy < 365)
    (hr100_lt : c100 < 3 → c4 * 1461 + (c1 * 365 + doy) < 36524)
    (heq : 60 + c400 * 146097 + c100 * 36524 + c4 * 1461 + c1 * 365 + doy = days) :
    let baseYear := c400 * 400 + c100 * 100 + c4 * 4 + c1
    let (m, dm) := findMarchMonthAux marchMonthTable 0 doy
    let p := if m < 10 then (baseYear, m + 3, dm + 1) else (baseYear + 1, m - 9, dm + 1)
    p.1 ≤ 9999 ∧ 1 ≤ p.2.1 ∧ p.2.1 ≤ 12 ∧ 1 ≤ p.2.2 ∧ p.2.2 ≤ daysInMonth p.1 p.2.1 ∧
    daysFromCivil p.1 p.2.1 p.2.2 = days := by
  have hsp := findMarchMonthAux_spec doy hdoy
  have hby := div_mod_400_100_4 c400 c100 c4 c1 (by omega) (by omega) (by omega)
  generalize hbase : c400 * 400 + c100 * 100 + c4 * 4 + c1 = baseYear at hby ⊢
  generalize hmm : findMarchMonthAux marchMonthTable 0 doy = mm at hsp ⊢
  rcases mm with ⟨m, dm⟩
  dsimp only at hsp ⊢
  rcases hsp with ⟨hm_le, hdm_lt, hcum, hfeb29⟩
  rcases hby with ⟨hb400, hb100, hb4, hb1⟩
  by_cases hm10 : m < 10
  · simp only [hm10, ↓reduceIte]
    have hdmDays : dm + 1 ≤ daysInMonth baseYear (m + 3) := by
      have htab : ∀ k : Fin 10, marchMonthTable.getD k.1 0 = daysInMonth baseYear (k.1 + 3) := by
        intro ⟨k, hk⟩
        match k, hk with
        | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ =>
          simp [marchMonthTable, daysInMonth]
      have h1 := htab ⟨m, hm10⟩
      dsimp only at h1; omega
    have hdfc : daysFromCivil baseYear (m + 3) (dm + 1) = days := by
      unfold daysFromCivil
      simp only [show ¬ (m + 3 ≤ 2) by omega, decide_false, Bool.and_false,
        Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel]
      change 60 + baseYear / 400 * 146097 + baseYear % 400 / 100 * 36524 +
        baseYear % 400 % 100 / 4 * 1461 + baseYear % 400 % 100 % 4 * 365 +
        marchMonthCumDays m + dm = days
      rw [hb400, hb100, hb4, hb1]; omega
    exact ⟨by omega, by omega, by omega, by omega, hdmDays, hdfc⟩
  · simp only [hm10, ↓reduceIte]
    have hcum10 : 306 ≤ marchMonthCumDays m := by
      have hm1011 : m = 10 ∨ m = 11 := by omega
      rcases hm1011 with h | h <;> simp [h, marchMonthCumDays]
    have hbyLt : baseYear < 9999 := by omega
    have hdmDays : dm + 1 ≤ daysInMonth (baseYear + 1) (m - 9) := by
      have hm1011 : m = 10 ∨ m = 11 := by omega
      rcases hm1011 with h10 | h11
      · rw [h10] at hdm_lt ⊢
        simp [marchMonthTable, daysInMonth] at hdm_lt ⊢; omega
      · rw [h11] at hdm_lt ⊢
        simp only [marchMonthTable, List.getD_eq_getElem?_getD, List.getElem?_cons_succ,
          List.getElem?_cons_zero, Option.getD_some] at hdm_lt
        simp only [daysInMonth]
        by_cases h28 : dm = 28
        · have hdoy365 : doy = 365 := hfeb29 h11 h28
          have hc1eq : c1 = 3 := by
            by_cases hlt3 : c1 < 3
            · have := hdoy_lt hlt3; omega
            · omega
          have hleap : isLeapYear (baseYear + 1) = true := by
            unfold isLeapYear
            by_cases hc4_24 : c4 = 24
            · have hc100_3 : c100 = 3 := by
                by_cases hlt3 : c100 < 3
                · have := hr100_lt hlt3; omega
                · omega
              have h400 : (baseYear + 1) % 400 = 0 := by omega
              simp [h400]
            · have h4 : (baseYear + 1) % 4 = 0 := by omega
              have h100 : (baseYear + 1) % 100 ≠ 0 := by omega
              simp [h4, h100]
          simp [hleap, h28]
        · cases isLeapYear (baseYear + 1) <;> simp <;> omega
    have hdfc : daysFromCivil (baseYear + 1) (m - 9) (dm + 1) = days := by
      unfold daysFromCivil
      have hnz : baseYear + 1 ≠ 0 := by omega
      have hle2 : m - 9 ≤ 2 := by omega
      have hmEq : m - 9 + 9 = m := by omega
      simp only [show (baseYear + 1 == 0) = false from beq_eq_false_iff_ne.mpr hnz,
        Bool.false_and, Bool.false_eq_true, ↓reduceIte, hle2, Nat.add_sub_cancel, hmEq]
      change 60 + baseYear / 400 * 146097 + baseYear % 400 / 100 * 36524 +
        baseYear % 400 % 100 / 4 * 1461 + baseYear % 400 % 100 % 4 * 365 +
        marchMonthCumDays m + dm = days
      rw [hb400, hb100, hb4, hb1]; omega
    exact ⟨by omega, by omega, by omega, by omega, hdmDays, hdfc⟩

private theorem civilFromDays_valid_and_roundtrip (days : Nat) (hdays : days ≤ 3652424) :
    let (y, mon, day) := civilFromDays days
    y ≤ 9999 ∧ 1 ≤ mon ∧ mon ≤ 12 ∧ 1 ≤ day ∧ day ≤ daysInMonth y mon ∧
    daysFromCivil y mon day = days := by
  unfold civilFromDays
  by_cases h60 : days < 60
  · simp only [h60, ↓reduceIte]
    by_cases h31 : days < 31
    · simp only [h31, ↓reduceIte]
      refine ⟨by omega, by omega, by omega, by omega, ?_, ?_⟩
      · simp [daysInMonth]; omega
      · simp [daysFromCivil]
    · simp only [h31, ↓reduceIte]
      refine ⟨by omega, by omega, by omega, by omega, ?_, ?_⟩
      · simp [daysInMonth, isLeapYear]; omega
      · simp [daysFromCivil]; omega
  · simp only [h60, ↓reduceIte]
    generalize hdMar : days - 60 = dMar
    have hdMarLe : dMar ≤ 3652364 := by omega
    generalize hc400 : dMar / 146097 = c400
    generalize hr400 : dMar % 146097 = r400
    have hdiv400 : c400 * 146097 + r400 = dMar ∧ r400 < 146097 := ⟨by omega, by omega⟩
    generalize hc100 : min 3 (r400 / 36524) = c100
    generalize hr100 : r400 - c100 * 36524 = r100
    have hdiv100 : c100 ≤ 3 ∧ c100 * 36524 + r100 = r400 ∧ r100 ≤ 36524 ∧
        (c100 < 3 → r100 < 36524) := ⟨by omega, by omega, by omega, by intro h; omega⟩
    generalize hc4 : r100 / 1461 = c4
    generalize hr4 : r100 % 1461 = r4
    have hdiv4 : c4 * 1461 + r4 = r100 ∧ r4 < 1461 := ⟨by omega, by omega⟩
    generalize hc1 : min 3 (r4 / 365) = c1
    generalize hdoy : r4 - c1 * 365 = doy
    have hdiv1 : c1 ≤ 3 ∧ c1 * 365 + doy = r4 ∧ doy ≤ 365 ∧ (c1 < 3 → doy < 365) :=
      ⟨by omega, by omega, by omega, by intro h; omega⟩
    exact civilFromMarchCoords_valid days c400 c100 c4 c1 doy hdays (by omega)
      hdiv100.1 (by omega) hdiv1.1 hdiv1.2.2.1 hdiv1.2.2.2
      (fun h => by have := hdiv100.2.2.2 h; omega) (by omega)

private theorem utcTime14FromPosix_eq_civil (epochSec : Int)
    (hlo : -62167219200 ≤ epochSec) (hhi : epochSec ≤ 253402300799) :
    utcTime14FromPosix epochSec =
      let shifted := (epochSec + 62167219200).toNat
      let c := civilFromDays (shifted / 86400)
      let remSec := shifted % 86400
      some (enc2Ascii (c.1 / 100) ++ enc2Ascii (c.1 % 100) ++ enc2Ascii c.2.1 ++
        enc2Ascii c.2.2 ++ enc2Ascii (remSec / 3600) ++ enc2Ascii ((remSec % 3600) / 60) ++
        enc2Ascii (remSec % 60)) := by
  have hnot : (epochSec < -62167219200 || epochSec > 253402300799) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
  unfold utcTime14FromPosix
  simp only [hnot, Bool.false_eq_true, ↓reduceIte]
  rfl

/-- `utcTime14FromPosix` ALWAYS produces a valid 14-byte Gregorian UTC timestamp across the entire
supported range `[-62167219200, 253402300799]`. -/
public theorem utcTime14FromPosix_valid (epochSec : Int) (t14 : List UInt8)
    (h : utcTime14FromPosix epochSec = some t14) :
    isValidTime14 t14 = true := by
  have hbounds : -62167219200 ≤ epochSec ∧ epochSec ≤ 253402300799 := by
    unfold utcTime14FromPosix at h
    split at h; · cases h
    rename_i hnb
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hnb
    omega
  rw [utcTime14FromPosix_eq_civil epochSec hbounds.1 hbounds.2] at h
  let shifted := (epochSec + 62167219200).toNat
  let y := (civilFromDays (shifted / 86400)).1
  let mon := (civilFromDays (shifted / 86400)).2.1
  let day := (civilFromDays (shifted / 86400)).2.2
  let remSec := shifted % 86400
  have ht14 : t14 =
      enc2Ascii (y / 100) ++ enc2Ascii (y % 100) ++ enc2Ascii mon ++ enc2Ascii day ++
      enc2Ascii (remSec / 3600) ++ enc2Ascii ((remSec % 3600) / 60) ++
      enc2Ascii (remSec % 60) := (Option.some.inj h).symm
  have hshLe : shifted ≤ 315569519999 := by omega
  have hdays : shifted / 86400 ≤ 3652424 := by omega
  have hciv := civilFromDays_valid_and_roundtrip (shifted / 86400) hdays
  change y ≤ 9999 ∧ 1 ≤ mon ∧ mon ≤ 12 ∧ 1 ≤ day ∧ day ≤ daysInMonth y mon ∧
    daysFromCivil y mon day = shifted / 86400 at hciv
  rcases hciv with ⟨hy, hmon1, hmon12, hday1, hdayM, _⟩
  have hremLt : remSec < 86400 := Nat.mod_lt _ (by decide)
  have hdim31 := daysInMonth_le_31 y mon
  have hp0 := enc2Ascii_props (y / 100) (by omega)
  have hp1 := enc2Ascii_props (y % 100) (by omega)
  have hp2 := enc2Ascii_props mon (by omega)
  have hp3 := enc2Ascii_props day (by omega)
  have hp4 := enc2Ascii_props (remSec / 3600) (by omega)
  have hp5 := enc2Ascii_props ((remSec % 3600) / 60) (by omega)
  have hp6 := enc2Ascii_props (remSec % 60) (by omega)
  have hlen : t14.length = 14 := by
    rw [ht14]; simp [hp0.1, hp1.1, hp2.1, hp3.1, hp4.1, hp5.1, hp6.1]
  have hall : t14.all isAsciiDigit = true := by
    rw [ht14]; simp [hp0.2.1, hp1.2.1, hp2.2.1, hp3.2.1, hp4.2.1, hp5.2.1, hp6.2.1]
  have hd0 : dec2At t14 0 = y / 100 := by
    rw [ht14]; simp only [List.append_assoc]; rw [dec2At_append_left _ _ 0 (by omega)]
    exact hp0.2.2
  have hd2 : dec2At t14 2 = y % 100 := by
    rw [ht14]; simp only [List.append_assoc]
    rw [dec2At_append_right _ _ 2 (by omega), hp0.1, dec2At_append_left _ _ 0 (by omega)]
    exact hp1.2.2
  have hd4 : dec2At t14 4 = mon := by
    rw [ht14]; simp only [List.append_assoc]
    rw [dec2At_append_right _ _ 4 (by omega), hp0.1, dec2At_append_right _ _ 2 (by omega), hp1.1,
      dec2At_append_left _ _ 0 (by omega)]
    exact hp2.2.2
  have hd6 : dec2At t14 6 = day := by
    rw [ht14]; simp only [List.append_assoc]
    rw [dec2At_append_right _ _ 6 (by omega), hp0.1, dec2At_append_right _ _ 4 (by omega), hp1.1,
      dec2At_append_right _ _ 2 (by omega), hp2.1, dec2At_append_left _ _ 0 (by omega)]
    exact hp3.2.2
  have hd8 : dec2At t14 8 = remSec / 3600 := by
    rw [ht14]; simp only [List.append_assoc]
    rw [dec2At_append_right _ _ 8 (by omega), hp0.1, dec2At_append_right _ _ 6 (by omega), hp1.1,
      dec2At_append_right _ _ 4 (by omega), hp2.1, dec2At_append_right _ _ 2 (by omega), hp3.1,
      dec2At_append_left _ _ 0 (by omega)]
    exact hp4.2.2
  have hd10 : dec2At t14 10 = (remSec % 3600) / 60 := by
    rw [ht14]; simp only [List.append_assoc]
    rw [dec2At_append_right _ _ 10 (by omega), hp0.1, dec2At_append_right _ _ 8 (by omega), hp1.1,
      dec2At_append_right _ _ 6 (by omega), hp2.1, dec2At_append_right _ _ 4 (by omega), hp3.1,
      dec2At_append_right _ _ 2 (by omega), hp4.1, dec2At_append_left _ _ 0 (by omega)]
    exact hp5.2.2
  have hd12 : dec2At t14 12 = remSec % 60 := by
    rw [ht14]; simp only [List.append_assoc]
    rw [dec2At_append_right _ _ 12 (by omega), hp0.1, dec2At_append_right _ _ 10 (by omega), hp1.1,
      dec2At_append_right _ _ 8 (by omega), hp2.1, dec2At_append_right _ _ 6 (by omega), hp3.1,
      dec2At_append_right _ _ 4 (by omega), hp4.1, dec2At_append_right _ _ 2 (by omega), hp5.1]
    exact hp6.2.2
  unfold isValidTime14
  simp only [hlen, bne_self_eq_false, hall, Bool.not_true, Bool.or_self, Bool.false_eq_true,
    ↓reduceIte, hd0, hd2, hd4, hd6, hd8, hd10, hd12, Bool.and_eq_true, decide_eq_true_eq]
  have hyEq : y / 100 * 100 + y % 100 = y := by omega
  rw [hyEq]
  exact ⟨⟨⟨⟨⟨⟨hmon1, hmon12⟩, hday1⟩, hdayM⟩, by omega⟩, by omega⟩, by omega⟩

/-- Exact POSIX-to-Gregorian UTC roundtrip across the ENTIRE 10,000-year range
`[-62167219200, 253402300799]` (`0000-01-01T00:00:00Z .. 9999-12-31T23:59:59Z`). -/
public theorem utcTime14FromPosix_roundtrip (epochSec : Int)
    (hlo : -62167219200 ≤ epochSec) (hhi : epochSec ≤ 253402300799) :
    ∃ t14, utcTime14FromPosix epochSec = some t14 ∧ posixFromTime14 t14 = some epochSec := by
  have heq := utcTime14FromPosix_eq_civil epochSec hlo hhi
  let shifted := (epochSec + 62167219200).toNat
  let y := (civilFromDays (shifted / 86400)).1
  let mon := (civilFromDays (shifted / 86400)).2.1
  let day := (civilFromDays (shifted / 86400)).2.2
  let remSec := shifted % 86400
  let t14 :=
    enc2Ascii (y / 100) ++ enc2Ascii (y % 100) ++ enc2Ascii mon ++ enc2Ascii day ++
    enc2Ascii (remSec / 3600) ++ enc2Ascii ((remSec % 3600) / 60) ++ enc2Ascii (remSec % 60)
  refine ⟨t14, heq, ?_⟩
  have hval := utcTime14FromPosix_valid epochSec t14 heq
  have hshLe : shifted ≤ 315569519999 := by omega
  have hciv := civilFromDays_valid_and_roundtrip (shifted / 86400) (by omega)
  change y ≤ 9999 ∧ 1 ≤ mon ∧ mon ≤ 12 ∧ 1 ≤ day ∧ day ≤ daysInMonth y mon ∧
    daysFromCivil y mon day = shifted / 86400 at hciv
  rcases hciv with ⟨hy, hmon1, hmon12, hday1, hdayM, hdfc⟩
  have hremLt : remSec < 86400 := Nat.mod_lt _ (by decide)
  have hdim31 := daysInMonth_le_31 y mon
  have hp0 := enc2Ascii_props (y / 100) (by omega)
  have hp1 := enc2Ascii_props (y % 100) (by omega)
  have hp2 := enc2Ascii_props mon (by omega)
  have hp3 := enc2Ascii_props day (by omega)
  have hp4 := enc2Ascii_props (remSec / 3600) (by omega)
  have hp5 := enc2Ascii_props ((remSec % 3600) / 60) (by omega)
  have hp6 := enc2Ascii_props (remSec % 60) (by omega)
  have hd0 : dec2At t14 0 = y / 100 := by
    simp only [t14, List.append_assoc]; rw [dec2At_append_left _ _ 0 (by omega)]; exact hp0.2.2
  have hd2 : dec2At t14 2 = y % 100 := by
    simp only [t14, List.append_assoc]
    rw [dec2At_append_right _ _ 2 (by omega), hp0.1, dec2At_append_left _ _ 0 (by omega)]
    exact hp1.2.2
  have hd4 : dec2At t14 4 = mon := by
    simp only [t14, List.append_assoc]
    rw [dec2At_append_right _ _ 4 (by omega), hp0.1, dec2At_append_right _ _ 2 (by omega), hp1.1,
      dec2At_append_left _ _ 0 (by omega)]
    exact hp2.2.2
  have hd6 : dec2At t14 6 = day := by
    simp only [t14, List.append_assoc]
    rw [dec2At_append_right _ _ 6 (by omega), hp0.1, dec2At_append_right _ _ 4 (by omega), hp1.1,
      dec2At_append_right _ _ 2 (by omega), hp2.1, dec2At_append_left _ _ 0 (by omega)]
    exact hp3.2.2
  have hd8 : dec2At t14 8 = remSec / 3600 := by
    simp only [t14, List.append_assoc]
    rw [dec2At_append_right _ _ 8 (by omega), hp0.1, dec2At_append_right _ _ 6 (by omega), hp1.1,
      dec2At_append_right _ _ 4 (by omega), hp2.1, dec2At_append_right _ _ 2 (by omega), hp3.1,
      dec2At_append_left _ _ 0 (by omega)]
    exact hp4.2.2
  have hd10 : dec2At t14 10 = (remSec % 3600) / 60 := by
    simp only [t14, List.append_assoc]
    rw [dec2At_append_right _ _ 10 (by omega), hp0.1, dec2At_append_right _ _ 8 (by omega), hp1.1,
      dec2At_append_right _ _ 6 (by omega), hp2.1, dec2At_append_right _ _ 4 (by omega), hp3.1,
      dec2At_append_right _ _ 2 (by omega), hp4.1, dec2At_append_left _ _ 0 (by omega)]
    exact hp5.2.2
  have hd12 : dec2At t14 12 = remSec % 60 := by
    simp only [t14, List.append_assoc]
    rw [dec2At_append_right _ _ 12 (by omega), hp0.1, dec2At_append_right _ _ 10 (by omega), hp1.1,
      dec2At_append_right _ _ 8 (by omega), hp2.1, dec2At_append_right _ _ 6 (by omega), hp3.1,
      dec2At_append_right _ _ 4 (by omega), hp4.1, dec2At_append_right _ _ 2 (by omega), hp5.1]
    exact hp6.2.2
  unfold posixFromTime14
  simp only [hval, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hd0, hd2, hd4, hd6, hd8, hd10,
    hd12, Option.some.injEq]
  have hdfc' : daysFromCivil y mon day = shifted / 86400 := hdfc
  have hyEq : y / 100 * 100 + y % 100 = y := by omega
  rw [hyEq, hdfc']
  have hshEq : shifted / 86400 * 86400 + remSec / 3600 * 3600 + (remSec % 3600) / 60 * 60 +
      remSec % 60 = shifted := by omega
  rw [hshEq]; omega

private theorem time14Le_append_of_lt (a1 a2 b1 b2 : List UInt8)
    (hlen : a1.length = a2.length) (hlt : time14Le a1 a2 = true ∧ a1 ≠ a2) :
    time14Le (a1 ++ b1) (a2 ++ b2) = true := by
  induction a1 generalizing a2 with
  | nil =>
    cases a2 with
    | nil => exact absurd rfl hlt.2
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases a2 with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.cons_append, time14Le] at hlt ⊢
      by_cases hxy : x < y
      · simp [hxy]
      · simp only [hxy, ↓reduceIte] at hlt ⊢
        by_cases hyx : y < x
        · simp [show x > y from hyx] at hlt
        · have heq : x = y := by
            have h1 : ¬ x.toNat < y.toNat := by rwa [← UInt8.lt_iff_toNat_lt]
            have h2 : ¬ y.toNat < x.toNat := by rwa [← UInt8.lt_iff_toNat_lt]
            exact UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by
              simp only [UInt8.toNat_toBitVec]; omega))
          subst heq
          have hnirr : ¬ (x > x) := by rw [gt_iff_lt, UInt8.lt_iff_toNat_lt]; exact Nat.lt_irrefl _
          simp only [hnirr, ↓reduceIte] at hlt ⊢
          exact ih ys (by simpa using hlen) ⟨hlt.1, fun h => hlt.2 (by rw [h])⟩

private theorem time14Le_append_same (a b1 b2 : List UInt8) :
    time14Le (a ++ b1) (a ++ b2) = time14Le b1 b2 := by
  induction a with
  | nil => rfl
  | cons x xs ih =>
    have hlt : ¬ (x < x) := by rw [UInt8.lt_iff_toNat_lt]; exact Nat.lt_irrefl _
    simp [time14Le, hlt, ih]

private theorem time14Le_enc2Ascii_lt (a b : Nat) (ha : a < 100) (hb : b < 100) (hlt : a < b) :
    time14Le (enc2Ascii a) (enc2Ascii b) = true ∧ enc2Ascii a ≠ enc2Ascii b := by
  have ha0 : (UInt8.ofNat (0x30 + (a / 10) % 10)).toNat = 0x30 + a / 10 := by
    simp only [UInt8.toNat_ofNat']; rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have ha1 : (UInt8.ofNat (0x30 + a % 10)).toNat = 0x30 + a % 10 := by
    simp only [UInt8.toNat_ofNat']; rw [Nat.mod_eq_of_lt (by omega)]
  have hb0 : (UInt8.ofNat (0x30 + (b / 10) % 10)).toNat = 0x30 + b / 10 := by
    simp only [UInt8.toNat_ofNat']; rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hb1 : (UInt8.ofNat (0x30 + b % 10)).toNat = 0x30 + b % 10 := by
    simp only [UInt8.toNat_ofNat']; rw [Nat.mod_eq_of_lt (by omega)]
  constructor
  · unfold enc2Ascii
    dsimp only [time14Le]
    by_cases hq : a / 10 < b / 10
    · have h1 : UInt8.ofNat (0x30 + (a / 10) % 10) < UInt8.ofNat (0x30 + (b / 10) % 10) := by
        rw [UInt8.lt_iff_toNat_lt, ha0, hb0]; omega
      simp only [h1, ↓reduceIte]
    · have hqEq : a / 10 = b / 10 := by omega
      have hr : a % 10 < b % 10 := by omega
      have h1 : UInt8.ofNat (0x30 + a % 10) < UInt8.ofNat (0x30 + b % 10) := by
        rw [UInt8.lt_iff_toNat_lt, ha1, hb1]; omega
      have hnirr : ¬ (UInt8.ofNat (0x30 + (b / 10) % 10) < UInt8.ofNat (0x30 + (b / 10) % 10)) := by
        rw [UInt8.lt_iff_toNat_lt]; exact Nat.lt_irrefl _
      rw [hqEq]
      simp only [hnirr, ↓reduceIte, h1]
  · intro heq
    have hdec := congrArg (fun bs => dec2At bs 0) heq
    rw [(enc2Ascii_props a ha).2.2, (enc2Ascii_props b hb).2.2] at hdec; omega

private def civilYearDays (y : Nat) : Nat :=
  y / 400 * 146097 + y % 400 / 100 * 36524 +
    y % 400 % 100 / 4 * 1461 + y % 400 % 100 % 4 * 365

private theorem civilYearStep (y : Nat) :
    civilYearDays y + (if isLeapYear (y + 1) then 366 else 365) = civilYearDays (y + 1) := by
  obtain ⟨q400, r400, h400, hr400⟩ : ∃ q r, y = q * 400 + r ∧ r < 400 :=
    ⟨y / 400, y % 400, (Nat.div_add_mod y 400).symm.trans (by rw [Nat.mul_comm]),
      Nat.mod_lt _ (by decide)⟩
  obtain ⟨q100, r100, h100, hr100⟩ : ∃ q r, r400 = q * 100 + r ∧ r < 100 :=
    ⟨r400 / 100, r400 % 100, (Nat.div_add_mod r400 100).symm.trans (by rw [Nat.mul_comm]),
      Nat.mod_lt _ (by decide)⟩
  obtain ⟨q4, r, h4, hr⟩ : ∃ q r, r100 = q * 4 + r ∧ r < 4 :=
    ⟨r100 / 4, r100 % 4, (Nat.div_add_mod r100 4).symm.trans (by rw [Nat.mul_comm]),
      Nat.mod_lt _ (by decide)⟩
  have hq100 : q100 < 4 := by omega
  have hq4 : q4 < 25 := by omega
  have hy : y = q400 * 400 + q100 * 100 + q4 * 4 + r := by
    rw [h400, h100, h4, Nat.add_assoc, Nat.add_assoc]
  have hd1 := div_mod_400_100_4 q400 q100 q4 r hq100 hq4 hr
  dsimp only at hd1; rw [← hy] at hd1
  have hcyd : civilYearDays y = q400 * 146097 + q100 * 36524 + q4 * 1461 + r * 365 := by
    unfold civilYearDays; rw [hd1.1, hd1.2.1, hd1.2.2.1, hd1.2.2.2]
  rw [hcyd]
  by_cases hr3 : r < 3
  · have hy1 : y + 1 = q400 * 400 + q100 * 100 + q4 * 4 + (r + 1) := by omega
    have hd2 := div_mod_400_100_4 q400 q100 q4 (r + 1) hq100 hq4 (by omega)
    dsimp only at hd2; rw [← hy1] at hd2
    have hcyd1 : civilYearDays (y + 1) =
        q400 * 146097 + q100 * 36524 + q4 * 1461 + (r + 1) * 365 := by
      unfold civilYearDays; rw [hd2.1, hd2.2.1, hd2.2.2.1, hd2.2.2.2]
    have hnl : isLeapYear (y + 1) = false := by
      unfold isLeapYear
      have hm4 : (y + 1) % 4 ≠ 0 := by omega
      have hm400 : (y + 1) % 400 ≠ 0 := by omega
      simp [hm4, hm400]
    rw [hcyd1, hnl]; simp; omega
  · by_cases hq4_24 : q4 < 24
    · have hy1 : y + 1 = q400 * 400 + q100 * 100 + (q4 + 1) * 4 + 0 := by omega
      have hd2 := div_mod_400_100_4 q400 q100 (q4 + 1) 0 hq100 (by omega) (by decide)
      dsimp only at hd2; rw [← hy1] at hd2
      have hcyd1 : civilYearDays (y + 1) =
          q400 * 146097 + q100 * 36524 + (q4 + 1) * 1461 + 0 * 365 := by
        unfold civilYearDays; rw [hd2.1, hd2.2.1, hd2.2.2.1, hd2.2.2.2]
      have hl : isLeapYear (y + 1) = true := by
        unfold isLeapYear
        have hm4 : (y + 1) % 4 = 0 := by omega
        have hm100 : (y + 1) % 100 ≠ 0 := by omega
        simp [hm4, hm100]
      rw [hcyd1, hl]; simp; omega
    · by_cases hq100_3 : q100 < 3
      · have hy1 : y + 1 = q400 * 400 + (q100 + 1) * 100 + 0 * 4 + 0 := by omega
        have hd2 := div_mod_400_100_4 q400 (q100 + 1) 0 0 (by omega) (by decide) (by decide)
        dsimp only at hd2; rw [← hy1] at hd2
        have hcyd1 : civilYearDays (y + 1) =
            q400 * 146097 + (q100 + 1) * 36524 + 0 * 1461 + 0 * 365 := by
          unfold civilYearDays; rw [hd2.1, hd2.2.1, hd2.2.2.1, hd2.2.2.2]
        have hnl : isLeapYear (y + 1) = false := by
          unfold isLeapYear
          have hm100 : (y + 1) % 100 = 0 := by omega
          have hm400 : (y + 1) % 400 ≠ 0 := by omega
          simp [hm100, hm400]
        rw [hcyd1, hnl]; simp; omega
      · have hy1 : y + 1 = (q400 + 1) * 400 + 0 * 100 + 0 * 4 + 0 := by omega
        have hd2 := div_mod_400_100_4 (q400 + 1) 0 0 0 (by decide) (by decide) (by decide)
        dsimp only at hd2; rw [← hy1] at hd2
        have hcyd1 : civilYearDays (y + 1) =
            (q400 + 1) * 146097 + 0 * 36524 + 0 * 1461 + 0 * 365 := by
          unfold civilYearDays; rw [hd2.1, hd2.2.1, hd2.2.2.1, hd2.2.2.2]
        have hl : isLeapYear (y + 1) = true := by
          unfold isLeapYear
          have hm400 : (y + 1) % 400 = 0 := by omega
          simp [hm400]
        rw [hcyd1, hl]; simp; omega

private theorem civilYearDays_mono (a b : Nat) (hab : a < b) :
    civilYearDays a + (if isLeapYear (a + 1) then 366 else 365) ≤ civilYearDays b := by
  have hstep : ∀ d,
      civilYearDays a + (if isLeapYear (a + 1) then 366 else 365) ≤ civilYearDays (a + 1 + d) := by
    intro d; induction d with
    | zero => exact Nat.le_of_eq (civilYearStep a)
    | succ d ih =>
      have h1 := civilYearStep (a + 1 + d)
      have h2 : a + 1 + (d + 1) = a + 1 + d + 1 := by omega
      rw [h2]; split at h1 <;> omega
  have := hstep (b - (a + 1))
  rwa [show a + 1 + (b - (a + 1)) = b by omega] at this

private theorem daysFromCivil_ge_eq (y m k : Nat) (h : (y == 0 && decide (m ≤ 2)) = false) :
    daysFromCivil y m k =
      60 + civilYearDays (if m ≤ 2 then y - 1 else y) +
        marchMonthCumDays (if m ≤ 2 then m + 9 else m - 3) + (k - 1) := by
  unfold daysFromCivil civilYearDays
  simp only [h, Bool.false_eq_true, ↓reduceIte]
  omega

private theorem civilFromDays_mono (d1 d2 : Nat) (h1 : d1 ≤ 3652424) (h2 : d2 ≤ 3652424)
    (hle : d1 ≤ d2) :
    let c1 := civilFromDays d1
    let c2 := civilFromDays d2
    c1.1 < c2.1 ∨ (c1.1 = c2.1 ∧ (c1.2.1 < c2.2.1 ∨ (c1.2.1 = c2.2.1 ∧ c1.2.2 ≤ c2.2.2))) := by
  have hc1 := civilFromDays_valid_and_roundtrip d1 h1
  have hc2 := civilFromDays_valid_and_roundtrip d2 h2
  have hdfcMono : ∀ y1 m1 k1 y2 m2 k2,
      1 ≤ m1 → m1 ≤ 12 → 1 ≤ k1 → k1 ≤ daysInMonth y1 m1 →
      1 ≤ m2 → m2 ≤ 12 → 1 ≤ k2 → k2 ≤ daysInMonth y2 m2 →
      (y1 < y2 ∨ (y1 = y2 ∧ (m1 < m2 ∨ (m1 = m2 ∧ k1 < k2)))) →
      daysFromCivil y1 m1 k1 < daysFromCivil y2 m2 k2 := by
    intro y1 m1 k1 y2 m2 k2 hm1l hm1h hk1l hk1h hm2l hm2h hk2l hk2h hlt
    have hmc : ∀ a b : Fin 12, a.1 < b.1 →
        marchMonthCumDays a.1 + marchMonthTable.getD a.1 0 ≤ marchMonthCumDays b.1 := by decide
    have hmd : ∀ y m, 1 ≤ m → m ≤ 12 →
        daysInMonth y m ≤ marchMonthTable.getD (if m ≤ 2 then m + 9 else m - 3) 0 := by
      intro y m hm1 hm12
      match m, hm1, hm12 with
      | 1, _, _ | 3, _, _ | 4, _, _ | 5, _, _ | 6, _, _ | 7, _, _
      | 8, _, _ | 9, _, _ | 10, _, _ | 11, _, _ | 12, _, _ =>
        simp [daysInMonth, marchMonthTable]
      | 2, _, _ =>
        simp only [daysInMonth, marchMonthTable, List.getD_eq_getElem?_getD]
        cases isLeapYear y <;> decide
    by_cases hz1 : (y1 == 0 && decide (m1 ≤ 2)) = true <;>
    by_cases hz2 : (y2 == 0 && decide (m2 ≤ 2)) = true
    · unfold daysFromCivil; simp only [hz1, hz2, ↓reduceIte]
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hz1 hz2
      have h1e : y1 = 0 := hz1.1; have h2e : y2 = 0 := hz2.1
      subst h1e; subst h2e
      have h31 : daysInMonth 0 1 = 31 := rfl
      by_cases hm1e : m1 = 1 <;> by_cases hm2e : m2 = 1
      · subst hm1e; subst hm2e; simp; omega
      · subst hm1e; simp [show (m2 == 1) = false from beq_eq_false_iff_ne.mpr hm2e]; omega
      · subst hm2e; simp [show (m1 == 1) = false from beq_eq_false_iff_ne.mpr hm1e]; omega
      · simp [show (m1 == 1) = false from beq_eq_false_iff_ne.mpr hm1e,
          show (m2 == 1) = false from beq_eq_false_iff_ne.mpr hm2e]; omega
    · have hz2f : (y2 == 0 && decide (m2 ≤ 2)) = false := by
        cases hb : (y2 == 0 && decide (m2 ≤ 2)) <;> simp_all
      rw [daysFromCivil_ge_eq y2 m2 k2 hz2f]
      unfold daysFromCivil; simp only [hz1, ↓reduceIte]
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hz1
      have h1e : y1 = 0 := hz1.1; subst h1e
      have h31 : daysInMonth 0 1 = 31 := rfl
      have h29 : daysInMonth 0 2 = 29 := rfl
      by_cases hm1e : m1 = 1
      · subst hm1e; simp only [beq_self_eq_true, ↓reduceIte]; rw [h31] at hk1h; omega
      · have hm2 : m1 = 2 := by omega
        subst hm2; simp only [show ((2 : Nat) == 1) = false by decide, Bool.false_eq_true,
          ↓reduceIte]; rw [h29] at hk1h; omega
    · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hz1 hz2
      omega
    · have hz1f : (y1 == 0 && decide (m1 ≤ 2)) = false := by
        cases hb : (y1 == 0 && decide (m1 ≤ 2)) <;> simp_all
      have hz2f : (y2 == 0 && decide (m2 ≤ 2)) = false := by
        cases hb : (y2 == 0 && decide (m2 ≤ 2)) <;> simp_all
      have hnz1 : ¬ (y1 = 0 ∧ m1 ≤ 2) := by
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hz1; exact hz1
      have hnz2 : ¬ (y2 = 0 ∧ m2 ≤ 2) := by
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hz2; exact hz2
      rw [daysFromCivil_ge_eq y1 m1 k1 hz1f, daysFromCivil_ge_eq y2 m2 k2 hz2f]
      let yy1 := if m1 ≤ 2 then y1 - 1 else y1
      let mm1 := if m1 ≤ 2 then m1 + 9 else m1 - 3
      let yy2 := if m2 ≤ 2 then y2 - 1 else y2
      let mm2 := if m2 ≤ 2 then m2 + 9 else m2 - 3
      change 60 + civilYearDays yy1 + marchMonthCumDays mm1 + (k1 - 1) <
        60 + civilYearDays yy2 + marchMonthCumDays mm2 + (k2 - 1)
      have hmm1Lt : mm1 < 12 := by dsimp only [mm1]; split <;> omega
      have hmm2Lt : mm2 < 12 := by dsimp only [mm2]; split <;> omega
      have hday1 : k1 - 1 < marchMonthTable.getD mm1 0 := by
        have := hmd y1 m1 hm1l hm1h; dsimp only [mm1]; omega
      have hday1_max : marchMonthCumDays mm1 + (k1 - 1) <
          (if isLeapYear (yy1 + 1) then 366 else 365) := by
        by_cases hfeb : mm1 = 11
        · have hm1eq : m1 = 2 := by dsimp only [mm1] at hfeb; split at hfeb <;> omega
          have hy1eq : y1 = yy1 + 1 := by dsimp only [yy1]; split <;> omega
          rw [hfeb, show marchMonthCumDays 11 = 337 from rfl]
          rw [hm1eq, hy1eq] at hk1h
          unfold daysInMonth at hk1h
          cases hlp : isLeapYear (yy1 + 1) <;> simp [hlp] at hk1h ⊢ <;> omega
        · have hbd := hmc ⟨mm1, hmm1Lt⟩ ⟨11, by decide⟩ (show mm1 < 11 by omega)
          dsimp only at hbd
          have h337 : marchMonthCumDays 11 = 337 := rfl
          split <;> omega
      by_cases hyyeq : yy1 = yy2
      · rw [hyyeq]
        have hmmLt : mm1 < mm2 ∨ (mm1 = mm2 ∧ k1 < k2) := by
          by_cases hm1_2 : m1 ≤ 2 <;> by_cases hm2_2 : m2 ≤ 2 <;>
            simp only [yy1, yy2, mm1, mm2, hm1_2, hm2_2, ↓reduceIte] at hyyeq ⊢ <;> omega
        rcases hmmLt with hmLt | ⟨hmEq, hkLt⟩
        · have hbd := hmc ⟨mm1, hmm1Lt⟩ ⟨mm2, hmm2Lt⟩ hmLt
          dsimp only at hbd; omega
        · rw [hmEq]; omega
      · have hyyLt : yy1 < yy2 := by
          by_cases hm1_2 : m1 ≤ 2 <;> by_cases hm2_2 : m2 ≤ 2 <;>
            simp only [yy1, yy2, hm1_2, hm2_2, ↓reduceIte] at hyyeq ⊢ <;> omega
        have hstep := civilYearDays_mono yy1 yy2 hyyLt
        omega
  let c1 := civilFromDays d1; let c2 := civilFromDays d2
  change c1.1 < c2.1 ∨ (c1.1 = c2.1 ∧ (c1.2.1 < c2.2.1 ∨ (c1.2.1 = c2.2.1 ∧ c1.2.2 ≤ c2.2.2)))
  by_cases hge : c1.1 < c2.1 ∨
      (c1.1 = c2.1 ∧ (c1.2.1 < c2.2.1 ∨ (c1.2.1 = c2.2.1 ∧ c1.2.2 ≤ c2.2.2)))
  · exact hge
  · have hrev : c2.1 < c1.1 ∨
        (c2.1 = c1.1 ∧ (c2.2.1 < c1.2.1 ∨ (c2.2.1 = c1.2.1 ∧ c2.2.2 < c1.2.2))) := by
      omega
    have hlt := hdfcMono c2.1 c2.2.1 c2.2.2 c1.1 c1.2.1 c1.2.2
      hc2.2.1 hc2.2.2.1 hc2.2.2.2.1 hc2.2.2.2.2.1
      hc1.2.1 hc1.2.2.1 hc1.2.2.2.1 hc1.2.2.2.2.1 hrev
    have hd1 : daysFromCivil c1.1 c1.2.1 c1.2.2 = d1 := hc1.2.2.2.2.2
    have hd2 : daysFromCivil c2.1 c2.2.1 c2.2.2 = d2 := hc2.2.2.2.2.2
    omega

/-- Lexicographic monotonicity of `utcTime14FromPosix`: `t1 ≤ t2` implies `time14Le out1 out2`
over the entire supported range `[-62167219200, 253402300799]`. -/
public theorem utcTime14FromPosix_mono (t1 t2 : Int) (out1 out2 : List UInt8)
    (h1 : utcTime14FromPosix t1 = some out1) (h2 : utcTime14FromPosix t2 = some out2)
    (hle : t1 ≤ t2) :
    time14Le out1 out2 = true := by
  have hb1 : -62167219200 ≤ t1 ∧ t1 ≤ 253402300799 := by
    unfold utcTime14FromPosix at h1; split at h1; · cases h1
    rename_i hnb; simp only [Bool.or_eq_true, decide_eq_true_eq] at hnb; omega
  have hb2 : -62167219200 ≤ t2 ∧ t2 ≤ 253402300799 := by
    unfold utcTime14FromPosix at h2; split at h2; · cases h2
    rename_i hnb; simp only [Bool.or_eq_true, decide_eq_true_eq] at hnb; omega
  rw [utcTime14FromPosix_eq_civil t1 hb1.1 hb1.2] at h1
  rw [utcTime14FromPosix_eq_civil t2 hb2.1 hb2.2] at h2
  let s1 := (t1 + 62167219200).toNat
  let s2 := (t2 + 62167219200).toNat
  have hsle : s1 ≤ s2 := by omega
  have hd1le : s1 / 86400 ≤ 3652424 := by omega
  have hd2le : s2 / 86400 ≤ 3652424 := by omega
  have hc1 := civilFromDays_valid_and_roundtrip (s1 / 86400) hd1le
  have hc2 := civilFromDays_valid_and_roundtrip (s2 / 86400) hd2le
  have hmo := civilFromDays_mono (s1 / 86400) (s2 / 86400) hd1le hd2le (Nat.div_le_div_right hsle)
  let y1 := (civilFromDays (s1 / 86400)).1; let m1 := (civilFromDays (s1 / 86400)).2.1
  let d1 := (civilFromDays (s1 / 86400)).2.2
  let y2 := (civilFromDays (s2 / 86400)).1; let m2 := (civilFromDays (s2 / 86400)).2.1
  let d2 := (civilFromDays (s2 / 86400)).2.2
  change y1 ≤ 9999 ∧ 1 ≤ m1 ∧ m1 ≤ 12 ∧ 1 ≤ d1 ∧ d1 ≤ daysInMonth y1 m1 ∧
    daysFromCivil y1 m1 d1 = s1 / 86400 at hc1
  change y2 ≤ 9999 ∧ 1 ≤ m2 ∧ m2 ≤ 12 ∧ 1 ≤ d2 ∧ d2 ≤ daysInMonth y2 m2 ∧
    daysFromCivil y2 m2 d2 = s2 / 86400 at hc2
  have hdim1 := daysInMonth_le_31 y1 m1
  have hdim2 := daysInMonth_le_31 y2 m2
  change y1 < y2 ∨ (y1 = y2 ∧ (m1 < m2 ∨ (m1 = m2 ∧ d1 ≤ d2))) at hmo
  have ho1 : out1 =
      enc2Ascii (y1 / 100) ++ enc2Ascii (y1 % 100) ++ enc2Ascii m1 ++ enc2Ascii d1 ++
      enc2Ascii ((s1 % 86400) / 3600) ++ enc2Ascii (((s1 % 86400) % 3600) / 60) ++
      enc2Ascii ((s1 % 86400) % 60) := (Option.some.inj h1).symm
  have ho2 : out2 =
      enc2Ascii (y2 / 100) ++ enc2Ascii (y2 % 100) ++ enc2Ascii m2 ++ enc2Ascii d2 ++
      enc2Ascii ((s2 % 86400) / 3600) ++ enc2Ascii (((s2 % 86400) % 3600) / 60) ++
      enc2Ascii ((s2 % 86400) % 60) := (Option.some.inj h2).symm
  rw [ho1, ho2]; simp only [List.append_assoc]
  rcases hmo with hylt | ⟨hyeq, hmlt | ⟨hmeq, hdle⟩⟩
  · by_cases hhi : y1 / 100 < y2 / 100
    · exact time14Le_append_of_lt _ _ _ _ rfl (time14Le_enc2Ascii_lt _ _ (by omega) (by omega) hhi)
    · have hhieq : y1 / 100 = y2 / 100 := by omega
      rw [hhieq, time14Le_append_same]
      exact time14Le_append_of_lt _ _ _ _ rfl
        (time14Le_enc2Ascii_lt _ _ (by omega) (by omega) (by omega))
  · rw [hyeq, time14Le_append_same, time14Le_append_same]
    exact time14Le_append_of_lt _ _ _ _ rfl (time14Le_enc2Ascii_lt _ _ (by omega) (by omega) hmlt)
  · rw [hyeq, hmeq, time14Le_append_same, time14Le_append_same, time14Le_append_same]
    by_cases hdlt : d1 < d2
    · exact time14Le_append_of_lt _ _ _ _ rfl
        (time14Le_enc2Ascii_lt _ _ (by omega) (by omega) hdlt)
    · have hdeq : d1 = d2 := by omega
      rw [hdeq, time14Le_append_same]
      have hdaysEq : s1 / 86400 = s2 / 86400 := by
        rw [← hc1.2.2.2.2.2, ← hc2.2.2.2.2.2, hyeq, hmeq, hdeq]
      have hremLe : s1 % 86400 ≤ s2 % 86400 := by omega
      have hr1 : s1 % 86400 < 86400 := Nat.mod_lt _ (by decide)
      have hr2 : s2 % 86400 < 86400 := Nat.mod_lt _ (by decide)
      by_cases hhlt : (s1 % 86400) / 3600 < (s2 % 86400) / 3600
      · exact time14Le_append_of_lt _ _ _ _ rfl
          (time14Le_enc2Ascii_lt _ _ (by omega) (by omega) hhlt)
      · have hheq : (s1 % 86400) / 3600 = (s2 % 86400) / 3600 := by omega
        rw [hheq, time14Le_append_same]
        by_cases hmlt : ((s1 % 86400) % 3600) / 60 < ((s2 % 86400) % 3600) / 60
        · exact time14Le_append_of_lt _ _ _ _ rfl
            (time14Le_enc2Ascii_lt _ _ (by omega) (by omega) hmlt)
        · have hmeq2 : ((s1 % 86400) % 3600) / 60 = ((s2 % 86400) % 3600) / 60 := by omega
          rw [hmeq2, time14Le_append_same]
          by_cases hslt : (s1 % 86400) % 60 < (s2 % 86400) % 60
          · exact (time14Le_enc2Ascii_lt _ _ (by omega) (by omega) hslt).1
          · have hseq : (s1 % 86400) % 60 = (s2 % 86400) % 60 := by omega
            rw [hseq]
            have hrefl : ∀ bs, time14Le bs bs = true := by
              intro bs; induction bs with
              | nil => rfl
              | cons c cs ih =>
                have hlt : ¬ (c < c) := by rw [UInt8.lt_iff_toNat_lt]; exact Nat.lt_irrefl _
                simp [time14Le, hlt, ih]
            exact hrefl _

/-- Concrete POSIX-to-UTC Gregorian epoch & leap-year KATs (`1970-01-01`, `2000-02-29`,
`2026-12-16`, `2100-03-01`, `0000-01-01`, `9999-12-31`). -/
public theorem utcTime14FromPosix_kats :
    utcTime14FromPosix 0 = some (strBytes "19700101000000") ∧
    utcTime14FromPosix 951782400 = some (strBytes "20000229000000") ∧
    utcTime14FromPosix 1797379200 = some (strBytes "20261216000000") ∧
    utcTime14FromPosix 4107542400 = some (strBytes "21000301000000") ∧
    utcTime14FromPosix 4107456000 = some (strBytes "21000228000000") ∧
    utcTime14FromPosix (-62167219200) = some (strBytes "00000101000000") ∧
    utcTime14FromPosix 253402300799 = some (strBytes "99991231235959") ∧
    utcTime14FromPosix (-62167219201) = none ∧
    utcTime14FromPosix 253402300800 = none := by
  decide


#assert_std3 udivremBits_eq_div_mod
#assert_std3 utcTime14FromPosix_valid
#assert_std3 utcTime14FromPosix_roundtrip
#assert_std3 utcTime14FromPosix_mono
#assert_std3 utcTime14FromPosix_kats

end LeanQbe.T.Examples.BoringSsl.Ref.WebPki
