/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.Hare.Std.Ascii
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.OpsLemmas

/-!
# Verified Hare `strconv` Integer Core Module (`Hare.Std.Strconv`)

Implements Hare's `strconv` integer parsing & formatting core (`stou64`, `stoi64`, `stou32`,
`stoi32`, `u64tos`, `i64tos`, `u32tos`, `i32tos`) across bases `{2, 8, 10, 16}` in verified Hare
Core PHOAS with:
- Branchless constant-time arithmetic digit decode/encode and zero `.rodata` lookup tables.
- Signed/unsigned two's-complement safety without signed overflow UB (even at `INT64_MIN` /
  `INT32_MIN`) using a shared unsigned magnitude core `strconv_parse_mag` / `strconv_fmt_mag`
  within SysV x86-64 `≤ 6` GPR arg / `≤ 7` GPR ret ABI limits.
- Explicit `(T | invalid | overflow)` / `(size | invalid | truncated)` tagged error unions and
  total abort-freedom (`A := fun _ _ => False`), compiled via `ClosedModule.toT_ok <= std3`.
- Pure mathematical proofs of `parse(format(n)) = ok n` round-trip and strict lowercase/no-leading-0
  canonicality (`isCanonical s → parse s = ok v → format v = ok s`).
-/

set_option autoImplicit false
set_option genSizeOf false

namespace LeanQbe.T.Frontend.Hare.Std

open LeanQbe.T (Member Tup TRel ModuleOk)
open LeanQbe.T.Frontend.Hare
open LeanQbe.T.Frontend.Hare.Builders
open scoped LeanQbe.T.Frontend.Hare.Notation

@[expose] public section

/-! ## 1. Error Types & Pure `strconv` Mathematical Specification -/

/-- Nominal Hare error type for integer overflow on string parsing (`!void`). -/
def errOverflow : HareTy := .alias "overflow" (.err .void)

/-- Supported radix predicate: base `2`, `8`, `10`, or `16`. -/
def strconvValidBase (base : UInt8) : Bool :=
  base == 2 || base == 8 || base == 10 || base == 16

noncomputable section

/-- Parse one ASCII byte in base `base` (`'0'..'9'`, `'A'..'F'`, `'a'..'f'`), requiring `< base`. -/
def strconvDigit? (base : Nat) (c : UInt8) : Option Nat :=
  let d? : Option Nat :=
    if 48 ≤ c.toNat ∧ c.toNat ≤ 57 then some (c.toNat - 48)
    else if 65 ≤ c.toNat ∧ c.toNat ≤ 70 then some (c.toNat - 55)
    else if 97 ≤ c.toNat ∧ c.toNat ≤ 102 then some (c.toNat - 87)
    else none
  match d? with
  | some d => if d < base then some d else none
  | none => none

/-- Format one digit (`0..15`) as canonical lowercase ASCII `'0'..'9'` or `'a'..'f'`. -/
def strconvDigitChar (d : Nat) : UInt8 :=
  let r := d % 16
  if r < 10 then UInt8.ofNat (48 + r) else UInt8.ofNat (87 + r)

/-- Pure result type for integer parsing `(val | invalid | overflow)`. -/
inductive StrconvParseResult (α : Type) : Type
  | ok (val : α)
  | invalid
  | overflow
  deriving DecidableEq, Repr

/-- Pure result type for bounded formatting into `dst` `(len | invalid | truncated)`. -/
inductive StrconvFmtResult : Type
  | ok (written : Nat) (bytes : List UInt8)
  | invalid
  | truncated
  deriving DecidableEq

/-- Left-to-right positional value accumulation (without overflow bound). -/
def strconvParseDigits? (base : Nat) (bs : List UInt8) (acc : Nat := 0) : Option Nat :=
  match bs with
  | [] => some acc
  | b :: rest =>
      match strconvDigit? base b with
      | none => none
      | some d => strconvParseDigits? base rest (acc * base + d)

/-- Checked left-to-right magnitude parser with upper bound `limit`. -/
def strconvParseLimitAux (base limit : Nat) : List UInt8 → Nat → StrconvParseResult Nat
  | [], acc => .ok acc
  | b :: rest, acc =>
      match strconvDigit? base b with
      | none => .invalid
      | some d =>
          let next := acc * base + d
          if limit < next then .overflow
          else strconvParseLimitAux base limit rest next

/-- Checked unsigned magnitude parser over a slice starting at index `start`. -/
def strconvParseMagPure (base : UInt8) (limit : Nat) (bs : List UInt8) (start : Nat) :
    StrconvParseResult Nat :=
  if !strconvValidBase base then .invalid
  else
    let dig := bs.drop start
    if dig.isEmpty then .invalid
    else strconvParseLimitAux base.toNat limit dig 0

/-- Pure spec for unsigned `stou64`/`stou32` (`w = 64` or `32`). -/
def strconvParseU (w : Nat) (bs : List UInt8) (base : UInt8) :
    StrconvParseResult (BitVec w) :=
  match strconvParseMagPure base (2 ^ w - 1) bs 0 with
  | .ok v => .ok (BitVec.ofNat w v)
  | .invalid => .invalid
  | .overflow => .overflow

/-- Pure spec for signed `stoi64`/`stoi32` (`w = 64` or `32`) accepting optional `-`/`+`. -/
def strconvParseI (w : Nat) (bs : List UInt8) (base : UInt8) :
    StrconvParseResult (BitVec w) :=
  if !strconvValidBase base then .invalid
  else
    match bs with
    | [] => .invalid
    | b0 :: _ =>
        if b0 == 45 then
          match strconvParseMagPure base (2 ^ (w - 1)) bs 1 with
          | .ok v => .ok (0#w - BitVec.ofNat w v)
          | .invalid => .invalid
          | .overflow => .overflow
        else if b0 == 43 then
          match strconvParseMagPure base (2 ^ (w - 1) - 1) bs 1 with
          | .ok v => .ok (BitVec.ofNat w v)
          | .invalid => .invalid
          | .overflow => .overflow
        else
          match strconvParseMagPure base (2 ^ (w - 1) - 1) bs 0 with
          | .ok v => .ok (BitVec.ofNat w v)
          | .invalid => .invalid
          | .overflow => .overflow

/-- Reverse lowercase digits for `n > 0` in base `base ≥ 2`. -/
def strconvFormatMagAux (base : Nat) (hb : 2 ≤ base) (n : Nat) : List UInt8 :=
  if hn : n = 0 then []
  else
    have : n / base < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn) hb
    strconvDigitChar (n % base) :: strconvFormatMagAux base hb (n / base)
termination_by n

/-- Canonical lowercase magnitude byte representation in base `base ≥ 2`. -/
def strconvFormatMag (base n : Nat) : List UInt8 :=
  if h : 2 ≤ base then
    if n = 0 then [strconvDigitChar 0]
    else (strconvFormatMagAux base h n).reverse
  else []

/-- Canonical signed/unsigned byte representation `(base ∈ {2, 8, 10, 16})`. -/
def strconvFormatMagSigned (isNeg : Bool) (base mag : Nat) : List UInt8 :=
  if isNeg then 45 :: strconvFormatMag base mag else strconvFormatMag base mag

/-- Pure spec for `u64tos`/`u32tos`/`i64tos`/`i32tos` writing into `dbs`. -/
def strconvFmtPure (dstLen : Nat) (isNeg : Bool) (mag : Nat) (base : UInt8) :
    StrconvFmtResult :=
  if !strconvValidBase base then .invalid
  else
    let out := strconvFormatMagSigned isNeg base.toNat mag
    if dstLen < out.length then .truncated
    else .ok out.length out

/-- Strict lowercase digit predicate `< base`. -/
private def strconvIsCanonDigit (base : Nat) (c : UInt8) : Bool :=
  match strconvDigit? base c with
  | some d => strconvDigitChar d == c
  | none => false

/-- Strict canonical magnitude byte list predicate (`"0"` or non-zero leading lowercase digits). -/
private def strconvIsCanonicalMag (base : Nat) : List UInt8 → Bool
  | [] => false
  | [c] => strconvIsCanonDigit base c
  | c0 :: rest =>
      match strconvDigit? base c0 with
      | some d0 => (strconvDigitChar d0 == c0) && (0 < d0) && rest.all (strconvIsCanonDigit base)
      | none => false

/-- Strict canonical signed byte list predicate (optional `'-'` iff non-`"0"`, never `'+'`). -/
private def strconvIsCanonicalSigned (base : Nat) : List UInt8 → Bool
  | 45 :: rest =>
      match rest with
      | [48] => false
      | _ => strconvIsCanonicalMag base rest
  | bs => strconvIsCanonicalMag base bs

end

/-! ## 2. Pure Round-Trip & Strict Canonicality Theorems (`<= std3`) -/

private theorem strconvValidBase_bounds {b : UInt8} (hb : strconvValidBase b = true) :
    b = 2 ∨ b = 8 ∨ b = 10 ∨ b = 16 := by
  simpa [strconvValidBase, Bool.or_eq_true, beq_iff_eq, or_assoc] using hb

theorem strconvValidBase_le {b : UInt8} (hb : strconvValidBase b = true) :
    2 ≤ b.toNat ∧ b.toNat ≤ 16 := by
  rcases strconvValidBase_bounds hb with rfl | rfl | rfl | rfl <;> decide

theorem strconvDigit_lt {base : Nat} {c : UInt8} {d : Nat}
    (hd : strconvDigit? base c = some d) : d < base ∧ d < 16 := by
  unfold strconvDigit? at hd
  dsimp only at hd
  by_cases h1 : 48 ≤ c.toNat ∧ c.toNat ≤ 57
  · simp only [h1] at hd
    by_cases hdb : c.toNat - 48 < base <;> simp [hdb] at hd <;> omega
  · by_cases h2 : 65 ≤ c.toNat ∧ c.toNat ≤ 70
    · simp only [h1, ↓reduceIte, h2] at hd
      by_cases hdb : c.toNat - 55 < base <;> simp [hdb] at hd <;> omega
    · by_cases h3 : 97 ≤ c.toNat ∧ c.toNat ≤ 102
      · simp only [h1, ↓reduceIte, h2, h3] at hd
        by_cases hdb : c.toNat - 87 < base <;> simp [hdb] at hd <;> omega
      · simp [h1, h2, h3] at hd

private theorem strconvDigit_char {base d : Nat} (hd : d < base) (h16 : d < 16) :
    strconvDigit? base (strconvDigitChar d) = some d := by
  unfold strconvDigit? strconvDigitChar
  rw [Nat.mod_eq_of_lt h16]
  by_cases hlt : d < 10
  · simp only [hlt, ↓reduceIte]
    have hbyte : (UInt8.ofNat (48 + d)).toNat = 48 + d := by
      rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    rw [hbyte]
    have hr : 48 ≤ 48 + d ∧ 48 + d ≤ 57 := by omega
    simp only [hr, and_self, ↓reduceIte, Nat.add_sub_cancel_left, hd]
  · simp only [hlt, ↓reduceIte]
    have hbyte : (UInt8.ofNat (87 + d)).toNat = 87 + d := by
      rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    rw [hbyte]
    have h1 : ¬ (48 ≤ 87 + d ∧ 87 + d ≤ 57) := by omega
    have h2 : ¬ (65 ≤ 87 + d ∧ 87 + d ≤ 70) := by omega
    have h3 : 97 ≤ 87 + d ∧ 87 + d ≤ 102 := by omega
    simp only [h1, ↓reduceIte, h2, h3, and_self, Nat.add_sub_cancel_left, hd]

private theorem strconvParseDigits_append (base : Nat) (xs ys : List UInt8) (acc : Nat) :
    strconvParseDigits? base (xs ++ ys) acc =
      match strconvParseDigits? base xs acc with
      | none => none
      | some acc' => strconvParseDigits? base ys acc' := by
  induction xs generalizing acc with
  | nil => rfl
  | cons b tl ih =>
      simp only [List.cons_append, strconvParseDigits?]
      cases strconvDigit? base b <;> simp [ih]

theorem strconvFormatMag_nonempty {base n : Nat} (hb : 2 ≤ base) :
    0 < (strconvFormatMag base n).length := by
  unfold strconvFormatMag
  simp only [hb, ↓reduceDIte]
  split
  · simp
  · next hnz =>
      conv => rhs; unfold strconvFormatMagAux
      simp [hnz]

theorem strconvFormatMag_length_le {base n k : Nat} (hb : 2 ≤ base) (hn : n < base ^ k)
    (hk : 1 ≤ k) : (strconvFormatMag base n).length ≤ k := by
  induction k generalizing n with
  | zero => cases hk
  | succ k ih =>
      by_cases h0 : n = 0
      · subst h0
        unfold strconvFormatMag
        simp only [hb, ↓reduceDIte, ↓reduceIte, List.length_singleton]
        exact hk
      · unfold strconvFormatMag
        simp only [hb, ↓reduceDIte, h0, ↓reduceIte, List.length_reverse]
        conv => lhs; arg 1; unfold strconvFormatMagAux
        simp only [h0, ↓reduceDIte, List.length_cons]
        by_cases hk0 : k = 0
        · subst hk0
          have h1 : n < base := by simpa using hn
          have hq : n / base = 0 := Nat.div_eq_of_lt h1
          simp [hq, strconvFormatMagAux]
        · have hk1 : 1 ≤ k := by omega
          by_cases hq0 : n / base = 0
          · simp [hq0, strconvFormatMagAux]
          · have hqn : n / base < base ^ k := by
              rw [Nat.div_lt_iff_lt_mul (by omega), ← Nat.pow_succ]
              exact hn
            have ihq := ih hqn hk1
            unfold strconvFormatMag at ihq
            simp only [hb, ↓reduceDIte, hq0, ↓reduceIte, List.length_reverse] at ihq
            omega

private theorem strconvFormatMagAux_getElem {base : Nat} (hb : 2 ≤ base) (n k : Nat)
    (hk : k < (strconvFormatMagAux base hb n).length) :
    (strconvFormatMagAux base hb n)[k]'hk = strconvDigitChar ((n / base ^ k) % base) := by
  induction k generalizing n with
  | zero =>
      by_cases h0 : n = 0
      · exfalso; simp [strconvFormatMagAux, h0] at hk
      · simp only [Nat.pow_zero, Nat.div_one]
        conv => lhs; arg 1; unfold strconvFormatMagAux
        simp [h0]
  | succ k ih =>
      by_cases h0 : n = 0
      · exfalso; simp [strconvFormatMagAux, h0] at hk
      · have hlen :
            (strconvFormatMagAux base hb n).length =
              (strconvFormatMagAux base hb (n / base)).length + 1 := by
          conv => lhs; arg 1; unfold strconvFormatMagAux
          simp [h0]
        have hk' : k < (strconvFormatMagAux base hb (n / base)).length := by omega
        have helem :
            (strconvFormatMagAux base hb n)[k + 1]'hk =
              (strconvFormatMagAux base hb (n / base))[k]'hk' := by
          conv => lhs; arg 1; unfold strconvFormatMagAux
          simp [h0]
        rw [helem, ih (n / base) hk', Nat.div_div_eq_div_mul, Nat.mul_comm base (base ^ k),
          ← Nat.pow_succ]

theorem strconvFormatMag_getElem {base n k : Nat} (hb : 2 ≤ base)
    (hk : k < (strconvFormatMag base n).length) :
    (strconvFormatMag base n)[(strconvFormatMag base n).length - 1 - k]'(by omega) =
      strconvDigitChar ((n / base ^ k) % base) := by
  by_cases h0 : n = 0
  · subst h0
    unfold strconvFormatMag at hk ⊢
    simp only [hb, ↓reduceDIte, ↓reduceIte, List.length_singleton] at hk ⊢
    have hk0 : k = 0 := by omega
    subst hk0
    simp [strconvDigitChar]
  · unfold strconvFormatMag at hk ⊢
    simp only [hb, ↓reduceDIte, h0, ↓reduceIte, List.length_reverse] at hk ⊢
    rw [List.getElem_reverse]
    have hidx :
        (strconvFormatMagAux base hb n).length - 1 -
          ((strconvFormatMagAux base hb n).length - 1 - k) = k := by omega
    simpa only [hidx] using strconvFormatMagAux_getElem hb n k hk

private theorem strconvParseDigits_formatMagAux {base : Nat} (hb : 2 ≤ base) (hb16 : base ≤ 16)
    (n : Nat) :
    strconvParseDigits? base (strconvFormatMagAux base hb n).reverse 0 = some n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
      by_cases h0 : n = 0
      · subst h0; simp [strconvFormatMagAux, strconvParseDigits?]
      · have hlt : n / base < n := Nat.div_lt_self (Nat.pos_of_ne_zero h0) hb
        have hrec := ih (n / base) hlt
        conv => lhs; arg 2; arg 1; unfold strconvFormatMagAux
        simp only [h0, ↓reduceDIte, List.reverse_cons, strconvParseDigits_append, hrec]
        have hmod : n % base < base := Nat.mod_lt n (by omega)
        simp only [strconvParseDigits?, strconvDigit_char hmod (by omega), Option.some.injEq]
        rw [Nat.div_add_mod']

private theorem strconvParseDigits_formatMag {base n : Nat} (hb : 2 ≤ base) (hb16 : base ≤ 16) :
    strconvParseDigits? base (strconvFormatMag base n) 0 = some n := by
  unfold strconvFormatMag
  simp only [hb, ↓reduceDIte]
  by_cases h0 : n = 0
  · subst h0
    simp only [↓reduceIte]
    unfold strconvParseDigits?
    rw [strconvDigit_char (by omega) (by decide)]
    simp [strconvParseDigits?]
  · simp only [h0, ↓reduceIte]
    exact strconvParseDigits_formatMagAux hb hb16 n

theorem strconv_limit_iff (acc d limit base : Nat) (hb : 2 ≤ base) (hd : d < base) :
    limit < acc * base + d ↔ (limit / base < acc ∨ (acc = limit / base ∧ limit % base < d)) := by
  have hdiv : limit = (limit / base) * base + limit % base := by
    rw [Nat.mul_comm]; exact (Nat.div_add_mod limit base).symm
  have hmod : limit % base < base := Nat.mod_lt limit (by omega)
  by_cases hgt : limit / base < acc
  · have h1 : limit / base + 1 ≤ acc := hgt
    have h2 : (limit / base + 1) * base ≤ acc * base := Nat.mul_le_mul_right base h1
    rw [Nat.add_mul, Nat.one_mul] at h2
    constructor <;> intro _
    · exact Or.inl hgt
    · omega
  · by_cases heq : acc = limit / base
    · subst heq
      constructor <;> intro h
      · exact Or.inr ⟨rfl, by omega⟩
      · rcases h with h | ⟨_, h⟩
        · exact absurd h hgt
        · omega
    · have hlt : acc + 1 ≤ limit / base := by omega
      have h2 : (acc + 1) * base ≤ (limit / base) * base := Nat.mul_le_mul_right base hlt
      rw [Nat.add_mul, Nat.one_mul] at h2
      constructor <;> intro h
      · omega
      · rcases h with h | ⟨h, _⟩ <;> contradiction

private theorem strconvParseDigits_mono {base : Nat} (hb : 2 ≤ base) :
    ∀ (l : List UInt8) (a v : Nat),
      strconvParseDigits? base l a = some v → a ≤ v := by
  intro l
  induction l with
  | nil => intro a v h; simp only [strconvParseDigits?, Option.some.injEq] at h; omega
  | cons x xs ih =>
      intro a v h
      simp only [strconvParseDigits?] at h
      cases hx : strconvDigit? base x with
      | none => rw [hx] at h; cases h
      | some d =>
          rw [hx] at h
          have hrec := ih (a * base + d) v h
          have hgrow : a ≤ a * base + d := by
            calc a ≤ a * 2 := by omega
              _ ≤ a * base := Nat.mul_le_mul_left a hb
              _ ≤ a * base + d := Nat.le_add_right _ _
          exact Nat.le_trans hgrow hrec

private theorem strconvParseLimit_ok_iff_acc {base limit : Nat} (hb : 2 ≤ base) (bs : List UInt8)
    (acc v : Nat) (hacc : acc ≤ limit) :
    strconvParseLimitAux base limit bs acc = .ok v ↔
      strconvParseDigits? base bs acc = some v ∧ v ≤ limit := by
  induction bs generalizing acc with
  | nil =>
      dsimp only [strconvParseLimitAux, strconvParseDigits?]
      simp only [Option.some.injEq,
        StrconvParseResult.ok.injEq]
      constructor
      · intro h; exact ⟨h, h ▸ hacc⟩
      · intro ⟨h, _⟩; exact h
  | cons b tl ih =>
      dsimp only [strconvParseLimitAux, strconvParseDigits?]
      cases hd : strconvDigit? base b with
      | none =>
          simp only
          constructor
          · intro h; cases h
          · intro ⟨h, _⟩; cases h
      | some d =>
          dsimp only
          by_cases hovf : limit < acc * base + d
          · simp only [hovf, ↓reduceIte]
            constructor
            · intro h; cases h
            · intro ⟨hdig, hle⟩
              have := strconvParseDigits_mono hb tl (acc * base + d) v hdig
              omega
          · simp only [hovf, ↓reduceIte]
            exact ih (acc * base + d) (by omega)

theorem strconvParseLimit_ok_iff {base limit : Nat} (hb : 2 ≤ base) (bs : List UInt8)
    {v : Nat} :
    strconvParseLimitAux base limit bs 0 = .ok v ↔
      strconvParseDigits? base bs 0 = some v ∧ v ≤ limit :=
  strconvParseLimit_ok_iff_acc hb bs 0 v (Nat.zero_le _)

theorem strconvParseU_formatU {w : Nat} (_hw : 1 ≤ w) (v : BitVec w) {b : UInt8}
    (hb : strconvValidBase b = true) :
    strconvParseU w (strconvFormatMag b.toNat v.toNat) b = .ok v := by
  have hbnds := strconvValidBase_le hb
  have hfmt := strconvParseDigits_formatMag hbnds.1 hbnds.2 (n := v.toNat)
  have hpos : 0 < 2 ^ w := Nat.two_pow_pos w
  have hle : v.toNat ≤ 2 ^ w - 1 := by have := v.isLt; omega
  have hlim : strconvParseLimitAux b.toNat (2 ^ w - 1) (strconvFormatMag b.toNat v.toNat) 0 =
      .ok v.toNat := (strconvParseLimit_ok_iff hbnds.1 _).mpr ⟨hfmt, hle⟩
  unfold strconvParseU strconvParseMagPure
  have hne : (strconvFormatMag b.toNat v.toNat).isEmpty = false := by
    have hpos2 := strconvFormatMag_nonempty (n := v.toNat) hbnds.1
    cases h : strconvFormatMag b.toNat v.toNat with
    | nil => simp [h] at hpos2
    | cons _ _ => rfl
  simp only [hb, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.drop_zero, hne]
  rw [hlim]
  simp [BitVec.ofNat_toNat]

private theorem bv_two_pow_succ_sub {w : Nat} (hw : 1 ≤ w) :
    2 ^ w = 2 * 2 ^ (w - 1) := by
  conv => lhs; rw [show w = (w - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]

private theorem bv_toInt_neg_of_lt_zero {w : Nat} (hw : 1 ≤ w) (v : BitVec w)
    (hlt : v.toInt < 0) :
    (0#w - v).toNat = v.toInt.natAbs ∧ v.toInt.natAbs ≤ 2 ^ (w - 1) ∧ 1 ≤ v.toInt.natAbs ∧
      v.toInt = -(v.toInt.natAbs : Int) := by
  have hpow := bv_two_pow_succ_sub hw
  have hltBV := v.isLt
  have hge : 2 * v.toNat ≥ 2 ^ w := by
    rw [BitVec.toInt_eq_toNat_cond] at hlt
    split at hlt <;> omega
  have htoInt : v.toInt = (v.toNat : Int) - 2 ^ w := by
    rw [BitVec.toInt_eq_toNat_cond]
    simp [show ¬ 2 * v.toNat < 2 ^ w by omega]
  have hsub : (0#w - v).toNat = 2 ^ w - v.toNat := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.zero_mod]
    have hlt2 : 2 ^ w - v.toNat < 2 ^ w := by omega
    simp [Nat.mod_eq_of_lt hlt2]
  have hpowZ : (2 ^ w : Int) = 2 * (2 ^ (w - 1) : Nat) := by exact_mod_cast hpow
  rw [hpow] at hltBV hge hsub
  rw [hpowZ] at htoInt
  have hHpos : 0 < 2 ^ (w - 1) := Nat.two_pow_pos _
  generalize hHeq : (2 ^ (w - 1) : Nat) = H at *
  clear hHeq hpow hpowZ hlt hw
  omega

private theorem bv_ofNat_neg_toInt {w : Nat} (hw : 1 ≤ w) (mag : Nat)
    (hmag : mag ≤ 2 ^ (w - 1)) :
    (0#w - BitVec.ofNat w mag).toInt = -(mag : Int) := by
  have hpow := bv_two_pow_succ_sub hw
  have hpos : 0 < 2 ^ (w - 1) := Nat.two_pow_pos _
  have hltW : mag < 2 ^ w := by omega
  by_cases h0 : mag = 0
  · subst h0; simp
  · have hposM : 0 < mag := Nat.pos_of_ne_zero h0
    have hsub : (0#w - BitVec.ofNat w mag).toNat = 2 ^ w - mag := by
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.zero_mod,
        Nat.mod_eq_of_lt hltW, Nat.add_zero, Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.toInt_eq_toNat_cond, hsub]
    have hge : ¬ 2 * (2 ^ w - mag) < 2 ^ w := by omega
    simp only [hge, ↓reduceIte]
    omega

private theorem bv_toInt_nonneg_of_ge_zero {w : Nat} (hw : 1 ≤ w) (v : BitVec w)
    (hge : 0 ≤ v.toInt) :
    v.toNat = v.toInt.toNat ∧ v.toNat ≤ 2 ^ (w - 1) - 1 ∧
      v = BitVec.ofNat w v.toNat := by
  have hpow := bv_two_pow_succ_sub hw
  have hpos : 0 < 2 ^ (w - 1) := Nat.two_pow_pos _
  have hltBV := v.isLt
  have hlt2 : 2 * v.toNat < 2 ^ w := by
    rw [BitVec.toInt_eq_toNat_cond] at hge
    split at hge <;> omega
  have htoInt : v.toInt = (v.toNat : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]; simp [hlt2]
  generalize hHeq : (2 ^ (w - 1) : Nat) = H at *
  refine ⟨by omega, by omega, by simp⟩

private theorem strconvFormatMag_head_ne_45 {base n : Nat} (hb : 2 ≤ base) (hb16 : base ≤ 16) :
    (strconvFormatMag base n).head? ≠ some 45 ∧ (strconvFormatMag base n).head? ≠ some 43 := by
  have hok := strconvParseDigits_formatMag hb hb16 (n := n)
  cases h : strconvFormatMag base n with
  | nil => simp
  | cons b tl =>
      rw [h] at hok
      simp only [List.head?_cons, Option.some.injEq, ne_eq]
      simp only [strconvParseDigits?] at hok
      cases hd : strconvDigit? base b with
      | none => rw [hd] at hok; cases hok
      | some d =>
          constructor <;> intro heq <;> subst heq <;> simp [strconvDigit?] at hd

theorem strconvParseI_formatI {w : Nat} (hw : 1 ≤ w) (v : BitVec w) {base : UInt8}
    (hb : strconvValidBase base = true) :
    strconvParseI w
      (strconvFormatMagSigned (decide (v.toInt < 0)) base.toNat v.toInt.natAbs) base =
      .ok v := by
  have hbnds := strconvValidBase_le hb
  unfold strconvParseI
  simp only [hb, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  by_cases hneg : v.toInt < 0
  · obtain ⟨_, hle, _, hEqInt⟩ := bv_toInt_neg_of_lt_zero hw v hneg
    have hdec : decide (v.toInt < 0) = true := decide_eq_true hneg
    simp only [hdec, ↓reduceIte, strconvFormatMagSigned]
    have hfmt := strconvParseDigits_formatMag hbnds.1 hbnds.2 (n := v.toInt.natAbs)
    have hlim : strconvParseLimitAux base.toNat (2 ^ (w - 1))
        (strconvFormatMag base.toNat v.toInt.natAbs) 0 = .ok v.toInt.natAbs :=
      (strconvParseLimit_ok_iff hbnds.1 _).mpr ⟨hfmt, hle⟩
    have hne : (strconvFormatMag base.toNat v.toInt.natAbs).isEmpty = false := by
      have hpos2 := strconvFormatMag_nonempty (n := v.toInt.natAbs) hbnds.1
      cases h : strconvFormatMag base.toNat v.toInt.natAbs with
      | nil => simp [h] at hpos2
      | cons _ _ => rfl
    simp only [beq_self_eq_true, ↓reduceIte, strconvParseMagPure, hb, Bool.not_true,
      Bool.false_eq_true, List.drop_succ_cons, List.drop_zero, hne]
    rw [hlim]
    dsimp only
    congr 1
    apply BitVec.eq_of_toInt_eq
    rw [bv_ofNat_neg_toInt hw _ hle]
    exact hEqInt.symm
  · obtain ⟨hNat, hle, _⟩ := bv_toInt_nonneg_of_ge_zero hw v (Int.not_lt.mp hneg)
    have hdec : decide (v.toInt < 0) = false := decide_eq_false hneg
    have hAbs : v.toInt.natAbs = v.toNat := by omega
    simp only [hdec, Bool.false_eq_true, ↓reduceIte, strconvFormatMagSigned, hAbs]
    have hfmt := strconvParseDigits_formatMag hbnds.1 hbnds.2 (n := v.toNat)
    have hlim : strconvParseLimitAux base.toNat (2 ^ (w - 1) - 1)
        (strconvFormatMag base.toNat v.toNat) 0 = .ok v.toNat :=
      (strconvParseLimit_ok_iff hbnds.1 _).mpr ⟨hfmt, hle⟩
    have hhead := strconvFormatMag_head_ne_45 hbnds.1 hbnds.2 (n := v.toNat)
    have hne := strconvFormatMag_nonempty (n := v.toNat) hbnds.1
    cases hlist : strconvFormatMag base.toNat v.toNat with
    | nil => simp [hlist] at hne
    | cons b0 rest =>
        rw [hlist] at hhead hlim
        have hb45 : (b0 == 45) = false := beq_false_of_ne (by simpa using hhead.1)
        have hb43 : (b0 == 43) = false := beq_false_of_ne (by simpa using hhead.2)
        dsimp only [strconvParseMagPure]
        rw [hb45, hb43]
        simp only [Bool.false_eq_true, ↓reduceIte, hb, Bool.not_true, List.drop_zero,
          List.isEmpty_cons]
        rw [hlim]
        simp [BitVec.ofNat_toNat]

private theorem list_snoc_ind {α : Type} (P : List α → Prop)
    (hnil : P []) (hsnoc : ∀ xs x, P xs → P (xs ++ [x])) (l : List α) : P l := by
  induction hn : l.length generalizing l with
  | zero =>
      have : l = [] := List.eq_nil_of_length_eq_zero hn
      subst this; exact hnil
  | succ n ih =>
      have hdrop : l.drop n = [l[n]'(by omega)] := by
        rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_nil_of_le (by omega)]
      rw [← List.take_append_drop n l, hdrop]
      exact hsnoc _ _ (ih (l.take n) (by simp [List.length_take, hn]))

private theorem strconvIsCanonDigit_eq {base : Nat} {c : UInt8}
    (h : strconvIsCanonDigit base c = true) :
    ∃ d, strconvDigit? base c = some d ∧ strconvDigitChar d = c := by
  unfold strconvIsCanonDigit at h
  cases hd : strconvDigit? base c with
  | none => rw [hd] at h; cases h
  | some d => rw [hd] at h; exact ⟨d, rfl, by simpa using h⟩

theorem strconvFormatMagAux_ne {base : Nat} (hb : 2 ≤ base) {n : Nat} (hn : n ≠ 0) :
    strconvFormatMagAux base hb n =
      strconvDigitChar (n % base) :: strconvFormatMagAux base hb (n / base) := by
  conv => lhs; unfold strconvFormatMagAux
  simp [hn]

private theorem strconvFormatMag_of_canonical {base : Nat} (hb : 2 ≤ base) (hb16 : base ≤ 16)
    (bs : List UInt8) (n : Nat) (hcan : strconvIsCanonicalMag base bs = true)
    (hp : strconvParseDigits? base bs 0 = some n) :
    strconvFormatMag base n = bs := by
  suffices h : ∀ (l : List UInt8) (m : Nat),
      strconvIsCanonicalMag base l = true → strconvParseDigits? base l 0 = some m →
      strconvFormatMag base m = l from h bs n hcan hp
  intro l
  refine list_snoc_ind (fun l => ∀ m,
      strconvIsCanonicalMag base l = true → strconvParseDigits? base l 0 = some m →
      strconvFormatMag base m = l)
    (fun _ hcan _ => by simp [strconvIsCanonicalMag] at hcan) ?_ l
  intro xs b ih m hcan hp
  rw [strconvParseDigits_append] at hp
  cases xs with
  | nil =>
      simp only [List.nil_append, strconvIsCanonicalMag] at hcan
      obtain ⟨d, hd, hch⟩ := strconvIsCanonDigit_eq hcan
      simp only [strconvParseDigits?, hd, Nat.zero_mul, Nat.zero_add, Option.some.injEq] at hp
      subst hp; subst hch
      have hdig := strconvDigit_lt hd
      by_cases h0 : d = 0
      · subst h0; unfold strconvFormatMag; simp [hb, strconvDigitChar]
      · unfold strconvFormatMag
        simp only [hb, ↓reduceDIte, h0, ↓reduceIte]
        rw [strconvFormatMagAux_ne hb h0, Nat.div_eq_of_lt hdig.1, Nat.mod_eq_of_lt hdig.1]
        simp [strconvFormatMagAux]
  | cons x0 xs' =>
      have hx0 : ∃ d0, strconvDigit? base x0 = some d0 ∧ strconvDigitChar d0 = x0 ∧
          0 < d0 := by
        cases hxs : xs' with
        | nil =>
            rw [hxs] at hcan
            simp only [List.cons_append, List.nil_append, strconvIsCanonicalMag] at hcan
            cases hd0 : strconvDigit? base x0 with
            | none => rw [hd0] at hcan; cases hcan
            | some d0 =>
                rw [hd0] at hcan
                simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hcan
                exact ⟨d0, rfl, by simpa using hcan.1.1, of_decide_eq_true hcan.1.2⟩
        | cons x1 xs'' =>
            rw [hxs] at hcan
            simp only [List.cons_append, strconvIsCanonicalMag] at hcan
            cases hd0 : strconvDigit? base x0 with
            | none => rw [hd0] at hcan; cases hcan
            | some d0 =>
                rw [hd0] at hcan
                simp only [Bool.and_eq_true] at hcan
                exact ⟨d0, rfl, by simpa using hcan.1.1, of_decide_eq_true hcan.1.2⟩
      obtain ⟨d0, hd0, hch0, hd0Pos⟩ := hx0
      have hallCan : ∀ c ∈ xs' ++ [b], strconvIsCanonDigit base c = true := by
        cases hxs : xs' with
        | nil =>
            have hcan' := hcan
            rw [hxs] at hcan'
            simp only [List.cons_append, List.nil_append, strconvIsCanonicalMag, hd0,
              List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hcan'
            intro c hc
            simp only [List.nil_append, List.mem_singleton] at hc
            subst hc
            exact hcan'.2
        | cons x1 xs'' =>
            have hcan' := hcan
            rw [hxs] at hcan'
            simp only [List.cons_append, strconvIsCanonicalMag, hd0, Bool.and_eq_true] at hcan'
            intro c hc
            have hmem : c ∈ x1 :: (xs'' ++ [b]) := by
              rw [List.cons_append] at hc; exact hc
            exact List.all_eq_true.mp hcan'.2 c hmem
      have hcanPref : strconvIsCanonicalMag base (x0 :: xs') = true := by
        cases hxs : xs' with
        | nil =>
            simp only [strconvIsCanonicalMag, strconvIsCanonDigit, hd0, hch0, beq_self_eq_true]
        | cons x1 xs'' =>
            simp only [strconvIsCanonicalMag, hd0, hch0, beq_self_eq_true, decide_eq_true hd0Pos,
              Bool.true_and, List.all_eq_true]
            intro c hc
            exact hallCan c (by rw [hxs]; exact List.mem_append_left _ hc)
      have hposPref : ∃ q0, strconvParseDigits? base (x0 :: xs') 0 = some q0 ∧ 0 < q0 := by
        have hrest : ∀ l a, (∀ c ∈ l, strconvIsCanonDigit base c = true) →
            ∃ r, strconvParseDigits? base l a = some r ∧ a ≤ r := by
          intro l
          induction l with
          | nil => intro a _; exact ⟨a, rfl, Nat.le_refl _⟩
          | cons y ys ihy =>
              intro a hy
              obtain ⟨dy, hdy, _⟩ := strconvIsCanonDigit_eq (hy y (by simp))
              obtain ⟨r, hr, hle⟩ := ihy (a * base + dy) (fun z hz => hy z (by simp [hz]))
              have hgrow : a ≤ a * base + dy := by
                calc a ≤ a * 2 := by omega
                  _ ≤ a * base := Nat.mul_le_mul_left a hb
                  _ ≤ a * base + dy := Nat.le_add_right _ _
              exact ⟨r, by simp [strconvParseDigits?, hdy, hr], Nat.le_trans hgrow hle⟩
        obtain ⟨r, hr, hle⟩ :=
          hrest xs' d0 (fun c hc => hallCan c (List.mem_append_left _ hc))
        exact ⟨r, by simp [strconvParseDigits?, hd0, hr], by omega⟩
      obtain ⟨q0, hq0, hqPos⟩ := hposPref
      rw [hq0] at hp
      obtain ⟨d, hdb, hchB⟩ := strconvIsCanonDigit_eq (hallCan b (by simp))
      simp only [strconvParseDigits?, hdb, Option.some.injEq] at hp
      subst hp
      have hdigB := strconvDigit_lt hdb
      have ihPref := ih q0 hcanPref hq0
      have hmPos : q0 * base + d ≠ 0 := by
        have : 0 < q0 * base := Nat.mul_pos hqPos (by omega)
        omega
      have hqNz : q0 ≠ 0 := by omega
      unfold strconvFormatMag at ihPref ⊢
      simp only [hb, ↓reduceDIte, hmPos, ↓reduceIte, hqNz] at ihPref ⊢
      rw [strconvFormatMagAux_ne hb hmPos]
      have hdiv : (q0 * base + d) / base = q0 := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega),
          Nat.div_eq_of_lt hdigB.1, Nat.zero_add]
      have hmod : (q0 * base + d) % base = d := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hdigB.1]
      rw [hdiv, hmod, hchB, List.reverse_cons, ihPref]

private theorem strconvFormatU_of_parseU {w : Nat} (_hw : 1 ≤ w) (bs : List UInt8) {base : UInt8}
    {v : BitVec w} (hcan : strconvIsCanonicalMag base.toNat bs = true)
    (hp : strconvParseU w bs base = .ok v) :
    strconvFormatMag base.toNat v.toNat = bs := by
  unfold strconvParseU strconvParseMagPure at hp
  by_cases hb : strconvValidBase base = true
  · simp only [hb, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.drop_zero] at hp
    have hbnds := strconvValidBase_le hb
    cases hne : bs.isEmpty with
    | true => simp [hne] at hp
    | false =>
        simp only [hne, Bool.false_eq_true, ↓reduceIte] at hp
        cases hlim : strconvParseLimitAux base.toNat (2 ^ w - 1) bs 0 with
        | invalid => rw [hlim] at hp; cases hp
        | overflow => rw [hlim] at hp; cases hp
        | ok val =>
            rw [hlim] at hp
            simp only [StrconvParseResult.ok.injEq] at hp
            subst hp
            obtain ⟨hdig, hle⟩ := (strconvParseLimit_ok_iff hbnds.1 bs).mp hlim
            have hpowPos : 0 < 2 ^ w := Nat.two_pow_pos w
            have hlt : val < 2 ^ w := by omega
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
            exact strconvFormatMag_of_canonical hbnds.1 hbnds.2 bs val hcan hdig
  · simp [hb] at hp

private theorem strconvFormatI_of_parseI {w : Nat} (hw : 1 ≤ w) (bs : List UInt8) {base : UInt8}
    {v : BitVec w} (hcan : strconvIsCanonicalSigned base.toNat bs = true)
    (hp : strconvParseI w bs base = .ok v) :
    strconvFormatMagSigned (decide (v.toInt < 0)) base.toNat v.toInt.natAbs = bs := by
  unfold strconvParseI at hp
  by_cases hb : strconvValidBase base = true
  · have hbnds := strconvValidBase_le hb
    simp only [hb, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hp
    cases bs with
    | nil => cases hp
    | cons b0 rest =>
        by_cases h45 : b0 = 45
        · subst h45
          simp only [beq_self_eq_true, ↓reduceIte] at hp
          simp only [strconvIsCanonicalSigned] at hcan
          have hcanRest : strconvIsCanonicalMag base.toNat rest = true := by
            rcases rest with _ | ⟨r0, rs⟩
            · simp [strconvIsCanonicalMag] at hcan
            · rcases rs with _ | ⟨r1, rs'⟩
              · by_cases hr0 : r0 = 48
                · subst hr0; simp at hcan
                · simp [hr0] at hcan; exact hcan
              · split at hcan
                · contradiction
                · exact hcan
          have hnzRest : rest ≠ [48] := by
            intro hr; subst hr; simp at hcan
          simp only [strconvParseMagPure, hb, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            List.drop_succ_cons, List.drop_zero] at hp
          cases hne : rest.isEmpty with
          | true => simp [hne] at hp
          | false =>
              simp only [hne, Bool.false_eq_true, ↓reduceIte] at hp
              cases hlim : strconvParseLimitAux base.toNat (2 ^ (w - 1)) rest 0 with
              | invalid => rw [hlim] at hp; cases hp
              | overflow => rw [hlim] at hp; cases hp
              | ok mag =>
                  rw [hlim] at hp
                  dsimp only at hp
                  simp only [StrconvParseResult.ok.injEq] at hp
                  subst hp
                  obtain ⟨hdig, hle⟩ := (strconvParseLimit_ok_iff hbnds.1 rest).mp hlim
                  have hfmt := strconvFormatMag_of_canonical hbnds.1 hbnds.2 rest mag hcanRest hdig
                  have hmagPos : 0 < mag := by
                    by_cases hm0 : mag = 0
                    · subst hm0
                      unfold strconvFormatMag at hfmt
                      simp only [hbnds.1, ↓reduceDIte, ↓reduceIte] at hfmt
                      exact absurd hfmt.symm hnzRest
                    · omega
                  have htoInt := bv_ofNat_neg_toInt hw mag hle
                  have hltZ : (0#w - BitVec.ofNat w mag).toInt < 0 := by omega
                  have habs : (0#w - BitVec.ofNat w mag).toInt.natAbs = mag := by omega
                  simp only [decide_eq_true hltZ, ↓reduceIte, strconvFormatMagSigned, habs, hfmt]
        · have hb45 : (b0 == 45) = false := beq_false_of_ne h45
          have hb43 : b0 ≠ 43 := by
            intro h43
            subst h43
            unfold strconvIsCanonicalSigned at hcan
            cases rest <;>
              simp [strconvIsCanonicalMag, strconvIsCanonDigit, strconvDigit?] at hcan
          have hcanPos : strconvIsCanonicalMag base.toNat (b0 :: rest) = true := by
            unfold strconvIsCanonicalSigned at hcan
            split at hcan
            · next heq =>
                simp only [List.cons.injEq] at heq
                exact absurd heq.1 h45
            · exact hcan
          dsimp only at hp
          rw [hb45, beq_false_of_ne hb43] at hp
          simp only [Bool.false_eq_true, ↓reduceIte, strconvParseMagPure, hb, Bool.not_true,
            List.drop_zero, List.isEmpty_cons] at hp
          cases hlim : strconvParseLimitAux base.toNat (2 ^ (w - 1) - 1) (b0 :: rest) 0 with
          | invalid => rw [hlim] at hp; cases hp
          | overflow => rw [hlim] at hp; cases hp
          | ok mag =>
              rw [hlim] at hp
              dsimp only at hp
              simp only [StrconvParseResult.ok.injEq] at hp
              subst hp
              obtain ⟨hdig, hle⟩ := (strconvParseLimit_ok_iff hbnds.1 (b0 :: rest)).mp hlim
              have hpow := bv_two_pow_succ_sub hw
              have hpos : 0 < 2 ^ (w - 1) := Nat.two_pow_pos _
              have hltW : mag < 2 ^ w := by omega
              have hfmt :=
                strconvFormatMag_of_canonical hbnds.1 hbnds.2 (b0 :: rest) mag hcanPos hdig
              have htoInt : (BitVec.ofNat w mag).toInt = (mag : Int) := by
                rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hltW]
                have hltHalf : 2 * mag < 2 ^ w := by omega
                simp [hltHalf]
              have hge0 : ¬ (BitVec.ofNat w mag).toInt < 0 := by omega
              have habs : (BitVec.ofNat w mag).toInt.natAbs = mag := by omega
              simp only [decide_eq_false hge0, Bool.false_eq_true, ↓reduceIte,
                strconvFormatMagSigned, habs, hfmt]
  · simp [hb] at hp

/-! ## 3. Branchless Arithmetic Digit Codecs & Hare Core AST (`strconvMod`) -/

/-- Tagged return types for `strconv` functions (`≤ 3` GPR return registers). -/
abbrev StrconvU64RetTy : HareTy := .tagged [.u64, errInvalid, errOverflow]
abbrev StrconvI64RetTy : HareTy := .tagged [.i64, errInvalid, errOverflow]
abbrev StrconvU32RetTy : HareTy := .tagged [.u32, errInvalid, errOverflow]
abbrev StrconvI32RetTy : HareTy := .tagged [.i32, errInvalid, errOverflow]
abbrev StrconvFmtRetTy : HareTy := .tagged [.size, errInvalid, errTruncated]

/-- Supported-base boolean expression `base == 2 || base == 8 || base == 10 || base == 16`. -/
def strconvValidBaseExpr {V L F retTy} (base : V .u8) : Expr V L F retTy .bool :=
  (.var base ==ₕ u8 2#8) ||ₕ (.var base ==ₕ u8 8#8) ||ₕ
    (.var base ==ₕ u8 10#8) ||ₕ (.var base ==ₕ u8 16#8)

/-- Branchless constant-time digit parser returning `u16`: `(ok << 8) | digitVal`. -/
def strconvDigitPackedExpr {V L F retTy} (base c : V .u8) : Expr V L F retTy .u16 :=
  letₕ x := .cast (.intCast .u8 .u16) (.var c);
  letₕ xLo := Builders.bitOr (.var x) (u16 0x20#16);
  letₕ mDig :=
    Builders.bitAnd
      ((Builders.bitAnd (u16 47#16 -ₕ .var x) (.var x -ₕ u16 58#16)) >>ₕ u32 15#32)
      (u16 1#16);
  letₕ mHex :=
    Builders.bitAnd
      ((Builders.bitAnd (u16 96#16 -ₕ .var xLo) (.var xLo -ₕ u16 103#16)) >>ₕ u32 15#32)
      (u16 1#16);
  letₕ inSet := Builders.bitOr (.var mDig) (.var mHex);
  letₕ dVal :=
    Builders.bitOr
      (Builders.bitAnd (u16 0#16 -ₕ .var mDig) (.var x -ₕ u16 48#16))
      (Builders.bitAnd (u16 0#16 -ₕ .var mHex) (.var xLo -ₕ u16 87#16));
  letₕ b16 := .cast (.intCast .u8 .u16) (.var base);
  letₕ mLt := Builders.bitAnd ((.var dVal -ₕ .var b16) >>ₕ u32 15#32) (u16 1#16);
  letₕ ok := Builders.bitAnd (.var inSet) (.var mLt);
  Builders.bitOr (.var ok <<ₕ u32 8#32) (Builders.bitAnd (.var dVal) (u16 0x0f#16))

/-- Formatting digit loop shared across unsigned/signed `strconv_fmt_mag`. -/
def strconvFmtLoopExpr {V L : HareTy → Type} {F : List HareTy → HareTy → Type} {retTy : HareTy}
    (dst : V (.slice .u8)) (mag : V .u64) (need nDigs : V .size) (base64 : V .u64) :
    Expr V L F retTy StrconvFmtRetTy :=
  Expr.forWhile
    (.mkTuple (.cons (size 0#64) (.cons (.var mag) .nil)))
    (fun st => .projTuple .here (.var st) <ₕ .var nDigs)
    (fun cont _ st =>
      letₕ k := .projTuple .here (.var st);
      letₕ cur := .projTuple (.there .here) (.var st);
      letₕ d8 := .cast (.intCast .u64 .u8) (Builders.rem (.var cur) (.var base64));
      letₕ over9 := (Builders.bitAnd (.var d8) (u8 0x0f#8) +ₕ u8 6#8) >>ₕ u32 4#32;
      letₕ adj := Builders.bitAnd (u8 0#8 -ₕ .var over9) (u8 39#8);
      letₕ ch := Builders.bitAnd (.var d8) (u8 0x0f#8) +ₕ u8 48#8 +ₕ .var adj;
      letₕ wIdx := (.var need -ₕ size 1#64) -ₕ .var k;
      .sliceStore (.var dst) (.var wIdx) (.var ch) ;ₕ
      .jump cont
        (.mkTuple (.cons (.var k +ₕ size 1#64)
          (.cons (Builders.div (.var cur) (.var base64)) .nil))))
    (fun _ => .mkTagged .here (.var need))

/-- Shared `strconv_parse_mag(s, start, base, limit)` core (`≤ 6` GPR args, `0` signed UB). -/
def strconvParseMagBody {V L F} (fDig : F [.u8, .u8] .u16)
    (s : V (.slice .u8)) (start : V .size) (base : V .u8) (limit : V .u64) :
    Expr V L F StrconvU64RetTy StrconvU64RetTy :=
  ifₕ !ₕ (strconvValidBaseExpr base) thenₕ
    .mkTagged (.there .here) (.const (t := errInvalid) ())
  elseₕ ifₕ (.sliceLen (.var s) <=ₕ .var start) thenₕ
    .mkTagged (.there .here) (.const (t := errInvalid) ())
  elseₕ
    letₕ base64 := .cast (.intCast .u8 .u64) (.var base);
    letₕ qLim := Builders.div (.var limit) (.var base64);
    letₕ rLim := Builders.rem (.var limit) (.var base64);
    Expr.forWhile
      (.mkTuple (.cons (.var start) (.cons (u64 0#64) .nil)))
      (fun st => .projTuple .here (.var st) <ₕ .sliceLen (.var s))
      (fun cont brk st =>
        letₕ pos := .projTuple .here (.var st);
        letₕ acc := .projTuple (.there .here) (.var st);
        letₕ ch := .sliceIndex (.var s) (.var pos);
        letₕ pk := Builders.call2 fDig (.var base) (.var ch);
        ifₕ ((.var pk >>ₕ u32 8#32) ==ₕ u16 0#16) thenₕ
          .jump brk (.mkTagged (.there .here) (.const (t := errInvalid) ()))
        elseₕ
          letₕ d := .cast (.intCast .u16 .u64) (Builders.bitAnd (.var pk) (u16 0x0f#16));
          ifₕ ((.var acc >ₕ .var qLim) ||ₕ
              ((.var acc ==ₕ .var qLim) &&ₕ (.var d >ₕ .var rLim))) thenₕ
            .jump brk (.mkTagged (.there (.there .here)) (.const (t := errOverflow) ()))
          elseₕ
            .jump cont
              (.mkTuple (.cons (.var pos +ₕ size 1#64)
                (.cons ((.var acc *ₕ .var base64) +ₕ .var d) .nil))))
      (fun st => .mkTagged .here (.projTuple (.there .here) (.var st)))

/-- Shared `strconv_fmt_mag(dst, mag, isNeg, base)` core writing canonical lowercase ASCII digits
backwards (`≤ 6` GPR args, `0` temporary allocations, `A := False`). -/
def strconvFmtMagBody {V L F}
    (dst : V (.slice .u8)) (mag : V .u64) (isNeg : V .u8) (base : V .u8) :
    Expr V L F StrconvFmtRetTy StrconvFmtRetTy :=
  ifₕ !ₕ (strconvValidBaseExpr base) thenₕ
    .mkTagged (.there .here) (.const (t := errInvalid) ())
  elseₕ
    letₕ base64 := .cast (.intCast .u8 .u64) (.var base);
    letₕ nDigs :=
      Expr.forWhile
        (.mkTuple (.cons (Builders.div (.var mag) (.var base64)) (.cons (size 1#64) .nil)))
        (fun st => .projTuple .here (.var st) >ₕ u64 0#64)
        (fun cont _ st =>
          letₕ t := .projTuple .here (.var st);
          letₕ c := .projTuple (.there .here) (.var st);
          .jump cont
            (.mkTuple (.cons (Builders.div (.var t) (.var base64))
              (.cons (.var c +ₕ size 1#64) .nil))))
        (fun st => .projTuple (.there .here) (.var st));
    letₕ pfx :=
      ifₕ (.var isNeg !=ₕ u8 0#8) thenₕ size 1#64
      elseₕ (size 0#64 : Expr V L F StrconvFmtRetTy .size);
    letₕ need := .var pfx +ₕ .var nDigs;
    ifₕ (.sliceLen (.var dst) <ₕ .var need) thenₕ
      .mkTagged (.there (.there .here)) (.const (t := errTruncated) ())
    elseₕ
      (ifₕ (.var isNeg !=ₕ u8 0#8) thenₕ .sliceStore (.var dst) (size 0#64) (u8 45#8)
        elseₕ Expr.voidLit) ;ₕ
      strconvFmtLoopExpr dst mag need nDigs base64

/-- Helper calling 4-arg function (`call4` not in `Builders`). -/
abbrev strconvCall4 {V L F retTy a b c d r} (f : F [a, b, c, d] r)
    (ea : Expr V L F retTy a) (eb : Expr V L F retTy b)
    (ec : Expr V L F retTy c) (ed : Expr V L F retTy d) : Expr V L F retTy r :=
  .call f (.cons ea (.cons eb (.cons ec (.cons ed .nil))))

/-- Shared `strconv_stoi64(s, base)` body dispatching optional `-`/`+` onto `fParseMag`. -/
def strconvStoi64Body {V L F}
    (fParseMag : F [.slice .u8, .size, .u8, .u64] StrconvU64RetTy)
    (s : V (.slice .u8)) (base : V .u8) :
    Expr V L F StrconvI64RetTy StrconvI64RetTy :=
  ifₕ !ₕ (strconvValidBaseExpr base) thenₕ
    .mkTagged (.there .here) (.const (t := errInvalid) ())
  elseₕ ifₕ (.sliceLen (.var s) ==ₕ size 0#64) thenₕ
    .mkTagged (.there .here) (.const (t := errInvalid) ())
  elseₕ
    letₕ b0 := .sliceIndex (.var s) (size 0#64);
    ifₕ (.var b0 ==ₕ u8 45#8) thenₕ
      letₕ res := strconvCall4 fParseMag (.var s) (size 1#64) (.var base)
        (u64 0x8000000000000000#64);
      .match_ (.var res)
        (.cons (fun m => .mkTagged .here (.cast (.intCast .u64 .i64) (u64 0#64 -ₕ .var m)))
        (.cons (fun _ => .mkTagged (.there .here) (.const (t := errInvalid) ()))
        (.cons (fun _ => .mkTagged (.there (.there .here)) (.const (t := errOverflow) ()))
        .nil)))
    elseₕ
      letₕ start :=
        ifₕ (.var b0 ==ₕ u8 43#8) thenₕ size 1#64 elseₕ
          (size 0#64 : Expr V L F StrconvI64RetTy .size);
      letₕ res := strconvCall4 fParseMag (.var s) (.var start) (.var base)
        (u64 0x7FFFFFFFFFFFFFFF#64);
      .match_ (.var res)
        (.cons (fun m => .mkTagged .here (.cast (.intCast .u64 .i64) (.var m)))
        (.cons (fun _ => .mkTagged (.there .here) (.const (t := errInvalid) ()))
        (.cons (fun _ => .mkTagged (.there (.there .here)) (.const (t := errOverflow) ()))
        .nil)))

/-- Shared `strconv_stou32(s, base)` body calling `fParseMag` with `UINT32_MAX`. -/
def strconvStou32Body {V L F}
    (fParseMag : F [.slice .u8, .size, .u8, .u64] StrconvU64RetTy)
    (s : V (.slice .u8)) (base : V .u8) :
    Expr V L F StrconvU32RetTy StrconvU32RetTy :=
  letₕ res := strconvCall4 fParseMag (.var s) (size 0#64) (.var base) (u64 0xFFFFFFFF#64);
  .match_ (.var res)
    (.cons (fun m => .mkTagged .here (.cast (.intCast .u64 .u32) (.var m)))
    (.cons (fun _ => .mkTagged (.there .here) (.const (t := errInvalid) ()))
    (.cons (fun _ => .mkTagged (.there (.there .here)) (.const (t := errOverflow) ()))
    .nil)))

/-- Shared `strconv_stoi32(s, base)` body dispatching optional `-`/`+` onto `fParseMag`. -/
def strconvStoi32Body {V L F}
    (fParseMag : F [.slice .u8, .size, .u8, .u64] StrconvU64RetTy)
    (s : V (.slice .u8)) (base : V .u8) :
    Expr V L F StrconvI32RetTy StrconvI32RetTy :=
  ifₕ !ₕ (strconvValidBaseExpr base) thenₕ
    .mkTagged (.there .here) (.const (t := errInvalid) ())
  elseₕ ifₕ (.sliceLen (.var s) ==ₕ size 0#64) thenₕ
    .mkTagged (.there .here) (.const (t := errInvalid) ())
  elseₕ
    letₕ b0 := .sliceIndex (.var s) (size 0#64);
    ifₕ (.var b0 ==ₕ u8 45#8) thenₕ
      letₕ res := strconvCall4 fParseMag (.var s) (size 1#64) (.var base) (u64 0x80000000#64);
      .match_ (.var res)
        (.cons (fun m =>
          letₕ m32 := .cast (.intCast .u64 .u32) (.var m);
          .mkTagged .here (.cast (.intCast .u32 .i32) (u32 0#32 -ₕ .var m32)))
        (.cons (fun _ => .mkTagged (.there .here) (.const (t := errInvalid) ()))
        (.cons (fun _ => .mkTagged (.there (.there .here)) (.const (t := errOverflow) ()))
        .nil)))
    elseₕ
      letₕ start :=
        ifₕ (.var b0 ==ₕ u8 43#8) thenₕ size 1#64 elseₕ
          (size 0#64 : Expr V L F StrconvI32RetTy .size);
      letₕ res := strconvCall4 fParseMag (.var s) (.var start) (.var base) (u64 0x7FFFFFFF#64);
      .match_ (.var res)
        (.cons (fun m =>
          .mkTagged .here (.cast (.intCast .u32 .i32) (.cast (.intCast .u64 .u32) (.var m))))
        (.cons (fun _ => .mkTagged (.there .here) (.const (t := errInvalid) ()))
        (.cons (fun _ => .mkTagged (.there (.there .here)) (.const (t := errOverflow) ()))
        .nil)))

/-- Format `i64` in base `base ∈ {2, 8, 10, 16}` via `strconv_fmt_mag`. -/
def strconvI64tosBody {V L F}
    (fFmtMag : F [.slice .u8, .u64, .u8, .u8] StrconvFmtRetTy)
    (dst : V (.slice .u8)) (v : V .i64) (base : V .u8) :
    Expr V L F StrconvFmtRetTy StrconvFmtRetTy :=
  ifₕ (.var v <ₕ Builders.i64 0#64) thenₕ
    letₕ mag := u64 0#64 -ₕ .cast (.intCast .i64 .u64) (.var v);
    strconvCall4 fFmtMag (.var dst) (.var mag) (u8 1#8) (.var base)
  elseₕ
    letₕ mag := .cast (.intCast .i64 .u64) (.var v);
    strconvCall4 fFmtMag (.var dst) (.var mag) (u8 0#8) (.var base)

/-- Format `i32` in base `base ∈ {2, 8, 10, 16}` via `strconv_fmt_mag`. -/
def strconvI32tosBody {V L F}
    (fFmtMag : F [.slice .u8, .u64, .u8, .u8] StrconvFmtRetTy)
    (dst : V (.slice .u8)) (v : V .i32) (base : V .u8) :
    Expr V L F StrconvFmtRetTy StrconvFmtRetTy :=
  ifₕ (.var v <ₕ Builders.i32 0#32) thenₕ
    letₕ mag32 := u32 0#32 -ₕ .cast (.intCast .i32 .u32) (.var v);
    letₕ mag := .cast (.intCast .u32 .u64) (.var mag32);
    strconvCall4 fFmtMag (.var dst) (.var mag) (u8 1#8) (.var base)
  elseₕ
    letₕ mag := .cast (.intCast .u32 .u64) (.cast (.intCast .i32 .u32) (.var v));
    strconvCall4 fFmtMag (.var dst) (.var mag) (u8 0#8) (.var base)

/-- Export signature list for `strconvMod`. -/
abbrev strconvExports : List FnSig :=
  [ ([.slice .u8, .u8], StrconvU64RetTy)
  , ([.slice .u8, .u8], StrconvI64RetTy)
  , ([.slice .u8, .u8], StrconvU32RetTy)
  , ([.slice .u8, .u8], StrconvI32RetTy)
  , ([.slice .u8, .u64, .u8], StrconvFmtRetTy)
  , ([.slice .u8, .i64, .u8], StrconvFmtRetTy)
  , ([.slice .u8, .u32, .u8], StrconvFmtRetTy)
  , ([.slice .u8, .i32, .u8], StrconvFmtRetTy)
  ]

/-- Verified Hare `strconv` integer core module (`stou64`, `stoi64`, `stou32`, `stoi32`,
`u64tos`, `i64tos`, `u32tos`, `i32tos`). -/
def strconvMod : ClosedModule strconvExports :=
  fun _ _ _ =>
    .letFn (as := [.u8, .u8]) (r := .u16) "strconv_digit"
      (fun (base, c, ()) => strconvDigitPackedExpr base c) fun fDig =>
    .letFn (as := [.slice .u8, .size, .u8, .u64]) (r := StrconvU64RetTy) "strconv_parse_mag"
      (fun (s, start, base, limit, ()) => strconvParseMagBody fDig s start base limit)
      fun fParseMag =>
    .letFn (as := [.slice .u8, .u64, .u8, .u8]) (r := StrconvFmtRetTy) "strconv_fmt_mag"
      (fun (dst, mag, isNeg, base, ()) => strconvFmtMagBody dst mag isNeg base)
      fun fFmtMag =>
    .letFn (as := [.slice .u8, .u8]) (r := StrconvU64RetTy) "strconv_stou64"
      (fun (s, base, ()) =>
        strconvCall4 fParseMag (.var s) (size 0#64) (.var base) (u64 0xFFFFFFFFFFFFFFFF#64))
      fun fStou64 =>
    .letFn (as := [.slice .u8, .u8]) (r := StrconvI64RetTy) "strconv_stoi64"
      (fun (s, base, ()) => strconvStoi64Body fParseMag s base) fun fStoi64 =>
    .letFn (as := [.slice .u8, .u8]) (r := StrconvU32RetTy) "strconv_stou32"
      (fun (s, base, ()) => strconvStou32Body fParseMag s base) fun fStou32 =>
    .letFn (as := [.slice .u8, .u8]) (r := StrconvI32RetTy) "strconv_stoi32"
      (fun (s, base, ()) => strconvStoi32Body fParseMag s base) fun fStoi32 =>
    .letFn (as := [.slice .u8, .u64, .u8]) (r := StrconvFmtRetTy) "strconv_u64tos"
      (fun (dst, v, base, ()) =>
        strconvCall4 fFmtMag (.var dst) (.var v) (u8 0#8) (.var base))
      fun fU64tos =>
    .letFn (as := [.slice .u8, .i64, .u8]) (r := StrconvFmtRetTy) "strconv_i64tos"
      (fun (dst, v, base, ()) => strconvI64tosBody fFmtMag dst v base) fun fI64tos =>
    .letFn (as := [.slice .u8, .u32, .u8]) (r := StrconvFmtRetTy) "strconv_u32tos"
      (fun (dst, v, base, ()) =>
        strconvCall4 fFmtMag (.var dst) (.cast (.intCast .u32 .u64) (.var v))
          (u8 0#8) (.var base))
      fun fU32tos =>
    .letFn (as := [.slice .u8, .i32, .u8]) (r := StrconvFmtRetTy) "strconv_i32tos"
      (fun (dst, v, base, ()) => strconvI32tosBody fFmtMag dst v base) fun fI32tos =>
    .export_
      ( fStou64, fStoi64, fStou32, fStoi32, fU64tos, fI64tos, fU32tos, fI32tos, () )

/-- Compiled QBE `LeanQbe.T.Module` for `strconvMod`. -/
def strconvTMod : LeanQbe.T.Module := strconvMod.toT

noncomputable section

/-- Specification of internal `strconv_parse_mag`. -/
def strconvParseMagSpec : FnSpec [.slice .u8, .size, .u8, .u64] StrconvU64RetTy :=
  fun (s, start, base, limit, ()) m Q _ =>
    ∃ sbs R, (sliceBytes s sbs ⋆ R) m ∧
      match strconvParseMagPure (UInt8.ofBitVec base) limit.toNat sbs start.toNat with
      | .ok v => Q (ValTagged.inj (ts := [.u64, errInvalid, errOverflow]) .here
          (BitVec.ofNat 64 v)) m
      | .invalid => Q (ValTagged.inj (ts := [.u64, errInvalid, errOverflow]) (.there .here) ()) m
      | .overflow =>
          Q (ValTagged.inj (ts := [.u64, errInvalid, errOverflow]) (.there (.there .here)) ()) m

/-- Specification of internal `strconv_fmt_mag`. -/
def strconvFmtMagSpec : FnSpec [.slice .u8, .u64, .u8, .u8] StrconvFmtRetTy :=
  fun (dst, mag, isNeg, base, ()) m Q _ =>
    ∃ dbs R, (sliceBytes dst dbs ⋆ R) m ∧
      match strconvFmtPure dbs.length (isNeg != 0#8) mag.toNat (UInt8.ofBitVec base) with
      | .invalid => Q (ValTagged.inj (ts := [.size, errInvalid, errTruncated]) (.there .here) ()) m
      | .truncated =>
          Q (ValTagged.inj (ts := [.size, errInvalid, errTruncated]) (.there (.there .here)) ()) m
      | .ok n out =>
          ∀ m', (sliceBytes dst (out ++ dbs.drop n) ⋆ R) m' →
            Q (ValTagged.inj (ts := [.size, errInvalid, errTruncated]) .here
              (BitVec.ofNat 64 n)) m'

/-- Helper formatting `ValTagged` result for `strconv_stou{32,64}` / `strconv_stoi{32,64}`. -/
def strconvParsePost {it : IntTy} {Q : Post (.tagged [.int it, errInvalid, errOverflow])}
    (m : _root_.Mem 64) (r : StrconvParseResult (BitVec it.width)) : Prop :=
  match r with
  | .ok v => Q (ValTagged.inj (ts := [.int it, errInvalid, errOverflow]) .here v) m
  | .invalid => Q (ValTagged.inj (ts := [.int it, errInvalid, errOverflow]) (.there .here) ()) m
  | .overflow =>
      Q (ValTagged.inj (ts := [.int it, errInvalid, errOverflow]) (.there (.there .here)) ()) m

/-- Specification of `strconv_stou64` (`A := False`). -/
def strconvStou64Spec : FnSpec [.slice .u8, .u8] StrconvU64RetTy :=
  fun (s, base, ()) m Q _ =>
    ∃ sbs R, (sliceBytes s sbs ⋆ R) m ∧
      @strconvParsePost .u64 Q m (strconvParseU 64 sbs (UInt8.ofBitVec base))

/-- Specification of `strconv_stoi64` (`A := False`). -/
def strconvStoi64Spec : FnSpec [.slice .u8, .u8] StrconvI64RetTy :=
  fun (s, base, ()) m Q _ =>
    ∃ sbs R, (sliceBytes s sbs ⋆ R) m ∧
      @strconvParsePost .i64 Q m (strconvParseI 64 sbs (UInt8.ofBitVec base))

/-- Specification of `strconv_stou32` (`A := False`). -/
def strconvStou32Spec : FnSpec [.slice .u8, .u8] StrconvU32RetTy :=
  fun (s, base, ()) m Q _ =>
    ∃ sbs R, (sliceBytes s sbs ⋆ R) m ∧
      @strconvParsePost .u32 Q m (strconvParseU 32 sbs (UInt8.ofBitVec base))

/-- Specification of `strconv_stoi32` (`A := False`). -/
def strconvStoi32Spec : FnSpec [.slice .u8, .u8] StrconvI32RetTy :=
  fun (s, base, ()) m Q _ =>
    ∃ sbs R, (sliceBytes s sbs ⋆ R) m ∧
      @strconvParsePost .i32 Q m (strconvParseI 32 sbs (UInt8.ofBitVec base))

/-- Specification of `strconv_u64tos` (`A := False`). -/
def strconvU64tosSpec : FnSpec [.slice .u8, .u64, .u8] StrconvFmtRetTy :=
  fun (dst, v, base, ()) m Q A =>
    strconvFmtMagSpec (dst, v, 0#8, base, ()) m Q A

/-- Specification of `strconv_i64tos` (`A := False`). -/
def strconvI64tosSpec : FnSpec [.slice .u8, .i64, .u8] StrconvFmtRetTy :=
  fun (dst, v, base, ()) m Q A =>
    strconvFmtMagSpec (dst, BitVec.ofNat 64 v.toInt.natAbs,
      (if v.toInt < 0 then 1#8 else 0#8), base, ()) m Q A

/-- Specification of `strconv_u32tos` (`A := False`). -/
def strconvU32tosSpec : FnSpec [.slice .u8, .u32, .u8] StrconvFmtRetTy :=
  fun (dst, v, base, ()) m Q A =>
    strconvFmtMagSpec (dst, v.setWidth 64, 0#8, base, ()) m Q A

/-- Specification of `strconv_i32tos` (`A := False`). -/
def strconvI32tosSpec : FnSpec [.slice .u8, .i32, .u8] StrconvFmtRetTy :=
  fun (dst, v, base, ()) m Q A =>
    strconvFmtMagSpec (dst, BitVec.ofNat 64 v.toInt.natAbs,
      (if v.toInt < 0 then 1#8 else 0#8), base, ()) m Q A

/-- Tuple of exported `strconvMod` specifications. -/
abbrev strconvSpecs : Tup (fun sig : FnSig => FnSpec sig.1 sig.2) strconvExports :=
  ( strconvStou64Spec
  , strconvStoi64Spec
  , strconvStou32Spec
  , strconvStoi32Spec
  , strconvU64tosSpec
  , strconvI64tosSpec
  , strconvU32tosSpec
  , strconvI32tosSpec
  , () )

end
end

end LeanQbe.T.Frontend.Hare.Std
