/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/-!
# BARE (`draft-devault-bare-15`) Canonical Varint, ZigZag & Fixed-LE Codec (`Frontend.Bare.Varint`)

Pure `Init`-only wire primitives per `draft-devault-bare-15` §3:
* Canonical unsigned `≤ 10`-octet LEB128 (`uint`, tags, lengths): rejects overlong zero-padded
  encodings (`idx > 0 ∧ b == 0`), `> 10`-octet streams, and `64`-bit overflow (`idx = 9 ∧ b ≠ 1`).
* Signed `64`-bit ZigZag (`int`): two's complement bijection mapped through canonical `uint`.
* Generic fixed-width little-endian integer codec (`u8`/`u16`/`u32`/`u64`, `i8`/`i16`/`i32`/`i64`,
  and IEEE 754 `f32`/`f64` bit carriers) with exact slice round-trip & canonicality proofs
  (`<= std3`).
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.Frontend.Bare

/-- Canonical ULEB128 encoding of a natural number as 7-bit groups, LSB byte first. -/
def encodeUintNat (n : Nat) : List UInt8 :=
  if n < 128 then
    [UInt8.ofNat n]
  else
    UInt8.ofNat (128 + n % 128) :: encodeUintNat (n / 128)
termination_by n

/-- Canonical ULEB128 encoding of a `UInt64` (`1` to `10` octets). -/
def encodeUint (u : UInt64) : ByteArray :=
  (encodeUintNat u.toNat).toByteArray

/-- Loop helper for canonical `≤ 10`-octet `UInt64` ULEB128 decoding at `bs[pos..]`. -/
def decodeUintLoop (idx acc : Nat) (bs : ByteArray) (pos : Nat) :
    Option (UInt64 × Nat) :=
  if hpos : pos < bs.size then
    if idx < 9 then
      if bs[pos].toNat < 128 then
        if idx > 0 && bs[pos].toNat == 0 then
          none
        else
          some (UInt64.ofNat (acc + bs[pos].toNat * 2 ^ (7 * idx)), pos + 1)
      else
        decodeUintLoop (idx + 1) (acc + (bs[pos].toNat - 128) * 2 ^ (7 * idx)) bs (pos + 1)
    else if idx == 9 then
      if bs[pos].toNat == 1 then
        some (UInt64.ofNat (acc + 2 ^ 63), pos + 1)
      else
        none
    else
      none
  else
    none
termination_by 10 - idx

/-- Decode a canonical `≤ 10`-octet BARE `uint` starting at byte offset `pos`. -/
def decodeUintAt (bs : ByteArray) (pos : Nat) : Option (UInt64 × Nat) :=
  decodeUintLoop 0 0 bs pos

/-- ZigZag map `Int64 → UInt64` (`n ≥ 0 ↦ 2n`, `-n < 0 ↦ 2n - 1`) per `draft-devault-bare-15` §3. -/
def zigzagEncode (x : Int64) : UInt64 :=
  if x.toUInt64.toNat < 2 ^ 63 then
    UInt64.ofNat (2 * x.toUInt64.toNat)
  else
    UInt64.ofNat (2 * (2 ^ 64 - x.toUInt64.toNat) - 1)

/-- Inverse ZigZag map `UInt64 → Int64`. -/
def zigzagDecode (u : UInt64) : Int64 :=
  if u.toNat % 2 == 0 then
    Int64.ofUInt64 (UInt64.ofNat (u.toNat / 2))
  else
    Int64.ofUInt64 (UInt64.ofNat (2 ^ 64 - (u.toNat / 2 + 1)))

/-- Canonical BARE `int` encoder (`zigzagEncode` followed by `encodeUint`). -/
def encodeInt (x : Int64) : ByteArray :=
  encodeUint (zigzagEncode x)

/-- Canonical BARE `int` decoder at byte offset `pos`. -/
def decodeIntAt (bs : ByteArray) (pos : Nat) : Option (Int64 × Nat) :=
  match decodeUintAt bs pos with
  | some (u, endPos) => some (zigzagDecode u, endPos)
  | none => none

/-- Generic little-endian `bytes`-octet natural number list encoder. -/
def encodeFixedLENat : Nat → Nat → List UInt8
  | 0, _ => []
  | k + 1, v => UInt8.ofNat (v % 256) :: encodeFixedLENat k (v / 256)

/-- Generic little-endian `bytes`-octet `ByteArray` encoder. -/
def encodeFixedLE (bytes v : Nat) : ByteArray :=
  (encodeFixedLENat bytes v).toByteArray

/-- Generic little-endian `bytes`-octet natural number decoder starting at `pos`. -/
def decodeFixedLEAt : Nat → ByteArray → Nat → Option (Nat × Nat)
  | 0, bs, pos =>
    if pos ≤ bs.size then some (0, pos) else none
  | k + 1, bs, pos =>
    if h : pos < bs.size then
      match decodeFixedLEAt k bs (pos + 1) with
      | some (rest, endPos) => some (bs[pos].toNat + 256 * rest, endPos)
      | none => none
    else
      none

/-- Fixed `1`-octet unsigned encoder (`u8`). -/
def encodeU8 (u : UInt8) : ByteArray :=
  encodeFixedLE 1 u.toNat

/-- Fixed `2`-octet little-endian unsigned encoder (`u16`). -/
def encodeU16 (u : UInt16) : ByteArray :=
  encodeFixedLE 2 u.toNat

/-- Fixed `4`-octet little-endian unsigned encoder (`u32`, `f32` bits). -/
def encodeU32 (u : UInt32) : ByteArray :=
  encodeFixedLE 4 u.toNat

/-- Fixed `8`-octet little-endian unsigned encoder (`u64`, `f64` bits). -/
def encodeU64 (u : UInt64) : ByteArray :=
  encodeFixedLE 8 u.toNat

/-- Fixed `1`-octet little-endian signed encoder (`i8`). -/
def encodeI8 (x : Int8) : ByteArray :=
  encodeU8 x.toUInt8

/-- Fixed `2`-octet little-endian signed encoder (`i16`). -/
def encodeI16 (x : Int16) : ByteArray :=
  encodeU16 x.toUInt16

/-- Fixed `4`-octet little-endian signed encoder (`i32`). -/
def encodeI32 (x : Int32) : ByteArray :=
  encodeU32 x.toUInt32

/-- Fixed `8`-octet little-endian signed encoder (`i64`). -/
def encodeI64 (x : Int64) : ByteArray :=
  encodeU64 x.toUInt64

/-- Fixed `1`-octet unsigned decoder (`u8`) at `pos`. -/
def decodeU8At (bs : ByteArray) (pos : Nat) : Option (UInt8 × Nat) :=
  match decodeFixedLEAt 1 bs pos with
  | some (n, endPos) => some (UInt8.ofNat n, endPos)
  | none => none

/-- Fixed `2`-octet little-endian unsigned decoder (`u16`) at `pos`. -/
def decodeU16At (bs : ByteArray) (pos : Nat) : Option (UInt16 × Nat) :=
  match decodeFixedLEAt 2 bs pos with
  | some (n, endPos) => some (UInt16.ofNat n, endPos)
  | none => none

/-- Fixed `4`-octet little-endian unsigned decoder (`u32`, `f32` bits) at `pos`. -/
def decodeU32At (bs : ByteArray) (pos : Nat) : Option (UInt32 × Nat) :=
  match decodeFixedLEAt 4 bs pos with
  | some (n, endPos) => some (UInt32.ofNat n, endPos)
  | none => none

/-- Fixed `8`-octet little-endian unsigned decoder (`u64`, `f64` bits) at `pos`. -/
def decodeU64At (bs : ByteArray) (pos : Nat) : Option (UInt64 × Nat) :=
  match decodeFixedLEAt 8 bs pos with
  | some (n, endPos) => some (UInt64.ofNat n, endPos)
  | none => none

/-- Fixed `1`-octet signed decoder (`i8`) at `pos`. -/
def decodeI8At (bs : ByteArray) (pos : Nat) : Option (Int8 × Nat) :=
  match decodeU8At bs pos with
  | some (u, endPos) => some (Int8.ofUInt8 u, endPos)
  | none => none

/-- Fixed `2`-octet little-endian signed decoder (`i16`) at `pos`. -/
def decodeI16At (bs : ByteArray) (pos : Nat) : Option (Int16 × Nat) :=
  match decodeU16At bs pos with
  | some (u, endPos) => some (Int16.ofUInt16 u, endPos)
  | none => none

/-- Fixed `4`-octet little-endian signed decoder (`i32`) at `pos`. -/
def decodeI32At (bs : ByteArray) (pos : Nat) : Option (Int32 × Nat) :=
  match decodeU32At bs pos with
  | some (u, endPos) => some (Int32.ofUInt32 u, endPos)
  | none => none

/-- Fixed `8`-octet little-endian signed decoder (`i64`) at `pos`. -/
def decodeI64At (bs : ByteArray) (pos : Nat) : Option (Int64 × Nat) :=
  match decodeU64At bs pos with
  | some (u, endPos) => some (Int64.ofUInt64 u, endPos)
  | none => none

end LeanQbe.T.Frontend.Bare

end

public section

syntax (name := barePeelOptTac) "peel_opt" ppSpace ident : tactic
syntax (name := barePeelExceptTac) "peel_except" ppSpace ident : tactic

macro_rules
  | `(tactic| peel_opt $h:ident) =>
    `(tactic|
      (repeat (
        (try dsimp only [bind, Bind.bind, pure, Pure.pure,
          Option.bind, Option.pure] at $h:ident)
        (try simp only [Option.bind_some, Option.none_bind,
          Bool.true_eq_true, Bool.false_eq_true,
          ↓reduceIte, ↓reduceDIte] at $h:ident)
        split at $h:ident
        <;> (try (first | contradiction | (cases $h:ident; done))))) <;>
      all_goals (repeat (
        (try dsimp only [bind, Bind.bind, pure, Pure.pure,
          Option.bind, Option.pure] at $h:ident)
        (try simp only [Option.bind_some, Option.none_bind,
          Bool.true_eq_true, Bool.false_eq_true,
          ↓reduceIte, ↓reduceDIte] at $h:ident)
        split at $h:ident
        <;> (try (first | contradiction | (cases $h:ident; done))))))
  | `(tactic| peel_except $h:ident) =>
    `(tactic|
      (repeat (
        (try dsimp only [bind, Bind.bind, pure, Pure.pure,
          Except.bind, Except.pure] at $h:ident)
        (try simp only [Bool.true_eq_true, Bool.false_eq_true,
          ↓reduceIte, ↓reduceDIte] at $h:ident)
        split at $h:ident
        <;> (try (first | contradiction | (cases $h:ident; done))))) <;>
      all_goals (repeat (
        (try dsimp only [bind, Bind.bind, pure, Pure.pure,
          Except.bind, Except.pure] at $h:ident)
        (try simp only [Bool.true_eq_true, Bool.false_eq_true,
          ↓reduceIte, ↓reduceDIte] at $h:ident)
        split at $h:ident
        <;> (try (first | contradiction | (cases $h:ident; done))))))

end

public section

namespace LeanQbe.T.Frontend.Bare

/-- Extract exact middle segment `(bs0 ++ mid ++ bs1).extract bs0.size (bs0.size + mid.size)`. -/
@[scoped grind =]
theorem byteArray_extract_slice (bs0 mid bs1 : ByteArray) :
    (bs0 ++ mid ++ bs1).extract bs0.size (bs0.size + mid.size) = mid := by
  rw [ByteArray.append_assoc]
  have h0 : (bs0 ++ (mid ++ bs1)).extract (bs0.size + 0) (bs0.size + mid.size) =
      (mid ++ bs1).extract 0 mid.size := ByteArray.extract_append_size_add
  rw [Nat.add_zero] at h0
  rw [h0, ByteArray.extract_append_eq_left rfl]

/-- Indexing into the middle segment of `bs0 ++ mid ++ bs1` at `bs0.size + i`. -/
@[scoped grind =]
theorem byteArray_getElem_append_mid (bs0 mid bs1 : ByteArray) (i : Nat) (hi : i < mid.size) :
    (bs0 ++ mid ++ bs1)[bs0.size + i]'(by simp only [ByteArray.size_append]; omega) =
      mid[i]'hi := by
  have hi' : bs0.size + i < (bs0 ++ mid).size := by simp only [ByteArray.size_append]; omega
  rw [ByteArray.getElem_append_left hi',
    ByteArray.getElem_append_right (Nat.le_add_right bs0.size i)]
  simp only [Nat.add_sub_cancel_left]

private theorem toByteArray_cons (b : UInt8) (rest : List UInt8) :
    (b :: rest).toByteArray = [b].toByteArray ++ rest.toByteArray := by
  rw [← List.toByteArray_append]
  rfl

private theorem pow64_sub_7_9 : 2 ^ (64 - 7 * 9) = 2 := rfl

private theorem pow63_lt_64 : (2 ^ 63 : Nat) < 2 ^ 64 := by decide

private theorem pow7_succ (idx : Nat) : 2 ^ (7 * (idx + 1)) = 128 * 2 ^ (7 * idx) := by
  rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mul_comm]

private theorem pow64_sub_7_succ (idx : Nat) (h : idx < 9) :
    2 ^ (64 - 7 * idx) = 128 * 2 ^ (64 - 7 * (idx + 1)) := by
  have heq : 64 - 7 * idx = 7 + (64 - 7 * (idx + 1)) := by omega
  rw [heq, Nat.pow_add]

private theorem mul_bound_128 {a b pow : Nat} (ha : a < pow) (hb : b < 128) :
    a + b * pow < 128 * pow := by
  have hle : b ≤ 127 := Nat.le_of_lt_succ hb
  have hmul : b * pow ≤ 127 * pow := Nat.mul_le_mul_right pow hle
  have h128 : pow + 127 * pow = (1 + 127) * pow := by
    rw [Nat.add_mul, Nat.one_mul]
  omega

private theorem add_mul_div_mod {r k q : Nat} (hk : 0 < k) (hr : r < k) :
    (r + k * q) % k = r ∧ (r + k * q) / k = q := by
  rw [Nat.add_comm r (k * q)]
  exact ⟨by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr],
         by rw [Nat.mul_add_div hk, Nat.div_eq_of_lt hr, Nat.add_zero]⟩

private theorem ui8_toNat_ofNat_lt {n : Nat} (hn : n < 256) : (UInt8.ofNat n).toNat = n := by
  rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt hn]

private theorem ui64_toNat_ofNat_lt {n : Nat} (hn : n < 2 ^ 64) : (UInt64.ofNat n).toNat = n := by
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hn]

private theorem int64_ext {a b : Int64} (h : a.toUInt64 = b.toUInt64) : a = b := by
  cases a; cases b; cases h; rfl

private theorem encodeUintNat_len_aux (n : Nat) :
    ∀ idx : Nat, idx ≤ 9 → n < 2 ^ (64 - 7 * idx) →
      1 ≤ (encodeUintNat n).length ∧ (encodeUintNat n).length + idx ≤ 10 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro idx hidx hn
    unfold encodeUintNat
    by_cases hlt : n < 128
    · simp only [hlt, ↓reduceIte, List.length_singleton]
      omega
    · simp only [hlt, ↓reduceIte, List.length_cons]
      have hidxlt : idx < 9 :=
        Nat.lt_of_le_of_ne hidx fun h9 => by
          subst h9; have := pow64_sub_7_9; omega
      have hp := pow64_sub_7_succ idx hidxlt
      have hdiv_lt : n / 128 < n := Nat.div_lt_self (by omega) (by decide)
      have hdiv_bd : n / 128 < 2 ^ (64 - 7 * (idx + 1)) := by
        rw [hp] at hn
        exact Nat.div_lt_of_lt_mul hn
      have hrec := ih (n / 128) hdiv_lt (idx + 1) (by omega) hdiv_bd
      omega

/-- Canonical `uint` encoding always uses `1` to `10` octets for any `UInt64`. -/
theorem encodeUint_size_bounds (u : UInt64) :
    1 ≤ (encodeUint u).size ∧ (encodeUint u).size ≤ 10 := by
  have h := encodeUintNat_len_aux u.toNat 0 (Nat.zero_le 9) u.toNat_lt
  simp only [encodeUint, List.size_toByteArray]
  exact h

private theorem decodeUintLoop_encodeUintNat_append (n : Nat) :
    ∀ (idx acc : Nat) (bs0 bs1 : ByteArray),
      idx ≤ 9 →
      acc < 2 ^ (7 * idx) →
      (idx > 0 → 1 ≤ n) →
      n < 2 ^ (64 - 7 * idx) →
      decodeUintLoop idx acc (bs0 ++ (encodeUintNat n).toByteArray ++ bs1) bs0.size =
        some (UInt64.ofNat (acc + n * 2 ^ (7 * idx)),
          bs0.size + (encodeUintNat n).length) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro idx acc bs0 bs1 hidx hacc hnz hn
    unfold encodeUintNat
    by_cases hlt : n < 128
    · simp only [hlt, ↓reduceIte, List.length_singleton]
      have hlt_sz : bs0.size < (bs0 ++ [UInt8.ofNat n].toByteArray ++ bs1).size := by
        simp only [ByteArray.size_append, List.size_toByteArray, List.length_singleton]
        omega
      have hget : (bs0 ++ [UInt8.ofNat n].toByteArray ++ bs1)[bs0.size]'hlt_sz =
          UInt8.ofNat n := by
        have h0 := byteArray_getElem_append_mid bs0 [UInt8.ofNat n].toByteArray bs1 0
          (by simp only [List.size_toByteArray, List.length_singleton]; exact Nat.zero_lt_one)
        rw [List.getElem_toByteArray] at h0
        exact h0
      have hbval : (UInt8.ofNat n).toNat = n := ui8_toNat_ofNat_lt (Nat.lt_trans hlt (by decide))
      unfold decodeUintLoop
      simp only [hlt_sz, ↓reduceDIte, hget, hbval]
      by_cases hidx9 : idx < 9
      · simp only [hidx9, ↓reduceIte, hlt]
        have hnz' : (decide (idx > 0) && (n == 0)) = false := by
          cases idx with
          | zero => rfl
          | succ k =>
            have h1 := hnz (Nat.succ_pos k)
            have hne : (n == 0) = false := beq_false_of_ne (Nat.ne_of_gt h1)
            rw [decide_eq_true (Nat.succ_pos k), Bool.true_and, hne]
        simp only [hnz', Bool.false_eq_true, ↓reduceIte]
      · have h9 : idx = 9 := by omega
        subst h9
        have h2 := pow64_sub_7_9
        have hnz1 := hnz (by decide)
        have hn1 : n = 1 := by omega
        subst hn1
        simp only [Nat.lt_irrefl, ↓reduceIte, beq_self_eq_true, Nat.one_mul]
    · simp only [hlt, ↓reduceIte, List.length_cons]
      have hidxlt : idx < 9 :=
        Nat.lt_of_le_of_ne hidx fun h9 => by
          subst h9; have := pow64_sub_7_9; omega
      let b : UInt8 := UInt8.ofNat (128 + n % 128)
      let rest : List UInt8 := encodeUintNat (n / 128)
      have hsplit : bs0 ++ (b :: rest).toByteArray ++ bs1 =
          (bs0 ++ [b].toByteArray) ++ rest.toByteArray ++ bs1 := by
        calc bs0 ++ (b :: rest).toByteArray ++ bs1
            = bs0 ++ ([b].toByteArray ++ rest.toByteArray) ++ bs1 := by rw [toByteArray_cons]
          _ = (bs0 ++ [b].toByteArray) ++ rest.toByteArray ++ bs1 := by
            rw [← ByteArray.append_assoc]
      have hlt_sz : bs0.size < (bs0 ++ (b :: rest).toByteArray ++ bs1).size := by
        simp only [ByteArray.size_append, List.size_toByteArray, List.length_cons]
        omega
      have hget : (bs0 ++ (b :: rest).toByteArray ++ bs1)[bs0.size]'hlt_sz = b := by
        have h0 := byteArray_getElem_append_mid bs0 (b :: rest).toByteArray bs1 0
          (by simp only [List.size_toByteArray, List.length_cons]; exact Nat.zero_lt_succ _)
        rw [List.getElem_toByteArray] at h0
        exact h0
      have hbval : b.toNat = 128 + n % 128 :=
        ui8_toNat_ofNat_lt (Nat.add_lt_add_left (Nat.mod_lt n (by decide : 0 < 128)) 128)
      unfold decodeUintLoop
      dsimp only [b, rest] at hlt_sz hget hbval
      simp only [hlt_sz, ↓reduceDIte, hget, hidxlt, ↓reduceIte, hbval]
      have hnotlt : ¬(128 + n % 128 < 128) := by omega
      simp only [hnotlt, ↓reduceIte]
      have hsub : 128 + n % 128 - 128 = n % 128 := Nat.add_sub_cancel_left 128 (n % 128)
      have hacc' : acc + (128 + n % 128 - 128) * 2 ^ (7 * idx) < 2 ^ (7 * (idx + 1)) := by
        rw [hsub, pow7_succ]
        exact mul_bound_128 hacc (Nat.mod_lt n (by decide))
      have hdiv_lt : n / 128 < n := Nat.div_lt_self (by omega) (by decide)
      have hp64 := pow64_sub_7_succ idx hidxlt
      have hdiv_bd : n / 128 < 2 ^ (64 - 7 * (idx + 1)) := by
        rw [hp64] at hn
        exact Nat.div_lt_of_lt_mul hn
      have hnz_div : idx + 1 > 0 → 1 ≤ n / 128 := fun _ => by omega
      have hrec := ih (n / 128) hdiv_lt (idx + 1)
        (acc + (128 + n % 128 - 128) * 2 ^ (7 * idx))
        (bs0 ++ [b].toByteArray) bs1 (Nat.le_of_lt_succ (Nat.succ_lt_succ hidxlt))
        hacc' hnz_div hdiv_bd
      have hsz1 : (bs0 ++ [b].toByteArray).size = bs0.size + 1 := by
        simp only [ByteArray.size_append, List.size_toByteArray, List.length_singleton]
      rw [hsz1] at hrec
      dsimp only [b, rest] at hsplit hrec
      rw [← hsplit] at hrec
      rw [hrec]
      refine congrArg some (Prod.ext (congrArg UInt64.ofNat ?_) ?_)
      · have hp := pow7_succ idx
        rw [hsub, hp, Nat.add_assoc, ← Nat.mul_assoc (n / 128) 128 (2 ^ (7 * idx)),
          Nat.mul_comm (n / 128) 128, ← Nat.add_mul, Nat.mod_add_div]
      · exact Nat.add_right_comm bs0.size 1 rest.length

/-- Round-trip of canonical `uint` decoding right after arbitrary prefix `bs0` and suffix `bs1`. -/
theorem decodeUintAt_encodeUint_append (u : UInt64) (bs0 bs1 : ByteArray) :
    decodeUintAt (bs0 ++ encodeUint u ++ bs1) bs0.size =
      some (u, bs0.size + (encodeUint u).size) := by
  have h := decodeUintLoop_encodeUintNat_append u.toNat 0 0 bs0 bs1
    (Nat.zero_le 9) (by decide) (fun h0 => False.elim (Nat.lt_irrefl 0 h0)) u.toNat_lt
  simp only [decodeUintAt, encodeUint, Nat.mul_zero, Nat.pow_zero, Nat.mul_one, Nat.zero_add,
    UInt64.ofNat_toNat, List.size_toByteArray] at h ⊢
  exact h

private theorem decodeUintLoop_spec_aux (steps : Nat) :
    ∀ (idx acc : Nat) (bs : ByteArray) (pos : Nat) (u : UInt64) (endPos : Nat),
      10 - idx = steps →
      acc < 2 ^ (7 * idx) → idx ≤ 9 →
      decodeUintLoop idx acc bs pos = some (u, endPos) →
      pos < endPos ∧ endPos ≤ bs.size ∧
        ∃ q : Nat, u.toNat = acc + q * 2 ^ (7 * idx) ∧ (idx > 0 → 1 ≤ q) ∧
          bs.extract pos endPos = (encodeUintNat q).toByteArray := by
  induction steps with
  | zero =>
    intro idx _ _ _ _ _ hsteps _ hidx _
    omega
  | succ steps ih =>
    intro idx acc bs pos u endPos hsteps hacc hidx h
    unfold decodeUintLoop at h
    by_cases hpos : pos < bs.size
    · simp only [hpos, ↓reduceDIte] at h
      by_cases hlt9 : idx < 9
      · simp only [hlt9, ↓reduceIte] at h
        by_cases hlt128 : bs[pos].toNat < 128
        · simp only [hlt128, ↓reduceIte] at h
          by_cases hzero : (decide (idx > 0) && (bs[pos].toNat == 0)) = true
          · simp only [hzero, ↓reduceIte, reduceCtorEq] at h
          · have hzero' : (decide (idx > 0) && (bs[pos].toNat == 0)) = false := by
              cases hb : decide (idx > 0) && (bs[pos].toNat == 0) with
              | false => rfl
              | true => exact absurd hb hzero
            simp only [hzero', Bool.false_eq_true, ↓reduceIte,
              Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            have hp7 : 128 * 2 ^ (7 * idx) = 2 ^ (7 * (idx + 1)) := (pow7_succ idx).symm
            have hbd_pow : 2 ^ (7 * (idx + 1)) ≤ 2 ^ 63 :=
              Nat.pow_le_pow_right (by decide) (by omega)
            have hmul : acc + bs[pos].toNat * 2 ^ (7 * idx) < 2 ^ (7 * (idx + 1)) := by
              rw [← hp7]
              exact mul_bound_128 hacc hlt128
            have h63 := pow63_lt_64
            have hval_lt : acc + bs[pos].toNat * 2 ^ (7 * idx) < 2 ^ 64 := by omega
            have hu : (UInt64.ofNat (acc + bs[pos].toNat * 2 ^ (7 * idx))).toNat =
                acc + bs[pos].toNat * 2 ^ (7 * idx) := ui64_toNat_ofNat_lt hval_lt
            have hnz_q : idx > 0 → 1 ≤ bs[pos].toNat := by
              intro hgt
              have hdec : decide (idx > 0) = true := decide_eq_true hgt
              rw [hdec, Bool.true_and] at hzero'
              have hne : bs[pos].toNat ≠ 0 := by intro h0; rw [h0] at hzero'; cases hzero'
              exact Nat.pos_of_ne_zero hne
            refine ⟨Nat.lt_succ_self pos, Nat.succ_le_of_lt hpos, bs[pos].toNat, hu, hnz_q, ?_⟩
            rw [ByteArray.extract_add_one hpos]
            have henc : encodeUintNat bs[pos].toNat = [bs[pos]] := by
              unfold encodeUintNat
              simp only [hlt128, ↓reduceIte, UInt8.ofNat_toNat]
            rw [henc]
        · simp only [hlt128, ↓reduceIte] at h
          have hlt256 : bs[pos].toNat < 256 := bs[pos].toNat_lt
          let acc' := acc + (bs[pos].toNat - 128) * 2 ^ (7 * idx)
          have hacc' : acc' < 2 ^ (7 * (idx + 1)) := by
            dsimp [acc']
            rw [pow7_succ]
            exact mul_bound_128 hacc (by omega : bs[pos].toNat - 128 < 128)
          have hrec := ih (idx + 1) acc' bs (pos + 1) u endPos
            (by omega) hacc' (by omega) h
          rcases hrec with ⟨hlt_pos, hle_sz, q', hq', hq'nz, hextr⟩
          let q := (bs[pos].toNat - 128) + 128 * q'
          have hq'ge : 1 ≤ q' := hq'nz (Nat.succ_pos idx)
          have hqge128 : ¬(q < 128) := by omega
          have hu : u.toNat = acc + q * 2 ^ (7 * idx) := by
            rw [hq']
            dsimp [acc', q]
            rw [pow7_succ, Nat.add_mul, Nat.mul_comm 128 q',
              Nat.mul_assoc q' 128 (2 ^ (7 * idx)),
              Nat.mul_comm q' (128 * 2 ^ (7 * idx)), Nat.add_assoc]
          have henc : encodeUintNat q = bs[pos] :: encodeUintNat q' := by
            conv => lhs; rw [encodeUintNat]
            simp only [hqge128, ↓reduceIte]
            have hdm := add_mul_div_mod (q := q') (by decide : 0 < 128)
              (by omega : bs[pos].toNat - 128 < 128)
            rw [hdm.1, hdm.2, List.cons.injEq]
            refine ⟨?_, rfl⟩
            rw [Nat.add_sub_of_le (Nat.not_lt.mp hlt128), UInt8.ofNat_toNat]
          refine ⟨by omega, hle_sz, q, hu, fun _ => by omega, ?_⟩
          rw [ByteArray.extract_eq_extract_append_extract (pos + 1) (by omega) (by omega),
            ByteArray.extract_add_one hpos, hextr, henc,
            toByteArray_cons bs[pos] (encodeUintNat q')]
      · simp only [hlt9, ↓reduceIte] at h
        have h9 : idx = 9 := by omega
        subst h9
        simp only [beq_self_eq_true, ↓reduceIte] at h
        by_cases hb1 : bs[pos].toNat = 1
        · have hbe : (bs[pos].toNat == 1) = true := beq_iff_eq.mpr hb1
          simp only [hbe, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          have hp63 : (2 ^ 63 : Nat) + 2 ^ 63 = 2 ^ 64 := by decide
          have hval_lt : acc + 2 ^ 63 < 2 ^ 64 := by omega
          have hu : (UInt64.ofNat (acc + 2 ^ 63)).toNat = acc + 1 * 2 ^ (7 * 9) :=
            ui64_toNat_ofNat_lt hval_lt
          refine ⟨Nat.lt_succ_self pos, Nat.succ_le_of_lt hpos, 1, hu, fun _ => Nat.le_refl 1, ?_⟩
          rw [ByteArray.extract_add_one hpos]
          have hb : bs[pos] = 1 := UInt8.toNat.inj hb1
          have henc1 : encodeUintNat 1 = [bs[pos]] := by
            unfold encodeUintNat
            simp only [hb]
            rfl
          rw [henc1]
        · have hbe : (bs[pos].toNat == 1) = false := beq_false_of_ne hb1
          simp only [hbe, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at h
    · simp only [hpos, ↓reduceDIte] at h
      cases h

private theorem decodeUintLoop_spec (idx acc : Nat) (bs : ByteArray) (pos : Nat)
    (u : UInt64) (endPos : Nat)
    (hacc : acc < 2 ^ (7 * idx)) (hidx : idx ≤ 9)
    (h : decodeUintLoop idx acc bs pos = some (u, endPos)) :
    pos < endPos ∧ endPos ≤ bs.size ∧
      ∃ q : Nat, u.toNat = acc + q * 2 ^ (7 * idx) ∧ (idx > 0 → 1 ≤ q) ∧
        bs.extract pos endPos = (encodeUintNat q).toByteArray :=
  decodeUintLoop_spec_aux (10 - idx) idx acc bs pos u endPos rfl hacc hidx h

/-- Canonicality of `decodeUintAt`: decoded `UInt64` re-encodes identically to consumed slice. -/
theorem encodeUint_of_decodeUintAt {bs : ByteArray} {pos endPos : Nat} {u : UInt64}
    (h : decodeUintAt bs pos = some (u, endPos)) :
    pos < endPos ∧ endPos ≤ bs.size ∧ bs.extract pos endPos = encodeUint u := by
  have hspec := decodeUintLoop_spec 0 0 bs pos u endPos (by decide) (by decide) h
  rcases hspec with ⟨hlt, hle, q, hq, _, hextr⟩
  simp only [Nat.mul_zero, Nat.pow_zero, Nat.mul_one, Nat.zero_add] at hq
  rw [← hq] at hextr
  exact ⟨hlt, hle, hextr⟩

/-- Canonicality / injectivity of `decodeUintAt`: equal wire prefixes imply equal decoded values. -/
theorem decodeUintAt_inj {u1 u2 : UInt64} {bs0 bs1 bs1' : ByteArray}
    (h : bs0 ++ encodeUint u1 ++ bs1 = bs0 ++ encodeUint u2 ++ bs1') : u1 = u2 := by
  have h1 := decodeUintAt_encodeUint_append u1 bs0 bs1
  have h2 := decodeUintAt_encodeUint_append u2 bs0 bs1'
  rw [h, h2] at h1
  simp only [Option.some.injEq, Prod.mk.injEq] at h1
  exact h1.1.symm

/-- `zigzagDecode` is left-inverse to `zigzagEncode` (`<= std3`). -/
theorem zigzagDecode_zigzagEncode (x : Int64) : zigzagDecode (zigzagEncode x) = x := by
  unfold zigzagEncode zigzagDecode
  have hx : x.toUInt64.toNat < 2 ^ 64 := x.toUInt64.toNat_lt
  by_cases hpos : x.toUInt64.toNat < 2 ^ 63
  · simp only [hpos, ↓reduceIte]
    have hu := ui64_toNat_ofNat_lt (by omega : 2 * x.toUInt64.toNat < 2 ^ 64)
    rw [hu]
    have hev : (2 * x.toUInt64.toNat % 2 == 0) = true :=
      beq_iff_eq.mpr (by rw [Nat.mul_comm 2 _, Nat.mul_mod_left])
    simp only [hev, ↓reduceIte, Nat.mul_div_right _ (by decide : 0 < 2),
      UInt64.ofNat_toNat]
  · simp only [hpos, ↓reduceIte]
    have hge : 2 ^ 63 ≤ x.toUInt64.toNat := Nat.not_lt.mp hpos
    have hu := ui64_toNat_ofNat_lt (by omega : 2 * (2 ^ 64 - x.toUInt64.toNat) - 1 < 2 ^ 64)
    rw [hu]
    have hodd : ((2 * (2 ^ 64 - x.toUInt64.toNat) - 1) % 2 == 0) = false :=
      beq_false_of_ne (by omega)
    simp only [hodd, Bool.false_eq_true, ↓reduceIte]
    have harith : 2 ^ 64 - ((2 * (2 ^ 64 - x.toUInt64.toNat) - 1) / 2 + 1) =
        x.toUInt64.toNat := by omega
    rw [harith, UInt64.ofNat_toNat]

/-- `zigzagEncode` is left-inverse to `zigzagDecode` (bijection on `2^64` values, `<= std3`). -/
theorem zigzagEncode_zigzagDecode (u : UInt64) : zigzagEncode (zigzagDecode u) = u := by
  unfold zigzagDecode zigzagEncode
  have hu : u.toNat < 2 ^ 64 := u.toNat_lt
  by_cases hev : u.toNat % 2 = 0
  · have hbev : (u.toNat % 2 == 0) = true := beq_iff_eq.mpr hev
    simp only [hbev, ↓reduceIte]
    have hhalf_lt : u.toNat / 2 < 2 ^ 63 := by omega
    have hnat := ui64_toNat_ofNat_lt (Nat.lt_trans hhalf_lt pow63_lt_64)
    rw [hnat]
    simp only [hhalf_lt, ↓reduceIte]
    have h2 : 2 * (u.toNat / 2) = u.toNat := by omega
    rw [h2, UInt64.ofNat_toNat]
  · have hbev : (u.toNat % 2 == 0) = false := beq_false_of_ne hev
    simp only [hbev, Bool.false_eq_true, ↓reduceIte]
    have hnat := ui64_toNat_ofNat_lt (by omega : 2 ^ 64 - (u.toNat / 2 + 1) < 2 ^ 64)
    rw [hnat]
    have hnotlt : ¬(2 ^ 64 - (u.toNat / 2 + 1) < 2 ^ 63) := by omega
    simp only [hnotlt, ↓reduceIte]
    have harith : 2 * (2 ^ 64 - (2 ^ 64 - (u.toNat / 2 + 1))) - 1 = u.toNat := by omega
    rw [harith, UInt64.ofNat_toNat]

/-- Round-trip of canonical `int` (ZigZag + ULEB128) decoding (`<= std3`). -/
theorem decodeIntAt_encodeInt_append (x : Int64) (bs0 bs1 : ByteArray) :
    decodeIntAt (bs0 ++ encodeInt x ++ bs1) bs0.size =
      some (x, bs0.size + (encodeInt x).size) := by
  simp only [decodeIntAt, encodeInt, decodeUintAt_encodeUint_append, zigzagDecode_zigzagEncode]

/-- Canonicality of `decodeIntAt`: decoded `Int64` re-encodes identically to consumed slice. -/
theorem encodeInt_of_decodeIntAt {bs : ByteArray} {pos endPos : Nat} {x : Int64}
    (h : decodeIntAt bs pos = some (x, endPos)) :
    pos < endPos ∧ endPos ≤ bs.size ∧ bs.extract pos endPos = encodeInt x := by
  unfold decodeIntAt at h
  cases hu : decodeUintAt bs pos with
  | none => simp only [hu, reduceCtorEq] at h
  | some p =>
    rcases p with ⟨u, pEnd⟩
    simp only [hu, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    have hspec := encodeUint_of_decodeUintAt hu
    simp only [encodeInt, zigzagEncode_zigzagDecode]
    exact hspec

/-- Length of `encodeFixedLENat k v` is always `k`. -/
theorem encodeFixedLENat_length (k v : Nat) : (encodeFixedLENat k v).length = k := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih => simp only [encodeFixedLENat, List.length_cons, ih]

/-- Byte size of `encodeFixedLE k v` is always `k`. -/
theorem encodeFixedLE_size (k v : Nat) : (encodeFixedLE k v).size = k := by
  simp only [encodeFixedLE, List.size_toByteArray]
  exact encodeFixedLENat_length k v

/-- Round-trip of generic `k`-octet little-endian decoding (`<= std3`). -/
theorem decodeFixedLEAt_encodeFixedLE_append (k v : Nat) (hv : v < 256 ^ k)
    (bs0 bs1 : ByteArray) :
    decodeFixedLEAt k (bs0 ++ encodeFixedLE k v ++ bs1) bs0.size =
      some (v, bs0.size + k) := by
  induction k generalizing v bs0 with
  | zero =>
    have hv0 : v = 0 := Nat.lt_one_iff.mp hv
    subst hv0
    have hle : bs0.size ≤ (bs0 ++ encodeFixedLE 0 0 ++ bs1).size := by
      simp only [ByteArray.size_append]
      omega
    simp only [decodeFixedLEAt, hle, ↓reduceIte, Nat.add_zero]
  | succ k ih =>
    let b : UInt8 := UInt8.ofNat (v % 256)
    have hsplit : bs0 ++ encodeFixedLE (k + 1) v ++ bs1 =
        (bs0 ++ [b].toByteArray) ++ encodeFixedLE k (v / 256) ++ bs1 := by
      dsimp only [encodeFixedLE, encodeFixedLENat, b]
      calc bs0 ++ (UInt8.ofNat (v % 256) :: encodeFixedLENat k (v / 256)).toByteArray ++ bs1
          = bs0 ++ ([UInt8.ofNat (v % 256)].toByteArray ++
              (encodeFixedLENat k (v / 256)).toByteArray) ++ bs1 := by rw [toByteArray_cons]
        _ = (bs0 ++ [UInt8.ofNat (v % 256)].toByteArray) ++
              (encodeFixedLENat k (v / 256)).toByteArray ++ bs1 := by
            rw [← ByteArray.append_assoc]
    have hlt : bs0.size < (bs0 ++ encodeFixedLE (k + 1) v ++ bs1).size := by
      simp only [ByteArray.size_append, encodeFixedLE_size]
      omega
    have hget : (bs0 ++ encodeFixedLE (k + 1) v ++ bs1)[bs0.size]'hlt = b := by
      have h0 := byteArray_getElem_append_mid bs0 (encodeFixedLE (k + 1) v) bs1 0
        (by rw [encodeFixedLE_size]; exact Nat.zero_lt_succ k)
      simp only [encodeFixedLE, encodeFixedLENat, List.getElem_toByteArray,
        List.getElem_cons_zero] at h0
      exact h0
    have hdiv_lt : v / 256 < 256 ^ k := by
      rw [Nat.pow_succ, Nat.mul_comm] at hv
      exact Nat.div_lt_of_lt_mul hv
    have hrec := ih (v / 256) hdiv_lt (bs0 ++ [b].toByteArray)
    have hsz : (bs0 ++ [b].toByteArray).size = bs0.size + 1 := by
      rw [ByteArray.size_append, List.size_toByteArray]
      rfl
    rw [hsz] at hrec
    dsimp only [b] at hsplit hrec
    rw [← hsplit] at hrec
    unfold decodeFixedLEAt
    simp only [hlt, ↓reduceDIte, hget, hrec, Option.some.injEq, Prod.mk.injEq]
    constructor
    · rw [ui8_toNat_ofNat_lt (Nat.mod_lt v (by decide : 0 < 256)), Nat.mod_add_div]
    · rw [Nat.add_assoc, Nat.add_comm 1 k]

/-- Canonicality of `decodeFixedLEAt`: consumed slice re-encodes identically (`<= std3`). -/
theorem encodeFixedLE_of_decodeFixedLEAt {k : Nat} {bs : ByteArray} {pos v endPos : Nat}
    (h : decodeFixedLEAt k bs pos = some (v, endPos)) :
    endPos = pos + k ∧ endPos ≤ bs.size ∧ v < 256 ^ k ∧
      bs.extract pos endPos = encodeFixedLE k v := by
  induction k generalizing pos v with
  | zero =>
    unfold decodeFixedLEAt at h
    split at h
    case isFalse => cases h
    case isTrue hle =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      refine ⟨rfl, hle, Nat.one_pos, ?_⟩
      apply ByteArray.ext
      apply Array.ext'
      apply List.eq_nil_of_length_eq_zero
      change (bs.extract pos pos).size = 0
      simp only [ByteArray.size_extract]
      omega
  | succ k ih =>
    unfold decodeFixedLEAt at h
    split at h
    case isFalse => cases h
    case isTrue hpos =>
      cases hdec : decodeFixedLEAt k bs (pos + 1) with
      | none => simp only [hdec, reduceCtorEq] at h
      | some p =>
        rcases p with ⟨rest, pEnd⟩
        simp only [hdec, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        have hrec := ih hdec
        rcases hrec with ⟨rfl, hle_sz, hrest_lt, hextr⟩
        have hb_lt : bs[pos].toNat < 256 := bs[pos].toNat_lt
        have hval_lt : bs[pos].toNat + 256 * rest < 256 ^ (k + 1) := by
          rw [Nat.pow_succ, Nat.mul_comm]
          have hle_rest : rest ≤ 256 ^ k - 1 := Nat.le_sub_one_of_lt hrest_lt
          have hmul : 256 * rest ≤ 256 * (256 ^ k - 1) := Nat.mul_le_mul_left 256 hle_rest
          have hp_pos : 1 ≤ 256 ^ k := Nat.one_le_pow k 256 (by decide)
          have hsub : 256 * (256 ^ k - 1) = 256 * 256 ^ k - 256 := by
            rw [Nat.mul_sub_left_distrib, Nat.mul_one]
          omega
        have hdm := add_mul_div_mod (q := rest) (by decide : 0 < 256) hb_lt
        refine ⟨Nat.add_right_comm pos 1 k, hle_sz, hval_lt, ?_⟩
        rw [ByteArray.extract_eq_extract_append_extract (pos + 1) (Nat.le_add_right pos 1)
            (Nat.le_add_right _ k),
          ByteArray.extract_add_one hpos, hextr]
        have henc : encodeFixedLE (k + 1) (bs[pos].toNat + 256 * rest) =
            [bs[pos]].toByteArray ++ encodeFixedLE k rest := by
          dsimp only [encodeFixedLE, encodeFixedLENat]
          rw [hdm.1, hdm.2, UInt8.ofNat_toNat, toByteArray_cons]
        rw [henc]

private theorem encodeUFixed_of_decodeUFixedAt {α : Type} {k : Nat}
    {ofN : Nat → α} {toN : α → Nat}
    (hto : ∀ {n}, n < 256 ^ k → toN (ofN n) = n)
    {bs : ByteArray} {pos endPos : Nat} {u : α}
    (h : (match decodeFixedLEAt k bs pos with
      | some (n, ep) => some (ofN n, ep) | none => none) = some (u, endPos)) :
    endPos = pos + k ∧ endPos ≤ bs.size ∧ bs.extract pos endPos = encodeFixedLE k (toN u) := by
  cases hdec : decodeFixedLEAt k bs pos with
  | none => simp only [hdec, reduceCtorEq] at h
  | some p =>
    rcases p with ⟨n, pEnd⟩
    simp only [hdec, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    rcases encodeFixedLE_of_decodeFixedLEAt hdec with ⟨rfl, hle, hlt, hex⟩
    exact ⟨rfl, hle, by rw [hex, hto hlt]⟩

private theorem encodeIFixed_of_decodeIFixedAt {α β : Type} {k : Nat}
    {decU : ByteArray → Nat → Option (α × Nat)}
    {encU : α → ByteArray} (ofU : α → β) (toU : β → α)
    (hid : ∀ u, toU (ofU u) = u)
    (hcanon : ∀ {bs pos u ep}, decU bs pos = some (u, ep) →
      ep = pos + k ∧ ep ≤ bs.size ∧ bs.extract pos ep = encU u)
    {bs : ByteArray} {pos endPos : Nat} {u : α} {x : β}
    (hu : decU bs pos = some (u, endPos)) (hx : ofU u = x) :
    endPos = pos + k ∧ endPos ≤ bs.size ∧ bs.extract pos endPos = encU (toU x) := by
  rcases hcanon hu with ⟨rfl, hle, hex⟩
  exact ⟨rfl, hle, by rw [← hx, hid, hex]⟩

/-- Round-trip of fixed-width `u8` decoding (`<= std3`). -/
theorem decodeU8At_encodeU8_append (u : UInt8) (bs0 bs1 : ByteArray) :
    decodeU8At (bs0 ++ encodeU8 u ++ bs1) bs0.size = some (u, bs0.size + 1) := by
  have h := decodeFixedLEAt_encodeFixedLE_append 1 u.toNat u.toNat_lt bs0 bs1
  simp only [decodeU8At, encodeU8, h, UInt8.ofNat_toNat]

/-- Canonicality of `decodeU8At` (`<= std3`). -/
theorem encodeU8_of_decodeU8At {bs : ByteArray} {pos endPos : Nat} {u : UInt8}
    (h : decodeU8At bs pos = some (u, endPos)) :
    endPos = pos + 1 ∧ endPos ≤ bs.size ∧ bs.extract pos endPos = encodeU8 u :=
  encodeUFixed_of_decodeUFixedAt
    (fun hlt => by rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt hlt]) h

/-- Round-trip of fixed-width `u16` decoding (`<= std3`). -/
theorem decodeU16At_encodeU16_append (u : UInt16) (bs0 bs1 : ByteArray) :
    decodeU16At (bs0 ++ encodeU16 u ++ bs1) bs0.size = some (u, bs0.size + 2) := by
  have h := decodeFixedLEAt_encodeFixedLE_append 2 u.toNat u.toNat_lt bs0 bs1
  simp only [decodeU16At, encodeU16, h, UInt16.ofNat_toNat]

/-- Canonicality of `decodeU16At` (`<= std3`). -/
theorem encodeU16_of_decodeU16At {bs : ByteArray} {pos endPos : Nat} {u : UInt16}
    (h : decodeU16At bs pos = some (u, endPos)) :
    endPos = pos + 2 ∧ endPos ≤ bs.size ∧ bs.extract pos endPos = encodeU16 u :=
  encodeUFixed_of_decodeUFixedAt
    (fun hlt => by rw [UInt16.toNat_ofNat', Nat.mod_eq_of_lt hlt]) h

/-- Round-trip of fixed-width `u32` / `f32` bits decoding (`<= std3`). -/
theorem decodeU32At_encodeU32_append (u : UInt32) (bs0 bs1 : ByteArray) :
    decodeU32At (bs0 ++ encodeU32 u ++ bs1) bs0.size = some (u, bs0.size + 4) := by
  have h := decodeFixedLEAt_encodeFixedLE_append 4 u.toNat u.toNat_lt bs0 bs1
  simp only [decodeU32At, encodeU32, h, UInt32.ofNat_toNat]

/-- Canonicality of `decodeU32At` (`<= std3`). -/
theorem encodeU32_of_decodeU32At {bs : ByteArray} {pos endPos : Nat} {u : UInt32}
    (h : decodeU32At bs pos = some (u, endPos)) :
    endPos = pos + 4 ∧ endPos ≤ bs.size ∧ bs.extract pos endPos = encodeU32 u :=
  encodeUFixed_of_decodeUFixedAt
    (fun hlt => by rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt hlt]) h

/-- Round-trip of fixed-width `u64` / `f64` bits decoding (`<= std3`). -/
theorem decodeU64At_encodeU64_append (u : UInt64) (bs0 bs1 : ByteArray) :
    decodeU64At (bs0 ++ encodeU64 u ++ bs1) bs0.size = some (u, bs0.size + 8) := by
  have h := decodeFixedLEAt_encodeFixedLE_append 8 u.toNat u.toNat_lt bs0 bs1
  simp only [decodeU64At, encodeU64, h, UInt64.ofNat_toNat]

/-- Canonicality of `decodeU64At` (`<= std3`). -/
theorem encodeU64_of_decodeU64At {bs : ByteArray} {pos endPos : Nat} {u : UInt64}
    (h : decodeU64At bs pos = some (u, endPos)) :
    endPos = pos + 8 ∧ endPos ≤ bs.size ∧ bs.extract pos endPos = encodeU64 u :=
  encodeUFixed_of_decodeUFixedAt
    (fun hlt => by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hlt]) h

/-- Round-trip of fixed-width `i8` decoding (`<= std3`). -/
theorem decodeI8At_encodeI8_append (x : Int8) (bs0 bs1 : ByteArray) :
    decodeI8At (bs0 ++ encodeI8 x ++ bs1) bs0.size = some (x, bs0.size + 1) := by
  unfold decodeI8At encodeI8; rw [decodeU8At_encodeU8_append]

/-- Canonicality of `decodeI8At` (`<= std3`). -/
theorem encodeI8_of_decodeI8At {bs : ByteArray} {pos endPos : Nat} {x : Int8}
    (h : decodeI8At bs pos = some (x, endPos)) :
    endPos = pos + 1 ∧ endPos ≤ bs.size ∧ bs.extract pos endPos = encodeI8 x := by
  unfold decodeI8At at h; peel_opt h; simp only [Option.some.injEq, Prod.mk.injEq] at h
  exact encodeIFixed_of_decodeIFixedAt Int8.ofUInt8 Int8.toUInt8 (fun _ => rfl)
    encodeU8_of_decodeU8At (by rcases h with ⟨_, rfl⟩; assumption) h.1

/-- Round-trip of fixed-width `i16` decoding (`<= std3`). -/
theorem decodeI16At_encodeI16_append (x : Int16) (bs0 bs1 : ByteArray) :
    decodeI16At (bs0 ++ encodeI16 x ++ bs1) bs0.size = some (x, bs0.size + 2) := by
  unfold decodeI16At encodeI16; rw [decodeU16At_encodeU16_append]

/-- Canonicality of `decodeI16At` (`<= std3`). -/
theorem encodeI16_of_decodeI16At {bs : ByteArray} {pos endPos : Nat} {x : Int16}
    (h : decodeI16At bs pos = some (x, endPos)) :
    endPos = pos + 2 ∧ endPos ≤ bs.size ∧ bs.extract pos endPos = encodeI16 x := by
  unfold decodeI16At at h; peel_opt h; simp only [Option.some.injEq, Prod.mk.injEq] at h
  exact encodeIFixed_of_decodeIFixedAt Int16.ofUInt16 Int16.toUInt16 (fun _ => rfl)
    encodeU16_of_decodeU16At (by rcases h with ⟨_, rfl⟩; assumption) h.1

/-- Round-trip of fixed-width `i32` decoding (`<= std3`). -/
theorem decodeI32At_encodeI32_append (x : Int32) (bs0 bs1 : ByteArray) :
    decodeI32At (bs0 ++ encodeI32 x ++ bs1) bs0.size = some (x, bs0.size + 4) := by
  unfold decodeI32At encodeI32; rw [decodeU32At_encodeU32_append]

/-- Canonicality of `decodeI32At` (`<= std3`). -/
theorem encodeI32_of_decodeI32At {bs : ByteArray} {pos endPos : Nat} {x : Int32}
    (h : decodeI32At bs pos = some (x, endPos)) :
    endPos = pos + 4 ∧ endPos ≤ bs.size ∧ bs.extract pos endPos = encodeI32 x := by
  unfold decodeI32At at h; peel_opt h; simp only [Option.some.injEq, Prod.mk.injEq] at h
  exact encodeIFixed_of_decodeIFixedAt Int32.ofUInt32 Int32.toUInt32 (fun _ => rfl)
    encodeU32_of_decodeU32At (by rcases h with ⟨_, rfl⟩; assumption) h.1

/-- Round-trip of fixed-width `i64` decoding (`<= std3`). -/
theorem decodeI64At_encodeI64_append (x : Int64) (bs0 bs1 : ByteArray) :
    decodeI64At (bs0 ++ encodeI64 x ++ bs1) bs0.size = some (x, bs0.size + 8) := by
  unfold decodeI64At encodeI64; rw [decodeU64At_encodeU64_append]

/-- Canonicality of `decodeI64At` (`<= std3`). -/
theorem encodeI64_of_decodeI64At {bs : ByteArray} {pos endPos : Nat} {x : Int64}
    (h : decodeI64At bs pos = some (x, endPos)) :
    endPos = pos + 8 ∧ endPos ≤ bs.size ∧ bs.extract pos endPos = encodeI64 x := by
  unfold decodeI64At at h; peel_opt h; simp only [Option.some.injEq, Prod.mk.injEq] at h
  exact encodeIFixed_of_decodeIFixedAt Int64.ofUInt64 Int64.toUInt64 (fun _ => rfl)
    encodeU64_of_decodeU64At (by rcases h with ⟨_, rfl⟩; assumption) h.1

end LeanQbe.T.Frontend.Bare

end
