module

public import LeanQbe.T.Logic.FrameCalc.Std
public meta import LeanQbe.T.Logic.FrameCalc.Std
public import LeanQbe.T.Logic.FrameCalc.Std.ArrayView
public import LeanQbe.T.Logic.MemLemmas
public import LeanQbe.T.Logic.FcFieldsExt

/-!
# `framecalc` standard module: `C0`

Bridges for C0's typed `cell` and `array` predicates. Importing this module registers `framecalc`
rules and procedures for C0's typed heap predicates:

* 64-bit aliases (`@[framecalc norm]`): `cell (t := i64)` and `array (t := i64)` normalize eagerly
  to the library's `cell64` and `array64`.
* 8/16/32-bit cells: decoders (`@[framecalc ←]`, tried before `=` in `pass3`) build
  `cell (t := i8/i16/i32)` with an unknown value from a `1`/`2`/`4`-byte buffer; equations
  (`@[framecalc]`) unfold known cells to `bytes a (Int.toBytes k v.toInt)`.
* Typed arrays (`array (t := t)`): `array_isArray`, `@[frameproc LeanQbe.T.array]` via
  `FC.Array.proc` for any `t` whose `t.bytes` evaluates to a positive numeral, `array_nil`, and
  `cons` equations with numeral strides at widths 8, 16, and 32.
* Re-exports `Std.ArrayView` for opt-in `array (t := i32)` <-> `array64` view conversions.
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.FC

open Std Std.ExtHashMap LeanQbe.T

/-! ## 64-bit aliases -/

@[framecalc norm] theorem cell_i64_eq (a v : BitVec 64) :
    cell (t := i64) a v = cell64 a v :=
  (cell64_eq_cell a v).symm

@[framecalc norm] theorem array_i64_eq (a : BitVec 64) (xs : List (BitVec 64)) :
    array (t := i64) a xs = array64 a xs :=
  (array64_eq_array a xs).symm

@[framecalc norm] theorem cell_f64_eq (a v : BitVec 64) :
    cell (t := f64) a v = cell64 a v := by
  unfold cell cell64; rfl

@[framecalc norm] theorem array_f64_eq (a : BitVec 64) (xs : List (BitVec 64)) :
    array (t := f64) a xs = array64 a xs := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih => simp only [array, array64, cell_f64_eq, ih]; rfl

/-! ## Cells of 8, 16, and 32 bits -/

private theorem cell_bits_eq_bytes (n k : Nat) (hn : n = 8 * k) (a : BitVec 64) (v : BitVec n) :
    cell (t := .bits n) a v = bytes a (Int.toBytes k v.toInt) := by
  subst hn
  have hk : (Ty.bits (8 * k)).bytes = k := by simp only [Ty.bytes, Ty.size]; omega
  unfold cell bytes
  dsimp only [toBits]
  rw [hk, BitVec.setWidth_eq]

private theorem cell_bits_of_bytes (n k : Nat) (hn : n = 8 * k) (a : BitVec 64)
    (bs : List UInt8) (hl : bs.length = k) (m : Mem 64) (h : bytes a bs m) :
    cell (t := .bits n) a (BitVec.ofInt n (Int.ofBytes bs)) m := by
  rw [cell_bits_eq_bytes n k hn, toBytes_ofInt_ofBytes n k hn hl]
  exact h

/-- Cell decoding: a 1-byte buffer is an `i8` cell holding its decoded value. -/
@[framecalc ←] theorem cell_i8_of_bytes (a : BitVec 64) (bs : List UInt8)
    (hl : Later (bs.length = 1)) (m : Mem 64) (h : bytes a bs m) :
    cell (t := i8) a (BitVec.ofInt 8 (Int.ofBytes bs)) m :=
  cell_bits_of_bytes 8 1 rfl a bs hl m h

@[framecalc] theorem cell_i8_eq_bytes (a : BitVec 64) (v : BitVec 8) :
    cell (t := i8) a v = bytes a (Int.toBytes 1 v.toInt) :=
  cell_bits_eq_bytes 8 1 rfl a v

/-- Cell decoding: a 2-byte buffer is an `i16` cell holding its decoded value. -/
@[framecalc ←] theorem cell_i16_of_bytes (a : BitVec 64) (bs : List UInt8)
    (hl : Later (bs.length = 2)) (m : Mem 64) (h : bytes a bs m) :
    cell (t := i16) a (BitVec.ofInt 16 (Int.ofBytes bs)) m :=
  cell_bits_of_bytes 16 2 rfl a bs hl m h

@[framecalc] theorem cell_i16_eq_bytes (a : BitVec 64) (v : BitVec 16) :
    cell (t := i16) a v = bytes a (Int.toBytes 2 v.toInt) :=
  cell_bits_eq_bytes 16 2 rfl a v

/-- Cell decoding: a 4-byte buffer is an `i32` cell holding its decoded value. -/
@[framecalc ←] theorem cell_i32_of_bytes (a : BitVec 64) (bs : List UInt8)
    (hl : Later (bs.length = 4)) (m : Mem 64) (h : bytes a bs m) :
    cell (t := i32) a (BitVec.ofInt 32 (Int.ofBytes bs)) m :=
  cell_bits_of_bytes 32 4 rfl a bs hl m h

@[framecalc] theorem cell_i32_eq_bytes (a : BitVec 64) (v : BitVec 32) :
    cell (t := i32) a v = bytes a (Int.toBytes 4 v.toInt) :=
  cell_bits_eq_bytes 32 4 rfl a v

/-! ## Typed arrays -/

theorem array_isArray (t : Ty) (n : Nat) (hn : t.bytes = n) :
    IsArray n (cell (t := t)) (array (t := t)) :=
  ⟨array_nil, fun a x xs => by rw [array_cons, hn]⟩

attribute [framecalc] LeanQbe.T.array_nil

@[framecalc] theorem array_i8_cons (a : BitVec 64) (x : BitVec 8) (xs : List (BitVec 8)) :
    array (t := i8) a (x :: xs) = (cell (t := i8) a x ⋆ array (t := i8) (a + 1) xs) := rfl

@[framecalc] theorem array_i16_cons (a : BitVec 64) (x : BitVec 16) (xs : List (BitVec 16)) :
    array (t := i16) a (x :: xs) = (cell (t := i16) a x ⋆ array (t := i16) (a + 2) xs) := rfl

@[framecalc] theorem array_i32_cons (a : BitVec 64) (x : BitVec 32) (xs : List (BitVec 32)) :
    array (t := i32) a (x :: xs) = (cell (t := i32) a x ⋆ array (t := i32) (a + 4) xs) := rfl

/-! ## `bytesOf` lengths and `array → bytes` bridges -/

@[scoped grind hom] theorem bytesOf_i8_length (xs : List (BitVec 8)) :
    (bytesOf (t := i8) xs).length = xs.length := by
  simpa [Ty.bytes, Ty.size, i8] using bytesOf_length (t := i8) xs

@[scoped grind hom] theorem bytesOf_i16_length (xs : List (BitVec 16)) :
    (bytesOf (t := i16) xs).length = 2 * xs.length := by
  simpa [Ty.bytes, Ty.size, i16] using bytesOf_length (t := i16) xs

@[scoped grind hom] theorem bytesOf_i32_length (xs : List (BitVec 32)) :
    (bytesOf (t := i32) xs).length = 4 * xs.length := by
  simpa [Ty.bytes, Ty.size, i32] using bytesOf_length (t := i32) xs

@[scoped grind hom] theorem bytesOf_i64_length (xs : List (BitVec 64)) :
    (bytesOf (t := i64) xs).length = 8 * xs.length := by
  simpa [Ty.bytes, Ty.size, i64] using bytesOf_length (t := i64) xs

/-- Opt-in `→` bridges from typed arrays to raw `bytes` (pass via `framecalc [→ array64_to_bytes]`
or `attribute [local framecalc →]`). Not registered globally because eager conversion of
`array a (xs.take 0)` breaks `arraySlice` repack during `C0Stepper` loads/stores. -/
theorem array64_to_bytes (a : BitVec 64) (xs : List (BitVec 64))
    (hfit : 8 * xs.length ≤ 2 ^ 64) (m : Mem 64) (hm : array64 a xs m) :
    bytes a (bytesOf (t := i64) xs) m := by
  rw [array64_eq_array] at hm
  exact (array_eq_bytesOf (t := i64) a xs hfit hm).symm

theorem array_i32_to_bytes (a : BitVec 64) (xs : List (BitVec 32))
    (hfit : 4 * xs.length ≤ 2 ^ 64) (m : Mem 64) (hm : array (t := i32) a xs m) :
    bytes a (bytesOf (t := i32) xs) m :=
  (array_eq_bytesOf (t := i32) a xs hfit hm).symm

theorem array_i16_to_bytes (a : BitVec 64) (xs : List (BitVec 16))
    (hfit : 2 * xs.length ≤ 2 ^ 64) (m : Mem 64) (hm : array (t := i16) a xs m) :
    bytes a (bytesOf (t := i16) xs) m :=
  (array_eq_bytesOf (t := i16) a xs hfit hm).symm

theorem array_i8_to_bytes (a : BitVec 64) (xs : List (BitVec 8))
    (hfit : xs.length ≤ 2 ^ 64) (m : Mem 64) (hm : array (t := i8) a xs m) :
    bytes a (bytesOf (t := i8) xs) m :=
  (array_eq_bytesOf (t := i8) a xs (by simpa [Ty.bytes, Ty.size, i8] using hfit) hm).symm

/-! ## Scaled `BitVec 32 → 64` and shift `[scoped grind hom]` bridges -/

theorem bv32_setWidth64_toNat (x : BitVec 32) :
    (BitVec.setWidth 64 x).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]

theorem bv32_setWidth64_mul2_toNat (x : BitVec 32) :
    (BitVec.setWidth 64 x * 2#64).toNat = 2 * x.toNat := by
  rw [BitVec.toNat_mul, bv32_setWidth64_toNat, BitVec.toNat_ofNat]
  have := x.isLt
  rw [show (2 : Nat) % 2 ^ 64 = 2 from rfl, Nat.mul_comm, Nat.mod_eq_of_lt (by omega)]

theorem bv32_mul2_setWidth64_toNat (x : BitVec 32) :
    (2#64 * BitVec.setWidth 64 x).toNat = 2 * x.toNat := by
  rw [BitVec.mul_comm]; exact bv32_setWidth64_mul2_toNat x

theorem bv32_setWidth64_mul4_toNat (x : BitVec 32) :
    (BitVec.setWidth 64 x * 4#64).toNat = 4 * x.toNat := by
  rw [BitVec.toNat_mul, bv32_setWidth64_toNat, BitVec.toNat_ofNat]
  have := x.isLt
  rw [show (4 : Nat) % 2 ^ 64 = 4 from rfl, Nat.mul_comm, Nat.mod_eq_of_lt (by omega)]

theorem bv32_mul4_setWidth64_toNat (x : BitVec 32) :
    (4#64 * BitVec.setWidth 64 x).toNat = 4 * x.toNat := by
  rw [BitVec.mul_comm]; exact bv32_setWidth64_mul4_toNat x

theorem bv32_setWidth64_mul_ofNat4_toNat (x : BitVec 32) :
    (BitVec.setWidth 64 x * BitVec.ofNat 64 4).toNat = 4 * x.toNat :=
  bv32_setWidth64_mul4_toNat x

theorem bv32_mul_ofNat4_setWidth64_toNat (x : BitVec 32) :
    (BitVec.ofNat 64 4 * BitVec.setWidth 64 x).toNat = 4 * x.toNat :=
  bv32_mul4_setWidth64_toNat x

theorem bv32_setWidth64_mul8_toNat (x : BitVec 32) :
    (BitVec.setWidth 64 x * 8#64).toNat = 8 * x.toNat := by
  rw [BitVec.toNat_mul, bv32_setWidth64_toNat, BitVec.toNat_ofNat]
  have := x.isLt
  rw [show (8 : Nat) % 2 ^ 64 = 8 from rfl, Nat.mul_comm, Nat.mod_eq_of_lt (by omega)]

theorem bv32_mul8_setWidth64_toNat (x : BitVec 32) :
    (8#64 * BitVec.setWidth 64 x).toNat = 8 * x.toNat := by
  rw [BitVec.mul_comm]; exact bv32_setWidth64_mul8_toNat x

theorem bv32_setWidth64_mul_ofNat8_toNat (x : BitVec 32) :
    (BitVec.setWidth 64 x * BitVec.ofNat 64 8).toNat = 8 * x.toNat :=
  bv32_setWidth64_mul8_toNat x

theorem bv32_mul_ofNat8_setWidth64_toNat (x : BitVec 32) :
    (BitVec.ofNat 64 8 * BitVec.setWidth 64 x).toNat = 8 * x.toNat :=
  bv32_mul8_setWidth64_toNat x

theorem bv32_setWidth64_shl1_nat_toNat (x : BitVec 32) :
    (BitVec.setWidth 64 x <<< (1 : Nat)).toNat = 2 * x.toNat := by
  rw [BitVec.toNat_shiftLeft, bv32_setWidth64_toNat, Nat.shiftLeft_eq]
  have := x.isLt; rw [Nat.mul_comm, Nat.mod_eq_of_lt (by omega)]

theorem bv32_setWidth64_shl1_toNat (x : BitVec 32) :
    (BitVec.setWidth 64 x <<< 1#64).toNat = 2 * x.toNat := by
  rw [BitVec.shiftLeft_eq']; exact bv32_setWidth64_shl1_nat_toNat x

theorem bv32_setWidth64_shl2_nat_toNat (x : BitVec 32) :
    (BitVec.setWidth 64 x <<< (2 : Nat)).toNat = 4 * x.toNat := by
  rw [BitVec.toNat_shiftLeft, bv32_setWidth64_toNat, Nat.shiftLeft_eq]
  have := x.isLt; rw [Nat.mul_comm, Nat.mod_eq_of_lt (by omega)]

theorem bv32_setWidth64_shl2_toNat (x : BitVec 32) :
    (BitVec.setWidth 64 x <<< 2#64).toNat = 4 * x.toNat := by
  rw [BitVec.shiftLeft_eq']; exact bv32_setWidth64_shl2_nat_toNat x

theorem bv32_setWidth64_shl_ofNat2_toNat (x : BitVec 32) :
    (BitVec.setWidth 64 x <<< BitVec.ofNat 64 2).toNat = 4 * x.toNat :=
  bv32_setWidth64_shl2_toNat x

theorem bv32_setWidth64_shl3_nat_toNat (x : BitVec 32) :
    (BitVec.setWidth 64 x <<< (3 : Nat)).toNat = 8 * x.toNat := by
  rw [BitVec.toNat_shiftLeft, bv32_setWidth64_toNat, Nat.shiftLeft_eq]
  have := x.isLt; rw [Nat.mul_comm, Nat.mod_eq_of_lt (by omega)]

theorem bv32_setWidth64_shl3_toNat (x : BitVec 32) :
    (BitVec.setWidth 64 x <<< 3#64).toNat = 8 * x.toNat := by
  rw [BitVec.shiftLeft_eq']; exact bv32_setWidth64_shl3_nat_toNat x

theorem bv32_setWidth64_shl_ofNat3_toNat (x : BitVec 32) :
    (BitVec.setWidth 64 x <<< BitVec.ofNat 64 3).toNat = 8 * x.toNat :=
  bv32_setWidth64_shl3_toNat x

theorem bv64_shl1_nat_toNat (x : BitVec 64) :
    (x <<< (1 : Nat)).toNat = (2 * x.toNat) % 2 ^ 64 := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mul_comm]

theorem bv64_shl1_toNat (x : BitVec 64) :
    (x <<< 1#64).toNat = (2 * x.toNat) % 2 ^ 64 := by
  rw [BitVec.shiftLeft_eq', show (1#64).toNat = 1 from rfl]; exact bv64_shl1_nat_toNat x

theorem bv64_shl2_nat_toNat (x : BitVec 64) :
    (x <<< (2 : Nat)).toNat = (4 * x.toNat) % 2 ^ 64 := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mul_comm]

theorem bv64_shl2_toNat (x : BitVec 64) :
    (x <<< 2#64).toNat = (4 * x.toNat) % 2 ^ 64 := by
  rw [BitVec.shiftLeft_eq']; exact bv64_shl2_nat_toNat x

theorem bv64_shl3_nat_toNat (x : BitVec 64) :
    (x <<< (3 : Nat)).toNat = (8 * x.toNat) % 2 ^ 64 := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mul_comm]

theorem bv64_shl3_toNat (x : BitVec 64) :
    (x <<< 3#64).toNat = (8 * x.toNat) % 2 ^ 64 := by
  rw [BitVec.shiftLeft_eq']; exact bv64_shl3_nat_toNat x

theorem bv64_mul4_toNat (k : BitVec 64) :
    (k * 4#64).toNat = (4 * k.toNat) % 2 ^ 64 := by
  rw [BitVec.toNat_mul, show (4#64).toNat = 4 from rfl, Nat.mul_comm]

theorem bv64_mul4_left_toNat (k : BitVec 64) :
    (4#64 * k).toNat = (4 * k.toNat) % 2 ^ 64 := by
  rw [BitVec.mul_comm]; exact bv64_mul4_toNat k

theorem bv64_mul_ofNat4_toNat (k : BitVec 64) :
    (k * BitVec.ofNat 64 4).toNat = (4 * k.toNat) % 2 ^ 64 :=
  bv64_mul4_toNat k

theorem bv64_mul_ofNat4_left_toNat (k : BitVec 64) :
    (BitVec.ofNat 64 4 * k).toNat = (4 * k.toNat) % 2 ^ 64 :=
  bv64_mul4_left_toNat k

theorem bv64_mul8_toNat (k : BitVec 64) :
    (k * 8#64).toNat = (8 * k.toNat) % 2 ^ 64 := by
  rw [BitVec.toNat_mul, show (8#64).toNat = 8 from rfl, Nat.mul_comm]

theorem bv64_mul8_left_toNat (k : BitVec 64) :
    (8#64 * k).toNat = (8 * k.toNat) % 2 ^ 64 := by
  rw [BitVec.mul_comm]; exact bv64_mul8_toNat k

theorem bv64_mul_ofNat8_toNat (k : BitVec 64) :
    (k * BitVec.ofNat 64 8).toNat = (8 * k.toNat) % 2 ^ 64 :=
  bv64_mul8_toNat k

theorem bv64_mul_ofNat8_left_toNat (k : BitVec 64) :
    (BitVec.ofNat 64 8 * k).toNat = (8 * k.toNat) % 2 ^ 64 :=
  bv64_mul8_left_toNat k

theorem bv32_shr1_nat_toNat (x : BitVec 32) :
    (x >>> (1 : Nat)).toNat = x.toNat / 2 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one]

theorem bv32_shr1_toNat (x : BitVec 32) :
    (x >>> 1#32).toNat = x.toNat / 2 := by
  rw [BitVec.ushiftRight_eq', show (1#32).toNat = 1 from rfl]; exact bv32_shr1_nat_toNat x

theorem bv32_shr1_ofNat_toNat (x : BitVec 32) :
    (x >>> BitVec.ofNat 32 1).toNat = x.toNat / 2 :=
  bv32_shr1_toNat x

theorem bv32_setWidth64_shr1_nat_toNat (x : BitVec 32) :
    (BitVec.setWidth 64 (x >>> (1 : Nat))).toNat = x.toNat / 2 := by
  rw [bv32_setWidth64_toNat, bv32_shr1_nat_toNat]

theorem bv32_setWidth64_shr1_toNat (x : BitVec 32) :
    (BitVec.setWidth 64 (x >>> 1#32)).toNat = x.toNat / 2 := by
  rw [bv32_setWidth64_toNat, bv32_shr1_toNat]

theorem bv32_setWidth64_shr1_mul4_toNat (x : BitVec 32) :
    (BitVec.setWidth 64 (x >>> 1#32) * 4#64).toNat = 4 * (x.toNat / 2) := by
  rw [bv32_setWidth64_mul4_toNat, bv32_shr1_toNat]

theorem bv32_setWidth64_shr1_nat_mul4_toNat (x : BitVec 32) :
    (BitVec.setWidth 64 (x >>> (1 : Nat)) * 4#64).toNat = 4 * (x.toNat / 2) := by
  rw [bv32_setWidth64_mul4_toNat, bv32_shr1_nat_toNat]

theorem bv32_mul4_setWidth64_shr1_toNat (x : BitVec 32) :
    (4#64 * BitVec.setWidth 64 (x >>> 1#32)).toNat = 4 * (x.toNat / 2) := by
  rw [bv32_mul4_setWidth64_toNat, bv32_shr1_toNat]

theorem bv32_mul4_setWidth64_shr1_nat_toNat (x : BitVec 32) :
    (4#64 * BitVec.setWidth 64 (x >>> (1 : Nat))).toNat = 4 * (x.toNat / 2) := by
  rw [bv32_mul4_setWidth64_toNat, bv32_shr1_nat_toNat]

theorem bv32_setWidth64_shr1_mul8_toNat (x : BitVec 32) :
    (BitVec.setWidth 64 (x >>> 1#32) * 8#64).toNat = 8 * (x.toNat / 2) := by
  rw [bv32_setWidth64_mul8_toNat, bv32_shr1_toNat]

theorem bv32_setWidth64_shr1_nat_mul8_toNat (x : BitVec 32) :
    (BitVec.setWidth 64 (x >>> (1 : Nat)) * 8#64).toNat = 8 * (x.toNat / 2) := by
  rw [bv32_setWidth64_mul8_toNat, bv32_shr1_nat_toNat]

theorem bv32_mul8_setWidth64_shr1_toNat (x : BitVec 32) :
    (8#64 * BitVec.setWidth 64 (x >>> 1#32)).toNat = 8 * (x.toNat / 2) := by
  rw [bv32_mul8_setWidth64_toNat, bv32_shr1_toNat]

theorem bv32_mul8_setWidth64_shr1_nat_toNat (x : BitVec 32) :
    (8#64 * BitVec.setWidth 64 (x >>> (1 : Nat))).toNat = 8 * (x.toNat / 2) := by
  rw [bv32_mul8_setWidth64_toNat, bv32_shr1_nat_toNat]

theorem bv32_setWidth64_shr1_shl2_toNat (x : BitVec 32) :
    (BitVec.setWidth 64 (x >>> 1#32) <<< 2#64).toNat = 4 * (x.toNat / 2) := by
  rw [bv32_setWidth64_shl2_toNat, bv32_shr1_toNat]

theorem bv32_setWidth64_shr1_shl2_nat_toNat (x : BitVec 32) :
    (BitVec.setWidth 64 (x >>> 1#32) <<< (2 : Nat)).toNat = 4 * (x.toNat / 2) := by
  rw [bv32_setWidth64_shl2_nat_toNat, bv32_shr1_toNat]

theorem bv32_setWidth64_shr1_nat_shl2_toNat (x : BitVec 32) :
    (BitVec.setWidth 64 (x >>> (1 : Nat)) <<< 2#64).toNat = 4 * (x.toNat / 2) := by
  rw [bv32_setWidth64_shl2_toNat, bv32_shr1_nat_toNat]

theorem bv32_setWidth64_shr1_nat_shl2_nat_toNat (x : BitVec 32) :
    (BitVec.setWidth 64 (x >>> (1 : Nat)) <<< (2 : Nat)).toNat = 4 * (x.toNat / 2) := by
  rw [bv32_setWidth64_shl2_nat_toNat, bv32_shr1_nat_toNat]

theorem bv32_setWidth64_shr1_shl3_toNat (x : BitVec 32) :
    (BitVec.setWidth 64 (x >>> 1#32) <<< 3#64).toNat = 8 * (x.toNat / 2) := by
  rw [bv32_setWidth64_shl3_toNat, bv32_shr1_toNat]

theorem bv32_setWidth64_shr1_shl3_nat_toNat (x : BitVec 32) :
    (BitVec.setWidth 64 (x >>> 1#32) <<< (3 : Nat)).toNat = 8 * (x.toNat / 2) := by
  rw [bv32_setWidth64_shl3_nat_toNat, bv32_shr1_toNat]

theorem bv32_setWidth64_shr1_nat_shl3_toNat (x : BitVec 32) :
    (BitVec.setWidth 64 (x >>> (1 : Nat)) <<< 3#64).toNat = 8 * (x.toNat / 2) := by
  rw [bv32_setWidth64_shl3_toNat, bv32_shr1_nat_toNat]

theorem bv32_setWidth64_shr1_nat_shl3_nat_toNat (x : BitVec 32) :
    (BitVec.setWidth 64 (x >>> (1 : Nat)) <<< (3 : Nat)).toNat = 8 * (x.toNat / 2) := by
  rw [bv32_setWidth64_shl3_nat_toNat, bv32_shr1_nat_toNat]

theorem bv32_and_7fffffff_toNat (x : BitVec 32) :
    (x &&& 0x7FFFFFFF#32).toNat = x.toNat % 2 ^ 31 := by
  rw [BitVec.toNat_and, show (0x7FFFFFFF#32).toNat = 2 ^ 31 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]

theorem bv32_zeroExtend64_toNat (x : BitVec 32) :
    (BitVec.zeroExtend 64 x).toNat = x.toNat := by
  rw [BitVec.zeroExtend_eq_setWidth]
  exact bv32_setWidth64_toNat x

private theorem bv64_and_not_pow2_sub_one_toNat (x : BitVec 64) (k : Nat) (hk : k ≤ 64) :
    (x &&& ~~~(BitVec.ofNat 64 (2 ^ k - 1))).toNat = x.toNat - x.toNat % 2 ^ k := by
  have hrhs : x.toNat - x.toNat % 2 ^ k = (x.toNat >>> k) <<< k := by
    rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.mul_comm]
    have hdm := Nat.div_add_mod x.toNat (2 ^ k)
    omega
  rw [hrhs]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [BitVec.testBit_toNat, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_ofNat,
    Nat.testBit_two_pow_sub_one, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
  by_cases hi : i < 64
  · by_cases hik : i < k
    · have hge : ¬ (k ≤ i) := Nat.not_le.mpr hik
      simp [hi, hik, hge]
    · have hge : k ≤ i := Nat.le_of_not_lt hik
      have hsub : k + (i - k) = i := Nat.add_sub_of_le hge
      simp [hi, hik, hge, hsub, BitVec.testBit_toNat]
  · have hge : k ≤ i := Nat.le_trans hk (Nat.le_of_not_lt hi)
    have hsub : k + (i - k) = i := Nat.add_sub_of_le hge
    simp [hi, hge, hsub, BitVec.testBit_toNat, BitVec.getLsbD_of_ge x i (Nat.le_of_not_lt hi)]

theorem bv64_and_not3_toNat (x : BitVec 64) :
    (x &&& ~~~3#64).toNat = x.toNat - x.toNat % 4 :=
  bv64_and_not_pow2_sub_one_toNat x 2 (by decide)

theorem bv64_and_not7_toNat (x : BitVec 64) :
    (x &&& ~~~7#64).toNat = x.toNat - x.toNat % 8 :=
  bv64_and_not_pow2_sub_one_toNat x 3 (by decide)

theorem bv64_and_not15_toNat (x : BitVec 64) :
    (x &&& ~~~15#64).toNat = x.toNat - x.toNat % 16 :=
  bv64_and_not_pow2_sub_one_toNat x 4 (by decide)

theorem bv64_and_not31_toNat (x : BitVec 64) :
    (x &&& ~~~31#64).toNat = x.toNat - x.toNat % 32 :=
  bv64_and_not_pow2_sub_one_toNat x 5 (by decide)

theorem bv64_and_not63_toNat (x : BitVec 64) :
    (x &&& ~~~63#64).toNat = x.toNat - x.toNat % 64 :=
  bv64_and_not_pow2_sub_one_toNat x 6 (by decide)

/-- Every byte list of length `4 * k` decodes to `k` little-endian `BitVec 32` words. -/
theorem exists_words32 (k : Nat) (bs : List UInt8) (hlen : bs.length = 4 * k) :
    ∃ ws : List (BitVec 32), ws.length = k ∧ bytesOf (t := i32) ws = bs :=
  exists_words32_flatMap k bs hlen

/-- Every byte list of length `8 * k` decodes to `k` little-endian `BitVec 64` words. -/
theorem exists_words64 (k : Nat) (bs : List UInt8) (hlen : bs.length = 8 * k) :
    ∃ ws : List (BitVec 64), ws.length = k ∧ bytes64 ws = bs :=
  exists_words64_flatMap k bs hlen

/-- Injectivity of little-endian 64-bit word serialization (`bytesOf (t := i64)`). -/
theorem bytesOf_i64_inj : ∀ {xs ys : List (BitVec 64)}, xs.length = ys.length →
    bytesOf (t := i64) xs = bytesOf (t := i64) ys → xs = ys
  | [], [], _, _ => rfl
  | x :: xs, y :: ys, hlen, hEq => by
    change Int.toBytes 8 x.toInt ++ bytesOf (t := i64) xs =
      Int.toBytes 8 y.toInt ++ bytesOf (t := i64) ys at hEq
    have hx8 := Int.toBytes_length 8 x.toInt; have hy8 := Int.toBytes_length 8 y.toInt
    have hhd : Int.toBytes 8 x.toInt = Int.toBytes 8 y.toInt := by
      have ht := congrArg (List.take 8) hEq
      rwa [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega),
        List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)] at ht
    have htl : bytesOf (t := i64) xs = bytesOf (t := i64) ys := by
      have hd := congrArg (List.drop 8) hEq
      rwa [List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega),
        List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega),
        List.nil_append, List.nil_append] at hd
    rw [← BitVec.ofInt_ofBytes_toBytes 64 8 rfl x, ← BitVec.ofInt_ofBytes_toBytes 64 8 rfl y, hhd,
      bytesOf_i64_inj (by simp at hlen; exact hlen) htl]

/-- Convert a `bytes p bs` chunk of length `8 * k` into `array64 p ws` with `bytesOf ws = bs`. -/
theorem bytes_to_array64 {p : BitVec 64} {k : Nat} {bs : List UInt8}
    (hk : 8 * k ≤ 2 ^ 64) (hlen : bs.length = 8 * k) :
    ∃ ws : List (BitVec 64), ws.length = k ∧ bytesOf (t := i64) ws = bs ∧
      bytes p bs = array64 p ws := by
  have h1 : ∀ (a : BitVec 64) (ws : List (BitVec 64)), 8 * ws.length ≤ 2 ^ 64 →
      bytes a (bytesOf (t := i64) ws) = array64 a ws := by
    intro a ws; induction ws generalizing a with
    | nil => intro _; exact bytes_nil a
    | cons w ws ih =>
      intro hle
      have hsp := bytes_append_split a (Int.toBytes 8 w.toInt) (bytesOf (t := i64) ws) 8
        (Int.toBytes_length 8 w.toInt)
        (by rw [List.length_append, Int.toBytes_length, bytesOf_i64_length]; simp at hle; omega)
      change bytes a (Int.toBytes 8 w.toInt ++ bytesOf (t := i64) ws) =
        (cell64 a w ⋆ array64 (a + 8#64) ws)
      rw [hsp, ← cell64_eq_bytes, ih (a + 8#64) (by simp at hle; omega)]
  obtain ⟨ws, hwlen, hbytes⟩ := exists_words64 k bs hlen
  exact ⟨ws, hwlen, hbytes, hbytes ▸ h1 p ws (hwlen ▸ hk)⟩

attribute [scoped grind hom]
  bv32_setWidth64_toNat bv32_zeroExtend64_toNat BitVec.toNat_ofBool
  bv64_and_not3_toNat bv64_and_not7_toNat bv64_and_not15_toNat
  bv64_and_not31_toNat bv64_and_not63_toNat
  bv32_setWidth64_mul2_toNat bv32_mul2_setWidth64_toNat
  bv32_setWidth64_mul4_toNat bv32_mul4_setWidth64_toNat
  bv32_setWidth64_mul_ofNat4_toNat bv32_mul_ofNat4_setWidth64_toNat
  bv32_setWidth64_mul8_toNat bv32_mul8_setWidth64_toNat
  bv32_setWidth64_mul_ofNat8_toNat bv32_mul_ofNat8_setWidth64_toNat
  bv32_setWidth64_shl1_nat_toNat bv32_setWidth64_shl1_toNat
  bv32_setWidth64_shl2_nat_toNat bv32_setWidth64_shl2_toNat bv32_setWidth64_shl_ofNat2_toNat
  bv32_setWidth64_shl3_nat_toNat bv32_setWidth64_shl3_toNat bv32_setWidth64_shl_ofNat3_toNat
  bv64_shl1_nat_toNat bv64_shl1_toNat
  bv64_shl2_nat_toNat bv64_shl2_toNat bv64_shl3_nat_toNat bv64_shl3_toNat
  bv64_mul4_toNat bv64_mul4_left_toNat bv64_mul_ofNat4_toNat bv64_mul_ofNat4_left_toNat
  bv64_mul8_toNat bv64_mul8_left_toNat bv64_mul_ofNat8_toNat bv64_mul_ofNat8_left_toNat
  bv32_shr1_nat_toNat bv32_shr1_toNat bv32_shr1_ofNat_toNat
  bv32_setWidth64_shr1_nat_toNat bv32_setWidth64_shr1_toNat
  bv32_setWidth64_shr1_mul4_toNat bv32_setWidth64_shr1_nat_mul4_toNat
  bv32_mul4_setWidth64_shr1_toNat bv32_mul4_setWidth64_shr1_nat_toNat
  bv32_setWidth64_shr1_mul8_toNat bv32_setWidth64_shr1_nat_mul8_toNat
  bv32_mul8_setWidth64_shr1_toNat bv32_mul8_setWidth64_shr1_nat_toNat
  bv32_setWidth64_shr1_shl2_toNat bv32_setWidth64_shr1_shl2_nat_toNat
  bv32_setWidth64_shr1_nat_shl2_toNat bv32_setWidth64_shr1_nat_shl2_nat_toNat
  bv32_setWidth64_shr1_shl3_toNat bv32_setWidth64_shr1_shl3_nat_toNat
  bv32_setWidth64_shr1_nat_shl3_toNat bv32_setWidth64_shr1_nat_shl3_nat_toNat
  bv32_and_7fffffff_toNat

end LeanQbe.T.FC

end

set_option compiler.extract_closed false
set_option compiler.reuse false
set_option genInjectivity false
set_option genSizeOf false
set_option genSizeOfSpec false
set_option genCtorIdx false

namespace FC.C0

open Lean Meta

public meta section

initialize c0KindMemoRef : IO.Ref (Std.HashMap Expr (Option Nat)) ← IO.mkRef {}

end

meta section

private initialize c0KindCacheRef : IO.Ref (Array (Expr × Option Nat)) ← IO.mkRef #[]

initialize FC.registerAddrCacheClearer do
  c0KindMemoRef.set {}
  c0KindCacheRef.set #[]

private def findCache (t : Expr) (arr : Array (Expr × Option Nat)) :
    Nat → Nat → Option (Option Nat)
  | 0, _ => none
  | rem + 1, i =>
    let (k, v) := arr[i]!
    if k == t then some v else findCache t arr rem (i + 1)

private def fastElemBytes? (t : Expr) : Option Nat :=
  match t.constName? with
  | some (.str (.str (.str .anonymous "LeanQbe") "T") s) =>
    if s == "i8" then some 1
    else if s == "i16" then some 2
    else if s == "i32" then some 4
    else if s == "i64" || s == "f64" then some 8
    else none
  | _ => none

private def evalElemBytesMemo (t : Expr) : MetaM (Option Nat) := do
  if let some n := fastElemBytes? t then return some n
  let cacheable := !t.hasFVar && !t.hasMVar && !t.hasLooseBVars
  if cacheable then
    let arr ← c0KindCacheRef.get
    if let some res := findCache t arr arr.size 0 then
      return res
  let bytesWhnf ← whnf (mkApp (mkConst ``LeanQbe.T.Ty.bytes) t)
  let n? := match FC.natLit? bytesWhnf with
    | some n => if n > 0 then some n else none
    | none => none
  if cacheable then
    c0KindCacheRef.modify fun arr =>
      let arr := if arr.size > 1024 then #[] else arr
      arr.push (t, n?)
  return n?

end

public meta section

/-- Recognises `array (t := t) a xs` for any type `t` whose `t.bytes` evaluates to a positive
numeral (memoized by `t`). -/
def arrayKind : FC.Array.Kind := fun e => do
  unless e.isAppOfArity ``LeanQbe.T.array 3 do return none
  let t := e.getArg! 0
  let some n ← evalElemBytesMemo t | return none
  let nE := mkNatLit n
  let hn := mkApp2 (mkConst ``Eq.refl [Level.succ Level.zero]) (mkConst ``Nat) nE
  return some {
    addr := e.getArg! 1
    list := e.getArg! 2
    elemBytes := n
    elem := mkApp (mkConst ``LeanQbe.T.cell) t
    arr := mkApp (mkConst ``LeanQbe.T.array) t
    isArray := mkApp3 (mkConst ``LeanQbe.T.FC.array_isArray) t nE hn
  }

@[frameproc LeanQbe.T.array] def arraySlice : FC.FrameProc :=
  FC.Array.proc arrayKind

end

end FC.C0
