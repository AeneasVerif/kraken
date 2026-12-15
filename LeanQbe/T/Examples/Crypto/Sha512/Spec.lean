/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/-!
# Pure Mathematical Specification: FIPS 180-4 SHA-512, RFC 2104 HMAC-SHA512, & RFC 5869 HKDF

Pure, self-contained (`Init`-only, `0` IR/compiler/ISA imports, `<= std3`) cryptographic reference
specifications and algebraic streaming equivalence theorems:

1. **FIPS 180-4 SHA-512 (§4.1.3, §4.2.3, §5.1.2, §5.3.5, §6.4.2)**:
   - 64-bit word operations `ch`, `maj`, `bigSigma0` (`Σ₀`), `bigSigma1` (`Σ₁`),
     `smallSigma0` (`σ₀`), and `smallSigma1` (`σ₁`).
   - All `80` 64-bit round constants `K512` and `8` initial hash words `initState512` (`H₀`).
   - Big-endian byte serialization (`u64ToBytesBE`, `bytesToU64BE`, `u128ToBytesBE`,
     `State512.toBytesBE`, `Block512.ofBytesBE`).
   - Textbook 80-word schedule `expandSchedule`, `sha512Round`, `sha512Compress`, `sha512Pad`,
     and `sha512`, plus 16-word rolling-register schedule equivalence (`sha512Compress_rolling_eq`
     and `sha512Compress_unrolled_eq`) and streaming tail-padding decomposition.
2. **RFC 2104 HMAC-SHA512**:
   - Block size `B = 128`, digest size `L = 64`, `hmacNormalizeKey`, `xorPad`, `hmacSha512`,
     and streaming inner/outer state decomposition.
3. **RFC 5869 HKDF-SHA512**:
   - `hkdfExtractSha512` (with `hkdfExtractSha512_eq_hmacSha512`), `hkdfExpandSha512`, and
     one-shot `hkdfSha512`.
4. **Kernel-checked official test vectors (`by decide`)**:
   - NIST FIPS 180-4 SHA-512 (`""`, `"abc"`, and the 112-byte 2-block boundary message).
   - RFC 4231 HMAC-SHA512 (Test Cases 1, 2, 3, 4, 6, and 7).
   - RFC 5869 HKDF-SHA512 (Test Cases 1, 2, and 3).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Crypto.Sha512.Spec

/-! ## 1. 64-Bit Words, State, Block, & Big-Endian Byte Conversions -/

public abbrev Word64 := BitVec 64

/-- Eight 64-bit working/chaining state words `a..h` (`H[0..7]`) of SHA-512. -/
public structure State512 where
  h0 : Word64
  h1 : Word64
  h2 : Word64
  h3 : Word64
  h4 : Word64
  h5 : Word64
  h6 : Word64
  h7 : Word64
  deriving DecidableEq, Repr

/-- Componentwise modulo-`2^64` state addition (`H^{(i-1)} + (a..h)`). -/
@[expose] public def State512.add : State512 → State512 → State512
  | ⟨x0, x1, x2, x3, x4, x5, x6, x7⟩, ⟨y0, y1, y2, y3, y4, y5, y6, y7⟩ =>
    ⟨x0 + y0, x1 + y1, x2 + y2, x3 + y3, x4 + y4, x5 + y5, x6 + y6, x7 + y7⟩

/-- Project `State512` to an 8-element `List Word64`. -/
@[expose] public def State512.toList : State512 → List Word64
  | ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ => [h0, h1, h2, h3, h4, h5, h6, h7]

/-- Sixteen 64-bit words (`1024` bits = `128` bytes) of a SHA-512 block or rolling window. -/
public structure Block512 where
  w0  : Word64
  w1  : Word64
  w2  : Word64
  w3  : Word64
  w4  : Word64
  w5  : Word64
  w6  : Word64
  w7  : Word64
  w8  : Word64
  w9  : Word64
  w10 : Word64
  w11 : Word64
  w12 : Word64
  w13 : Word64
  w14 : Word64
  w15 : Word64
  deriving DecidableEq, Repr

/-- Project `Block512` to a 16-element `List Word64`. -/
@[expose] public def Block512.toList (b : Block512) : List Word64 :=
  [b.w0, b.w1, b.w2, b.w3, b.w4, b.w5, b.w6, b.w7,
   b.w8, b.w9, b.w10, b.w11, b.w12, b.w13, b.w14, b.w15]

/-- Index into `Block512` (`0..15`, returning `0#64` out of range). -/
@[expose] public def Block512.get (b : Block512) : Nat → Word64
  | 0  => b.w0  | 1  => b.w1  | 2  => b.w2  | 3  => b.w3
  | 4  => b.w4  | 5  => b.w5  | 6  => b.w6  | 7  => b.w7
  | 8  => b.w8  | 9  => b.w9  | 10 => b.w10 | 11 => b.w11
  | 12 => b.w12 | 13 => b.w13 | 14 => b.w14 | 15 => b.w15
  | _  => 0#64

/-- Pointwise XOR of every word in a `Block512` (`0x3636...` or `0x5c5c...`). -/
@[expose] public def Block512.xorConst (b : Block512) (mask : Word64) : Block512 where
  w0  := b.w0  ^^^ mask
  w1  := b.w1  ^^^ mask
  w2  := b.w2  ^^^ mask
  w3  := b.w3  ^^^ mask
  w4  := b.w4  ^^^ mask
  w5  := b.w5  ^^^ mask
  w6  := b.w6  ^^^ mask
  w7  := b.w7  ^^^ mask
  w8  := b.w8  ^^^ mask
  w9  := b.w9  ^^^ mask
  w10 := b.w10 ^^^ mask
  w11 := b.w11 ^^^ mask
  w12 := b.w12 ^^^ mask
  w13 := b.w13 ^^^ mask
  w14 := b.w14 ^^^ mask
  w15 := b.w15 ^^^ mask

/-- Serialize one `BitVec 64` into 8 big-endian bytes (MSB first, FIPS 180-4 §3.1). -/
@[expose] public def u64ToBytesBE (w : Word64) : List UInt8 :=
  [ UInt8.ofBitVec ((w >>> 56).setWidth 8)
  , UInt8.ofBitVec ((w >>> 48).setWidth 8)
  , UInt8.ofBitVec ((w >>> 40).setWidth 8)
  , UInt8.ofBitVec ((w >>> 32).setWidth 8)
  , UInt8.ofBitVec ((w >>> 24).setWidth 8)
  , UInt8.ofBitVec ((w >>> 16).setWidth 8)
  , UInt8.ofBitVec ((w >>> 8).setWidth 8)
  , UInt8.ofBitVec (w.setWidth 8) ]

/-- Assemble 8 big-endian bytes (MSB `b0` .. LSB `b7`) into a `BitVec 64`. -/
@[expose] public def bytesToU64BE (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) : Word64 :=
  (BitVec.ofNat 64 b0.toNat <<< 56) |||
  (BitVec.ofNat 64 b1.toNat <<< 48) |||
  (BitVec.ofNat 64 b2.toNat <<< 40) |||
  (BitVec.ofNat 64 b3.toNat <<< 32) |||
  (BitVec.ofNat 64 b4.toNat <<< 24) |||
  (BitVec.ofNat 64 b5.toNat <<< 16) |||
  (BitVec.ofNat 64 b6.toNat <<< 8)  |||
  BitVec.ofNat 64 b7.toNat

/-- Read an 8-byte big-endian `BitVec 64` at byte offset `off` from `bs` (zero-defaulted). -/
@[expose] public def readU64BE (bs : List UInt8) (off : Nat) : Word64 :=
  bytesToU64BE
    (bs.getD off 0)       (bs.getD (off + 1) 0)
    (bs.getD (off + 2) 0) (bs.getD (off + 3) 0)
    (bs.getD (off + 4) 0) (bs.getD (off + 5) 0)
    (bs.getD (off + 6) 0) (bs.getD (off + 7) 0)

/-- Serialize `State512` into a 64-byte big-endian SHA-512 digest. -/
@[expose] public def State512.toBytesBE : State512 → List UInt8
  | ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ =>
    u64ToBytesBE h0 ++ u64ToBytesBE h1 ++ u64ToBytesBE h2 ++ u64ToBytesBE h3 ++
    u64ToBytesBE h4 ++ u64ToBytesBE h5 ++ u64ToBytesBE h6 ++ u64ToBytesBE h7

/-- Parse a 64-byte big-endian buffer into `State512`. -/
@[expose] public def State512.ofBytesBE (bs : List UInt8) : State512 where
  h0 := readU64BE bs 0
  h1 := readU64BE bs 8
  h2 := readU64BE bs 16
  h3 := readU64BE bs 24
  h4 := readU64BE bs 32
  h5 := readU64BE bs 40
  h6 := readU64BE bs 48
  h7 := readU64BE bs 56

/-- Parse a 128-byte big-endian block at `off` (default `0`) into `Block512`. -/
@[expose] public def Block512.ofBytesBE (bs : List UInt8) (off : Nat := 0) : Block512 where
  w0  := readU64BE bs (off + 0)
  w1  := readU64BE bs (off + 8)
  w2  := readU64BE bs (off + 16)
  w3  := readU64BE bs (off + 24)
  w4  := readU64BE bs (off + 32)
  w5  := readU64BE bs (off + 40)
  w6  := readU64BE bs (off + 48)
  w7  := readU64BE bs (off + 56)
  w8  := readU64BE bs (off + 64)
  w9  := readU64BE bs (off + 72)
  w10 := readU64BE bs (off + 80)
  w11 := readU64BE bs (off + 88)
  w12 := readU64BE bs (off + 96)
  w13 := readU64BE bs (off + 104)
  w14 := readU64BE bs (off + 112)
  w15 := readU64BE bs (off + 120)

/-- Serialize `Block512` into 128 big-endian bytes. -/
@[expose] public def Block512.toBytesBE (b : Block512) : List UInt8 :=
  b.toList.flatMap u64ToBytesBE

/-- Serialize a 128-bit integer `bitLen` into 16 big-endian bytes (high `u64` ++ low `u64`). -/
@[expose] public def u128ToBytesBE (bitLen : Nat) : List UInt8 :=
  u64ToBytesBE (BitVec.ofNat 64 (bitLen / 2 ^ 64)) ++
  u64ToBytesBE (BitVec.ofNat 64 bitLen)

/-! ## 2. FIPS 180-4 §4.1.3 Logical Functions, §4.2.3 `K512`, & §5.3.5 `H₀` -/

/-- FIPS 180-4 §4.1.3 `Ch(x, y, z) = (x ∧ y) ⊕ (¬x ∧ z)`. -/
@[expose] public def ch (x y z : Word64) : Word64 :=
  (x &&& y) ^^^ ((~~~x) &&& z)

/-- FIPS 180-4 §4.1.3 `Maj(x, y, z) = (x ∧ y) ⊕ (x ∧ z) ⊕ (y ∧ z)`. -/
@[expose] public def maj (x y z : Word64) : Word64 :=
  (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)

/-- FIPS 180-4 §4.1.3 `Σ₀^{512}(x) = ROTR^{28}(x) ⊕ ROTR^{34}(x) ⊕ ROTR^{39}(x)`. -/
@[expose] public def bigSigma0 (x : Word64) : Word64 :=
  x.rotateRight 28 ^^^ x.rotateRight 34 ^^^ x.rotateRight 39

/-- FIPS 180-4 §4.1.3 `Σ₁^{512}(x) = ROTR^{14}(x) ⊕ ROTR^{18}(x) ⊕ ROTR^{41}(x)`. -/
@[expose] public def bigSigma1 (x : Word64) : Word64 :=
  x.rotateRight 14 ^^^ x.rotateRight 18 ^^^ x.rotateRight 41

/-- FIPS 180-4 §4.1.3 `σ₀^{512}(x) = ROTR^{1}(x) ⊕ ROTR^{8}(x) ⊕ SHR^{7}(x)`. -/
@[expose] public def smallSigma0 (x : Word64) : Word64 :=
  x.rotateRight 1 ^^^ x.rotateRight 8 ^^^ (x >>> 7)

/-- FIPS 180-4 §4.1.3 `σ₁^{512}(x) = ROTR^{19}(x) ⊕ ROTR^{61}(x) ⊕ SHR^{6}(x)`. -/
@[expose] public def smallSigma1 (x : Word64) : Word64 :=
  x.rotateRight 19 ^^^ x.rotateRight 61 ^^^ (x >>> 6)

/-- FIPS 180-4 §4.2.3: All 80 64-bit SHA-512 round constants `K_0^{512} .. K_{79}^{512}`. -/
@[expose] public def K512 : List Word64 :=
  [ 0x428a2f98d728ae22#64, 0x7137449123ef65cd#64, 0xb5c0fbcfec4d3b2f#64, 0xe9b5dba58189dbbc#64
  , 0x3956c25bf348b538#64, 0x59f111f1b605d019#64, 0x923f82a4af194f9b#64, 0xab1c5ed5da6d8118#64
  , 0xd807aa98a3030242#64, 0x12835b0145706fbe#64, 0x243185be4ee4b28c#64, 0x550c7dc3d5ffb4e2#64
  , 0x72be5d74f27b896f#64, 0x80deb1fe3b1696b1#64, 0x9bdc06a725c71235#64, 0xc19bf174cf692694#64
  , 0xe49b69c19ef14ad2#64, 0xefbe4786384f25e3#64, 0x0fc19dc68b8cd5b5#64, 0x240ca1cc77ac9c65#64
  , 0x2de92c6f592b0275#64, 0x4a7484aa6ea6e483#64, 0x5cb0a9dcbd41fbd4#64, 0x76f988da831153b5#64
  , 0x983e5152ee66dfab#64, 0xa831c66d2db43210#64, 0xb00327c898fb213f#64, 0xbf597fc7beef0ee4#64
  , 0xc6e00bf33da88fc2#64, 0xd5a79147930aa725#64, 0x06ca6351e003826f#64, 0x142929670a0e6e70#64
  , 0x27b70a8546d22ffc#64, 0x2e1b21385c26c926#64, 0x4d2c6dfc5ac42aed#64, 0x53380d139d95b3df#64
  , 0x650a73548baf63de#64, 0x766a0abb3c77b2a8#64, 0x81c2c92e47edaee6#64, 0x92722c851482353b#64
  , 0xa2bfe8a14cf10364#64, 0xa81a664bbc423001#64, 0xc24b8b70d0f89791#64, 0xc76c51a30654be30#64
  , 0xd192e819d6ef5218#64, 0xd69906245565a910#64, 0xf40e35855771202a#64, 0x106aa07032bbd1b8#64
  , 0x19a4c116b8d2d0c8#64, 0x1e376c085141ab53#64, 0x2748774cdf8eeb99#64, 0x34b0bcb5e19b48a8#64
  , 0x391c0cb3c5c95a63#64, 0x4ed8aa4ae3418acb#64, 0x5b9cca4f7763e373#64, 0x682e6ff3d6b2b8a3#64
  , 0x748f82ee5defb2fc#64, 0x78a5636f43172f60#64, 0x84c87814a1f0ab72#64, 0x8cc702081a6439ec#64
  , 0x90befffa23631e28#64, 0xa4506cebde82bde9#64, 0xbef9a3f7b2c67915#64, 0xc67178f2e372532b#64
  , 0xca273eceea26619c#64, 0xd186b8c721c0c207#64, 0xeada7dd6cde0eb1e#64, 0xf57d4f7fee6ed178#64
  , 0x06f067aa72176fba#64, 0x0a637dc5a2c898a6#64, 0x113f9804bef90dae#64, 0x1b710b35131c471b#64
  , 0x28db77f523047d84#64, 0x32caab7b40c72493#64, 0x3c9ebe0a15c9bebc#64, 0x431d67c49c100d4c#64
  , 0x4cc5d4becb3e42b6#64, 0x597f299cfc657e2a#64, 0x5fcb6fab3ad6faec#64, 0x6c44198c4a475817#64 ]

/-- Round constant `K512[t]` (`0#64` if `t ≥ 80`). -/
@[expose] public def k512 (t : Nat) : Word64 :=
  K512.getD t 0#64

/-- FIPS 180-4 §5.3.5: Initial SHA-512 hash value `H^{(0)}`. -/
@[expose] public def initState512 : State512 where
  h0 := 0x6a09e667f3bcc908#64
  h1 := 0xbb67ae8584caa73b#64
  h2 := 0x3c6ef372fe94f82b#64
  h3 := 0xa54ff53a5f1d36f1#64
  h4 := 0x510e527fade682d1#64
  h5 := 0x9b05688c2b3e6c1f#64
  h6 := 0x1f83d9abfb41bd6b#64
  h7 := 0x5be0cd19137e2179#64

/-! ## 3. FIPS 180-4 §6.4.2 Message Schedule, Compression, & Rolling-Window Equivalence -/

/-- Textbook FIPS 180-4 §6.4.2 schedule expansion helper appending `n` words onto `ws`. -/
@[expose] public def expandScheduleAux : Nat → List Word64 → List Word64
  | 0, ws => ws
  | n + 1, ws =>
    let t := ws.length
    let wt :=
      smallSigma1 (ws.getD (t - 2) 0#64) +
      ws.getD (t - 7) 0#64 +
      smallSigma0 (ws.getD (t - 15) 0#64) +
      ws.getD (t - 16) 0#64
    expandScheduleAux n (ws ++ [wt])

/-- Textbook FIPS 180-4 §6.4.2 80-word message schedule `W[0..79]`. -/
@[expose] public def expandSchedule (blk : Block512) : List Word64 :=
  expandScheduleAux 64 blk.toList

/-- Single FIPS 180-4 §6.4.2 SHA-512 round step with round constant `kt` and schedule word `wt`. -/
@[expose] public def sha512Round (kt wt : Word64) : State512 → State512
  | ⟨a, b, c, d, e, f, g, h⟩ =>
    let t1 := h + bigSigma1 e + ch e f g + kt + wt
    let t2 := bigSigma0 a + maj a b c
    ⟨t1 + t2, a, b, c, d + t1, e, f, g⟩

/-- Run `n` SHA-512 rounds starting at round index `t` against an explicit schedule `W`. -/
@[expose] public def sha512Rounds : Nat → Nat → State512 → List Word64 → State512
  | 0, _, s, _ => s
  | n + 1, t, s, W => sha512Rounds n (t + 1) (sha512Round (k512 t) (W.getD t 0#64) s) W

/-- Textbook FIPS 180-4 §6.4.2 SHA-512 block compression function. -/
@[expose] public def sha512Compress (h : State512) (blk : Block512) : State512 :=
  h.add (sha512Rounds 80 0 h (expandSchedule blk))

/-- Next schedule word `σ₁(w14) + w9 + σ₀(w1) + w0` computed from a 16-word rolling window. -/
@[expose] public def schedNext : Block512 → Word64
  | ⟨w0, w1, _, _, _, _, _, _, _, w9, _, _, _, _, w14, _⟩ =>
    smallSigma1 w14 + w9 + smallSigma0 w1 + w0

/-- Shift the 16-word rolling window left by 1 word, inserting `wn` at `w15`. -/
@[expose] public def schedShift : Block512 → Word64 → Block512
  | ⟨_, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15⟩, wn =>
    ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, wn⟩

/-- Advance the 16-word rolling schedule window by 1 round. -/
@[expose] public def schedStep (b : Block512) : Block512 :=
  schedShift b (schedNext b)

/-- Rolling-register execution of `n` rounds starting at `t` (advancing `b` via `schedStep`). -/
@[expose] public def sha512RoundsRolling : Nat → Nat → State512 → Block512 → State512
  | 0, _, s, _ => s
  | n + 1, t, s, b =>
    sha512RoundsRolling n (t + 1) (sha512Round (k512 t) b.w0 s) (schedStep b)

/-- Unrolled-style rolling execution: expands schedule when `16 < n + 1` (`16 ≤ n`), and shifts
`0#64` in the final 16 rounds where `w15` can no longer reach `w0`. -/
@[expose] public def sha512RoundsUnrolled : Nat → Nat → State512 → Block512 → State512
  | 0, _, s, _ => s
  | n + 1, t, s, b =>
    let b' := if 16 ≤ n then schedStep b else schedShift b 0#64
    sha512RoundsUnrolled n (t + 1) (sha512Round (k512 t) b.w0 s) b'

private theorem d_true {p : Prop} [Decidable p] (h : decide p = true) : p := of_decide_eq_true h
private theorem n_mul8_add_lt {k j m : Nat} (hk : k < m) (hj : j < 8) : 8 * k + j < 8 * m :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj _)
    (Nat.mul_succ 8 k ▸ Nat.mul_le_mul_left 8 (Nat.succ_le_of_lt hk))
private theorem n_mul8_add_div {k j : Nat} (hj : j < 8) : (8 * k + j) / 8 = k := by
  rw [Nat.mul_add_div (d_true rfl), Nat.div_eq_of_lt hj, Nat.add_zero]
private theorem n_mul8_add_mod {k j : Nat} (hj : j < 8) : (8 * k + j) % 8 = j := by
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
private theorem n_div_mul_eq {a b : Nat} (h : a % b = 0) : a = b * (a / b) := by
  have hd := Nat.div_add_mod a b; rw [h, Nat.add_zero] at hd; exact hd.symm
private theorem n_sub_mul_div (a b : Nat) : a - b * (a / b) = a % b :=
  Nat.sub_eq_of_eq_add' (Nat.div_add_mod a b).symm
private theorem n_add_sub_eq {a b c : Nat} (h : decide (b ≤ a) = true) :
    c + a - b = c + (a - b) := Nat.add_sub_assoc (d_true h) c
private theorem n_le_of_lt_not {a b : Nat} (h1 : ¬ a < b) (h2 : a ≠ b) : b + 1 ≤ a :=
  Nat.succ_le_of_lt (Nat.lt_of_le_of_ne (Nat.le_of_not_lt h1) h2.symm)
private theorem n_sub_lt_self {a b : Nat} (h1 : decide (0 < b) = true) (h2 : b ≤ a) : a - b < a :=
  Nat.sub_lt (Nat.lt_of_lt_of_le (d_true h1) h2) (d_true h1)

private theorem getD_append_left (xs ys : List Word64) (i : Nat) (hi : i < xs.length) :
    (xs ++ ys).getD i 0#64 = xs.getD i 0#64 := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x rest ih =>
    cases i with
    | zero => rfl
    | succ j => exact ih j (Nat.lt_of_succ_lt_succ hi)

private theorem getD_append_singleton_self (xs : List Word64) (w : Word64) :
    (xs ++ [w]).getD xs.length 0#64 = w := by
  induction xs with
  | nil => rfl
  | cons _ rest ih => exact ih

private theorem expandScheduleAux_prefix (n : Nat) (ws : List Word64) (i : Nat)
    (hi : i < ws.length) :
    (expandScheduleAux n ws).getD i 0#64 = ws.getD i 0#64 := by
  induction n generalizing ws with
  | zero => rfl
  | succ k ih =>
    dsimp only [expandScheduleAux]
    rw [ih _ (by rw [List.length_append]; exact Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _)),
      getD_append_left _ _ i hi]

private theorem expandScheduleAux_length (n : Nat) (ws : List Word64) :
    (expandScheduleAux n ws).length = ws.length + n := by
  induction n generalizing ws with
  | zero => simp [expandScheduleAux]
  | succ k ih =>
    dsimp only [expandScheduleAux]
    rw [ih, List.length_append, List.length_singleton, Nat.add_right_comm, Nat.add_assoc]

public theorem expandSchedule_length (blk : Block512) :
    (expandSchedule blk).length = 80 := by
  rw [expandSchedule, expandScheduleAux_length]
  rfl

private theorem expandScheduleAux_rec (n : Nat) (ws : List Word64) (t : Nat)
    (h16 : 16 ≤ ws.length) (hlo : ws.length ≤ t) (hhi : t < ws.length + n) :
    let W := expandScheduleAux n ws
    W.getD t 0#64 =
      smallSigma1 (W.getD (t - 2) 0#64) +
      W.getD (t - 7) 0#64 +
      smallSigma0 (W.getD (t - 15) 0#64) +
      W.getD (t - 16) 0#64 := by
  induction n generalizing ws with
  | zero => exact absurd hhi (Nat.not_lt.mpr (Nat.add_zero _ ▸ hlo))
  | succ k ih =>
    dsimp only [expandScheduleAux]
    let wt :=
      smallSigma1 (ws.getD (ws.length - 2) 0#64) +
      ws.getD (ws.length - 7) 0#64 +
      smallSigma0 (ws.getD (ws.length - 15) 0#64) +
      ws.getD (ws.length - 16) 0#64
    by_cases heq : t = ws.length
    · subst heq
      have hlen1 : (ws ++ [wt]).length = ws.length + 1 := by simp
      have hsub := fun c (h0 : decide (0 < c) = true) (h1 : decide (c ≤ 16) = true) =>
        n_sub_lt_self h0 (Nat.le_trans (d_true h1) h16)
      have hsub1 : ∀ c, decide (0 < c) = true → decide (c ≤ 16) = true →
          ws.length - c < (ws ++ [wt]).length := fun c h0 h1 => by
        rw [hlen1]; exact Nat.lt_succ_of_lt (hsub c h0 h1)
      have hself : ws.length < (ws ++ [wt]).length := by rw [hlen1]; exact Nat.lt_succ_self _
      rw [expandScheduleAux_prefix k (ws ++ [wt]) ws.length hself,
        expandScheduleAux_prefix k (ws ++ [wt]) (ws.length - 2) (hsub1 2 rfl rfl),
        expandScheduleAux_prefix k (ws ++ [wt]) (ws.length - 7) (hsub1 7 rfl rfl),
        expandScheduleAux_prefix k (ws ++ [wt]) (ws.length - 15) (hsub1 15 rfl rfl),
        expandScheduleAux_prefix k (ws ++ [wt]) (ws.length - 16) (hsub1 16 rfl rfl),
        getD_append_singleton_self,
        getD_append_left ws [wt] (ws.length - 2) (hsub 2 rfl rfl),
        getD_append_left ws [wt] (ws.length - 7) (hsub 7 rfl rfl),
        getD_append_left ws [wt] (ws.length - 15) (hsub 15 rfl rfl),
        getD_append_left ws [wt] (ws.length - 16) (hsub 16 rfl rfl)]
    · have hlen1 : (ws ++ [wt]).length = ws.length + 1 := by simp
      exact ih (ws ++ [wt])
        (hlen1 ▸ Nat.le_trans h16 (Nat.le_succ _))
        (hlen1 ▸ Nat.succ_le_of_lt (Nat.lt_of_le_of_ne hlo (Ne.symm heq)))
        (by rw [hlen1, Nat.add_right_comm]; exact hhi)

public theorem expandSchedule_get_lt16 (blk : Block512) (i : Nat) (hi : i < 16) :
    (expandSchedule blk).getD i 0#64 = blk.get i := by
  have hlen : blk.toList.length = 16 := rfl
  rw [expandSchedule, expandScheduleAux_prefix 64 blk.toList i (hlen.symm ▸ hi)]
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | n
  all_goals first | rfl | exact absurd hi (Nat.not_lt.mpr (Nat.le_add_left 16 n))

public theorem expandSchedule_get_ge16 (blk : Block512) (t : Nat) (hlo : 16 ≤ t) (hhi : t < 80) :
    let W := expandSchedule blk
    W.getD t 0#64 =
      smallSigma1 (W.getD (t - 2) 0#64) +
      W.getD (t - 7) 0#64 +
      smallSigma0 (W.getD (t - 15) 0#64) +
      W.getD (t - 16) 0#64 := by
  have hlen : blk.toList.length = 16 := rfl
  exact expandScheduleAux_rec 64 blk.toList t (hlen ▸ Nat.le_refl 16) hlo (hlen.symm ▸ hhi)

private theorem schedShift_get_lt15 (b : Block512) (wn : Word64) (i : Nat) (hi : i < 15) :
    (schedShift b wn).get i = b.get (i + 1) := by
  rcases b with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | n
  all_goals first | rfl | exact absurd hi (Nat.not_lt.mpr (Nat.le_add_left 15 n))

private theorem schedShift_get_15 (b : Block512) (wn : Word64) :
    (schedShift b wn).get 15 = wn := by
  rcases b with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  rfl

private theorem schedNext_eq_get (b : Block512) :
    schedNext b = smallSigma1 (b.get 14) + b.get 9 + smallSigma0 (b.get 1) + b.get 0 := by
  rcases b with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  rfl

private theorem block_w0_eq_get0 (b : Block512) : b.w0 = b.get 0 := rfl

private theorem schedStep_win_eq (blk : Block512) {n t : Nat} {b : Block512}
    (htn : t + (n + 1) ≤ 80)
    (hwin : ∀ i, i < 16 → i < n + 1 → b.get i = (expandSchedule blk).getD (t + i) 0#64)
    {i : Nat} (hi16 : i < 16) (hin : i < n) :
    (schedStep b).get i = (expandSchedule blk).getD (t + 1 + i) 0#64 := by
  by_cases hi15 : i < 15
  · rw [schedStep, schedShift_get_lt15 b _ i hi15,
      hwin (i + 1) (Nat.succ_lt_succ hi15) (Nat.succ_lt_succ hin),
      Nat.add_right_comm, Nat.add_assoc]
  · have hi : i = 15 := Nat.le_antisymm (Nat.le_of_lt_succ hi16) (Nat.le_of_not_lt hi15)
    subst hi
    have h15 : 15 < n := hin
    have hlt := fun c (hc : decide (c < 15) = true) =>
      Nat.lt_trans (d_true hc) (Nat.lt_succ_of_lt h15)
    rw [schedStep, schedShift_get_15, schedNext_eq_get,
      hwin 14 (d_true rfl) (hlt 14 rfl), hwin 9 (d_true rfl) (hlt 9 rfl),
      hwin 1 (d_true rfl) (hlt 1 rfl), hwin 0 (d_true rfl) (hlt 0 rfl)]
    have h16n : 16 ≤ n := Nat.succ_le_of_lt h15
    have ht16 : t + 16 < 80 := Nat.lt_of_lt_of_le
      (Nat.add_lt_add_left (Nat.lt_succ_of_le h16n) t) htn
    have hrec := expandSchedule_get_ge16 blk (t + 16) (Nat.le_add_left 16 t) ht16
    dsimp only at hrec
    rw [Nat.add_assoc t 1 15, hrec, n_add_sub_eq (a := 16) (b := 2) rfl,
      n_add_sub_eq (a := 16) (b := 7) rfl, n_add_sub_eq (a := 16) (b := 15) rfl,
      n_add_sub_eq (a := 16) (b := 16) rfl]

private theorem sha512RoundsRolling_eq_aux (blk : Block512) :
    ∀ (n t : Nat) (s : State512) (b : Block512),
      t + n ≤ 80 →
      (∀ i, i < 16 → i < n → b.get i = (expandSchedule blk).getD (t + i) 0#64) →
      sha512RoundsRolling n t s b = sha512Rounds n t s (expandSchedule blk)
  | 0, _, _, _, _, _ => rfl
  | n + 1, t, s, b, htn, hwin => by
    dsimp only [sha512RoundsRolling, sha512Rounds]
    have hw0 : b.w0 = (expandSchedule blk).getD t 0#64 := by
      rw [block_w0_eq_get0, hwin 0 (d_true rfl) (Nat.zero_lt_succ n), Nat.add_zero]
    rw [hw0]
    refine sha512RoundsRolling_eq_aux blk n (t + 1) _ (schedStep b)
      (Nat.add_right_comm t 1 n ▸ Nat.add_assoc t n 1 ▸ htn)
      fun i hi16 hin => schedStep_win_eq blk htn hwin hi16 hin

private theorem sha512RoundsUnrolled_eq_aux (blk : Block512) :
    ∀ (n t : Nat) (s : State512) (b : Block512),
      t + n ≤ 80 →
      (∀ i, i < 16 → i < n → b.get i = (expandSchedule blk).getD (t + i) 0#64) →
      sha512RoundsUnrolled n t s b = sha512Rounds n t s (expandSchedule blk)
  | 0, _, _, _, _, _ => rfl
  | n + 1, t, s, b, htn, hwin => by
    dsimp only [sha512RoundsUnrolled, sha512Rounds]
    have hw0 : b.w0 = (expandSchedule blk).getD t 0#64 := by
      rw [block_w0_eq_get0, hwin 0 (d_true rfl) (Nat.zero_lt_succ n), Nat.add_zero]
    rw [hw0]
    refine sha512RoundsUnrolled_eq_aux blk n (t + 1) _ _
      (Nat.add_right_comm t 1 n ▸ Nat.add_assoc t n 1 ▸ htn) fun i hi16 hin => ?_
    by_cases h16 : 16 ≤ n
    · simp only [h16, ↓reduceIte]; exact schedStep_win_eq blk htn hwin hi16 hin
    · simp only [h16, ↓reduceIte]
      have hi15 : i < 15 := Nat.lt_of_lt_of_le hin (Nat.le_of_lt_succ (Nat.lt_of_not_le h16))
      rw [schedShift_get_lt15 b 0#64 i hi15,
        hwin (i + 1) (Nat.succ_lt_succ hi15) (Nat.succ_lt_succ hin),
        Nat.add_right_comm, Nat.add_assoc]

/-- Equivalence of the 80-round 16-word rolling loop with textbook FIPS 180-4 `sha512Compress`. -/
public theorem sha512Compress_rolling_eq (h : State512) (blk : Block512) :
    h.add (sha512RoundsRolling 80 0 h blk) = sha512Compress h blk :=
  congrArg (State512.add h) <|
    sha512RoundsRolling_eq_aux blk 80 0 h blk (Nat.le_refl 80) fun i hi _ => by
      rw [Nat.zero_add]
      exact (expandSchedule_get_lt16 blk i hi).symm

/-- Equivalence of 64+16 unrolled rolling compression with textbook FIPS 180-4 `sha512Compress`. -/
public theorem sha512Compress_unrolled_eq (h : State512) (blk : Block512) :
    h.add (sha512RoundsUnrolled 80 0 h blk) = sha512Compress h blk :=
  congrArg (State512.add h) <|
    sha512RoundsUnrolled_eq_aux blk 80 0 h blk (Nat.le_refl 80) fun i hi _ => by
      rw [Nat.zero_add]
      exact (expandSchedule_get_lt16 blk i hi).symm

/-! ## 4. FIPS 180-4 §5.1.2 Padding & Multi-Block Streaming SHA-512 -/

/-- Number of zero padding bytes appended after `0x80` for a message of byte length `len`. -/
@[expose] public def sha512ZeroPadCount (len : Nat) : Nat :=
  let rem := len % 128
  if rem < 112 then 111 - rem else (127 - rem) + 112

/-- FIPS 180-4 §5.1.2 SHA-512 message padding: `msg ++ [0x80] ++ 0^k ++ bitLen128BE`. -/
@[expose] public def sha512Pad (msg : List UInt8) : List UInt8 :=
  msg ++ [0x80] ++ List.replicate (sha512ZeroPadCount msg.length) 0 ++
    u128ToBytesBE (8 * msg.length)

public theorem sha512Pad_length_mod (msg : List UInt8) :
    (sha512Pad msg).length % 128 = 0 := by
  have hu : (u128ToBytesBE (8 * msg.length)).length = 16 := rfl
  simp only [sha512Pad, List.length_append, List.length_singleton, List.length_replicate, hu,
    sha512ZeroPadCount]
  let q := msg.length / 128
  let r := msg.length % 128
  have hdm : msg.length = 128 * q + r := (Nat.div_add_mod msg.length 128).symm
  by_cases h112 : msg.length % 128 < 112
  · simp only [h112, ↓reduceIte]
    have hsum : msg.length + 1 + (111 - r) + 16 = 128 * (q + 1) := by
      rw [hdm, Nat.add_assoc (128 * q), Nat.add_assoc (128 * q), Nat.add_assoc (128 * q),
        Nat.add_right_comm r 1, Nat.add_sub_of_le (Nat.le_of_lt_succ h112), Nat.mul_succ]
    rw [hsum, Nat.mul_mod_right]
  · simp only [h112, ↓reduceIte]
    have hlt128 : r < 128 := Nat.mod_lt _ (d_true rfl)
    have hsum : msg.length + 1 + (127 - r + 112) + 16 = 128 * (q + 2) := by
      rw [hdm, Nat.add_assoc (128 * q), Nat.add_assoc (128 * q), Nat.add_assoc (128 * q),
        ← Nat.add_assoc (r + 1), Nat.add_right_comm r 1,
        Nat.add_sub_of_le (Nat.le_of_lt_succ hlt128), Nat.mul_add]
    rw [hsum, Nat.mul_mod_right]

/-- Compress `n` 128-byte blocks from `padded` starting at byte offset `off`. -/
@[expose] public def sha512CompressBlocks : Nat → State512 → List UInt8 → Nat → State512
  | 0, st, _, _ => st
  | n + 1, st, padded, off =>
    sha512CompressBlocks n (sha512Compress st (Block512.ofBytesBE padded off)) padded (off + 128)

/-- Pure FIPS 180-4 SHA-512 hash function returning the 64-byte big-endian digest. -/
@[expose] public def sha512 (msg : List UInt8) : List UInt8 :=
  let padded := sha512Pad msg
  (sha512CompressBlocks (padded.length / 128) initState512 padded 0).toBytesBE

/-! ## 5. Padded Byte/Word Packing Helpers for Streaming Verification -/

/-- Virtual padded byte at index `idx` of a `< 128`-byte tail slice `bs`:
returns `bs[idx]` for `idx < bs.length`, `padByte` at `idx = bs.length`, and `0` beyond. -/
@[expose] public def getPaddedByte (bs : List UInt8) (padByte : UInt8) (idx : Nat) : UInt8 :=
  if h : idx < bs.length then bs[idx]'h
  else if idx = bs.length then padByte
  else 0

/-- Pack 8 virtual padded bytes `baseIdx .. baseIdx + 7` into one big-endian `BitVec 64`. -/
@[expose] public def packPaddedWord (bs : List UInt8) (padByte : UInt8) (baseIdx : Nat) : Word64 :=
  bytesToU64BE
    (getPaddedByte bs padByte (baseIdx + 0))
    (getPaddedByte bs padByte (baseIdx + 1))
    (getPaddedByte bs padByte (baseIdx + 2))
    (getPaddedByte bs padByte (baseIdx + 3))
    (getPaddedByte bs padByte (baseIdx + 4))
    (getPaddedByte bs padByte (baseIdx + 5))
    (getPaddedByte bs padByte (baseIdx + 6))
    (getPaddedByte bs padByte (baseIdx + 7))

/-- Build a 16-word `Block512` from `packPaddedWord bs padByte (8 * k)` for `k = 0..15`. -/
@[expose] public def packPaddedBlock (bs : List UInt8) (padByte : UInt8) : Block512 where
  w0  := packPaddedWord bs padByte 0
  w1  := packPaddedWord bs padByte 8
  w2  := packPaddedWord bs padByte 16
  w3  := packPaddedWord bs padByte 24
  w4  := packPaddedWord bs padByte 32
  w5  := packPaddedWord bs padByte 40
  w6  := packPaddedWord bs padByte 48
  w7  := packPaddedWord bs padByte 56
  w8  := packPaddedWord bs padByte 64
  w9  := packPaddedWord bs padByte 72
  w10 := packPaddedWord bs padByte 80
  w11 := packPaddedWord bs padByte 88
  w12 := packPaddedWord bs padByte 96
  w13 := packPaddedWord bs padByte 104
  w14 := packPaddedWord bs padByte 112
  w15 := packPaddedWord bs padByte 120

/-- Replace the last two words (`w14`, `w15`) of a `Block512` with the 128-bit bit length. -/
@[expose] public def Block512.withBitLen (b : Block512) (hi lo : Word64) : Block512 :=
  { b with w14 := hi, w15 := lo }

/-- All-zero `Block512` except `w14 = hi` and `w15 = lo` (second tail block when `112 ≤ rem`). -/
@[expose] public def lenOnlyBlock (hi lo : Word64) : Block512 :=
  { w0 := 0#64, w1 := 0#64, w2 := 0#64, w3 := 0#64
    w4 := 0#64, w5 := 0#64, w6 := 0#64, w7 := 0#64
    w8 := 0#64, w9 := 0#64, w10 := 0#64, w11 := 0#64
    w12 := 0#64, w13 := 0#64, w14 := hi, w15 := lo }

/-- Streaming tail finalization on state `st` for remaining `< 128`-byte `tail` and total message
byte count `totalBytes`. -/
@[expose] public def sha512FinalizeTail (st : State512) (tail : List UInt8)
    (totalBytes : Nat) : State512 :=
  let hi := BitVec.ofNat 64 ((8 * totalBytes) / 2 ^ 64)
  let lo := BitVec.ofNat 64 (8 * totalBytes)
  let raw := packPaddedBlock tail 0x80
  if tail.length < 112 then
    sha512Compress st (raw.withBitLen hi lo)
  else
    sha512Compress (sha512Compress st raw) (lenOnlyBlock hi lo)

/-! ### Algebraic Streaming & Big-Endian Roundtrip Theorems -/

public theorem u64ToBytesBE_length (w : Word64) : (u64ToBytesBE w).length = 8 := rfl

public theorem State512.toBytesBE_length (s : State512) : s.toBytesBE.length = 64 := by
  rcases s with ⟨_, _, _, _, _, _, _, _⟩
  rfl

private theorem getLsbD_u8_lane64_aux (b : UInt8) (k i : Nat) (hi : i < 64) :
    (BitVec.ofNat 64 b.toNat <<< (8 * k)).getLsbD i =
      if i / 8 = k then b.toBitVec.getLsbD (i % 8) else false := by
  rw [BitVec.getLsbD_shiftLeft]
  by_cases hdiv : i / 8 = k
  · simp only [hdiv, ↓reduceIte]
    have hge : 8 * k ≤ i := hdiv ▸ Nat.mul_div_le i 8
    have hsub : i - 8 * k = i % 8 := by rw [← hdiv]; exact n_sub_mul_div i 8
    have hlt64 : i % 8 < 64 := Nat.lt_of_le_of_lt (Nat.mod_le i 8) hi
    simp only [hi, decide_true, Bool.true_and, BitVec.getLsbD_ofNat,
      decide_eq_false (Nat.not_lt.mpr hge), Bool.not_false, hsub,
      decide_eq_true hlt64, Bool.true_and]
    simp only [BitVec.getLsbD, UInt8.toNat_toBitVec]
  · simp only [hdiv, ↓reduceIte]
    by_cases hge : 8 * k ≤ i
    · have hk_le : k ≤ i / 8 := (Nat.le_div_iff_mul_le (d_true rfl)).mpr (Nat.mul_comm k 8 ▸ hge)
      have hk1 : 8 * k + 8 ≤ i := Nat.le_trans
        (Nat.mul_succ 8 k ▸ Nat.mul_le_mul_left 8 (Nat.succ_le_of_lt (Nat.lt_of_le_of_ne hk_le
          (Ne.symm hdiv)))) (Nat.mul_div_le i 8)
      have hpow : 2 ^ 8 ≤ 2 ^ (i - 8 * k) :=
        Nat.pow_le_pow_right (d_true rfl) (Nat.le_sub_of_add_le' hk1)
      have hlt2 : b.toNat < 2 ^ (i - 8 * k) := Nat.lt_of_lt_of_le b.toBitVec.isLt hpow
      simp only [hi, decide_true, Bool.true_and, BitVec.getLsbD_ofNat,
        decide_eq_false (Nat.not_lt.mpr hge), Bool.not_false,
        decide_eq_true (Nat.lt_of_le_of_lt (Nat.sub_le i _) hi),
        Nat.testBit_lt_two_pow hlt2, Bool.and_false]
    · simp only [hi, decide_true, Bool.true_and,
        decide_eq_true (Nat.lt_of_not_le hge), Bool.not_true, Bool.false_and]

private theorem getLsbD_bytesToU64BE (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) (i : Nat) (hi : i < 64) :
    (bytesToU64BE b0 b1 b2 b3 b4 b5 b6 b7).getLsbD i =
      ([b7, b6, b5, b4, b3, b2, b1, b0].getD (i / 8) 0).toBitVec.getLsbD (i % 8) := by
  dsimp only [bytesToU64BE]
  simp only [BitVec.getLsbD_or]
  have l7 := getLsbD_u8_lane64_aux b7 0 i hi
  simp only [Nat.mul_zero, BitVec.shiftLeft_zero] at l7
  rw [getLsbD_u8_lane64_aux b0 7 i hi, getLsbD_u8_lane64_aux b1 6 i hi,
    getLsbD_u8_lane64_aux b2 5 i hi, getLsbD_u8_lane64_aux b3 4 i hi,
    getLsbD_u8_lane64_aux b4 3 i hi, getLsbD_u8_lane64_aux b5 2 i hi,
    getLsbD_u8_lane64_aux b6 1 i hi, l7]
  rcases hq : i / 8 with _ | _ | _ | _ | _ | _ | _ | _ | n
  all_goals first
    | (simp only [Nat.reduceEqDiff, ↓reduceIte, Bool.or_false, Bool.false_or]; rfl)
    | (simp only [Nat.reduceEqDiff, ↓reduceIte, Bool.or_false]; rfl)
    | (have hq8 : i / 8 < 8 := Nat.div_lt_of_lt_mul hi; rw [hq] at hq8
       exact absurd hq8 (Nat.not_lt.mpr (Nat.le_add_left 8 n)))

public theorem bytesToU64BE_u64ToBytesBE (w : Word64) :
    bytesToU64BE
      (UInt8.ofBitVec ((w >>> 56).setWidth 8))
      (UInt8.ofBitVec ((w >>> 48).setWidth 8))
      (UInt8.ofBitVec ((w >>> 40).setWidth 8))
      (UInt8.ofBitVec ((w >>> 32).setWidth 8))
      (UInt8.ofBitVec ((w >>> 24).setWidth 8))
      (UInt8.ofBitVec ((w >>> 16).setWidth 8))
      (UInt8.ofBitVec ((w >>> 8).setWidth 8))
      (UInt8.ofBitVec (w.setWidth 8)) = w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [getLsbD_bytesToU64BE _ _ _ _ _ _ _ _ i hi]
  have hr : i % 8 < 8 := Nat.mod_lt i (d_true rfl)
  have hdm := Nat.div_add_mod i 8
  have hlane : ∀ q s, i / 8 = q → 8 * q = s →
      (UInt8.ofBitVec ((w >>> s).setWidth 8)).toBitVec.getLsbD (i % 8) = w.getLsbD i := by
    intro q s hq hs
    simp only [BitVec.getLsbD_setWidth, hr, decide_true, Bool.true_and,
      BitVec.getLsbD_ushiftRight]
    rw [← hs, ← hq, hdm]
  rcases hq : i / 8 with _ | _ | _ | _ | _ | _ | _ | _ | n
  · dsimp only [List.getD, List.getElem?_cons_zero, Option.getD_some]
    simpa only [BitVec.ushiftRight_zero] using hlane 0 0 hq rfl
  · exact hlane 1 8 hq rfl
  · exact hlane 2 16 hq rfl
  · exact hlane 3 24 hq rfl
  · exact hlane 4 32 hq rfl
  · exact hlane 5 40 hq rfl
  · exact hlane 6 48 hq rfl
  · exact hlane 7 56 hq rfl
  · have hq8 : i / 8 < 8 := Nat.div_lt_of_lt_mul hi; rw [hq] at hq8
    exact absurd hq8 (Nat.not_lt.mpr (Nat.le_add_left 8 n))

public theorem u64ToBytesBE_bytesToU64BE (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    u64ToBytesBE (bytesToU64BE b0 b1 b2 b3 b4 b5 b6 b7) = [b0, b1, b2, b3, b4, b5, b6, b7] := by
  have bit_byte : ∀ (k : Nat) (hk : k < 8) (tgt : UInt8),
      [b7, b6, b5, b4, b3, b2, b1, b0].getD k 0 = tgt →
      UInt8.ofBitVec ((bytesToU64BE b0 b1 b2 b3 b4 b5 b6 b7 >>> (8 * k)).setWidth 8) = tgt := by
    intro k hk tgt ht
    apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro j hj
    simp only [BitVec.getLsbD_setWidth, hj, decide_true, Bool.true_and,
      BitVec.getLsbD_ushiftRight]
    rw [getLsbD_bytesToU64BE _ _ _ _ _ _ _ _ (8 * k + j) (n_mul8_add_lt hk hj),
      n_mul8_add_div hj, n_mul8_add_mod hj, ht]
  dsimp only [u64ToBytesBE]
  have h0 := bit_byte 0 (d_true rfl) b7 rfl
  simp only [Nat.mul_zero, BitVec.ushiftRight_zero] at h0
  rw [bit_byte 7 (d_true rfl) b0 rfl, bit_byte 6 (d_true rfl) b1 rfl,
    bit_byte 5 (d_true rfl) b2 rfl, bit_byte 4 (d_true rfl) b3 rfl,
    bit_byte 3 (d_true rfl) b4 rfl, bit_byte 2 (d_true rfl) b5 rfl,
    bit_byte 1 (d_true rfl) b6 rfl, h0]

public theorem bytesToU64BE_xor (b0 b1 b2 b3 b4 b5 b6 b7 m : UInt8) :
    bytesToU64BE (b0 ^^^ m) (b1 ^^^ m) (b2 ^^^ m) (b3 ^^^ m)
      (b4 ^^^ m) (b5 ^^^ m) (b6 ^^^ m) (b7 ^^^ m) =
    bytesToU64BE b0 b1 b2 b3 b4 b5 b6 b7 ^^^ bytesToU64BE m m m m m m m m := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_xor, getLsbD_bytesToU64BE _ _ _ _ _ _ _ _ i hi,
    getLsbD_bytesToU64BE _ _ _ _ _ _ _ _ i hi, getLsbD_bytesToU64BE _ _ _ _ _ _ _ _ i hi]
  rcases hq : i / 8 with _ | _ | _ | _ | _ | _ | _ | _ | n
  all_goals first
    | (simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
        UInt8.toBitVec_xor, BitVec.getLsbD_xor]; done)
    | (have hq8 : i / 8 < 8 := Nat.div_lt_of_lt_mul hi; rw [hq] at hq8
       exact absurd hq8 (Nat.not_lt.mpr (Nat.le_add_left 8 n)))

public theorem State512.ofBytesBE_toBytesBE (s : State512) :
    State512.ofBytesBE s.toBytesBE = s := by
  rcases s with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
  dsimp only [State512.toBytesBE, u64ToBytesBE, State512.ofBytesBE, readU64BE,
    List.cons_append, List.nil_append, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some]
  simp only [bytesToU64BE_u64ToBytesBE]

private theorem getD_u8_append_left (xs ys : List UInt8) (i : Nat) (hi : i < xs.length) :
    (xs ++ ys).getD i 0 = xs.getD i 0 := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons _ rest ih =>
    cases i with
    | zero => rfl
    | succ j => exact ih j (Nat.lt_of_succ_lt_succ hi)

private theorem getD_u8_append_right (xs ys : List UInt8) (i : Nat) :
    (xs ++ ys).getD (xs.length + i) 0 = ys.getD i 0 := by
  induction xs with
  | nil => simp
  | cons _ rest ih =>
    simp only [List.length_cons, Nat.succ_add, List.cons_append, List.getD,
      List.getElem?_cons_succ]
    exact ih

private theorem readU64BE_congr (bs : List UInt8) (f : Nat → UInt8) (off : Nat)
    (h : ∀ j < 8, bs.getD (off + j) 0 = f (off + j)) :
    readU64BE bs off = bytesToU64BE (f off) (f (off + 1)) (f (off + 2)) (f (off + 3))
      (f (off + 4)) (f (off + 5)) (f (off + 6)) (f (off + 7)) := by
  have h0 := h 0 (d_true rfl); rw [Nat.add_zero] at h0
  dsimp only [readU64BE]
  rw [h0, h 1 (d_true rfl), h 2 (d_true rfl), h 3 (d_true rfl),
    h 4 (d_true rfl), h 5 (d_true rfl), h 6 (d_true rfl), h 7 (d_true rfl)]

public theorem readU64BE_append_left (xs ys : List UInt8) (off : Nat)
    (hoff : off + 8 ≤ xs.length) :
    readU64BE (xs ++ ys) off = readU64BE xs off :=
  readU64BE_congr (xs ++ ys) (fun k => xs.getD k 0) off fun j hj =>
    getD_u8_append_left xs ys (off + j) (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj off) hoff)

public theorem readU64BE_append_right (xs ys : List UInt8) (off : Nat) :
    readU64BE (xs ++ ys) (xs.length + off) = readU64BE ys off := by
  dsimp only [readU64BE]
  simp only [Nat.add_assoc, getD_u8_append_right]

private theorem block512_ext {a b : Block512}
    (e0 : a.w0 = b.w0) (e1 : a.w1 = b.w1) (e2 : a.w2 = b.w2) (e3 : a.w3 = b.w3)
    (e4 : a.w4 = b.w4) (e5 : a.w5 = b.w5) (e6 : a.w6 = b.w6) (e7 : a.w7 = b.w7)
    (e8 : a.w8 = b.w8) (e9 : a.w9 = b.w9) (e10 : a.w10 = b.w10) (e11 : a.w11 = b.w11)
    (e12 : a.w12 = b.w12) (e13 : a.w13 = b.w13) (e14 : a.w14 = b.w14) (e15 : a.w15 = b.w15) :
    a = b := by
  cases a; cases b; dsimp only at *
  subst e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15; rfl

private theorem block512_ext_off16 {f g : Nat → Word64} (h : ∀ d, d + 8 ≤ 128 → f d = g d) :
    Block512.mk (f 0) (f 8) (f 16) (f 24) (f 32) (f 40) (f 48) (f 56)
      (f 64) (f 72) (f 80) (f 88) (f 96) (f 104) (f 112) (f 120) =
    Block512.mk (g 0) (g 8) (g 16) (g 24) (g 32) (g 40) (g 48) (g 56)
      (g 64) (g 72) (g 80) (g 88) (g 96) (g 104) (g 112) (g 120) :=
  block512_ext (h 0 (d_true rfl)) (h 8 (d_true rfl)) (h 16 (d_true rfl)) (h 24 (d_true rfl))
    (h 32 (d_true rfl)) (h 40 (d_true rfl)) (h 48 (d_true rfl)) (h 56 (d_true rfl))
    (h 64 (d_true rfl)) (h 72 (d_true rfl)) (h 80 (d_true rfl)) (h 88 (d_true rfl))
    (h 96 (d_true rfl)) (h 104 (d_true rfl)) (h 112 (d_true rfl)) (h 120 (d_true rfl))

private theorem block512_ext_off14 {f g : Nat → Word64} {a14 b14 a15 b15 : Word64}
    (h : ∀ d, d + 8 ≤ 112 → f d = g d) (h14 : a14 = b14) (h15 : a15 = b15) :
    Block512.mk (f 0) (f 8) (f 16) (f 24) (f 32) (f 40) (f 48) (f 56)
      (f 64) (f 72) (f 80) (f 88) (f 96) (f 104) a14 a15 =
    Block512.mk (g 0) (g 8) (g 16) (g 24) (g 32) (g 40) (g 48) (g 56)
      (g 64) (g 72) (g 80) (g 88) (g 96) (g 104) b14 b15 :=
  block512_ext (h 0 (d_true rfl)) (h 8 (d_true rfl)) (h 16 (d_true rfl)) (h 24 (d_true rfl))
    (h 32 (d_true rfl)) (h 40 (d_true rfl)) (h 48 (d_true rfl)) (h 56 (d_true rfl))
    (h 64 (d_true rfl)) (h 72 (d_true rfl)) (h 80 (d_true rfl)) (h 88 (d_true rfl))
    (h 96 (d_true rfl)) (h 104 (d_true rfl)) h14 h15

public theorem Block512.ofBytesBE_append_left (xs ys : List UInt8) (off : Nat)
    (hoff : off + 128 ≤ xs.length) :
    Block512.ofBytesBE (xs ++ ys) off = Block512.ofBytesBE xs off :=
  block512_ext_off16 (f := fun d => readU64BE (xs ++ ys) (off + d))
    (g := fun d => readU64BE xs (off + d)) fun d hd =>
    readU64BE_append_left xs ys (off + d)
      (Nat.add_assoc off d 8 ▸ Nat.le_trans (Nat.add_le_add_left hd off) hoff)

public theorem Block512.ofBytesBE_append_right (xs ys : List UInt8) (off : Nat) :
    Block512.ofBytesBE (xs ++ ys) (xs.length + off) = Block512.ofBytesBE ys off :=
  block512_ext_off16 (f := fun d => readU64BE (xs ++ ys) (xs.length + off + d))
    (g := fun d => readU64BE ys (off + d)) fun d _ => by
    rw [Nat.add_assoc]; exact readU64BE_append_right xs ys (off + d)

public theorem sha512CompressBlocks_append_right (n : Nat) (st : State512)
    (xs ys : List UInt8) (off : Nat) :
    sha512CompressBlocks n st (xs ++ ys) (xs.length + off) =
      sha512CompressBlocks n st ys off := by
  induction n generalizing st off with
  | zero => rfl
  | succ k ih =>
    dsimp only [sha512CompressBlocks]
    rw [Block512.ofBytesBE_append_right, Nat.add_assoc]
    exact ih _ _

public theorem sha512CompressBlocks_split (m n : Nat) (st : State512)
    (xs ys : List UInt8) (off : Nat) (hoff : off + 128 * m ≤ xs.length) :
    sha512CompressBlocks (m + n) st (xs ++ ys) off =
      sha512CompressBlocks n (sha512CompressBlocks m st xs off) (xs ++ ys) (off + 128 * m) := by
  induction m generalizing st off with
  | zero => simp [sha512CompressBlocks]
  | succ k ih =>
    rw [Nat.succ_add]
    dsimp only [sha512CompressBlocks]
    have hmul : off + 128 + 128 * k = off + 128 * (k + 1) := by
      rw [Nat.mul_succ, Nat.add_comm (128 * k) 128, Nat.add_assoc]
    have h128 : off + 128 ≤ xs.length :=
      Nat.le_trans (Nat.le_add_right _ _) (hmul.symm ▸ hoff)
    rw [Block512.ofBytesBE_append_left xs ys off h128, ih _ (off + 128) (hmul ▸ hoff), hmul]

public theorem sha512CompressBlocks_append_exact (m n : Nat) (st : State512)
    (xs ys : List UInt8) (hx : xs.length = 128 * m) :
    sha512CompressBlocks (m + n) st (xs ++ ys) 0 =
      sha512CompressBlocks n (sha512CompressBlocks m st xs 0) ys 0 := by
  rw [sha512CompressBlocks_split m n st xs ys 0 (by rw [Nat.zero_add, hx]; exact Nat.le_refl _),
    Nat.zero_add, ← hx, ← Nat.add_zero xs.length, sha512CompressBlocks_append_right]

private theorem getD_padded_prefix (tail rest : List UInt8) (z : Nat) (i : Nat)
    (hi : i < tail.length + 1 + z) :
    (tail ++ [0x80] ++ List.replicate z 0 ++ rest).getD i 0 =
      getPaddedByte tail 0x80 i := by
  have hl : (tail ++ [0x80] ++ List.replicate z 0).length = tail.length + 1 + z := by
    simp only [List.length_append, List.length_singleton, List.length_replicate]
  rw [getD_u8_append_left _ rest i (hl ▸ hi)]
  dsimp only [getPaddedByte]
  by_cases hlt : i < tail.length
  · simp only [hlt, ↓reduceDIte]
    rw [List.append_assoc, getD_u8_append_left tail _ i hlt, List.getD,
      List.getElem?_eq_getElem hlt, Option.getD_some]
  · simp only [hlt, ↓reduceDIte]
    by_cases heq : i = tail.length
    · subst heq; simp only [↓reduceIte]
      have hr := getD_u8_append_right tail (([0x80] : List UInt8) ++ List.replicate z 0) 0
      rw [Nat.add_zero, ← List.append_assoc] at hr; exact hr
    · simp only [heq, ↓reduceIte]
      have hgt : tail.length + 1 ≤ i := n_le_of_lt_not hlt heq
      have h1 : (tail ++ [0x80]).length = tail.length + 1 := by simp
      let d := i - (tail.length + 1)
      have hi_eq : i = (tail ++ [0x80]).length + d := by
        rw [h1, Nat.add_sub_of_le hgt]
      rw [hi_eq, getD_u8_append_right (tail ++ [0x80]) (List.replicate z 0) d]
      have hd : d < z := Nat.sub_lt_left_of_lt_add hgt (Nat.add_comm z _ ▸ hi)
      rw [List.getD, List.getElem?_eq_getElem (by simp [hd]), List.getElem_replicate,
        Option.getD_some]

private theorem readU64BE_padded_prefix (tail rest : List UInt8) (z off : Nat)
    (hoff : off + 8 ≤ tail.length + 1 + z) :
    readU64BE (tail ++ [0x80] ++ List.replicate z 0 ++ rest) off =
      packPaddedWord tail 0x80 off :=
  readU64BE_congr _ (getPaddedByte tail 0x80) off fun j hj =>
    getD_padded_prefix tail rest z (off + j) (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj off) hoff)

private theorem readU64BE_u64ToBytesBE_exact (w : Word64) :
    readU64BE (u64ToBytesBE w) 0 = w := by
  dsimp only [u64ToBytesBE, readU64BE, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some]
  exact bytesToU64BE_u64ToBytesBE w

private theorem readU64BE_replicate_zero (n off : Nat) (ho : off + 8 ≤ n) :
    readU64BE (List.replicate n 0) off = 0#64 :=
  (readU64BE_congr _ (fun _ => 0) off fun j hj => by
    have hk : off + j < n := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj off) ho
    rw [List.getD, List.getElem?_eq_getElem (by simp [hk]),
      List.getElem_replicate, Option.getD_some]).trans (by decide)

private theorem readU64BE_u128_pair (bs : List UInt8) (hi lo : Word64) (hb : bs.length = 112) :
    readU64BE (bs ++ (u64ToBytesBE hi ++ u64ToBytesBE lo)) 112 = hi ∧
    readU64BE (bs ++ (u64ToBytesBE hi ++ u64ToBytesBE lo)) 120 = lo := by
  have h112 : (112 : Nat) = bs.length + 0 := hb.symm
  have h120 : (120 : Nat) = bs.length + (u64ToBytesBE hi).length + 0 := by
    rw [hb, u64ToBytesBE_length]
  refine ⟨?_, ?_⟩
  · rw [h112, readU64BE_append_right,
      readU64BE_append_left _ _ 0 (by rw [u64ToBytesBE_length]; exact Nat.le_refl 8),
      readU64BE_u64ToBytesBE_exact]
  · rw [h120, Nat.add_assoc, readU64BE_append_right, readU64BE_append_right,
      readU64BE_u64ToBytesBE_exact]

private theorem replicate_add_u8 (a b : Nat) (x : UInt8) :
    List.replicate (a + b) x = List.replicate a x ++ List.replicate b x := by
  induction a with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_add, List.replicate_succ, List.replicate_succ, List.cons_append, ih]

public theorem sha512FinalizeTail_eq_pad (st : State512) (tail : List UInt8) (totalBytes : Nat)
    (htail : tail.length < 128) (hmod : totalBytes % 128 = tail.length) :
    let padTail := tail ++ [0x80] ++ List.replicate (sha512ZeroPadCount totalBytes) 0 ++
      u128ToBytesBE (8 * totalBytes)
    sha512CompressBlocks (padTail.length / 128) st padTail 0 =
      sha512FinalizeTail st tail totalBytes := by
  have hz : sha512ZeroPadCount totalBytes = sha512ZeroPadCount tail.length := by
    simp [sha512ZeroPadCount, hmod, Nat.mod_eq_of_lt htail]
  dsimp only [sha512FinalizeTail]; rw [hz]
  let hi := BitVec.ofNat 64 ((8 * totalBytes) / 2 ^ 64)
  let lo := BitVec.ofNat 64 (8 * totalBytes)
  have hu16 : (u128ToBytesBE (8 * totalBytes)).length = 16 := rfl
  by_cases h112 : tail.length < 112
  · have hzc : sha512ZeroPadCount tail.length = 111 - tail.length := by
      simp [sha512ZeroPadCount, Nat.mod_eq_of_lt htail, h112]
    simp only [h112, ↓reduceIte, hzc]
    let pre := tail ++ [0x80] ++ List.replicate (111 - tail.length) 0
    have hpre112 : pre.length = 112 := by
      simp only [pre, List.length_append, List.length_singleton, List.length_replicate]
      rw [Nat.add_right_comm, Nat.add_sub_of_le (Nat.le_of_lt_succ h112)]
    have hlen128 : (pre ++ u128ToBytesBE (8 * totalBytes)).length / 128 = 1 := by
      rw [List.length_append, hpre112, hu16]
    change sha512CompressBlocks ((pre ++ u128ToBytesBE (8 * totalBytes)).length / 128) st
      (pre ++ u128ToBytesBE (8 * totalBytes)) 0 = _
    rw [hlen128]; dsimp only [sha512CompressBlocks]
    apply congrArg (sha512Compress st)
    have hp := readU64BE_u128_pair pre hi lo hpre112
    have hsum : tail.length + 1 + (111 - tail.length) = 112 := by
      rw [Nat.add_right_comm, Nat.add_sub_of_le (Nat.le_of_lt_succ h112)]
    exact block512_ext_off14 (f := readU64BE (pre ++ u128ToBytesBE (8 * totalBytes)))
      (g := packPaddedWord tail 0x80)
      (fun off ho => readU64BE_padded_prefix tail _ (111 - tail.length) off (hsum.symm ▸ ho))
      hp.1 hp.2
  · have hzc : sha512ZeroPadCount tail.length = (127 - tail.length) + 112 := by
      simp [sha512ZeroPadCount, Nat.mod_eq_of_lt htail, h112]
    simp only [h112, ↓reduceIte, hzc]
    let blk1 := tail ++ [0x80] ++ List.replicate (127 - tail.length) 0
    let blk2 := List.replicate 112 0 ++ u128ToBytesBE (8 * totalBytes)
    have hrep := replicate_add_u8 (127 - tail.length) 112 0
    have hsplit : tail ++ [0x80] ++ List.replicate ((127 - tail.length) + 112) 0 ++
        u128ToBytesBE (8 * totalBytes) = blk1 ++ blk2 := by
      simp only [blk1, blk2, hrep, List.append_assoc]
    have hsum : tail.length + 1 + (127 - tail.length) = 128 := by
      rw [Nat.add_right_comm, Nat.add_sub_of_le (Nat.le_of_lt_succ htail)]
    have hlen1 : blk1.length = 128 := by
      simp only [blk1, List.length_append, List.length_singleton, List.length_replicate, hsum]
    have hlen2 : blk2.length = 128 := by simp [blk2, hu16]
    rw [hsplit]
    have hdiv2 : (blk1 ++ blk2).length / 128 = 1 + 1 := by rw [List.length_append, hlen1, hlen2]
    rw [hdiv2, sha512CompressBlocks_append_exact 1 1 st blk1 blk2 hlen1]
    dsimp only [sha512CompressBlocks]
    have hb1 : Block512.ofBytesBE blk1 0 = packPaddedBlock tail 0x80 := by
      rw [show blk1 = blk1 ++ [] from (List.append_nil blk1).symm]
      exact block512_ext_off16 (f := readU64BE (blk1 ++ [])) (g := packPaddedWord tail 0x80)
        fun off ho => readU64BE_padded_prefix tail [] (127 - tail.length) off (hsum.symm ▸ ho)
    have hb2 : Block512.ofBytesBE blk2 0 = lenOnlyBlock hi lo := by
      have hp := readU64BE_u128_pair (List.replicate 112 0) hi lo (List.length_replicate)
      exact block512_ext_off14 (f := readU64BE blk2) (g := fun _ => 0#64)
        (fun off ho => by
          rw [readU64BE_append_left (List.replicate 112 0) _ off
            (by rw [List.length_replicate]; exact ho)]
          exact readU64BE_replicate_zero 112 off ho)
        hp.1 hp.2
    rw [hb1, hb2]

/-- Fundamental streaming SHA-512 theorem: compressing `prefixBytes` (a multiple of 128 bytes),
then `data.length / 128` full blocks of `data`, then `sha512FinalizeTail` on the `< 128`-byte tail
produces the exact FIPS 180-4 `sha512 (prefixBytes ++ data)` digest. -/
public theorem sha512Stream_eq (prefixBytes data : List UInt8)
    (hpref : prefixBytes.length % 128 = 0) :
    let p := prefixBytes.length / 128
    let q := data.length / 128
    let st0 := sha512CompressBlocks p initState512 prefixBytes 0
    let st1 := sha512CompressBlocks q st0 data 0
    (sha512FinalizeTail st1 (data.drop (128 * q)) (prefixBytes.length + data.length)).toBytesBE =
      sha512 (prefixBytes ++ data) := by
  let p := prefixBytes.length / 128
  let q := data.length / 128
  let full := data.take (128 * q)
  let tail := data.drop (128 * q)
  have hp_len : prefixBytes.length = 128 * p := n_div_mul_eq hpref
  have hfull_len : full.length = 128 * q := List.length_take_of_le (Nat.mul_div_le _ 128)
  have hdata_eq : full ++ tail = data := List.take_append_drop (128 * q) data
  have htail_len : tail.length = data.length % 128 := by
    dsimp only [tail]; rw [List.length_drop]; exact n_sub_mul_div _ _
  have htail_lt : tail.length < 128 := by rw [htail_len]; exact Nat.mod_lt _ (d_true rfl)
  have htot_len : (prefixBytes ++ data).length = prefixBytes.length + data.length :=
    List.length_append
  have hmod : (prefixBytes.length + data.length) % 128 = tail.length := by
    rw [hp_len, Nat.mul_add_mod, htail_len]
  let padTail := tail ++ [0x80] ++
    List.replicate (sha512ZeroPadCount (prefixBytes.length + data.length)) 0 ++
    u128ToBytesBE (8 * (prefixBytes.length + data.length))
  have hpad_eq : sha512Pad (prefixBytes ++ data) = prefixBytes ++ (full ++ padTail) := by
    dsimp only [sha512Pad, padTail]; rw [htot_len, ← hdata_eq]; simp only [List.append_assoc]
  have hpadTail_mod : padTail.length % 128 = 0 := by
    have h := sha512Pad_length_mod (prefixBytes ++ data)
    rw [hpad_eq, List.length_append, List.length_append, hp_len, hfull_len,
      Nat.mul_add_mod, Nat.mul_add_mod] at h
    exact h
  let r := padTail.length / 128
  have hpadTail_len : padTail.length = 128 * r := n_div_mul_eq hpadTail_mod
  have htot_blocks : (sha512Pad (prefixBytes ++ data)).length / 128 = p + (q + r) := by
    rw [hpad_eq, List.length_append, List.length_append, hp_len, hfull_len, hpadTail_len,
      ← Nat.mul_add, ← Nat.mul_add, Nat.mul_div_right _ (d_true rfl)]
  dsimp only [sha512]
  rw [htot_blocks, hpad_eq,
    sha512CompressBlocks_append_exact p (q + r) initState512 prefixBytes (full ++ padTail) hp_len,
    sha512CompressBlocks_append_exact q r _ full padTail hfull_len]
  have hst1_eq : sha512CompressBlocks q
      (sha512CompressBlocks p initState512 prefixBytes 0) full 0 =
    sha512CompressBlocks q (sha512CompressBlocks p initState512 prefixBytes 0) data 0 := by
    have h := sha512CompressBlocks_split q 0
      (sha512CompressBlocks p initState512 prefixBytes 0) full tail 0
      (by rw [Nat.zero_add, hfull_len]; exact Nat.le_refl _)
    dsimp only [sha512CompressBlocks] at h; rw [Nat.add_zero, hdata_eq] at h; exact h.symm
  rw [hst1_eq, sha512FinalizeTail_eq_pad _ tail (prefixBytes.length + data.length) htail_lt hmod]

/-! ## 6. RFC 2104 HMAC-SHA512 & RFC 5869 HKDF-SHA512 -/

/-- RFC 2104 key normalization to `B = 128` bytes: hash with SHA-512 if `> 128` bytes, then
zero-pad on the right to `128` bytes. -/
@[expose] public def hmacNormalizeKey (key : List UInt8) : List UInt8 :=
  let k' := if 128 < key.length then sha512 key else key
  k' ++ List.replicate (128 - k'.length) 0

/-- XOR every byte in `bs` with `padByte` (`0x36` for `ipad`, `0x5c` for `opad`). -/
@[expose] public def xorPad (bs : List UInt8) (padByte : UInt8) : List UInt8 :=
  bs.map (· ^^^ padByte)

/-- RFC 2104 `HMAC-SHA512(key, msg)` returning the 64-byte authentication tag. -/
@[expose] public def hmacSha512 (key msg : List UInt8) : List UInt8 :=
  let k0 := hmacNormalizeKey key
  let ipad := xorPad k0 0x36
  let opad := xorPad k0 0x5c
  sha512 (opad ++ sha512 (ipad ++ msg))

/-- Fixed single-block padded outer payload for a 64-byte inner digest (`128 + 64 = 192` bytes
= `1536` bits). -/
@[expose] public def hmacOuterFinalBlock (inner : State512) : Block512 where
  w0  := inner.h0
  w1  := inner.h1
  w2  := inner.h2
  w3  := inner.h3
  w4  := inner.h4
  w5  := inner.h5
  w6  := inner.h6
  w7  := inner.h7
  w8  := 0x8000000000000000#64
  w9  := 0#64
  w10 := 0#64
  w11 := 0#64
  w12 := 0#64
  w13 := 0#64
  w14 := 0#64
  w15 := 1536#64

/-- Short HMAC key (`key.length ≤ 128`): `Block512.ofBytesBE (hmacNormalizeKey key) 0` equals
`packPaddedBlock key 0x00`. -/
public theorem hmacNormalizeKey_short_block (key : List UInt8) (hle : key.length ≤ 128) :
    Block512.ofBytesBE (hmacNormalizeKey key) 0 = packPaddedBlock key 0x00 := by
  have hnot : ¬(128 < key.length) := Nat.not_lt.mpr hle
  have hnorm : hmacNormalizeKey key = key ++ List.replicate (128 - key.length) 0 := by
    simp [hmacNormalizeKey, hnot]
  rw [hnorm]
  have hget : ∀ i, i < 128 →
      (key ++ List.replicate (128 - key.length) 0).getD i 0 = getPaddedByte key 0x00 i := by
    intro i hi; dsimp only [getPaddedByte]
    by_cases hlt : i < key.length
    · simp only [hlt, ↓reduceDIte]
      rw [getD_u8_append_left key _ i hlt, List.getD, List.getElem?_eq_getElem hlt,
        Option.getD_some]
    · simp only [hlt, ↓reduceDIte]
      have hge : key.length ≤ i := Nat.le_of_not_lt hlt
      have hd : i - key.length < 128 - key.length := Nat.sub_lt_sub_right hge hi
      have hl : (key ++ List.replicate (128 - key.length) 0).getD i 0 = 0 := by
        rw [← Nat.add_sub_of_le hge, getD_u8_append_right key _ (i - key.length), List.getD,
          List.getElem?_eq_getElem (by simp [hd]), List.getElem_replicate, Option.getD_some]
      rw [hl]; by_cases heq : i = key.length <;> simp [heq]
  exact block512_ext_off16 (f := readU64BE (key ++ List.replicate (128 - key.length) 0))
    (g := packPaddedWord key 0x00) fun off ho =>
    readU64BE_congr _ (getPaddedByte key 0x00) off fun j hj =>
      hget (off + j) (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj off) ho)

/-- Long HMAC key (`128 < key.length`) or 64-byte `PRK`: zero-padding a 64-byte digest `d`
(`d = st.toBytesBE`) to 128 bytes yields `⟨st.h0 .. st.h7, 0 .. 0⟩`. -/
public theorem block_ofBytesBE_state_pad64 (st : State512) :
    Block512.ofBytesBE (st.toBytesBE ++ List.replicate 64 0) 0 =
      ⟨st.h0, st.h1, st.h2, st.h3, st.h4, st.h5, st.h6, st.h7,
       0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64⟩ := by
  have hlen64 : st.toBytesBE.length = 64 := st.toBytesBE_length
  have hst : State512.ofBytesBE st.toBytesBE = st := st.ofBytesBE_toBytesBE
  have hlo : ∀ off, off + 8 ≤ 64 →
      readU64BE (st.toBytesBE ++ List.replicate 64 0) off = readU64BE st.toBytesBE off :=
    fun off ho => readU64BE_append_left st.toBytesBE _ off (hlen64.symm ▸ ho)
  have hhi : ∀ d, d + 8 ≤ 64 →
      readU64BE (st.toBytesBE ++ List.replicate 64 0) (64 + d) = 0#64 := fun d hd => by
    rw [show 64 + d = st.toBytesBE.length + d by rw [hlen64], readU64BE_append_right]
    exact readU64BE_replicate_zero 64 d hd
  rcases st with ⟨s0, s1, s2, s3, s4, s5, s6, s7⟩
  dsimp only [State512.ofBytesBE] at hst
  injection hst with e0 e1 e2 e3 e4 e5 e6 e7
  exact block512_ext
    ((hlo 0 (d_true rfl)).trans e0) ((hlo 8 (d_true rfl)).trans e1)
    ((hlo 16 (d_true rfl)).trans e2) ((hlo 24 (d_true rfl)).trans e3)
    ((hlo 32 (d_true rfl)).trans e4) ((hlo 40 (d_true rfl)).trans e5)
    ((hlo 48 (d_true rfl)).trans e6) ((hlo 56 (d_true rfl)).trans e7)
    (hhi 0 (d_true rfl)) (hhi 8 (d_true rfl)) (hhi 16 (d_true rfl)) (hhi 24 (d_true rfl))
    (hhi 32 (d_true rfl)) (hhi 40 (d_true rfl)) (hhi 48 (d_true rfl)) (hhi 56 (d_true rfl))

public theorem xorPad_block_eq (k0 : List UInt8) (hk0 : k0.length = 128) (padByte : UInt8) :
    Block512.ofBytesBE (xorPad k0 padByte) 0 =
      (Block512.ofBytesBE k0 0).xorConst
        (bytesToU64BE padByte padByte padByte padByte padByte padByte padByte padByte) := by
  have hget : ∀ i, i < 128 →
      (xorPad k0 padByte).getD i 0 = k0.getD i 0 ^^^ padByte := fun i hi => by
    have hi' : i < k0.length := hk0.symm ▸ hi
    dsimp only [xorPad]
    rw [List.getD, List.getD, List.getElem?_map, List.getElem?_eq_getElem hi', Option.map_some,
      Option.getD_some, Option.getD_some]
  exact block512_ext_off16 (f := readU64BE (xorPad k0 padByte))
    (g := fun off => readU64BE k0 off ^^^
      bytesToU64BE padByte padByte padByte padByte padByte padByte padByte padByte) fun off ho => by
    rw [readU64BE_congr _ (fun k => k0.getD k 0 ^^^ padByte) off fun j hj =>
      hget (off + j) (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj off) ho), bytesToU64BE_xor]; rfl

/-- Outer HMAC SHA-512 compression identity: hashing `opad ++ innerSt.toBytesBE` (128 + 64 = 192
bytes) equals compressing `opad` followed by compressing `hmacOuterFinalBlock innerSt`. -/
public theorem hmacOuter_eq (opad : List UInt8) (hopad : opad.length = 128) (innerSt : State512) :
    sha512 (opad ++ innerSt.toBytesBE) =
      (sha512Compress (sha512Compress initState512 (Block512.ofBytesBE opad 0))
        (hmacOuterFinalBlock innerSt)).toBytesBE := by
  have hst := sha512Stream_eq opad innerSt.toBytesBE (by rw [hopad])
  dsimp only at hst; rw [← hst, hopad, innerSt.toBytesBE_length]
  change (sha512FinalizeTail
    (sha512CompressBlocks 0 (sha512CompressBlocks 1 initState512 opad 0) innerSt.toBytesBE 0)
    (innerSt.toBytesBE.drop 0) (128 + 64)).toBytesBE = _
  dsimp only [sha512CompressBlocks, List.drop, sha512FinalizeTail]
  rw [innerSt.toBytesBE_length]; simp only [show 64 < 112 from d_true rfl, ↓reduceIte]
  apply congrArg State512.toBytesBE
  apply congrArg (sha512Compress (sha512Compress initState512 (Block512.ofBytesBE opad 0)))
  rcases innerSt with ⟨i0, i1, i2, i3, i4, i5, i6, i7⟩
  let bs := (State512.mk i0 i1 i2 i3 i4 i5 i6 i7).toBytesBE
  have hbs : bs.length = 64 := rfl
  have hlo : ∀ off, off + 8 ≤ 64 → packPaddedWord bs 0x80 off = readU64BE bs off := fun off ho =>
    (readU64BE_congr bs (getPaddedByte bs 0x80) off fun j hj => by
      have hk : off + j < bs.length := hbs.symm ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj off) ho
      simp [getPaddedByte, hk, List.getD]).symm
  have hgt : ∀ k, 64 < k → getPaddedByte bs 0x80 k = 0 := fun k hk => by
    have h1 : ¬(k < bs.length) := Nat.not_lt.mpr (Nat.le_of_lt (hbs.symm ▸ hk))
    have h2 : k ≠ bs.length := Nat.ne_of_gt (hbs.symm ▸ hk)
    simp [getPaddedByte, h1, h2]
  have hw8 : packPaddedWord bs 0x80 64 = 0x8000000000000000#64 := by
    have h64 : getPaddedByte bs 0x80 64 = 0x80 := by simp [getPaddedByte, hbs]
    dsimp only [packPaddedWord]
    rw [Nat.add_zero, h64, hgt 65 (d_true rfl), hgt 66 (d_true rfl), hgt 67 (d_true rfl),
      hgt 68 (d_true rfl), hgt 69 (d_true rfl), hgt 70 (d_true rfl), hgt 71 (d_true rfl)]; rfl
  have hhi : ∀ off, 64 < off → packPaddedWord bs 0x80 off = 0#64 := fun off ho => by
    dsimp only [packPaddedWord]
    have hg := fun d => hgt (off + d) (Nat.lt_of_lt_of_le ho (Nat.le_add_right off d))
    rw [hg 0, hg 1, hg 2, hg 3, hg 4, hg 5, hg 6, hg 7]; rfl
  have hof : State512.ofBytesBE bs = ⟨i0, i1, i2, i3, i4, i5, i6, i7⟩ :=
    State512.ofBytesBE_toBytesBE _
  dsimp only [State512.ofBytesBE] at hof
  injection hof with e0 e1 e2 e3 e4 e5 e6 e7
  exact block512_ext
    ((hlo 0 (d_true rfl)).trans e0) ((hlo 8 (d_true rfl)).trans e1)
    ((hlo 16 (d_true rfl)).trans e2) ((hlo 24 (d_true rfl)).trans e3)
    ((hlo 32 (d_true rfl)).trans e4) ((hlo 40 (d_true rfl)).trans e5)
    ((hlo 48 (d_true rfl)).trans e6) ((hlo 56 (d_true rfl)).trans e7)
    hw8 (hhi 72 (d_true rfl)) (hhi 80 (d_true rfl)) (hhi 88 (d_true rfl))
    (hhi 96 (d_true rfl)) (hhi 104 (d_true rfl)) rfl rfl

/-- Rolling-schedule block window after `k` steps of `schedStep`. -/
@[expose] public def blockAt (blk : Block512) : Nat → Block512
  | 0 => blk
  | k + 1 => schedStep (blockAt blk k)

public theorem blockAt_zero (blk : Block512) : blockAt blk 0 = blk := rfl

public theorem blockAt_succ (blk : Block512) (k : Nat) :
    blockAt blk (k + 1) = schedStep (blockAt blk k) := rfl

public theorem blockAt_add (blk : Block512) (a b : Nat) :
    blockAt blk (a + b) = blockAt (blockAt blk b) a := by
  induction a with
  | zero => simp [blockAt]
  | succ a ih => rw [Nat.succ_add, blockAt_succ, blockAt_succ, ih]

public theorem blockAt_lt16_w0 {t : Nat} (ht : t < 16) (blk : Block512) :
    (blockAt blk t).w0 = blk.get t := by
  rcases t with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | n
  all_goals first | rfl | exact absurd ht (Nat.not_lt.mpr (Nat.le_add_left 16 n))

public theorem blockAt_16_w0 (b : Block512) : (blockAt b 16).w0 = schedNext b := by
  cases b; rfl

public theorem blockAt_ge16_w0 {t : Nat} (ht : 16 ≤ t) (blk : Block512) :
    (blockAt blk t).w0 = schedNext (blockAt blk (t - 16)) := by
  conv => lhs; rw [(Nat.add_sub_of_le ht).symm]
  rw [blockAt_add, blockAt_16_w0]

public theorem schedStep_get_lt15 (b : Block512) {k : Nat} (hk : k < 15) :
    (schedStep b).get k = b.get (k + 1) := by
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | n
  all_goals first | rfl | exact absurd hk (Nat.not_lt.mpr (Nat.le_add_left 15 n))

public theorem schedStep_get_15 (b : Block512) :
    (schedStep b).get 15 = schedNext b := by
  cases b; rfl

public theorem block512_ofBytesBE_get (bs : List UInt8) (off i : Nat) (hi : i < 16) :
    (Block512.ofBytesBE bs off).get i = readU64BE bs (off + 8 * i) := by
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | n
  all_goals first | rfl | exact absurd hi (Nat.not_lt.mpr (Nat.le_add_left 16 n))

public theorem state512_toBytesBE_eq_flatMap (s : State512) :
    s.toBytesBE = List.flatMap u64ToBytesBE s.toList := by
  cases s
  simp [State512.toBytesBE, State512.toList, List.flatMap, List.append_assoc]

public theorem sha512_length (msg : List UInt8) : (sha512 msg).length = 64 := by
  simp [sha512, State512.toBytesBE_length]

public theorem replicate_add (a b : Nat) (x : UInt8) :
    List.replicate (a + b) x = List.replicate a x ++ List.replicate b x :=
  replicate_add_u8 a b x

public theorem readU64BE_u64ToBytesBE (v : BitVec 64) :
    readU64BE (u64ToBytesBE v) 0 = v :=
  readU64BE_u64ToBytesBE_exact v

public theorem finalizeTail_bytes_short (tail : List UInt8) (ht : tail.length < 112)
    (hi lo : BitVec 64) :
    let raw := (tail ++ [0x80] ++ List.replicate (111 - tail.length) 0) ++
      u64ToBytesBE hi ++ u64ToBytesBE lo
    Block512.ofBytesBE raw = (packPaddedBlock tail 128).withBitLen hi lo := by
  intro raw
  let pre := tail ++ [0x80] ++ List.replicate (111 - tail.length) 0
  have hsum : tail.length + 1 + (111 - tail.length) = 112 := by
    rw [Nat.add_right_comm, Nat.add_sub_of_le (Nat.le_of_lt_succ ht)]
  have hpre : pre.length = 112 := by
    simp only [pre, List.length_append, List.length_singleton, List.length_replicate, hsum]
  have hraw : raw = pre ++ (u64ToBytesBE hi ++ u64ToBytesBE lo) := List.append_assoc _ _ _
  have hp := readU64BE_u128_pair pre hi lo hpre
  rw [hraw]
  exact block512_ext_off14 (f := readU64BE (pre ++ (u64ToBytesBE hi ++ u64ToBytesBE lo)))
    (g := packPaddedWord tail 0x80)
    (fun off ho => readU64BE_padded_prefix tail _ (111 - tail.length) off (hsum.symm ▸ ho))
    hp.1 hp.2

public theorem finalizeTail_bytes_long (tail : List UInt8) (ht : tail.length < 128) :
    let raw := tail ++ [0x80] ++ List.replicate (127 - tail.length) 0
    Block512.ofBytesBE raw = packPaddedBlock tail 128 := by
  intro raw
  have hsum : tail.length + 1 + (127 - tail.length) = 128 := by
    rw [Nat.add_right_comm, Nat.add_sub_of_le (Nat.le_of_lt_succ ht)]
  rw [show raw = raw ++ [] from (List.append_nil raw).symm]
  exact block512_ext_off16 (f := readU64BE (raw ++ [])) (g := packPaddedWord tail 0x80)
    fun off ho => readU64BE_padded_prefix tail [] (127 - tail.length) off (hsum.symm ▸ ho)

public theorem lenOnlyBlock_ofBytesBE (hi lo : BitVec 64) :
    let raw := List.replicate 112 0 ++ u64ToBytesBE hi ++ u64ToBytesBE lo
    Block512.ofBytesBE raw = lenOnlyBlock hi lo := by
  intro raw
  have hraw : raw = List.replicate 112 0 ++ (u64ToBytesBE hi ++ u64ToBytesBE lo) :=
    List.append_assoc _ _ _
  have hp := readU64BE_u128_pair (List.replicate 112 0) hi lo List.length_replicate
  rw [hraw]
  exact block512_ext_off14
    (f := readU64BE (List.replicate 112 0 ++ (u64ToBytesBE hi ++ u64ToBytesBE lo)))
    (g := fun _ => 0#64)
    (fun off ho => by
      rw [readU64BE_append_left (List.replicate 112 0) _ off
        (by rw [List.length_replicate]; exact ho)]
      exact readU64BE_replicate_zero 112 off ho)
    hp.1 hp.2

/-- RFC 5869 §2.2 `HKDF-Extract(salt, IKM) -> PRK` (64 bytes). -/
@[expose] public def hkdfExtractSha512 (salt ikm : List UInt8) : List UInt8 :=
  let salt' := if salt.isEmpty then List.replicate 64 0 else salt
  hmacSha512 salt' ikm

/-- Empty salt (`[]` zero-padded to 128 bytes) and `0^64` salt (`0^64` zero-padded to 128 bytes)
yield the exact same 128-byte normalized HMAC key `0^128`. -/
public theorem hkdfExtractSha512_eq_hmacSha512 (salt ikm : List UInt8) :
    hkdfExtractSha512 salt ikm = hmacSha512 salt ikm := by
  unfold hkdfExtractSha512
  cases salt with
  | nil =>
    have hnorm : hmacNormalizeKey (List.replicate 64 0) = hmacNormalizeKey [] := by
      simp [hmacNormalizeKey]
    simp only [List.isEmpty, ↓reduceIte, hmacSha512, hnorm]
  | cons _ _ => rfl

/-- Recursive accumulator for RFC 5869 §2.3 `HKDF-Expand`: generates `rem` blocks starting at
counter `ctr` (`1..N`) from previous block `prevT`. -/
@[expose] public def hkdfExpandBlocks (prk info : List UInt8) :
    Nat → Nat → List UInt8 → List UInt8
  | 0, _, _ => []
  | rem + 1, ctr, prevT =>
    let ti := hmacSha512 prk (prevT ++ info ++ [UInt8.ofNat ctr])
    ti ++ hkdfExpandBlocks prk info rem (ctr + 1) ti

/-- RFC 5869 §2.3 `HKDF-Expand(PRK, info, outLen) -> OKM` (`outLen ≤ 255 * 64`). -/
@[expose] public def hkdfExpandSha512 (prk info : List UInt8) (outLen : Nat) : List UInt8 :=
  let nBlocks := (outLen + 63) / 64
  (hkdfExpandBlocks prk info nBlocks 1 []).take outLen

/-- RFC 5869 one-shot `HKDF-SHA512(salt, IKM, info, outLen) -> OKM`. -/
@[expose] public def hkdfSha512 (salt ikm info : List UInt8) (outLen : Nat) : List UInt8 :=
  hkdfExpandSha512 (hkdfExtractSha512 salt ikm) info outLen

/-! ## 6b. Pure BitVec, Rolling Schedule, Padding, & List Equivalence Lemmas -/

public theorem bv64_ch_xor (e f g : BitVec 64) : g ^^^ (e &&& (f ^^^ g)) = ch e f g := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [ch, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true,
    Bool.true_and]
  cases e.getLsbD i <;> cases f.getLsbD i <;> cases g.getLsbD i <;> rfl

public theorem bv64_maj_xor (a b c : BitVec 64) : (a &&& b) ^^^ (c &&& (a ^^^ b)) = maj a b c := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [maj, BitVec.getLsbD_xor, BitVec.getLsbD_and]
  cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.getLsbD i <;> rfl

public theorem getLsbD_u8_lane64 (b : UInt8) (k i : Nat) (hi : i < 64) :
    (BitVec.ofNat 64 b.toNat <<< (8 * k)).getLsbD i =
      if i / 8 = k then b.toBitVec.getLsbD (i % 8) else false :=
  getLsbD_u8_lane64_aux b k i hi

public theorem bv64_toNat_ofNat_lt {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

public theorem bv64_add1_eq {i : Nat} (h : i < 2 ^ 64) :
    (BitVec.ofNat 64 i + 1 : BitVec 64) = BitVec.ofNat 64 (i + 1) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, bv64_toNat_ofNat_lt h, BitVec.toNat_ofNat]

public theorem bv64_ult_iff {i : Nat} {c : BitVec 64} (hi : i < 2 ^ 64) :
    ((BitVec.ofNat 64 i).ult c = true → i < c.toNat) ∧
      ((BitVec.ofNat 64 i).ult c = false → c.toNat ≤ i) := by
  dsimp only [BitVec.ult]; rw [bv64_toNat_ofNat_lt hi]
  exact ⟨of_decide_eq_true, fun h => Nat.le_of_not_lt (of_decide_eq_false h)⟩

public theorem bv64_ult_const {x : BitVec 64} {c : Nat} (hc : c < 2 ^ 64) :
    (x.ult (BitVec.ofNat 64 c) = true → x.toNat < c) ∧
      (x.ult (BitVec.ofNat 64 c) = false → c ≤ x.toNat) := by
  dsimp only [BitVec.ult]; rw [bv64_toNat_ofNat_lt hc]
  exact ⟨of_decide_eq_true, fun h => Nat.le_of_not_lt (of_decide_eq_false h)⟩

public theorem storeLE_zero_eq_rep8 :
    [{ toBitVec := BitVec.setWidth 8 (0#64) },
     { toBitVec := BitVec.setWidth 8 (0#64 >>> 8) },
     { toBitVec := BitVec.setWidth 8 (0#64 >>> 16) },
     { toBitVec := BitVec.setWidth 8 (0#64 >>> 24) },
     { toBitVec := BitVec.setWidth 8 (0#64 >>> 32) },
     { toBitVec := BitVec.setWidth 8 (0#64 >>> 40) },
     { toBitVec := BitVec.setWidth 8 (0#64 >>> 48) },
     { toBitVec := BitVec.setWidth 8 (0#64 >>> 56) }] =
      List.replicate 8 (0 : UInt8) := by decide

public theorem getLsbD_packLE (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) (i : Nat) (hi : i < 64) :
    (BitVec.ofNat 64 b0.toNat ||| BitVec.ofNat 64 b1.toNat <<< 8 |||
     BitVec.ofNat 64 b2.toNat <<< 16 ||| BitVec.ofNat 64 b3.toNat <<< 24 |||
     BitVec.ofNat 64 b4.toNat <<< 32 ||| BitVec.ofNat 64 b5.toNat <<< 40 |||
     BitVec.ofNat 64 b6.toNat <<< 48 ||| BitVec.ofNat 64 b7.toNat <<< 56).getLsbD i =
      match i / 8 with
      | 0 => b0.toBitVec.getLsbD (i % 8) | 1 => b1.toBitVec.getLsbD (i % 8)
      | 2 => b2.toBitVec.getLsbD (i % 8) | 3 => b3.toBitVec.getLsbD (i % 8)
      | 4 => b4.toBitVec.getLsbD (i % 8) | 5 => b5.toBitVec.getLsbD (i % 8)
      | 6 => b6.toBitVec.getLsbD (i % 8) | _ => b7.toBitVec.getLsbD (i % 8) := by
  simp only [BitVec.getLsbD_or]
  have l0 := getLsbD_u8_lane64_aux b0 0 i hi
  simp only [Nat.mul_zero, BitVec.shiftLeft_zero] at l0
  rw [l0, getLsbD_u8_lane64_aux b1 1 i hi, getLsbD_u8_lane64_aux b2 2 i hi,
    getLsbD_u8_lane64_aux b3 3 i hi, getLsbD_u8_lane64_aux b4 4 i hi,
    getLsbD_u8_lane64_aux b5 5 i hi, getLsbD_u8_lane64_aux b6 6 i hi,
    getLsbD_u8_lane64_aux b7 7 i hi]
  rcases hq : i / 8 with _ | _ | _ | _ | _ | _ | _ | _ | n
  all_goals first
    | (simp only [Nat.reduceEqDiff, ↓reduceIte, Bool.or_false, Bool.false_or]; done)
    | (have hq8 : i / 8 < 8 := Nat.div_lt_of_lt_mul hi; rw [hq] at hq8
       exact absurd hq8 (Nat.not_lt.mpr (Nat.le_add_left 8 n)))

/-- Pack 8 identical copies of byte `pad` into a `BitVec 64`. -/
@[expose] public def repByteWord64 (pad : UInt8) : BitVec 64 :=
  BitVec.ofNat 64 (pad.toNat * 0x0101010101010101)

private theorem repByteWord64_eq_packLE (pad : UInt8) :
    repByteWord64 pad =
      (BitVec.ofNat 64 pad.toNat ||| BitVec.ofNat 64 pad.toNat <<< 8 |||
       BitVec.ofNat 64 pad.toNat <<< 16 ||| BitVec.ofNat 64 pad.toNat <<< 24 |||
       BitVec.ofNat 64 pad.toNat <<< 32 ||| BitVec.ofNat 64 pad.toNat <<< 40 |||
       BitVec.ofNat 64 pad.toNat <<< 48 ||| BitVec.ofNat 64 pad.toNat <<< 56) :=
  (by decide : ∀ x : BitVec 8, BitVec.ofNat 64 (x.toNat * 0x0101010101010101) =
    (BitVec.ofNat 64 x.toNat ||| BitVec.ofNat 64 x.toNat <<< 8 |||
     BitVec.ofNat 64 x.toNat <<< 16 ||| BitVec.ofNat 64 x.toNat <<< 24 |||
     BitVec.ofNat 64 x.toNat <<< 32 ||| BitVec.ofNat 64 x.toNat <<< 40 |||
     BitVec.ofNat 64 x.toNat <<< 48 ||| BitVec.ofNat 64 x.toNat <<< 56)) pad.toBitVec

private theorem getLsbD_repByteWord64 (pad : UInt8) (i : Nat) (hi : i < 64) :
    (repByteWord64 pad).getLsbD i = pad.toBitVec.getLsbD (i % 8) := by
  rw [repByteWord64_eq_packLE, getLsbD_packLE _ _ _ _ _ _ _ _ i hi]
  rcases i / 8 with _ | _ | _ | _ | _ | _ | _ | _ <;> rfl

public theorem storeLE_xor_repByte (b0 b1 b2 b3 b4 b5 b6 b7 pad : UInt8) :
    let w := BitVec.ofNat 64 b0.toNat ||| BitVec.ofNat 64 b1.toNat <<< 8 |||
      BitVec.ofNat 64 b2.toNat <<< 16 ||| BitVec.ofNat 64 b3.toNat <<< 24 |||
      BitVec.ofNat 64 b4.toNat <<< 32 ||| BitVec.ofNat 64 b5.toNat <<< 40 |||
      BitVec.ofNat 64 b6.toNat <<< 48 ||| BitVec.ofNat 64 b7.toNat <<< 56
    let x := w ^^^ repByteWord64 pad
    [{ toBitVec := BitVec.setWidth 8 x }, { toBitVec := BitVec.setWidth 8 (x >>> 8) },
     { toBitVec := BitVec.setWidth 8 (x >>> 16) }, { toBitVec := BitVec.setWidth 8 (x >>> 24) },
     { toBitVec := BitVec.setWidth 8 (x >>> 32) }, { toBitVec := BitVec.setWidth 8 (x >>> 40) },
     { toBitVec := BitVec.setWidth 8 (x >>> 48) }, { toBitVec := BitVec.setWidth 8 (x >>> 56) }] =
      [b0 ^^^ pad, b1 ^^^ pad, b2 ^^^ pad, b3 ^^^ pad,
       b4 ^^^ pad, b5 ^^^ pad, b6 ^^^ pad, b7 ^^^ pad] := by
  intro w x
  have hl : ∀ k (hk : k < 8) (tgt : UInt8),
      [b0, b1, b2, b3, b4, b5, b6, b7].getD k 0 = tgt →
      ({ toBitVec := BitVec.setWidth 8 (x >>> (8 * k)) } : UInt8) = tgt ^^^ pad := by
    intro k hk tgt ht
    apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro j hj
    simp only [BitVec.getLsbD_setWidth, hj, decide_true, Bool.true_and,
      BitVec.getLsbD_ushiftRight, UInt8.toBitVec_xor, BitVec.getLsbD_xor, x]
    rw [getLsbD_packLE _ _ _ _ _ _ _ _ _ (n_mul8_add_lt hk hj),
      getLsbD_repByteWord64 pad _ (n_mul8_add_lt hk hj),
      n_mul8_add_div hj, n_mul8_add_mod hj]
    rcases k with _ | _ | _ | _ | _ | _ | _ | _ | n
    all_goals first
      | (subst ht; rfl)
      | exact absurd hk (Nat.not_lt.mpr (Nat.le_add_left 8 n))
  simp only [List.cons.injEq, and_true]
  exact ⟨by simpa only [Nat.mul_zero, BitVec.ushiftRight_zero] using hl 0 (d_true rfl) b0 rfl,
    hl 1 (d_true rfl) b1 rfl, hl 2 (d_true rfl) b2 rfl, hl 3 (d_true rfl) b3 rfl,
    hl 4 (d_true rfl) b4 rfl, hl 5 (d_true rfl) b5 rfl, hl 6 (d_true rfl) b6 rfl,
    hl 7 (d_true rfl) b7 rfl⟩

public theorem list_chunk8_replace (pfx mid suf : List UInt8) (n : Nat) (hp : pfx.length = n) :
    (pfx ++ suf).take n ++ mid ++ (pfx ++ suf).drop (n + 8) = pfx ++ mid ++ suf.drop 8 := by
  rw [List.take_append_of_le_length (hp ▸ Nat.le_refl n),
    List.take_of_length_le (hp ▸ Nat.le_refl n), List.drop_append]
  have hdrop : pfx.drop (n + 8) = [] :=
    List.drop_eq_nil_of_le (hp ▸ Nat.le_add_right n 8)
  simp only [hp, hdrop, List.nil_append, Nat.add_sub_cancel_left]

public theorem flatMap_u64ToBytesBE_length (ws : List (BitVec 64)) :
    (ws.flatMap u64ToBytesBE).length = 8 * ws.length := by
  induction ws with
  | nil => rfl
  | cons _ _ ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, u64ToBytesBE_length, ih]
    rw [Nat.mul_succ, Nat.add_comm]

public theorem list_copy_prefix_step (dbs sbs : List UInt8) (i : Nat)
    (hi_s : i < sbs.length) (hi_d : i < dbs.length) :
    (sbs.take i ++ dbs.drop i).set i sbs[i] = sbs.take (i + 1) ++ dbs.drop (i + 1) := by
  have htake : (sbs.take i).length = i := List.length_take_of_le (Nat.le_of_lt hi_s)
  have htake1 : (sbs.take (i + 1)).length = i + 1 :=
    List.length_take_of_le (Nat.succ_le_of_lt hi_s)
  apply List.ext_getElem?; intro k; by_cases hlt : k < i
  · rw [List.getElem?_set_ne (Nat.ne_of_gt hlt),
      List.getElem?_append_left (htake.symm ▸ hlt),
      List.getElem?_append_left (htake1.symm ▸ Nat.lt_succ_of_lt hlt),
      List.getElem?_take_of_lt hlt, List.getElem?_take_of_lt (Nat.lt_succ_of_lt hlt)]
  · by_cases heq : k = i
    · have hlen : i < (sbs.take i ++ dbs.drop i).length := by
        rw [List.length_append, htake, List.length_drop]
        exact Nat.lt_add_of_pos_right (Nat.sub_pos_of_lt hi_d)
      rw [heq, List.getElem?_set_self hlen,
        List.getElem?_append_left (htake1.symm ▸ Nat.lt_succ_self i),
        List.getElem?_take_of_lt (Nat.lt_succ_self i), List.getElem?_eq_getElem hi_s]
    · have hgt : i < k := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Ne.symm heq)
      have hge1 : i + 1 ≤ k := Nat.succ_le_of_lt hgt
      rw [List.getElem?_set_ne (Nat.ne_of_lt hgt),
        List.getElem?_append_right (htake.symm ▸ Nat.le_of_lt hgt),
        List.getElem?_append_right (htake1.symm ▸ hge1)]
      simp only [htake, htake1, List.getElem?_drop]
      rw [Nat.add_sub_of_le (Nat.le_of_lt hgt), Nat.add_sub_of_le hge1]

public theorem list_xorPad_prefix_step (dbs sbs : List UInt8) (pad : UInt8) (i : Nat)
    (hs : sbs.length = 128) (hi : i < 16) :
    ((sbs.take (8 * i)).map (· ^^^ pad) ++ dbs.drop (8 * i)).take (8 * i) ++
      ((sbs.drop (8 * i)).take 8).map (· ^^^ pad) ++
      ((sbs.take (8 * i)).map (· ^^^ pad) ++ dbs.drop (8 * i)).drop (8 * i + 8) =
    (sbs.take (8 * (i + 1))).map (· ^^^ pad) ++ dbs.drop (8 * (i + 1)) := by
  have hle : 8 * i ≤ sbs.length :=
    hs.symm ▸ Nat.mul_le_mul_left 8 (Nat.le_of_lt hi)
  have hp : ((sbs.take (8 * i)).map (· ^^^ pad)).length = 8 * i := by
    rw [List.length_map, List.length_take_of_le hle]
  rw [list_chunk8_replace _ _ _ _ hp]
  have htake_add : sbs.take (8 * (i + 1)) = sbs.take (8 * i) ++ (sbs.drop (8 * i)).take 8 := by
    rw [Nat.mul_succ, List.take_add]
  rw [htake_add, List.map_append, List.drop_drop, Nat.mul_succ]

public theorem list_storeBe_step (outBs : List UInt8) (s : State512) (i : Nat) (hi : i < 8) :
    ((s.toList.take i).flatMap u64ToBytesBE ++ outBs.drop (8 * i)).take (8 * i) ++
      u64ToBytesBE s.toList[i] ++
      ((s.toList.take i).flatMap u64ToBytesBE ++ outBs.drop (8 * i)).drop (8 * i + 8) =
    (s.toList.take (i + 1)).flatMap u64ToBytesBE ++ outBs.drop (8 * (i + 1)) := by
  have hsl : s.toList.length = 8 := by cases s; rfl
  have hp : ((s.toList.take i).flatMap u64ToBytesBE).length = 8 * i := by
    rw [flatMap_u64ToBytesBE_length, List.length_take_of_le (hsl.symm ▸ Nat.le_of_lt hi)]
  rw [list_chunk8_replace _ _ _ _ hp]
  have ht : s.toList.take (i + 1) = s.toList.take i ++ [s.toList[i]] :=
    List.take_succ_eq_append_getElem (hsl.symm ▸ hi)
  rw [ht, List.flatMap_append, List.flatMap_singleton, List.drop_drop]
  simp only [Nat.mul_succ, List.append_assoc]

@[expose] public def rollingState (s : State512) (blk : Block512) : Nat → State512
  | 0 => s
  | t + 1 => sha512Round (k512 t) (blockAt blk t).w0 (rollingState s blk t)

public theorem rollingState_eq_rounds (s : State512) (blk : Block512) :
    ∀ t ≤ 80, sha512RoundsRolling (80 - t) t (rollingState s blk t) (blockAt blk t) =
      sha512RoundsRolling 80 0 s blk
  | 0, _ => rfl
  | t + 1, ht => by
    have hsub : 80 - t = (80 - (t + 1)) + 1 := by
      rw [Nat.sub_succ', Nat.sub_add_cancel (Nat.sub_pos_of_lt (Nat.lt_of_succ_le ht))]
    rw [← rollingState_eq_rounds s blk t (Nat.le_of_succ_le ht), hsub]; rfl

public theorem rollingState_80 (s : State512) (blk : Block512) :
    rollingState s blk 80 = sha512RoundsRolling 80 0 s blk :=
  rollingState_eq_rounds s blk 80 (Nat.le_refl 80)

public theorem schedNext_eq (b : Block512) :
    ((b.w0 + (BitVec.rotateRight b.w1 1 ^^^ BitVec.rotateRight b.w1 8 ^^^ (b.w1 >>> 7))) + b.w9) +
      (BitVec.rotateRight b.w14 19 ^^^ BitVec.rotateRight b.w14 61 ^^^ (b.w14 >>> 6)) =
      schedNext b := by
  cases b; dsimp only [schedNext, smallSigma0, smallSigma1]; ac_rfl

public theorem bv64_and15_mod (i : Nat) (hi : i < 2 ^ 64) :
    ((BitVec.ofNat 64 i &&& (15 : BitVec 64)).toNat) = i % 16 := by
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi,
    show (15 : BitVec 64).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

public theorem bv64_ring_addr (wptr : BitVec 64) {i k : Nat} (hik : i + k < 2 ^ 64) :
    wptr + BitVec.ofNat 64 (8 * ((BitVec.ofNat 64 i + BitVec.ofNat 64 k) &&&
      (15 : BitVec 64)).toNat) = wptr + BitVec.ofNat 64 (8 * ((i + k) % 16)) := by
  have hadd : BitVec.ofNat 64 i + BitVec.ofNat 64 k = BitVec.ofNat 64 (i + k) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hik]
  rw [hadd, bv64_and15_mod (i + k) hik]

public theorem block512_slice_eq (bs : List UInt8) (off : Nat) (h : off + 128 ≤ bs.length) :
    Block512.ofBytesBE ((bs.drop off).take 128) = Block512.ofBytesBE bs off :=
  block512_ext_off16 (f := readU64BE ((bs.drop off).take 128))
    (g := fun d => readU64BE bs (off + d)) fun d hd =>
    readU64BE_congr _ (fun k => bs.getD (off + k) 0) d fun j hj => by
      have hdj : d + j < 128 := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj d) hd
      have h1 : d + j < ((bs.drop off).take 128).length := by
        rw [List.length_take, List.length_drop, Nat.min_eq_left (Nat.le_sub_of_add_le' h)]
        exact hdj
      have h2 : off + (d + j) < bs.length :=
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left hdj off) h
      dsimp only [List.getD]
      rw [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2,
        Option.getD_some, Option.getD_some, List.getElem_take, List.getElem_drop]

@[expose] public def blocksState (s : State512) (bs : List UInt8) : Nat → State512
  | 0 => s | i + 1 => sha512Compress (blocksState s bs i) (Block512.ofBytesBE bs (128 * i))

public theorem sha512CompressBlocks_eq_blocksState :
    ∀ (rem i : Nat) (s : State512) (bs : List UInt8),
      sha512CompressBlocks (i + rem) s bs 0 =
        sha512CompressBlocks rem (blocksState s bs i) bs (128 * i)
  | rem, 0, _, _ => by simp [blocksState]
  | rem, i + 1, s, bs => by
    rw [Nat.add_right_comm i 1 rem, Nat.add_assoc i rem 1,
      sha512CompressBlocks_eq_blocksState (rem + 1) i s bs]
    rfl

public theorem blocksState_n (n : Nat) (s : State512) (bs : List UInt8) :
    blocksState s bs n = sha512CompressBlocks n s bs 0 :=
  (sha512CompressBlocks_eq_blocksState 0 n s bs).symm

public theorem bv64_ushiftRight61_eq (x : BitVec 64) :
    (x >>> 61 : BitVec 64) = BitVec.ofNat 64 (8 * x.toNat / 2 ^ 64) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
  have hdiv : 8 * x.toNat / 2 ^ 64 = x.toNat / 2 ^ 61 :=
    Nat.mul_div_mul_left x.toNat (2 ^ 61) (d_true rfl)
  rw [hdiv, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) x.isLt)]

public theorem tail_zero_copy_0x80 (tail : List UInt8) (ht : tail.length < 128) :
    (tail ++ (List.replicate 128 (0 : UInt8)).drop tail.length).set
        tail.length { toBitVec := 128 } =
      tail ++ [0x80] ++ List.replicate (127 - tail.length) 0 := by
  have hsub : 128 - tail.length = (127 - tail.length) + 1 :=
    Nat.sub_add_comm (m := 1) (Nat.le_of_lt_succ ht)
  have hd : (List.replicate 128 (0 : UInt8)).drop tail.length =
      0 :: List.replicate (127 - tail.length) 0 := by
    rw [List.drop_replicate, hsub]; rfl
  rw [hd]; simp [List.set_append_right]

public theorem store112_120_step (pfx sfx : List UInt8) (hp : pfx.length = 112)
    (hs : sfx.length = 16) (hi lo : BitVec 64) :
    let b0 := pfx ++ sfx; let b1 := b0.take 112 ++ u64ToBytesBE hi ++ b0.drop 120
    b1.take 120 ++ u64ToBytesBE lo ++ b1.drop 128 = pfx ++ u64ToBytesBE hi ++ u64ToBytesBE lo := by
  intro b0 b1
  have hb0_t : b0.take 112 = pfx := by
    dsimp only [b0]
    rw [List.take_append_of_le_length (hp ▸ Nat.le_refl 112),
      List.take_of_length_le (hp ▸ Nat.le_refl 112)]
  have hb0_d : b0.drop 120 = sfx.drop 8 := by
    dsimp only [b0]
    rw [List.drop_append, List.drop_of_length_le (hp ▸ d_true rfl), List.nil_append, hp]
  have hsd : (sfx.drop 8).length = 8 := by simp [hs]
  have hb1 : b1 = pfx ++ u64ToBytesBE hi ++ sfx.drop 8 := by dsimp only [b1]; rw [hb0_t, hb0_d]
  have hp2 : (pfx ++ u64ToBytesBE hi).length = 120 := by simp [hp, u64ToBytesBE_length]
  rw [hb1, List.take_append_of_le_length (hp2 ▸ Nat.le_refl 120),
    List.take_of_length_le (hp2 ▸ Nat.le_refl 120),
    List.drop_of_length_le (by simp [hp, u64ToBytesBE_length, hsd]), List.append_nil]

public theorem bv64_stream_split (x : BitVec 64) :
    (x >>> 7 : BitVec 64).toNat = x.toNat / 128 ∧
      (x &&& (127 : BitVec 64)).toNat = x.toNat % 128 ∧
      (x &&& ~~~(127 : BitVec 64)) = BitVec.ofNat 64 (128 * (x.toNat / 128)) := by
  refine ⟨by rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow],
    by rw [BitVec.toNat_and, show (127 : BitVec 64).toNat = 2 ^ 7 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod], ?_⟩
  rw [show BitVec.ofNat 64 (128 * (x.toNat / 128)) = BitVec.ofNat 64 (x.toNat / 128) <<< 7 by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) x.isLt), Nat.mul_comm]]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat]
  rw [show (127 : BitVec 64) = BitVec.ofNat 64 127 from rfl, BitVec.getLsbD_ofNat,
    decide_eq_true hi, Bool.true_and]
  by_cases hi7 : i < 7
  · have hlt : (127 : Nat).testBit i = true := by
      rcases i with _ | _ | _ | _ | _ | _ | _ | n
      all_goals first | rfl | exact absurd hi7 (Nat.not_lt.mpr (Nat.le_add_left 7 n))
    simp [hi7, hlt]
  · have hge7 : 7 ≤ i := Nat.le_of_not_lt hi7
    have hgt : (127 : Nat).testBit i = false := by
      rw [Nat.testBit_lt_two_pow]
      exact Nat.lt_of_lt_of_le (d_true rfl) (Nat.pow_le_pow_right (d_true rfl) hge7)
    have hidiv : (x.toNat / 128).testBit (i - 7) = x.toNat.testBit i := by
      rw [show (128 : Nat) = 2 ^ 7 from rfl, Nat.testBit_div_two_pow, Nat.sub_add_cancel hge7]
    simp [hi7, hgt, hidiv, Nat.lt_of_le_of_lt (Nat.sub_le i 7) hi]; rfl

public theorem state512_toList_length (s : State512) : s.toList.length = 8 := by
  rcases s with ⟨_, _, _, _, _, _, _, _⟩; rfl

public theorem bv64_off (p a : BitVec 64) (n : Nat) (c : BitVec 64)
    (h : a + BitVec.ofNat 64 n = c := by decide) :
    p + a + BitVec.ofNat 64 n = p + c := by rw [BitVec.add_assoc, h]

public theorem xorPad_len (xs : List UInt8) (pad : UInt8) :
    (xorPad xs pad).length = xs.length := by simp [xorPad]

public theorem bv64_ofNat_add_one (n : Nat) :
    BitVec.ofNat 64 n + (1 : BitVec 64) = BitVec.ofNat 64 (n + 1) := by simp [BitVec.ofNat_add]

public theorem bv64_shl3_eq (i : Nat) :
    BitVec.ofNat 64 i <<< (BitVec.toNat (3 : BitVec 64) % 64) = BitVec.ofNat 64 (8 * i) := by
  apply BitVec.eq_of_toNat_eq; simp [Nat.shiftLeft_eq, Nat.mul_comm]

public theorem bv64_ring_mod16 (i : Nat) (k : BitVec 64) :
    ((BitVec.ofNat 64 i + k) &&& (15 : BitVec 64)) <<< (BitVec.toNat (3 : BitVec 64) % 64) =
      BitVec.ofNat 64 (8 * ((i + k.toNat) % 16)) := by
  apply BitVec.eq_of_toNat_eq; have h15 : (15 : BitVec 64).toNat = 2 ^ 4 - 1 := rfl
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_and, h15, Nat.and_two_pow_sub_one_eq_mod,
    BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_mod_of_dvd _ (d_true rfl : 16 ∣ 2 ^ 64), Nat.add_mod _ _ 16,
    Nat.mod_mod_of_dvd i (d_true rfl : 16 ∣ 2 ^ 64), ← Nat.add_mod,
    show BitVec.toNat (3 : BitVec 64) % 64 = 3 from rfl, Nat.shiftLeft_eq, Nat.mul_comm _ (2 ^ 3)]

public theorem bv64_ugt_const (klen : BitVec 64) {c : Nat} (hc : c < 2 ^ 64) :
    ((BitVec.ofNat 64 c).ult klen = true → c < klen.toNat) ∧
    ((BitVec.ofNat 64 c).ult klen = false → ¬ c < klen.toNat) := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc, decide_eq_true_eq,
    decide_eq_false_iff_not]
  exact ⟨fun h => h, fun h => h⟩

/-! ## 7. Official NIST FIPS 180-4, RFC 4231, & RFC 5869 Test Vectors (`<= std3`) -/

@[expose] public def asciiBytes (s : String) : List UInt8 :=
  s.toUTF8.data.toList

@[expose] public def hexVal (c : Char) : Nat :=
  if '0' ≤ c ∧ c ≤ '9' then c.toNat - '0'.toNat
  else if 'a' ≤ c ∧ c ≤ 'f' then c.toNat - 'a'.toNat + 10
  else if 'A' ≤ c ∧ c ≤ 'F' then c.toNat - 'A'.toNat + 10
  else 0

@[expose] public def hexToBytesAux : List Char → List UInt8
  | c1 :: c2 :: rest => UInt8.ofNat (16 * hexVal c1 + hexVal c2) :: hexToBytesAux rest
  | _ => []

/-- Decode an even-length hex string into `List UInt8`. -/
@[expose] public def hexToBytes (s : String) : List UInt8 :=
  hexToBytesAux s.toList

/-- Official NIST FIPS 180-4 SHA-512 Vector 1: `""` (empty message). -/
@[expose] public def nistSha512EmptyExpected : List UInt8 :=
  hexToBytes
    ("cf83e1357eefb8bdf1542850d66d8007d620e4050b5715dc83f4a921d36ce9ce" ++
     "47d0d13c5d85f2b0ff8318d2877eec2f63b931bd47417a81a538327af927da3e")

/-- Official NIST FIPS 180-4 SHA-512 Vector 2: `"abc"`. -/
@[expose] public def nistSha512AbcMsg : List UInt8 := asciiBytes "abc"

@[expose] public def nistSha512AbcExpected : List UInt8 :=
  hexToBytes
    ("ddaf35a193617abacc417349ae20413112e6fa4e89a97ea20a9eeee64b55d39a" ++
     "2192992a274fc1a836ba3c23a3feebbd454d4423643ce80e2a9ac94fa54ca49f")

/-- Official NIST FIPS 180-4 SHA-512 Vector 3: 112-byte 2-block boundary message. -/
@[expose] public def nistSha512TwoBlockMsg : List UInt8 :=
  asciiBytes
    ("abcdefghbcdefghicdefghijdefghijkefghijklfghijklmghijklmnhijklmno" ++
     "ijklmnopjklmnopqklmnopqrlmnopqrsmnopqrstnopqrstu")

@[expose] public def nistSha512TwoBlockExpected : List UInt8 :=
  hexToBytes
    ("8e959b75dae313da8cf4f72814fc143f8f7779c6eb9f7fa17299aeadb6889018" ++
     "501d289e4900f7e4331b99dec4b5433ac7d329eeb6dd26545e96e55b874be909")

/-- Official RFC 4231 HMAC-SHA512 Test Case 1 (`20`-byte `0x0b` key, `"Hi There"`). -/
@[expose] public def rfc4231Tc1Key : List UInt8 := List.replicate 20 0x0b
@[expose] public def rfc4231Tc1Msg : List UInt8 := asciiBytes "Hi There"
@[expose] public def rfc4231Tc1Expected : List UInt8 :=
  hexToBytes
    ("87aa7cdea5ef619d4ff0b4241a1d6cb02379f4e2ce4ec2787ad0b30545e17cde" ++
     "daa833b7d6b8a702038b274eaea3f4e4be9d914eeb61f1702e696c203a126854")

/-- Official RFC 4231 HMAC-SHA512 Test Case 2 (`"Jefe"`, `"what do ya want for nothing?"`). -/
@[expose] public def rfc4231Tc2Key : List UInt8 := asciiBytes "Jefe"
@[expose] public def rfc4231Tc2Msg : List UInt8 := asciiBytes "what do ya want for nothing?"
@[expose] public def rfc4231Tc2Expected : List UInt8 :=
  hexToBytes
    ("164b7a7bfcf819e2e395fbe73b56e0a387bd64222e831fd610270cd7ea250554" ++
     "9758bf75c05a994a6d034f65f8f0e6fdcaeab1a34d4a6b4b636e070a38bce737")

/-- Official RFC 4231 HMAC-SHA512 Test Case 3 (`20 × 0xaa`, `50 × 0xdd`). -/
@[expose] public def rfc4231Tc3Key : List UInt8 := List.replicate 20 0xaa
@[expose] public def rfc4231Tc3Msg : List UInt8 := List.replicate 50 0xdd
@[expose] public def rfc4231Tc3Expected : List UInt8 :=
  hexToBytes
    ("fa73b0089d56a284efb0f0756c890be9b1b5dbdd8ee81a3655f83e33b2279d39" ++
     "bf3e848279a722c806b485a47e67c807b946a337bee8942674278859e13292fb")

/-- Official RFC 4231 HMAC-SHA512 Test Case 4 (`0x01..0x19`, `50 × 0xcd`). -/
@[expose] public def rfc4231Tc4Key : List UInt8 :=
  (List.range 25).map fun i => UInt8.ofNat (i + 1)
@[expose] public def rfc4231Tc4Msg : List UInt8 := List.replicate 50 0xcd
@[expose] public def rfc4231Tc4Expected : List UInt8 :=
  hexToBytes
    ("b0ba465637458c6990e5a8c5f61d4af7e576d97ff94b872de76f8050361ee3db" ++
     "a91ca5c11aa25eb4d679275cc5788063a5f19741120c4f2de2adebeb10a298dd")

/-- Official RFC 4231 HMAC-SHA512 Test Case 6 (`131 × 0xaa` key > `128` B block size!). -/
@[expose] public def rfc4231Tc6Key : List UInt8 := List.replicate 131 0xaa
@[expose] public def rfc4231Tc6Msg : List UInt8 :=
  asciiBytes "Test Using Larger Than Block-Size Key - Hash Key First"
@[expose] public def rfc4231Tc6Expected : List UInt8 :=
  hexToBytes
    ("80b24263c7c1a3ebb71493c1dd7be8b49b46d1f41b4aeec1121b013783f8f352" ++
     "6b56d037e05f2598bd0fd2215d6a1e5295e64f73f63f0aec8b915a985d786598")

/-- Official RFC 4231 HMAC-SHA512 Test Case 7 (`131 × 0xaa` key > `128` B, `152`-byte message). -/
@[expose] public def rfc4231Tc7Key : List UInt8 := List.replicate 131 0xaa
@[expose] public def rfc4231Tc7Msg : List UInt8 :=
  asciiBytes
    ("This is a test using a larger than block-size key and a larger " ++
     "than block-size data. The key needs to be hashed before being " ++
     "used by the HMAC algorithm.")
@[expose] public def rfc4231Tc7Expected : List UInt8 :=
  hexToBytes
    ("e37b6a775dc87dbaa4dfa9f96e5e3ffddebd71f8867289865df5a32d20cdc944" ++
     "b6022cac3c4982b10d5eeb55c3e4de15134676fb6de0446065c97440fa8c6a58")

/-- RFC 5869 HKDF-SHA512 Test Case 1 (`22 × 0x0b` IKM, `0x00..0x0c` salt, `0xf0..0xf9` info,
`L = 42`). -/
@[expose] public def rfc5869Tc1Salt : List UInt8 := (List.range 13).map UInt8.ofNat
@[expose] public def rfc5869Tc1Ikm : List UInt8 := List.replicate 22 0x0b
@[expose] public def rfc5869Tc1Info : List UInt8 :=
  (List.range 10).map fun i => UInt8.ofNat (0xf0 + i)
@[expose] public def rfc5869Tc1PrkExpected : List UInt8 :=
  hexToBytes
    ("665799823737ded04a88e47e54a5890bb2c3d247c7a4254a8e61350723590a26" ++
     "c36238127d8661b88cf80ef802d57e2f7cebcf1e00e083848be19929c61b4237")
@[expose] public def rfc5869Tc1OkmExpected : List UInt8 :=
  hexToBytes
    "832390086cda71fb47625bb5ceb168e4c8e26a1a16ed34d9fc7fe92c1481579338da362cb8d9f925d7cb"

/-- RFC 5869 HKDF-SHA512 Test Case 2 (80-byte IKM/salt/info, `L = 82` multi-block OKM). -/
@[expose] public def rfc5869Tc2Salt : List UInt8 :=
  (List.range 80).map fun i => UInt8.ofNat (0x60 + i)
@[expose] public def rfc5869Tc2Ikm : List UInt8 := (List.range 80).map UInt8.ofNat
@[expose] public def rfc5869Tc2Info : List UInt8 :=
  (List.range 80).map fun i => UInt8.ofNat (0xb0 + i)
@[expose] public def rfc5869Tc2OkmExpected : List UInt8 :=
  hexToBytes
    ("ce6c97192805b346e6161e821ed165673b84f400a2b514b2fe23d84cd189ddf1" ++
     "b695b48cbd1c8388441137b3ce28f16aa64ba33ba466b24df6cfcb021ecff235" ++
     "f6a2056ce3af1de44d572097a8505d9e7a93")

/-- RFC 5869 HKDF-SHA512 Test Case 3 (empty salt `[]`, empty info `[]`, `L = 42`). -/
@[expose] public def rfc5869Tc3OkmExpected : List UInt8 :=
  hexToBytes
    "f5fa02b18298a72a8c23898a8703472c6eb179dc204c03425c970e3b164bf90fff22d04836d0e2343bac"

#guard sha512 [] == nistSha512EmptyExpected
#guard sha512 nistSha512AbcMsg == nistSha512AbcExpected
#guard sha512 nistSha512TwoBlockMsg == nistSha512TwoBlockExpected

#guard hmacSha512 rfc4231Tc1Key rfc4231Tc1Msg == rfc4231Tc1Expected
#guard hmacSha512 rfc4231Tc2Key rfc4231Tc2Msg == rfc4231Tc2Expected
#guard hmacSha512 rfc4231Tc3Key rfc4231Tc3Msg == rfc4231Tc3Expected
#guard hmacSha512 rfc4231Tc4Key rfc4231Tc4Msg == rfc4231Tc4Expected
#guard hmacSha512 rfc4231Tc6Key rfc4231Tc6Msg == rfc4231Tc6Expected
#guard hmacSha512 rfc4231Tc7Key rfc4231Tc7Msg == rfc4231Tc7Expected

#guard hkdfExtractSha512 rfc5869Tc1Salt rfc5869Tc1Ikm == rfc5869Tc1PrkExpected
#guard hkdfSha512 rfc5869Tc1Salt rfc5869Tc1Ikm rfc5869Tc1Info 42 == rfc5869Tc1OkmExpected
#guard hkdfSha512 rfc5869Tc2Salt rfc5869Tc2Ikm rfc5869Tc2Info 82 == rfc5869Tc2OkmExpected
#guard hkdfSha512 [] rfc5869Tc1Ikm [] 42 == rfc5869Tc3OkmExpected

end LeanQbe.T.Examples.Crypto.Sha512.Spec
