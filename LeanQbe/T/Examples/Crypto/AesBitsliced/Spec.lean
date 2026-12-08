/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/-!
# Pure NIST FIPS-197 AES-128 / AES-256 & NIST SP 800-38D GHASH Specification (`AesBitsliced.Spec`)

Pure mathematical reference specification (`0` compiler/ISA imports, `0` lookup tables, `<= std3`):

1. **NIST FIPS-197 §4.1–4.2 $\text{GF}(2^8) \cong \mathbb{F}_2[x]/(x^8 + x^4 + x^3 + x + 1)$**:
   `xtime`, `gf256Mul`, `gf256Pow`, multiplicative inverse `gf256Inv a = a^{254}` ($0 \mapsto 0$),
   affine transform `aesAffine` (§5.1.1 Eq. 5.1), and pure algebraic `sbox`.
2. **NIST FIPS-197 §5.1–5.2 AES-128 ($N_k = 4, N_r = 10$) & AES-256 ($N_k = 8, N_r = 14$)**:
   column-major $4 \times 4$ `AesBlock`, `subBytes`, `shiftRows`, `mixColumn`/`mixColumns`,
   `addRoundKey`, `expandKey128` (11 round keys), `expandKey256` (15 round keys),
   `aes128Encrypt`, `aes256Encrypt`, and 4-block parallel `aes128Encrypt4` / `aes256Encrypt4`.
3. **NIST SP 800-38D §6.3–6.4 $\text{GF}(2^{128})$ Multiplication & GHASH**:
   MSB-first polynomial field
   $\mathbb{F}_2[\alpha]/(\alpha^{128} + \alpha^7 + \alpha^2 + \alpha + 1)$
   with reduction constant $R = \text{0xe1} \| 0^{120}$, Algorithm 1 `gf128Mul`, and Algorithm 2
   multi-block `ghashBlocks`.
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.Examples.Crypto.AesBitsliced

/-! ## 1. NIST FIPS-197 §4.1–4.2 $\text{GF}(2^8)$ Arithmetic & Algebraic S-Box -/

/-- Multiply by $x$ (`0x02`) in $\text{GF}(2^8) = \mathbb{F}_2[x]/(x^8 + x^4 + x^3 + x + 1)$
(NIST FIPS-197 §4.2.1). -/
def xtime (a : BitVec 8) : BitVec 8 :=
  if a.getLsbD 7 then (a <<< 1) ^^^ 0x1b#8 else a <<< 1

/-- Polynomial multiplication in $\text{GF}(2^8)$ modulo $x^8 + x^4 + x^3 + x + 1$ (`0x11b`). -/
def gf256MulAux (a b acc : BitVec 8) : Nat → BitVec 8
  | 0 => acc
  | n + 1 =>
    let acc' := if b.getLsbD 0 then acc ^^^ a else acc
    gf256MulAux (xtime a) (b >>> 1) acc' n

/-- Multiplication in $\text{GF}(2^8)$ (NIST FIPS-197 §4.2). -/
def gf256Mul (a b : BitVec 8) : BitVec 8 :=
  gf256MulAux a b 0#8 8

/-- Exponentiation in $\text{GF}(2^8)$. -/
def gf256Pow (a : BitVec 8) : Nat → BitVec 8
  | 0 => 1#8
  | n + 1 => gf256Mul a (gf256Pow a n)

/-- Multiplicative inverse in $\text{GF}(2^8)$ with $0 \mapsto 0$:
$a^{254} = a^{2+4+8+16+32+64+128}$
by Lagrange's theorem on $\text{GF}(2^8)^\times$ of order $255$ (NIST FIPS-197 §4.2 / §5.1.1). -/
def gf256Inv (a : BitVec 8) : BitVec 8 :=
  let a2   := gf256Mul a a
  let a4   := gf256Mul a2 a2
  let a8   := gf256Mul a4 a4
  let a16  := gf256Mul a8 a8
  let a32  := gf256Mul a16 a16
  let a64  := gf256Mul a32 a32
  let a128 := gf256Mul a64 a64
  gf256Mul (gf256Mul (gf256Mul (gf256Mul (gf256Mul (gf256Mul a2 a4) a8) a16) a32) a64) a128

/-- NIST FIPS-197 §5.1.1 Eq. (5.1) $\text{GF}(2)$-affine transformation with constant `0x63`. -/
def aesAffine (y : BitVec 8) : BitVec 8 :=
  y ^^^ y.rotateLeft 1 ^^^ y.rotateLeft 2 ^^^ y.rotateLeft 3 ^^^ y.rotateLeft 4 ^^^ 0x63#8

/-- Pure algebraic NIST FIPS-197 §5.1.1 forward S-box (`0` lookup tables). -/
def sbox (x : BitVec 8) : BitVec 8 :=
  aesAffine (gf256Inv x)

/-! ## 2. 128-Bit AES State Block & Wire Marshaling -/

/-- 16-byte AES state block in NIST FIPS-197 §3.4 column-major order ($S[r, c] = b_{r + 4c}$). -/
structure AesBlock where
  b0  : BitVec 8
  b1  : BitVec 8
  b2  : BitVec 8
  b3  : BitVec 8
  b4  : BitVec 8
  b5  : BitVec 8
  b6  : BitVec 8
  b7  : BitVec 8
  b8  : BitVec 8
  b9  : BitVec 8
  b10 : BitVec 8
  b11 : BitVec 8
  b12 : BitVec 8
  b13 : BitVec 8
  b14 : BitVec 8
  b15 : BitVec 8
  deriving DecidableEq, Repr, Inhabited

/-- 256-bit AES-256 key consisting of two consecutive 16-byte halves `(lo, hi)`. -/
structure Aes256Key where
  lo : AesBlock
  hi : AesBlock
  deriving DecidableEq, Repr, Inhabited

/-- Extract byte `i` (`0 ≤ i < 8`) from a 64-bit little-endian word. -/
def byteOfU64LE (w : BitVec 64) (i : Nat) : BitVec 8 :=
  (w >>> (8 * i)).setWidth 8

/-- Pack 8 bytes into a 64-bit little-endian word. -/
def packU64LE (x0 x1 x2 x3 x4 x5 x6 x7 : BitVec 8) : BitVec 64 :=
  x0.setWidth 64 |||
  (x1.setWidth 64 <<< 8) |||
  (x2.setWidth 64 <<< 16) |||
  (x3.setWidth 64 <<< 24) |||
  (x4.setWidth 64 <<< 32) |||
  (x5.setWidth 64 <<< 40) |||
  (x6.setWidth 64 <<< 48) |||
  (x7.setWidth 64 <<< 56)

/-- Pack 4 bytes into a 32-bit little-endian word. -/
def packU32LE (x0 x1 x2 x3 : BitVec 8) : BitVec 32 :=
  x0.setWidth 32 |||
  (x1.setWidth 32 <<< 8) |||
  (x2.setWidth 32 <<< 16) |||
  (x3.setWidth 32 <<< 24)

/-- Extract byte `i` (`0 ≤ i < 4`) from a 32-bit little-endian word. -/
def byteOfU32LE (w : BitVec 32) (i : Nat) : BitVec 8 :=
  (w >>> (8 * i)).setWidth 8

namespace AesBlock

/-- All-zero 16-byte AES block. -/
def zero : AesBlock :=
  ⟨0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8⟩

/-- Construct an `AesBlock` from two 64-bit little-endian words `(lo, hi)`. -/
def ofWords64LE (lo hi : BitVec 64) : AesBlock :=
  ⟨byteOfU64LE lo 0, byteOfU64LE lo 1, byteOfU64LE lo 2, byteOfU64LE lo 3,
   byteOfU64LE lo 4, byteOfU64LE lo 5, byteOfU64LE lo 6, byteOfU64LE lo 7,
   byteOfU64LE hi 0, byteOfU64LE hi 1, byteOfU64LE hi 2, byteOfU64LE hi 3,
   byteOfU64LE hi 4, byteOfU64LE hi 5, byteOfU64LE hi 6, byteOfU64LE hi 7⟩

/-- Serialize an `AesBlock` into two 64-bit little-endian words `(lo, hi)`. -/
def toWords64LE (s : AesBlock) : BitVec 64 × BitVec 64 :=
  (packU64LE s.b0 s.b1 s.b2 s.b3 s.b4 s.b5 s.b6 s.b7,
   packU64LE s.b8 s.b9 s.b10 s.b11 s.b12 s.b13 s.b14 s.b15)

/-- Construct an `AesBlock` from four 32-bit little-endian column words. -/
def ofCols32LE (c0 c1 c2 c3 : BitVec 32) : AesBlock :=
  ⟨byteOfU32LE c0 0, byteOfU32LE c0 1, byteOfU32LE c0 2, byteOfU32LE c0 3,
   byteOfU32LE c1 0, byteOfU32LE c1 1, byteOfU32LE c1 2, byteOfU32LE c1 3,
   byteOfU32LE c2 0, byteOfU32LE c2 1, byteOfU32LE c2 2, byteOfU32LE c2 3,
   byteOfU32LE c3 0, byteOfU32LE c3 1, byteOfU32LE c3 2, byteOfU32LE c3 3⟩

/-- Extract the four 32-bit little-endian column words of `s`. -/
def toCols32LE (s : AesBlock) : BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 :=
  (packU32LE s.b0 s.b1 s.b2 s.b3,
   packU32LE s.b4 s.b5 s.b6 s.b7,
   packU32LE s.b8 s.b9 s.b10 s.b11,
   packU32LE s.b12 s.b13 s.b14 s.b15)

/-- Serialize an `AesBlock` to a 16-element `List UInt8`. -/
def toBytes (s : AesBlock) : List UInt8 :=
  [UInt8.ofBitVec s.b0,  UInt8.ofBitVec s.b1,  UInt8.ofBitVec s.b2,  UInt8.ofBitVec s.b3,
   UInt8.ofBitVec s.b4,  UInt8.ofBitVec s.b5,  UInt8.ofBitVec s.b6,  UInt8.ofBitVec s.b7,
   UInt8.ofBitVec s.b8,  UInt8.ofBitVec s.b9,  UInt8.ofBitVec s.b10, UInt8.ofBitVec s.b11,
   UInt8.ofBitVec s.b12, UInt8.ofBitVec s.b13, UInt8.ofBitVec s.b14, UInt8.ofBitVec s.b15]

/-- Parse a 16-byte `List UInt8` into an `AesBlock` (padding missing trailing bytes with `0`). -/
def ofBytes (bs : List UInt8) : AesBlock :=
  let g (i : Nat) : BitVec 8 := (bs.getD i 0).toBitVec
  ⟨g 0, g 1, g 2, g 3, g 4, g 5, g 6, g 7, g 8, g 9, g 10, g 11, g 12, g 13, g 14, g 15⟩

/-- Access byte `i` (`0 ≤ i < 16`) in FIPS-197 linear order (proof-free `Nat` index). -/
def getByteNat (s : AesBlock) : Nat → BitVec 8
  | 0  => s.b0  | 1  => s.b1  | 2  => s.b2  | 3  => s.b3
  | 4  => s.b4  | 5  => s.b5  | 6  => s.b6  | 7  => s.b7
  | 8  => s.b8  | 9  => s.b9  | 10 => s.b10 | 11 => s.b11
  | 12 => s.b12 | 13 => s.b13 | 14 => s.b14 | _  => s.b15

/-- Access state cell $S[r, c] = b_{r + 4c}$ (proof-free `Nat` indices `0 ≤ r, c < 4`). -/
def atRCNat (s : AesBlock) (r c : Nat) : BitVec 8 :=
  s.getByteNat (r + 4 * c)

/-- Access byte `i` (`0 ≤ i < 16`) in FIPS-197 linear order. -/
def getByte (s : AesBlock) (i : Fin 16) : BitVec 8 :=
  s.getByteNat i.val

/-- Access state cell $S[r, c] = b_{r + 4c}$ (`r, c : Fin 4`). -/
def atRC (s : AesBlock) (r c : Fin 4) : BitVec 8 :=
  s.atRCNat r.val c.val

end AesBlock

/-! ## 3. NIST FIPS-197 §5.1 Round Transformations -/

/-- NIST FIPS-197 §5.1.1 `SubBytes`: apply `sbox` independently to each state byte. -/
def subBytes (s : AesBlock) : AesBlock :=
  ⟨sbox s.b0,  sbox s.b1,  sbox s.b2,  sbox s.b3,
   sbox s.b4,  sbox s.b5,  sbox s.b6,  sbox s.b7,
   sbox s.b8,  sbox s.b9,  sbox s.b10, sbox s.b11,
   sbox s.b12, sbox s.b13, sbox s.b14, sbox s.b15⟩

/-- NIST FIPS-197 §5.1.2 `ShiftRows`: cyclically shift row $r$ left by $r$ columns. -/
def shiftRows (s : AesBlock) : AesBlock :=
  ⟨s.b0,  s.b5,  s.b10, s.b15,
   s.b4,  s.b9,  s.b14, s.b3,
   s.b8,  s.b13, s.b2,  s.b7,
   s.b12, s.b1,  s.b6,  s.b11⟩

/-- NIST FIPS-197 §5.1.3 Eq. (5.6) `MixColumns` on a single 4-byte column. -/
def mixColumn (a0 a1 a2 a3 : BitVec 8) :
    BitVec 8 × BitVec 8 × BitVec 8 × BitVec 8 :=
  (gf256Mul 0x02#8 a0 ^^^ gf256Mul 0x03#8 a1 ^^^ a2 ^^^ a3,
   a0 ^^^ gf256Mul 0x02#8 a1 ^^^ gf256Mul 0x03#8 a2 ^^^ a3,
   a0 ^^^ a1 ^^^ gf256Mul 0x02#8 a2 ^^^ gf256Mul 0x03#8 a3,
   gf256Mul 0x03#8 a0 ^^^ a1 ^^^ a2 ^^^ gf256Mul 0x02#8 a3)

/-- NIST FIPS-197 §5.1.3 `MixColumns` across all 4 columns of `s`. -/
def mixColumns (s : AesBlock) : AesBlock :=
  let (c00, c01, c02, c03) := mixColumn s.b0  s.b1  s.b2  s.b3
  let (c10, c11, c12, c13) := mixColumn s.b4  s.b5  s.b6  s.b7
  let (c20, c21, c22, c23) := mixColumn s.b8  s.b9  s.b10 s.b11
  let (c30, c31, c32, c33) := mixColumn s.b12 s.b13 s.b14 s.b15
  ⟨c00, c01, c02, c03, c10, c11, c12, c13, c20, c21, c22, c23, c30, c31, c32, c33⟩

/-- NIST FIPS-197 §5.1.4 `AddRoundKey`: bitwise XOR of state `s` with round key `rk`. -/
def addRoundKey (s rk : AesBlock) : AesBlock :=
  ⟨s.b0  ^^^ rk.b0,  s.b1  ^^^ rk.b1,  s.b2  ^^^ rk.b2,  s.b3  ^^^ rk.b3,
   s.b4  ^^^ rk.b4,  s.b5  ^^^ rk.b5,  s.b6  ^^^ rk.b6,  s.b7  ^^^ rk.b7,
   s.b8  ^^^ rk.b8,  s.b9  ^^^ rk.b9,  s.b10 ^^^ rk.b10, s.b11 ^^^ rk.b11,
   s.b12 ^^^ rk.b12, s.b13 ^^^ rk.b13, s.b14 ^^^ rk.b14, s.b15 ^^^ rk.b15⟩

/-- Standard non-final AES round (`SubBytes` -> `ShiftRows` -> `MixColumns` -> `AddRoundKey`). -/
def aesFullRound (s rk : AesBlock) : AesBlock :=
  addRoundKey (mixColumns (shiftRows (subBytes s))) rk

/-- Final AES round (`SubBytes` -> `ShiftRows` -> `AddRoundKey`, omitting `MixColumns`). -/
def aesFinalRound (s rk : AesBlock) : AesBlock :=
  addRoundKey (shiftRows (subBytes s)) rk

/-! ## 4. NIST FIPS-197 §5.2 Key Expansion (AES-128 & AES-256) & Block Encryption -/

/-- NIST FIPS-197 §5.2 `RotWord` on a 32-bit little-endian word
`[b0, b1, b2, b3] -> [b1, b2, b3, b0]`. -/
def rotWord (w : BitVec 32) : BitVec 32 :=
  (w >>> 8) ||| (w <<< 24)

/-- NIST FIPS-197 §5.2 `SubWord`: apply `sbox` to each of the 4 bytes of a 32-bit word. -/
def subWord (w : BitVec 32) : BitVec 32 :=
  packU32LE (sbox (byteOfU32LE w 0)) (sbox (byteOfU32LE w 1))
    (sbox (byteOfU32LE w 2)) (sbox (byteOfU32LE w 3))

/-- NIST FIPS-197 §5.2 round constant $Rcon[i] = [x^{i-1}, 0, 0, 0]$ (`1 ≤ i ≤ 10`) in LE `u32`. -/
def rconWord (i : Nat) : BitVec 32 :=
  (gf256Pow 0x02#8 (i - 1)).setWidth 32

/-- One 4-word step of AES-128 key expansion given round constant `rc : BitVec 32`. -/
def aes128KeyStep (rc w0 w1 w2 w3 : BitVec 32) :
    BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 :=
  let u0 := w0 ^^^ subWord (rotWord w3) ^^^ rc
  let u1 := w1 ^^^ u0
  let u2 := w2 ^^^ u1
  let u3 := w3 ^^^ u2
  (u0, u1, u2, u3)

/-- NIST FIPS-197 §5.2 AES-128 key expansion producing the 11 round keys `[rk0 .. rk10]`. -/
def expandKey128 (key : AesBlock) : List AesBlock :=
  let (w0, w1, w2, w3) := key.toCols32LE
  let rk0 := AesBlock.ofCols32LE w0 w1 w2 w3
  let (w0, w1, w2, w3) := aes128KeyStep (rconWord 1)  w0 w1 w2 w3
  let rk1 := AesBlock.ofCols32LE w0 w1 w2 w3
  let (w0, w1, w2, w3) := aes128KeyStep (rconWord 2)  w0 w1 w2 w3
  let rk2 := AesBlock.ofCols32LE w0 w1 w2 w3
  let (w0, w1, w2, w3) := aes128KeyStep (rconWord 3)  w0 w1 w2 w3
  let rk3 := AesBlock.ofCols32LE w0 w1 w2 w3
  let (w0, w1, w2, w3) := aes128KeyStep (rconWord 4)  w0 w1 w2 w3
  let rk4 := AesBlock.ofCols32LE w0 w1 w2 w3
  let (w0, w1, w2, w3) := aes128KeyStep (rconWord 5)  w0 w1 w2 w3
  let rk5 := AesBlock.ofCols32LE w0 w1 w2 w3
  let (w0, w1, w2, w3) := aes128KeyStep (rconWord 6)  w0 w1 w2 w3
  let rk6 := AesBlock.ofCols32LE w0 w1 w2 w3
  let (w0, w1, w2, w3) := aes128KeyStep (rconWord 7)  w0 w1 w2 w3
  let rk7 := AesBlock.ofCols32LE w0 w1 w2 w3
  let (w0, w1, w2, w3) := aes128KeyStep (rconWord 8)  w0 w1 w2 w3
  let rk8 := AesBlock.ofCols32LE w0 w1 w2 w3
  let (w0, w1, w2, w3) := aes128KeyStep (rconWord 9)  w0 w1 w2 w3
  let rk9 := AesBlock.ofCols32LE w0 w1 w2 w3
  let (w0, w1, w2, w3) := aes128KeyStep (rconWord 10) w0 w1 w2 w3
  let rk10 := AesBlock.ofCols32LE w0 w1 w2 w3
  [rk0, rk1, rk2, rk3, rk4, rk5, rk6, rk7, rk8, rk9, rk10]

/-- First half of an AES-256 8-word expansion cycle ($i \bmod 8 \in \{0,1,2,3\}$). -/
def aes256KeyStepA (rc w0 w1 w2 w3 w7 : BitVec 32) :
    BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 :=
  let u0 := w0 ^^^ subWord (rotWord w7) ^^^ rc
  let u1 := w1 ^^^ u0
  let u2 := w2 ^^^ u1
  let u3 := w3 ^^^ u2
  (u0, u1, u2, u3)

/-- Second half of an AES-256 8-word expansion cycle
($i \bmod 8 \in \{4,5,6,7\}$, extra `SubWord`). -/
def aes256KeyStepB (w4 w5 w6 w7 u3 : BitVec 32) :
    BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 :=
  let u4 := w4 ^^^ subWord u3
  let u5 := w5 ^^^ u4
  let u6 := w6 ^^^ u5
  let u7 := w7 ^^^ u6
  (u4, u5, u6, u7)

/-- NIST FIPS-197 §5.2 AES-256 key expansion producing the 15 round keys `[rk0 .. rk14]`. -/
def expandKey256 (key : Aes256Key) : List AesBlock :=
  let (w0, w1, w2, w3) := key.lo.toCols32LE
  let (w4, w5, w6, w7) := key.hi.toCols32LE
  let rk0 := AesBlock.ofCols32LE w0 w1 w2 w3
  let rk1 := AesBlock.ofCols32LE w4 w5 w6 w7
  let (w0, w1, w2, w3) := aes256KeyStepA (rconWord 1) w0 w1 w2 w3 w7
  let rk2 := AesBlock.ofCols32LE w0 w1 w2 w3
  let (w4, w5, w6, w7) := aes256KeyStepB w4 w5 w6 w7 w3
  let rk3 := AesBlock.ofCols32LE w4 w5 w6 w7
  let (w0, w1, w2, w3) := aes256KeyStepA (rconWord 2) w0 w1 w2 w3 w7
  let rk4 := AesBlock.ofCols32LE w0 w1 w2 w3
  let (w4, w5, w6, w7) := aes256KeyStepB w4 w5 w6 w7 w3
  let rk5 := AesBlock.ofCols32LE w4 w5 w6 w7
  let (w0, w1, w2, w3) := aes256KeyStepA (rconWord 3) w0 w1 w2 w3 w7
  let rk6 := AesBlock.ofCols32LE w0 w1 w2 w3
  let (w4, w5, w6, w7) := aes256KeyStepB w4 w5 w6 w7 w3
  let rk7 := AesBlock.ofCols32LE w4 w5 w6 w7
  let (w0, w1, w2, w3) := aes256KeyStepA (rconWord 4) w0 w1 w2 w3 w7
  let rk8 := AesBlock.ofCols32LE w0 w1 w2 w3
  let (w4, w5, w6, w7) := aes256KeyStepB w4 w5 w6 w7 w3
  let rk9 := AesBlock.ofCols32LE w4 w5 w6 w7
  let (w0, w1, w2, w3) := aes256KeyStepA (rconWord 5) w0 w1 w2 w3 w7
  let rk10 := AesBlock.ofCols32LE w0 w1 w2 w3
  let (w4, w5, w6, w7) := aes256KeyStepB w4 w5 w6 w7 w3
  let rk11 := AesBlock.ofCols32LE w4 w5 w6 w7
  let (w0, w1, w2, w3) := aes256KeyStepA (rconWord 6) w0 w1 w2 w3 w7
  let rk12 := AesBlock.ofCols32LE w0 w1 w2 w3
  let (w4, w5, w6, w7) := aes256KeyStepB w4 w5 w6 w7 w3
  let rk13 := AesBlock.ofCols32LE w4 w5 w6 w7
  let (w0, w1, w2, w3) := aes256KeyStepA (rconWord 7) w0 w1 w2 w3 w7
  let rk14 := AesBlock.ofCols32LE w0 w1 w2 w3
  [rk0, rk1, rk2, rk3, rk4, rk5, rk6, rk7, rk8, rk9, rk10, rk11, rk12, rk13, rk14]

/-- Execute a list of middle AES rounds (`aesFullRound`) on state `s`. -/
def aesMiddleRounds (s : AesBlock) : List AesBlock → AesBlock
  | [] => s
  | rk :: rest => aesMiddleRounds (aesFullRound s rk) rest

/-- Encrypt one 16-byte block under a pre-expanded round-key schedule `rk0 :: mid ++ [rkFinal]`. -/
def aesEncryptWithRks (rks : List AesBlock) (pt : AesBlock) : AesBlock :=
  match rks with
  | [] => pt
  | [rk0] => addRoundKey pt rk0
  | rk0 :: rest =>
    let mid := rest.dropLast
    let rkFinal := rest.getLastD AesBlock.zero
    aesFinalRound (aesMiddleRounds (addRoundKey pt rk0) mid) rkFinal

/-- NIST FIPS-197 §5.1 AES-128 single-block encryption ($N_r = 10$). -/
def aes128Encrypt (key pt : AesBlock) : AesBlock :=
  aesEncryptWithRks (expandKey128 key) pt

/-- NIST FIPS-197 §5.1 AES-256 single-block encryption ($N_r = 14$). -/
def aes256Encrypt (key : Aes256Key) (pt : AesBlock) : AesBlock :=
  aesEncryptWithRks (expandKey256 key) pt

/-- 4-block parallel AES-128 encryption under shared key `key`. -/
def aes128Encrypt4 (key b0 b1 b2 b3 : AesBlock) :
    AesBlock × AesBlock × AesBlock × AesBlock :=
  let rks := expandKey128 key
  (aesEncryptWithRks rks b0, aesEncryptWithRks rks b1,
   aesEncryptWithRks rks b2, aesEncryptWithRks rks b3)

/-- 4-block parallel AES-256 encryption under shared key `key`. -/
def aes256Encrypt4 (key : Aes256Key) (b0 b1 b2 b3 : AesBlock) :
    AesBlock × AesBlock × AesBlock × AesBlock :=
  let rks := expandKey256 key
  (aesEncryptWithRks rks b0, aesEncryptWithRks rks b1,
   aesEncryptWithRks rks b2, aesEncryptWithRks rks b3)

/-- Byte-slice AES-128 4-block encryption (`16`-byte key, `64`-byte input -> `64`-byte output). -/
def aes128Encrypt4Bytes (key16 pt64 : List UInt8) : List UInt8 :=
  let k := AesBlock.ofBytes key16
  let b0 := AesBlock.ofBytes (pt64.take 16)
  let b1 := AesBlock.ofBytes ((pt64.drop 16).take 16)
  let b2 := AesBlock.ofBytes ((pt64.drop 32).take 16)
  let b3 := AesBlock.ofBytes ((pt64.drop 48).take 16)
  let (c0, c1, c2, c3) := aes128Encrypt4 k b0 b1 b2 b3
  c0.toBytes ++ c1.toBytes ++ c2.toBytes ++ c3.toBytes

/-- Byte-slice AES-256 4-block encryption (`32`-byte key, `64`-byte input -> `64`-byte output). -/
def aes256Encrypt4Bytes (key32 pt64 : List UInt8) : List UInt8 :=
  let k : Aes256Key := ⟨AesBlock.ofBytes (key32.take 16), AesBlock.ofBytes (key32.drop 16)⟩
  let b0 := AesBlock.ofBytes (pt64.take 16)
  let b1 := AesBlock.ofBytes ((pt64.drop 16).take 16)
  let b2 := AesBlock.ofBytes ((pt64.drop 32).take 16)
  let b3 := AesBlock.ofBytes ((pt64.drop 48).take 16)
  let (c0, c1, c2, c3) := aes256Encrypt4 k b0 b1 b2 b3
  c0.toBytes ++ c1.toBytes ++ c2.toBytes ++ c3.toBytes

/-! ## 5. NIST SP 800-38D §6.3–6.4 $\text{GF}(2^{128})$ Multiplication & GHASH -/

/-- 128-bit GHASH field element stored as two big-endian 64-bit halves `(hi, lo)` matching
NIST SP 800-38D §6.3 MSB-first polynomial bit numbering ($x_0$ = bit 63 of `hi`, $x_{127}$ = bit 0
of `lo`). -/
structure GhashBlock where
  hi : BitVec 64
  lo : BitVec 64
  deriving DecidableEq, Repr, Inhabited

/-- Byte-reverse a 64-bit word (converting little-endian memory load to big-endian register value
and vice versa). -/
def bswap64 (w : BitVec 64) : BitVec 64 :=
  packU64LE (byteOfU64LE w 7) (byteOfU64LE w 6) (byteOfU64LE w 5) (byteOfU64LE w 4)
    (byteOfU64LE w 3) (byteOfU64LE w 2) (byteOfU64LE w 1) (byteOfU64LE w 0)

namespace GhashBlock

/-- Zero element $0^{128} \in \text{GF}(2^{128})$. -/
def zero : GhashBlock := ⟨0#64, 0#64⟩

/-- Addition (bitwise XOR) in $\text{GF}(2^{128})$. -/
def xor (a b : GhashBlock) : GhashBlock :=
  ⟨a.hi ^^^ b.hi, a.lo ^^^ b.lo⟩

/-- Construct a `GhashBlock` from two little-endian 64-bit memory words `(w0, w1)`. -/
def ofWords64LE (w0 w1 : BitVec 64) : GhashBlock :=
  ⟨bswap64 w0, bswap64 w1⟩

/-- Convert a `GhashBlock` back to two little-endian 64-bit memory words `(w0, w1)`. -/
def toWords64LE (g : GhashBlock) : BitVec 64 × BitVec 64 :=
  (bswap64 g.hi, bswap64 g.lo)

/-- Parse a 16-byte big-endian block into a `GhashBlock`. -/
def ofBytes (bs : List UInt8) : GhashBlock :=
  let (w0, w1) := (AesBlock.ofBytes bs).toWords64LE
  ofWords64LE w0 w1

/-- Serialize a `GhashBlock` into a 16-byte big-endian `List UInt8`. -/
def toBytes (g : GhashBlock) : List UInt8 :=
  let (w0, w1) := g.toWords64LE
  (AesBlock.ofWords64LE w0 w1).toBytes

end GhashBlock

/-- NIST SP 800-38D §6.3 reduction polynomial high word $R = \text{0xe100000000000000}$
($1 + \alpha + \alpha^2 + \alpha^7$). -/
def ghashPolyHi : BitVec 64 := 0xe100000000000000#64

/-- One step of NIST SP 800-38D §6.3 Algorithm 1 (`X • Y` in $\text{GF}(2^{128})$):
consumes the current MSB of `x` (`x.hi` bit 63), updates accumulator `z`, shifts `x` left by 1,
and shifts `v` right by 1 modulo $R$. -/
def gf128Step (x v z : GhashBlock) : GhashBlock × GhashBlock × GhashBlock :=
  let z' : GhashBlock := if x.hi.getLsbD 63 then z.xor v else z
  let x' : GhashBlock := ⟨(x.hi <<< 1) ||| (x.lo >>> 63), x.lo <<< 1⟩
  let lsb := v.lo.getLsbD 0
  let vl' := (v.lo >>> 1) ||| (v.hi <<< 63)
  let vh' := if lsb then (v.hi >>> 1) ^^^ ghashPolyHi else v.hi >>> 1
  (x', ⟨vh', vl'⟩, z')

/-- Iterate `gf128Step` `n` times. -/
def gf128Steps : Nat → GhashBlock → GhashBlock → GhashBlock →
    GhashBlock × GhashBlock × GhashBlock
  | 0, x, v, z => (x, v, z)
  | n + 1, x, v, z =>
    let (x', v', z') := gf128Step x v z
    gf128Steps n x' v' z'

/-- NIST SP 800-38D §6.3 Algorithm 1 multiplication $X \cdot Y$ in $\text{GF}(2^{128})$. -/
def gf128Mul (x y : GhashBlock) : GhashBlock :=
  (gf128Steps 128 x y GhashBlock.zero).2.2

/-- NIST SP 800-38D §6.4 Algorithm 2 `GHASH_H(X_1 || ... || X_m)`. -/
def ghashBlocksAcc (h acc : GhashBlock) : List GhashBlock → GhashBlock
  | [] => acc
  | x :: rest => ghashBlocksAcc h (gf128Mul (acc.xor x) h) rest

/-- NIST SP 800-38D §6.4 `GHASH_H` starting from $Y_0 = 0^{128}$. -/
def ghashBlocks (h : GhashBlock) (xs : List GhashBlock) : GhashBlock :=
  ghashBlocksAcc h GhashBlock.zero xs

/-- Chunk a byte list of length `16 * m` into `m` 16-byte `GhashBlock`s. -/
def bytesToGhashBlocks : Nat → List UInt8 → List GhashBlock
  | 0, _ => []
  | n + 1, bs => GhashBlock.ofBytes (bs.take 16) :: bytesToGhashBlocks n (bs.drop 16)

/-- Byte-level `GHASH_H` over `hBytes` (`16` bytes) and `dataBytes` (`16 * m` bytes). -/
def ghashBytes (hBytes dataBytes : List UInt8) : List UInt8 :=
  (ghashBlocks (GhashBlock.ofBytes hBytes)
    (bytesToGhashBlocks (dataBytes.length / 16) dataBytes)).toBytes

end LeanQbe.T.Examples.Crypto.AesBitsliced

end
