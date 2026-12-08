/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/-!
# Pure RFC 8032 Edwards25519 Mathematical Specification (`LeanQbe.T.Examples.Crypto.Ed25519.Spec`)

Pure, `Init`-only, architecture-free, IR-free (`0` LeanQbe compiler/ISA imports, `<= std3`)
RFC 8032 mathematical specification of Ed25519 / Edwards25519 over $\mathbb{F}_{2^{255}-19}$:
1. **Prime Field $\mathbb{F}_{p}$** ($p = 2^{255}-19$): modular addition, subtraction, negation,
   multiplication, squaring, binary exponentiation (`fePowMod`), Fermat inversion `feInv` and its
   addition-chain realization `feInvChain`, plus RFC 8032 §5.1.3 $(p-5)/8$ chain `fePow252m3`.
2. **Extended Twisted-Edwards Curve $-x^2 + y^2 = 1 + d x^2 y^2$** (`ExtPoint` $(X:Y:Z:T)$):
   canonical curve invariants (`-X^2 + Y^2 ≡ Z^2 + d T^2 (mod p)`, `X Y ≡ Z T (mod p)`), neutral
   element `(0:1:1:0)`, RFC 8032 base point `B`, unified complete extended addition `edPointAdd`,
   doubling `edPointDouble`, constant-time `edScalarmult`, `edPointEncode` (point compression),
   and `edPointDecode` (point decompression & validation), together with algebraic
   curve-preservation and extended-vs-affine equivalence proofs.
3. **Scalar Arithmetic Modulo Order $L$** ($L = 2^{252} + 27742317777372353535851937790883648493$):
   RFC 8032 §5.1.5 key-prefix clamping, 512-bit modular reduction (`edScalarReduceBytes`),
   multiply-add (`edScalarMulAddBytes`), and exact 2-step Barrett reduction (`barrett_reduce_L_eq`).
4. **Official RFC 8032 §5.1 / §7.1 Test Vector Constants & Kernel Proofs**:
   RFC 8032 §7.1 TV1/TV2/TV3 public keys, scalar reductions, `[1]B`, `[2]B`, and `[L]B = Id`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 512

namespace LeanQbe.T.Examples.Crypto.Ed25519

/-! ## 1. Field, Curve, and Subgroup Order Constants -/

@[expose] public section

/-- Curve25519 prime modulus $p = 2^{255} - 19$. -/
def p25519 : Nat := 2 ^ 255 - 19

/-- Ed25519 prime-order subgroup size $L = 2^{252} + 27742317777372353535851937790883648493$. -/
def edL : Nat := 2 ^ 252 + 27742317777372353535851937790883648493

/-- Low 125-bit offset $C = L - 2^{252}$. -/
def edC : Nat := 27742317777372353535851937790883648493

/-- Barrett reciprocal $\mu_{504} = \lfloor 2^{504} / L \rfloor$ (`252` bits). -/
def edMu504 : Nat := (2 ^ 252 * 2 ^ 252) / edL

/-- Pre-reduction residue $R_{384} = 2^{384} \bmod L$ (`250` bits). -/
def edR384 : Nat := (2 ^ 192 * 2 ^ 192) % edL

/-- Twisted-Edwards curve parameter $d = -121665 / 121666 \bmod p$. -/
def edD : Nat :=
  0x52036cee2b6ffe738cc740797779e89800700a4d4141d8ab75eb4dca135978a3

/-- Precomputed constant $2d \bmod p$ for unified extended addition. -/
def ed2D : Nat := (2 * edD) % p25519

/-- Positive square root of $-1 \bmod p$, i.e. $2^{(p-1)/4} \bmod p$. -/
def edSqrtM1 : Nat :=
  0x2b8324804fc1df0b2b4d00993dfbd7a72f431806ad2fe478c4ee1b274a0ea0b0

/-- RFC 8032 §5.1 base point affine $x$-coordinate $B_x$. -/
def edBx : Nat :=
  0x216936d3cd6e53fec0a4e231fdd6dc5c692cc7609525a7b2c9562d608f25d51a

/-- RFC 8032 §5.1 base point affine $y$-coordinate $B_y = 4/5 \bmod p$. -/
def edBy : Nat :=
  0x6666666666666666666666666666666666666666666666666666666666666658

/-- RFC 8032 §5.1 base point extended coordinate $B_t = B_x B_y \bmod p$. -/
def edBt : Nat :=
  0x67875f0fd78b766566ea4e8e64abe37d20f09f80775152f56dde8ab3a5b7dda3

/-! ## 2. Little-Endian Byte Encoding, Hex Parsing, and RFC 8032 Clamping -/

/-- Little-endian natural number value of a byte list. -/
def leBytesToNat : List UInt8 → Nat
  | [] => 0
  | b :: bs => b.toNat + 256 * leBytesToNat bs

/-- Encode `n` into `len` little-endian bytes (`n mod 2^(8 * len)`). -/
def natToLEBytes : Nat → Nat → List UInt8
  | 0, _ => []
  | len + 1, n => UInt8.ofNat (n % 256) :: natToLEBytes len (n / 256)

/-- Parse one lowercase or uppercase hexadecimal ASCII character. -/
def hexNibble (c : Char) : Nat :=
  if '0' ≤ c ∧ c ≤ '9' then c.toNat - '0'.toNat
  else if 'a' ≤ c ∧ c ≤ 'f' then c.toNat - 'a'.toNat + 10
  else if 'A' ≤ c ∧ c ≤ 'F' then c.toNat - 'A'.toNat + 10
  else 0

def hexCharsToBytes : List Char → List UInt8
  | hi :: lo :: rest => UInt8.ofNat (16 * hexNibble hi + hexNibble lo) :: hexCharsToBytes rest
  | _ => []

/-- Decode a hex string into bytes (`0`-padded on odd tail). -/
def hexToBytes (s : String) : List UInt8 :=
  hexCharsToBytes s.toList

/-- RFC 8032 §5.1.5 256-bit scalar clamping on `Nat` (clear bits 0..2 & 255, set bit 254). -/
def clampScalarNat (s : Nat) : Nat :=
  let s0 := (s % 2 ^ 256) / 8 * 8
  (s0 % 2 ^ 255) ||| 2 ^ 254

/-- RFC 8032 §5.1.5 32-byte scalar clamping on little-endian byte list. -/
def clampScalarBytes (bs : List UInt8) : List UInt8 :=
  let bs32 := bs.take 32
  (List.range bs32.length).map fun i =>
    let b := bs32.getD i 0
    if i = 0 then b &&& (248 : UInt8)
    else if i = 31 then (b &&& (127 : UInt8)) ||| (64 : UInt8)
    else b

/-! ## 3. Prime Field Arithmetic Modulo `p25519 = 2^255 - 19` -/

def feAdd (a b : Nat) : Nat := (a + b) % p25519

def feSub (a b : Nat) : Nat := (a + p25519 - b % p25519) % p25519

def feNeg (a : Nat) : Nat := feSub 0 a

def feMul (a b : Nat) : Nat := (a * b) % p25519

def feSqr (a : Nat) : Nat := (a * a) % p25519

def feSqrN : Nat → Nat → Nat
  | 0, a => a % p25519
  | n + 1, a => feSqr (feSqrN n a)

/-- Binary square-and-multiply exponentiation $a^e \bmod p_{25519}$. -/
def fePowModAux : Nat → Nat → Nat → Nat
  | 0, _, acc => acc % p25519
  | e + 1, base, acc =>
      let b' := feSqr base
      let acc' := if (e + 1) % 2 = 1 then feMul acc base else acc
      fePowModAux ((e + 1) / 2) b' acc'
termination_by e _ _ => e
decreasing_by omega

def fePowMod (a e : Nat) : Nat :=
  fePowModAux e (a % p25519) (1 % p25519)

/-- Field inverse $z^{p_{25519}-2} \bmod p_{25519}$. -/
def feInv (z : Nat) : Nat := fePowMod z (p25519 - 2)

/-- RFC 8032 / Curve25519 shared prefix computing $z^{2^{250}-1} \bmod p_{25519}$. -/
def fePow250m1 (z : Nat) : Nat :=
  let x1 := z % p25519
  let t0 := feSqr x1
  let t1 := feSqrN 2 t0
  let t2 := feMul x1 t1
  let x2 := feMul t0 t2
  let t3 := feSqr x2
  let x3 := feMul t2 t3
  let t4 := feSqrN 5 x3
  let x6 := feMul t4 x3
  let t5 := feSqrN 10 x6
  let x12 := feMul t5 x6
  let t6 := feSqrN 20 x12
  let x24 := feMul t6 x12
  let t7 := feSqrN 10 x24
  let x25 := feMul t7 x6
  let t8 := feSqrN 50 x25
  let x50 := feMul t8 x25
  let t9 := feSqrN 100 x50
  let x100 := feMul t9 x50
  let t10 := feSqrN 50 x100
  feMul t10 x25

/-- 254-squaring / 11-mul addition chain computing $z^{p_{25519}-2} \bmod p_{25519}$. -/
def feInvChain (z : Nat) : Nat :=
  let x1 := z % p25519
  let t0 := feSqr x1
  let t1 := feSqrN 2 t0
  let t2 := feMul x1 t1
  let x2 := feMul t0 t2
  let x200 := fePow250m1 z
  let t11 := feSqrN 5 x200
  feMul t11 x2

/-- RFC 8032 §5.1.3 addition chain computing $z^{(p_{25519}-5)/8} = z^{2^{252}-3} \bmod p$. -/
def fePow252m3 (z : Nat) : Nat :=
  let x200 := fePow250m1 z
  feMul (feSqrN 2 x200) (z % p25519)

/-! ## 4. Extended Twisted-Edwards Point Arithmetic -/

/-- Extended twisted-Edwards point $(X : Y : Z : T)$ representing affine $(X/Z, Y/Z)$ with
$X Y \equiv Z T \pmod{p_{25519}}$. -/
structure ExtPoint where
  X : Nat
  Y : Nat
  Z : Nat
  T : Nat
  deriving DecidableEq, Repr

/-- Neutral identity element $(0 : 1 : 1 : 0)$. -/
def edPointNeutral : ExtPoint := ⟨0, 1, 1, 0⟩

/-- RFC 8032 §5.1 base point $B = (B_x : B_y : 1 : B_t)$. -/
def edPointBase : ExtPoint := ⟨edBx, edBy, 1, edBt⟩

/-- Affine curve predicate $-x^2 + y^2 \equiv 1 + d x^2 y^2 \pmod{p_{25519}}$ written without
subtraction. -/
def OnCurveAffine (x y : Nat) : Prop :=
  x < p25519 ∧ y < p25519 ∧
  (y * y) % p25519 = (1 + x * x + edD * (x * x * (y * y))) % p25519

/-- Extended curve invariant: coordinates reduced modulo $p$, $-X^2 + Y^2 \equiv Z^2 + d T^2
\pmod p$, and $X Y \equiv Z T \pmod p$. -/
def ExtPoint.OnCurve (P : ExtPoint) : Prop :=
  P.X < p25519 ∧ P.Y < p25519 ∧ P.Z < p25519 ∧ P.T < p25519 ∧
  (P.Y * P.Y) % p25519 = (P.X * P.X + P.Z * P.Z + edD * (P.T * P.T)) % p25519 ∧
  (P.X * P.Y) % p25519 = (P.Z * P.T) % p25519

/-- Valid non-degenerate extended point (`P.OnCurve ∧ P.Z ≠ 0`). -/
def ExtPoint.Valid (P : ExtPoint) : Prop :=
  P.OnCurve ∧ P.Z ≠ 0

/-- Projective point equivalence modulo $p_{25519}$. -/
def ExtPoint.Equiv (P Q : ExtPoint) : Prop :=
  (P.X * Q.Z) % p25519 = (Q.X * P.Z) % p25519 ∧
  (P.Y * Q.Z) % p25519 = (Q.Y * P.Z) % p25519

/-- RFC 8032 §5.1.4 complete unified extended addition ($a = -1$). -/
def edPointAdd (P Q : ExtPoint) : ExtPoint :=
  let a := feMul (feSub P.Y P.X) (feSub Q.Y Q.X)
  let b := feMul (feAdd P.Y P.X) (feAdd Q.Y Q.X)
  let c := feMul (feMul ed2D P.T) Q.T
  let zz := feMul P.Z Q.Z
  let d := feAdd zz zz
  let e := feSub b a
  let f := feSub d c
  let g := feAdd d c
  let h := feAdd b a
  ⟨feMul e f, feMul g h, feMul f g, feMul e h⟩

/-- RFC 8032 §5.1.4 extended point doubling (`dbl-2008-hwcd`). -/
def edPointDouble (P : ExtPoint) : ExtPoint :=
  let a := feSqr P.X
  let b := feSqr P.Y
  let z2 := feSqr P.Z
  let c := feAdd z2 z2
  let h0 := feAdd a b
  let e := feSub (feSqr (feAdd P.X P.Y)) h0
  let g := feSub b a
  let f := feSub g c
  let h := feNeg h0
  ⟨feMul e f, feMul g h, feMul f g, feMul e h⟩

/-- Branch-free conditional swap of two extended points when `c % 2 = 1`. -/
def edPointCswap (c : Nat) (P Q : ExtPoint) : ExtPoint × ExtPoint :=
  if c % 2 = 1 then (Q, P) else (P, Q)

/-- 256-bit MSb-first double-and-add loop matching the constant-time `tqbe` implementation. -/
def edScalarmultAux (rem : Nat) (k : Nat) (P Q : ExtPoint) : ExtPoint :=
  match rem with
  | 0 => Q
  | r + 1 =>
      let q2 := edPointDouble Q
      let qp := edPointAdd q2 P
      let bit := (k / 2 ^ r) % 2
      let qNext := if bit = 1 then qp else q2
      edScalarmultAux r k P qNext

/-- Scalar multiplication `[k]P` for arbitrary natural scalar `k` (`0 ≤ k < 2^256`). -/
def edScalarmult (k : Nat) (P : ExtPoint) : ExtPoint :=
  edScalarmultAux 256 k P edPointNeutral

/-- Fixed-base scalar multiplication `[k]B`. -/
def edScalarmultBase (k : Nat) : ExtPoint :=
  edScalarmult k edPointBase

/-- RFC 8032 §5.1.2 canonical 32-byte point compression (`y || ((x & 1) << 255)`). -/
def edPointEncode (P : ExtPoint) : List UInt8 :=
  let zi := feInv P.Z
  let x := feMul P.X zi
  let y := feMul P.Y zi
  natToLEBytes 32 (y + (x % 2) * 2 ^ 255)

/-- Byte-level fixed-base scalar multiplication encoding (`[leBytesToNat s] B`). -/
def edScalarmultBaseSpec (s : List UInt8) : List UInt8 :=
  edPointEncode (edScalarmultBase (leBytesToNat s))

/-- RFC 8032 §5.1.5 public-key derivation from the first 32 bytes of `SHA-512(seed)`. -/
def edDerivePubkeySpec (h32 : List UInt8) : List UInt8 :=
  edPointEncode (edScalarmultBase (clampScalarNat (leBytesToNat h32)))

/-- Square-root candidate selection helper for compressed Edwards point decoding. -/
def edPointDecodeX (y signBit u v cand : Nat) : Option ExtPoint :=
  let vrr := feMul v (feSqr cand)
  let xOpt :=
    if vrr = u then some cand
    else if vrr = feNeg u then some (feMul cand edSqrtM1)
    else none
  match xOpt with
  | none => none
  | some x0 =>
    if x0 = 0 ∧ signBit = 1 then none
    else
      let x := if x0 % 2 ≠ signBit then feNeg x0 else x0
      some ⟨x, y, 1, feMul x y⟩

/-- RFC 8032 §5.1.3 32-byte compressed point decoding (`none` iff invalid encoding). -/
def edPointDecode (bs : List UInt8) : Option ExtPoint :=
  if bs.length ≠ 32 then none
  else
    let raw := leBytesToNat bs
    let signBit := raw / 2 ^ 255
    let y := raw % 2 ^ 255
    if y ≥ p25519 then none
    else
      let y2 := feSqr y
      let u := feSub y2 1
      let v := feAdd (feMul edD y2) 1
      let v2 := feSqr v
      let v3 := feMul v2 v
      let v4 := feSqr v2
      let v7 := feMul v3 v4
      let uv3 := feMul u v3
      let uv7 := feMul u v7
      let cand := feMul uv3 (fePow252m3 uv7)
      edPointDecodeX y signBit u v cand

/-! ## 5. Scalar Arithmetic Modulo `L` -/

/-- Exact 2-step Barrett reduction mod `edL` (`x < 2^512`), matching the branchless QBE code. -/
def edBarrettStep (x : Nat) : Nat :=
  let lo := x % 2 ^ 384
  let hi := x / 2 ^ 384
  let r1 := lo + hi * edR384
  let q := ((r1 / 2 ^ 252) * edMu504) / 2 ^ 252
  r1 - q * edL

/-- Scalar reduction modulo subgroup order `L`. -/
def edScalarReduce (x : Nat) : Nat := x % edL

/-- RFC 8032 §5.1.6 64-byte scalar reduction modulo `L` into 32 little-endian bytes. -/
def edScalarReduceBytes (bs64 : List UInt8) : List UInt8 :=
  natToLEBytes 32 (leBytesToNat bs64 % edL)

/-- Ed25519 signature scalar compute `(a * b + c) mod L` in 32-byte little-endian form. -/
def edScalarMulAddBytes (a b c : List UInt8) : List UInt8 :=
  natToLEBytes 32 ((leBytesToNat a * leBytesToNat b + leBytesToNat c) % edL)

/-! ## 6. Official RFC 8032 §5.1 & §7.1 Known-Answer Test Vectors -/

/-- RFC 8032 §7.1 TV1 first 32 bytes of `SHA-512(sk)`. -/
def rfc8032_tv1_h32 : List UInt8 :=
  hexToBytes "357c83864f2833cb427a2ef1c00a013cfdff2768d980c0a3a520f006904de90f"

/-- RFC 8032 §7.1 TV1 clamped scalar. -/
def rfc8032_tv1_s : List UInt8 :=
  hexToBytes "307c83864f2833cb427a2ef1c00a013cfdff2768d980c0a3a520f006904de94f"

/-- RFC 8032 §7.1 TV1 public key. -/
def rfc8032_tv1_pk : List UInt8 :=
  hexToBytes "d75a980182b10ab7d54bfed3c964073a0ee172f3daa62325af021a68f707511a"

/-- RFC 8032 §7.1 TV1 SHA-512 nonce digest `r_hash` (64 bytes). -/
def rfc8032_tv1_r_hash : List UInt8 :=
  hexToBytes ("b6b19cd8e0426f5983fa112d89a143aa97dab8bc5deb8d5b6253c928b65272f4" ++
              "044098c2a990039cde5b6a4818df0bfb6e40dc5dee54248032962323e701352d")

/-- RFC 8032 §7.1 TV1 reduced nonce `r = r_hash mod L`. -/
def rfc8032_tv1_r_modL : List UInt8 :=
  hexToBytes "f38907308c893deaf244787db4af53682249107418afc2edc58f75ac58a07404"

/-- RFC 8032 §7.1 TV1 challenge scalar `k = H(R||A||M) mod L`. -/
def rfc8032_tv1_k_modL : List UInt8 :=
  hexToBytes "86eabc8e4c96193d290504e7c600df6cf8d8256131ec2c138a3e7e162e525404"

/-- RFC 8032 §7.1 TV1 signature `S = (r + k * s) mod L`. -/
def rfc8032_tv1_S : List UInt8 :=
  hexToBytes "5fb8821590a33bacc61e39701cf9b46bd25bf5f0595bbe24655141438e7a100b"

/-- RFC 8032 §7.1 TV2 first 32 bytes of `SHA-512(sk)`. -/
def rfc8032_tv2_h32 : List UInt8 :=
  hexToBytes "6ebd9ed75882d52815a97585caf4790a7f6c6b3b7f821c5e259a24b02e502e11"

/-- RFC 8032 §7.1 TV2 clamped scalar. -/
def rfc8032_tv2_s : List UInt8 :=
  hexToBytes "68bd9ed75882d52815a97585caf4790a7f6c6b3b7f821c5e259a24b02e502e51"

/-- RFC 8032 §7.1 TV2 public key. -/
def rfc8032_tv2_pk : List UInt8 :=
  hexToBytes "3d4017c3e843895a92b70aa74d1b7ebc9c982ccf2ec4968cc0cd55f12af4660c"

/-- RFC 8032 §7.1 TV2 SHA-512 nonce digest `r_hash` (64 bytes). -/
def rfc8032_tv2_r_hash : List UInt8 :=
  hexToBytes ("d3ed2599eb78018fb16df36634c8cc5c5925536d258f8d676a750a5f62bf0ce3" ++
              "96d4e16dc701d63e8b001bcb902f27b75bca8583c34deaf31a373cdf12d0714f")

def rfc8032_tv2_r_modL : List UInt8 :=
  hexToBytes "8fbfff709903dbcc23af59ab09657ea6697185a1b5072a52c83a5d9edb2e3308"

def rfc8032_tv2_k_modL : List UInt8 :=
  hexToBytes "b376577bd8d2f8126988cfeb185170fb810eafc8a14e0b11104552f607e35c03"

def rfc8032_tv2_S : List UInt8 :=
  hexToBytes "085ac1e43e15996e458f3613d0f11d8c387b2eaeb4302aeeb00d291612bb0c00"

/-- RFC 8032 §7.1 TV3 first 32 bytes of `SHA-512(sk)`, clamped scalar, and public key. -/
def rfc8032_tv3_h32 : List UInt8 :=
  hexToBytes "909a8b755ed902849023a55b15c23d11ba4d7f4ec5c2f51b1325a181991ea99c"

def rfc8032_tv3_s : List UInt8 :=
  hexToBytes "909a8b755ed902849023a55b15c23d11ba4d7f4ec5c2f51b1325a181991ea95c"

def rfc8032_tv3_pk : List UInt8 :=
  hexToBytes "fc51cd8e6218a1a38da47ed00230f0580816ed13ba3303ac5deb911548908025"

/-- Compressed encoding of `1 * B`. -/
def ed25519_enc_B1 : List UInt8 :=
  hexToBytes "5866666666666666666666666666666666666666666666666666666666666666"

/-- Compressed encoding of `2 * B`. -/
def ed25519_enc_B2 : List UInt8 :=
  hexToBytes "c9a3f86aae465f0e56513864510f3997561fa2c9e85ea21dc2292309f3cd6022"

/-- Compressed encoding of `[L] B` (= neutral identity). -/
def ed25519_enc_BL : List UInt8 :=
  hexToBytes "0100000000000000000000000000000000000000000000000000000000000000"

end

/-! ## 7. Bounds, Curve Algebraic Equivalence, Barrett Reduction, and KAT Theorems -/

public section

theorem edMu504_eq : edMu504 = 2 ^ 504 / edL :=
  Eq.trans (congrArg (· / edL) (Nat.pow_add 2 252 252).symm)
    (congrArg (fun k => (2 ^ k) / edL) (rfl : 252 + 252 = 504))

theorem edR384_eq : edR384 = 2 ^ 384 % edL :=
  Eq.trans (congrArg (· % edL) (Nat.pow_add 2 192 192).symm)
    (congrArg (fun k => (2 ^ k) % edL) (rfl : 192 + 192 = 384))

theorem p25519_pos : 0 < p25519 := by decide
theorem edL_pos : 0 < edL := by decide
theorem edL_mul3_lt : 3 * edL < 2 ^ 256 := by decide
theorem edSqrtM1_sq : (edSqrtM1 * edSqrtM1 + 1) % p25519 = 0 := by decide
theorem ed2D_eq : ed2D = (2 * edD) % p25519 := rfl

theorem leBytesToNat_lt (bs : List UInt8) : leBytesToNat bs < 2 ^ (8 * bs.length) := by
  induction bs with
  | nil => simp [leBytesToNat]
  | cons b bs ih =>
    have hb : b.toNat < 256 := b.toNat_lt
    simp only [leBytesToNat, List.length_cons, Nat.mul_add, Nat.mul_one, Nat.pow_add]
    have h256 : (2 ^ 8 : Nat) = 256 := rfl
    rw [h256]
    have h1 : 256 * leBytesToNat bs ≤ 256 * (2 ^ (8 * bs.length) - 1) :=
      Nat.mul_le_mul_left 256 (by omega)
    omega

theorem natToLEBytes_length (len n : Nat) : (natToLEBytes len n).length = len := by
  induction len generalizing n with
  | zero => rfl
  | succ l ih => simp [natToLEBytes, ih]

theorem leBytesToNat_natToLEBytes (len n : Nat) :
    leBytesToNat (natToLEBytes len n) = n % 2 ^ (8 * len) := by
  induction len generalizing n with
  | zero => simp [natToLEBytes, leBytesToNat, Nat.mod_one]
  | succ l ih =>
    simp only [natToLEBytes, leBytesToNat, ih, Nat.mul_add, Nat.mul_one, Nat.pow_add]
    have h256 : (2 : Nat) ^ 8 = 256 := rfl
    have hu : (UInt8.ofNat (n % 256)).toNat = n % 256 := by
      rw [UInt8.toNat_ofNat']
      exact Nat.mod_eq_of_lt (Nat.mod_lt n (by omega))
    rw [hu, h256]
    have hdm : n / 256 % 2 ^ (8 * l) = (n % (2 ^ (8 * l) * 256)) / 256 := by
      rw [Nat.mul_comm (2 ^ (8 * l)) 256, Nat.mod_mul_right_div_self]
    rw [hdm]
    have hm : n % (2 ^ (8 * l) * 256) =
        n % 256 + 256 * ((n % (2 ^ (8 * l) * 256)) / 256) := by
      have hdiv := Nat.mod_add_div (n % (2 ^ (8 * l) * 256)) 256
      have h256dvd : 256 ∣ 2 ^ (8 * l) * 256 := ⟨2 ^ (8 * l), by omega⟩
      have hm2 : n % (2 ^ (8 * l) * 256) % 256 = n % 256 := Nat.mod_mod_of_dvd n h256dvd
      omega
    exact hm.symm

theorem natToLEBytes_leBytesToNat (bs : List UInt8) :
    natToLEBytes bs.length (leBytesToNat bs) = bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.length_cons, leBytesToNat, natToLEBytes]
    have hb : b.toNat < 256 := b.toNat_lt
    have hmod : (b.toNat + 256 * leBytesToNat bs) % 256 = b.toNat := by omega
    have hdiv : (b.toNat + 256 * leBytesToNat bs) / 256 = leBytesToNat bs := by omega
    have hbu : UInt8.ofNat b.toNat = b := UInt8.ofNat_toNat
    rw [hmod, hdiv, hbu, ih]

theorem feAdd_lt (a b : Nat) : feAdd a b < p25519 := Nat.mod_lt _ p25519_pos
theorem feSub_lt (a b : Nat) : feSub a b < p25519 := Nat.mod_lt _ p25519_pos
theorem feNeg_lt (a : Nat) : feNeg a < p25519 := Nat.mod_lt _ p25519_pos
theorem feMul_lt (a b : Nat) : feMul a b < p25519 := Nat.mod_lt _ p25519_pos
theorem feSqr_lt (a : Nat) : feSqr a < p25519 := Nat.mod_lt _ p25519_pos

theorem feSqrN_lt (n a : Nat) : feSqrN n a < p25519 := by
  induction n with
  | zero => exact Nat.mod_lt _ p25519_pos
  | succ _ _ => exact feSqr_lt _

theorem fePow250m1_lt (z : Nat) : fePow250m1 z < p25519 := feMul_lt _ _
theorem feInvChain_lt (z : Nat) : feInvChain z < p25519 := feMul_lt _ _
theorem fePow252m3_lt (z : Nat) : fePow252m3 z < p25519 := feMul_lt _ _

theorem edPointNeutral_valid : edPointNeutral.Valid := by
  refine ⟨⟨by decide, by decide, by decide, by decide, by decide, by decide⟩, by decide⟩

theorem edPointBase_valid : edPointBase.Valid := by
  refine ⟨⟨by decide, by decide, by decide, by decide, by decide, by decide⟩, by decide⟩

private theorem fePowModAux_eq (e base acc : Nat) :
    fePowModAux e base acc = (acc * base ^ e) % p25519 := by
  cases e with
  | zero => simp [fePowModAux]
  | succ k =>
    have ih := fePowModAux_eq ((k + 1) / 2) (feSqr base)
      (if (k + 1) % 2 = 1 then feMul acc base else acc)
    rw [fePowModAux, ih]
    have hd : k + 1 = 2 * ((k + 1) / 2) + (k + 1) % 2 := by omega
    rcases Nat.mod_two_eq_zero_or_one (k + 1) with hm | hm
    · have hif : (if (k + 1) % 2 = 1 then feMul acc base else acc) = acc := by simp [hm]
      rw [hif, feSqr]
      have hexp : base ^ (k + 1) = (base * base) ^ ((k + 1) / 2) := by
        calc base ^ (k + 1) = base ^ (2 * ((k + 1) / 2) + (k + 1) % 2) := congrArg (base ^ ·) hd
          _ = base ^ (2 * ((k + 1) / 2)) := by rw [hm, Nat.add_zero]
          _ = (base ^ 2) ^ ((k + 1) / 2) := Nat.pow_mul _ _ _
          _ = (base * base) ^ ((k + 1) / 2) := by rw [Nat.pow_two]
      rw [hexp, Nat.mul_mod acc ((base * base % p25519) ^ ((k + 1) / 2)),
        ← Nat.pow_mod (base * base) ((k + 1) / 2) p25519, ← Nat.mul_mod]
    · have hif : (if (k + 1) % 2 = 1 then feMul acc base else acc) = acc * base % p25519 := by
        simp [hm, feMul]
      rw [hif, feSqr]
      have hexp : base ^ (k + 1) = base * (base * base) ^ ((k + 1) / 2) := by
        calc base ^ (k + 1) = base ^ (2 * ((k + 1) / 2) + (k + 1) % 2) := congrArg (base ^ ·) hd
          _ = base ^ (2 * ((k + 1) / 2)) * base := by rw [hm, Nat.pow_add, Nat.pow_one]
          _ = base * (base * base) ^ ((k + 1) / 2) := by
            rw [Nat.pow_mul, Nat.pow_two, Nat.mul_comm]
      rw [hexp, ← Nat.mul_assoc]
      rw [Nat.mul_mod (acc * base % p25519) ((base * base % p25519) ^ ((k + 1) / 2)) p25519]
      rw [Nat.mod_mod, ← Nat.pow_mod (base * base) ((k + 1) / 2) p25519, ← Nat.mul_mod]
termination_by e
decreasing_by omega

theorem fePowMod_eq_pow (a e : Nat) : fePowMod a e = a ^ e % p25519 := by
  simp only [fePowMod, fePowModAux_eq]
  simp [Nat.one_mul, Nat.pow_mod]

theorem feInv_eq_pow (z : Nat) : feInv z = z ^ (p25519 - 2) % p25519 :=
  fePowMod_eq_pow z (p25519 - 2)

theorem feInv_one : feInv 1 = 1 := by
  rw [feInv_eq_pow, Nat.one_pow]; decide

private theorem feSqrN_pow_mod (n a : Nat) : feSqrN n a = a ^ (2 ^ n) % p25519 := by
  induction n with
  | zero => simp [feSqrN]
  | succ k ih =>
    rw [feSqrN, feSqr, ih, ← Nat.mul_mod, ← Nat.pow_two, ← Nat.pow_mul, ← Nat.pow_succ]

private theorem feMul_pow_mod (z a b : Nat) :
    feMul (z ^ a % p25519) (z ^ b % p25519) = z ^ (a + b) % p25519 := by
  rw [feMul, ← Nat.mul_mod, ← Nat.pow_add]

private theorem feSqr_pow_mod (z a : Nat) :
    feSqr (z ^ a % p25519) = z ^ (2 * a) % p25519 := by
  rw [feSqr, ← Nat.mul_mod, ← Nat.pow_add, show a + a = 2 * a from by omega]

private theorem feSqrN_pow_mod' (n z a : Nat) :
    feSqrN n (z ^ a % p25519) = z ^ (a * 2 ^ n) % p25519 := by
  rw [feSqrN_pow_mod, ← Nat.pow_mod, ← Nat.pow_mul]

private theorem feSqr_pow_of {z a e k : Nat} (h : a = z ^ e % p25519) (hk : 2 * e = k) :
    feSqr a = z ^ k % p25519 := by rw [h, feSqr_pow_mod, hk]

private theorem feSqrN_pow_of {z a e : Nat} (n : Nat) (h : a = z ^ e % p25519) :
    feSqrN n a = z ^ (e * 2 ^ n) % p25519 := by rw [h, feSqrN_pow_mod']

private theorem feMul_pow_of {z a b ea eb k : Nat}
    (ha : a = z ^ ea % p25519) (hb : b = z ^ eb % p25519) (hk : ea + eb = k) :
    feMul a b = z ^ k % p25519 := by rw [ha, hb, feMul_pow_mod, hk]

theorem fePow250m1_eq_pow (z : Nat) :
    fePow250m1 z = z ^ (2 ^ 250 - 1) % p25519 := by
  dsimp only [fePow250m1]
  have hx1 : z % p25519 = z ^ 1 % p25519 := by simp
  have ht0 := feSqr_pow_of hx1 (rfl : 2 * 1 = 2)
  have ht1 := feSqrN_pow_of 2 ht0
  have ht2 := feMul_pow_of hx1 ht1 (rfl : 1 + 2 * 2 ^ 2 = 9)
  have hx2 := feMul_pow_of ht0 ht2 (rfl : 2 + 9 = 11)
  have ht3 := feSqr_pow_of hx2 (rfl : 2 * 11 = 22)
  have hx3 := feMul_pow_of ht2 ht3 (rfl : 9 + 22 = 31)
  have hx6 := feMul_pow_of (feSqrN_pow_of 5 hx3) hx3
    (by decide : 31 * 2 ^ 5 + 31 = 2 ^ 10 - 1)
  have hx12 := feMul_pow_of (feSqrN_pow_of 10 hx6) hx6
    (by decide : (2 ^ 10 - 1) * 2 ^ 10 + (2 ^ 10 - 1) = 2 ^ 20 - 1)
  have hx24 := feMul_pow_of (feSqrN_pow_of 20 hx12) hx12
    (by decide : (2 ^ 20 - 1) * 2 ^ 20 + (2 ^ 20 - 1) = 2 ^ 40 - 1)
  have hx25 := feMul_pow_of (feSqrN_pow_of 10 hx24) hx6
    (by decide : (2 ^ 40 - 1) * 2 ^ 10 + (2 ^ 10 - 1) = 2 ^ 50 - 1)
  have hx50 := feMul_pow_of (feSqrN_pow_of 50 hx25) hx25
    (by decide : (2 ^ 50 - 1) * 2 ^ 50 + (2 ^ 50 - 1) = 2 ^ 100 - 1)
  have hx100 := feMul_pow_of (feSqrN_pow_of 100 hx50) hx50
    (by decide : (2 ^ 100 - 1) * 2 ^ 100 + (2 ^ 100 - 1) = 2 ^ 200 - 1)
  have h250 := feMul_pow_of (feSqrN_pow_of 50 hx100) hx25
    (by decide : (2 ^ 200 - 1) * 2 ^ 50 + (2 ^ 50 - 1) = 2 ^ 250 - 1)
  exact h250

theorem feInvChain_eq_feInv (z : Nat) : feInvChain z = feInv z := by
  rw [feInv_eq_pow]
  dsimp only [feInvChain]
  have hx1 : z % p25519 = z ^ 1 % p25519 := by simp
  have ht0 := feSqr_pow_of hx1 (rfl : 2 * 1 = 2)
  have ht1 := feSqrN_pow_of 2 ht0
  have ht2 := feMul_pow_of hx1 ht1 (rfl : 1 + 2 * 2 ^ 2 = 9)
  have hx2 := feMul_pow_of ht0 ht2 (rfl : 2 + 9 = 11)
  have ht11 := feSqrN_pow_of 5 (fePow250m1_eq_pow z)
  have hfin := feMul_pow_of ht11 hx2 (by decide : (2 ^ 250 - 1) * 2 ^ 5 + 11 = p25519 - 2)
  exact hfin

theorem fePow252m3_eq_pow (z : Nat) :
    fePow252m3 z = fePowMod z ((p25519 - 5) / 8) := by
  rw [fePowMod_eq_pow]
  dsimp only [fePow252m3]
  have hx1 : z % p25519 = z ^ 1 % p25519 := by simp
  have hfin := feMul_pow_of (feSqrN_pow_of 2 (fePow250m1_eq_pow z)) hx1
    (by decide : (2 ^ 250 - 1) * 2 ^ 2 + 1 = (p25519 - 5) / 8)
  exact hfin

/-! ### Algebraic Extended Twisted-Edwards Proofs (`mod p25519`) -/

private def congP (x y : Int) : Prop := x % p25519 = y % p25519
local infixl:50 " ≡ₚ " => congP

private theorem congP_refl (x : Int) : x ≡ₚ x := rfl
private theorem congP_symm {x y : Int} (h : x ≡ₚ y) : y ≡ₚ x := h.symm
private theorem congP_trans {x y z : Int} (h1 : x ≡ₚ y) (h2 : y ≡ₚ z) : x ≡ₚ z := h1.trans h2

private theorem congP_add {a b c d : Int} (h1 : a ≡ₚ b) (h2 : c ≡ₚ d) : (a + c) ≡ₚ (b + d) := by
  simp only [congP] at *; rw [Int.add_emod, h1, h2, ← Int.add_emod]

private theorem congP_sub {a b c d : Int} (h1 : a ≡ₚ b) (h2 : c ≡ₚ d) : (a - c) ≡ₚ (b - d) := by
  simp only [congP] at *; rw [Int.sub_emod, h1, h2, ← Int.sub_emod]

private theorem congP_neg {a b : Int} (h : a ≡ₚ b) : (-a) ≡ₚ (-b) := by
  have hz : (0 : Int) ≡ₚ (0 : Int) := rfl
  simpa using congP_sub hz h

private theorem congP_mul {a b c d : Int} (h1 : a ≡ₚ b) (h2 : c ≡ₚ d) : (a * c) ≡ₚ (b * d) := by
  simp only [congP] at *; rw [Int.mul_emod, h1, h2, ← Int.mul_emod]

private theorem congP_nat {a b : Nat} (h : a % p25519 = b % p25519) : (a : Int) ≡ₚ (b : Int) := by
  simp only [congP, ← Int.natCast_emod, h]

private theorem nat_mod_of_congP {a b : Nat} (h : (a : Int) ≡ₚ (b : Int)) :
    a % p25519 = b % p25519 := by
  simp only [congP, ← Int.natCast_emod] at h; exact Int.ofNat.inj h

private theorem feAdd_congP (a b : Nat) : ((feAdd a b : Nat) : Int) ≡ₚ ((a : Int) + b) := by
  simp only [congP, feAdd, Int.natCast_emod, Int.natCast_add, Int.emod_emod]

private theorem feSub_congP (a b : Nat) : ((feSub a b : Nat) : Int) ≡ₚ ((a : Int) - b) := by
  simp only [congP, feSub]
  have hp : b % p25519 < p25519 := Nat.mod_lt b p25519_pos
  have hle : b % p25519 ≤ a + p25519 := by omega
  rw [Int.natCast_emod, Int.emod_emod, Int.natCast_sub hle, Int.natCast_add, Int.natCast_emod]
  rw [show (a : Int) + p25519 - (b : Int) % p25519 = (a : Int) - (b : Int) % p25519 + p25519 by
    omega]
  rw [Int.add_emod_right, Int.sub_emod, Int.emod_emod, ← Int.sub_emod]

private theorem feNeg_congP (a : Nat) : ((feNeg a : Nat) : Int) ≡ₚ -(a : Int) := by
  have h := feSub_congP 0 a
  simpa only [feNeg, Int.natCast_zero, Int.zero_sub] using h

private theorem feMul_congP (a b : Nat) : ((feMul a b : Nat) : Int) ≡ₚ ((a : Int) * b) := by
  simp only [congP, feMul, Int.natCast_emod, Int.natCast_mul, Int.emod_emod]

private theorem feSqr_congP (a : Nat) : ((feSqr a : Nat) : Int) ≡ₚ ((a : Int) * a) := by
  simp only [congP, feSqr, Int.natCast_emod, Int.natCast_mul, Int.emod_emod]

private theorem ed2D_congP : ((ed2D : Nat) : Int) ≡ₚ (2 * (edD : Int)) := by
  apply congP_nat; simp [ed2D]

private theorem poly_dbl_curve_eq (x y z t d : Int)
    (hc : y * y ≡ₚ x * x + z * z + d * (t * t)) (ht : x * y ≡ₚ z * t) :
    let e := 2 * x * y
    let g := y * y - x * x
    let f := g - 2 * z * z
    let h := -(x * x + y * y)
    (g * h) * (g * h) ≡ₚ (e * f) * (e * f) + (f * g) * (f * g) + d * ((e * h) * (e * h)) := by
  intro e g f h
  have hg : g ≡ₚ z * z + d * (t * t) := by
    have h1 := congP_sub hc (congP_refl (x * x))
    have heq : (y * y - x * x : Int) = g := rfl
    have hr : (x * x + z * z + d * (t * t) - x * x : Int) = z * z + d * (t * t) := by omega
    rw [heq] at h1; rw [hr] at h1; exact h1
  have hl1 : (g * h) * (g * h) - (f * g) * (f * g) =
      4 * (g * g) * ((x * x + z * z) * (y * y - z * z)) := by grind
  have hl2 : (x * x + z * z) * (y * y - z * z) =
      (x * y) * (x * y) + (z * z) * ((y * y - x * x) - z * z) := by grind
  have hl3 : (x * y) * (x * y) + (z * z) * ((y * y - x * x) - z * z) ≡ₚ
      (z * t) * (z * t) + (z * z) * (d * (t * t)) := by
    refine congP_add (congP_mul ht ht) (congP_mul (congP_refl _) ?_)
    have : z * z + d * (t * t) - z * z = d * (t * t) := by omega
    simpa [g, this] using congP_sub hg (congP_refl (z * z))
  have hl4 : (g * h) * (g * h) - (f * g) * (f * g) ≡ₚ
      4 * (g * g) * ((z * t) * (z * t) + (z * z) * (d * (t * t))) := by
    rw [hl1, hl2]; exact congP_mul (congP_refl _) hl3
  have hr1 : e * e ≡ₚ 4 * ((z * t) * (z * t)) := by
    have : e * e = 4 * ((x * y) * (x * y)) := by grind
    rw [this]; exact congP_mul (congP_refl _) (congP_mul ht ht)
  have hr2 : h * h = g * g + 4 * ((x * y) * (x * y)) := by grind
  have hr3 : h * h ≡ₚ g * g + 4 * ((z * t) * (z * t)) := by
    rw [hr2]; exact congP_add (congP_refl _) (congP_mul (congP_refl _) (congP_mul ht ht))
  have hr4 : f * f + d * (h * h) ≡ₚ
      f * f + d * (g * g + 4 * ((z * t) * (z * t))) :=
    congP_add (congP_refl _) (congP_mul (congP_refl _) hr3)
  have hr5 : f * f + d * (g * g + 4 * ((z * t) * (z * t))) =
      (1 + d) * (g * g) + 4 * (z * z) * (z * z + d * (t * t) - g) := by grind
  have hr6 :
      (1 + d) * (g * g) + 4 * (z * z) * (z * z + d * (t * t) - g) ≡ₚ (1 + d) * (g * g) := by
    have hsub : z * z + d * (t * t) - g ≡ₚ 0 := by
      have h0 := congP_sub (congP_symm hg) (congP_refl g)
      simpa using h0
    have hadd :=
      congP_add (congP_refl ((1 + d) * (g * g))) (congP_mul (congP_refl (4 * (z * z))) hsub)
    simpa only [Int.mul_zero, Int.add_zero] using hadd
  have hr7 : (e * f) * (e * f) + d * ((e * h) * (e * h)) = (e * e) * (f * f + d * (h * h)) := by
    grind
  have hr8 : (e * e) * (f * f + d * (h * h)) ≡ₚ 4 * ((z * t) * (z * t)) * ((1 + d) * (g * g)) :=
    congP_mul hr1 (hr4.trans (by rw [hr5]; exact hr6))
  have heq : 4 * (g * g) * ((z * t) * (z * t) + (z * z) * (d * (t * t))) =
      4 * ((z * t) * (z * t)) * ((1 + d) * (g * g)) := by grind
  have hsubEq : (g * h) * (g * h) - (f * g) * (f * g) ≡ₚ
      (e * f) * (e * f) + d * ((e * h) * (e * h)) := by
    rw [hr7]; exact hl4.trans (heq ▸ congP_symm hr8)
  have hfin := congP_add hsubEq (congP_refl ((f * g) * (f * g)))
  have h1 : (g * h) * (g * h) - (f * g) * (f * g) + (f * g) * (f * g) = (g * h) * (g * h) := by
    omega
  have h2 : (e * f) * (e * f) + d * ((e * h) * (e * h)) + (f * g) * (f * g) =
      (e * f) * (e * f) + (f * g) * (f * g) + d * ((e * h) * (e * h)) := by omega
  rw [h1, h2] at hfin; exact hfin

theorem edPointDouble_onCurve {P : ExtPoint} (hP : P.OnCurve) :
    (edPointDouble P).OnCurve := by
  rcases hP with ⟨_, _, _, _, hPc, hPt⟩
  refine ⟨feMul_lt _ _, feMul_lt _ _, feMul_lt _ _, feMul_lt _ _, ?_, ?_⟩
  · dsimp only [edPointDouble]
    apply nat_mod_of_congP
    have ha := feSqr_congP P.X
    have hb := feSqr_congP P.Y
    have hz2 := feSqr_congP P.Z
    have hc := congP_trans (feAdd_congP _ _) (congP_add hz2 hz2)
    have hh0 := congP_trans (feAdd_congP _ _) (congP_add ha hb)
    have hs := congP_trans (feSqr_congP _) (congP_mul (feAdd_congP P.X P.Y) (feAdd_congP P.X P.Y))
    have he0 : ((feSub (feSqr (feAdd P.X P.Y)) (feAdd (feSqr P.X) (feSqr P.Y)) : Nat) : Int) ≡ₚ
        2 * (P.X : Int) * P.Y := by
      have hsub := congP_trans (feSub_congP _ _) (congP_sub hs hh0)
      have hring : ((P.X : Int) + P.Y) * ((P.X : Int) + P.Y) - ((P.X : Int) * P.X + P.Y * P.Y) =
          2 * (P.X : Int) * P.Y := by grind
      rwa [hring] at hsub
    have hg := congP_trans (feSub_congP _ _) (congP_sub hb ha)
    have hf := congP_trans (feSub_congP _ _) (congP_sub hg hc)
    have hf' :
        ((feSub (feSub (feSqr P.Y) (feSqr P.X)) (feAdd (feSqr P.Z) (feSqr P.Z)) : Nat) : Int)
        ≡ₚ ((P.Y : Int) * P.Y - P.X * P.X - 2 * P.Z * P.Z) := by
      have hr : (P.Y : Int) * P.Y - P.X * P.X - (P.Z * P.Z + P.Z * P.Z) =
          (P.Y : Int) * P.Y - P.X * P.X - 2 * P.Z * P.Z := by grind
      rwa [hr] at hf
    have hh := congP_trans (feNeg_congP _) (congP_neg hh0)
    have hcP : (P.Y : Int) * P.Y ≡ₚ P.X * P.X + P.Z * P.Z + (edD : Int) * (P.T * P.T) := by
      have := congP_nat hPc; simpa [Int.natCast_add, Int.natCast_mul] using this
    have htP : (P.X : Int) * P.Y ≡ₚ P.Z * P.T := by
      have := congP_nat hPt; simpa [Int.natCast_mul] using this
    have hpoly := poly_dbl_curve_eq P.X P.Y P.Z P.T edD hcP htP
    have hX := congP_trans (feMul_congP _ _) (congP_mul he0 hf')
    have hY := congP_trans (feMul_congP _ _) (congP_mul hg hh)
    have hZ := congP_trans (feMul_congP _ _) (congP_mul hf' hg)
    have hT := congP_trans (feMul_congP _ _) (congP_mul he0 hh)
    have hl := congP_mul hY hY
    have hr := congP_add (congP_add (congP_mul hX hX) (congP_mul hZ hZ))
      (congP_mul (congP_refl (edD : Int)) (congP_mul hT hT))
    simp only [Int.natCast_add, Int.natCast_mul]
    exact congP_trans hl (congP_trans hpoly (congP_symm hr))
  · dsimp only [edPointDouble]
    apply nat_mod_of_congP
    simp only [Int.natCast_mul]
    refine congP_trans (congP_mul (feMul_congP _ _) (feMul_congP _ _)) ?_
    have hm2 := congP_mul (feMul_congP
      (feSub (feSub (feSqr P.Y) (feSqr P.X)) (feAdd (feSqr P.Z) (feSqr P.Z)))
      (feSub (feSqr P.Y) (feSqr P.X)))
      (feMul_congP
        (feSub (feSqr (feAdd P.X P.Y)) (feAdd (feSqr P.X) (feSqr P.Y)))
        (feNeg (feAdd (feSqr P.X) (feSqr P.Y))))
    have heq :
        (((feSub (feSqr (feAdd P.X P.Y)) (feAdd (feSqr P.X) (feSqr P.Y)) : Nat) : Int) *
         ((feSub (feSub (feSqr P.Y) (feSqr P.X)) (feAdd (feSqr P.Z) (feSqr P.Z)) : Nat) : Int)) *
        (((feSub (feSqr P.Y) (feSqr P.X) : Nat) : Int) *
         ((feNeg (feAdd (feSqr P.X) (feSqr P.Y)) : Nat) : Int)) =
        (((feSub (feSub (feSqr P.Y) (feSqr P.X)) (feAdd (feSqr P.Z) (feSqr P.Z)) : Nat) : Int) *
         ((feSub (feSqr P.Y) (feSqr P.X) : Nat) : Int)) *
        (((feSub (feSqr (feAdd P.X P.Y)) (feAdd (feSqr P.X) (feSqr P.Y)) : Nat) : Int) *
         ((feNeg (feAdd (feSqr P.X) (feSqr P.Y)) : Nat) : Int)) := by grind
    exact heq ▸ congP_symm hm2

private theorem poly_add_curve_eq (x1 y1 z1 t1 x2 y2 z2 t2 d : Int)
    (hc1 : y1 * y1 ≡ₚ x1 * x1 + z1 * z1 + d * (t1 * t1)) (ht1 : x1 * y1 ≡ₚ z1 * t1)
    (hc2 : y2 * y2 ≡ₚ x2 * x2 + z2 * z2 + d * (t2 * t2)) (ht2 : x2 * y2 ≡ₚ z2 * t2) :
    let A := (y1 - x1) * (y2 - x2)
    let B := (y1 + x1) * (y2 + x2)
    let C := 2 * d * t1 * t2
    let D := 2 * z1 * z2
    let E := B - A
    let F := D - C
    let G := D + C
    let H := B + A
    (G * H) * (G * H) ≡ₚ (E * F) * (E * F) + (F * G) * (F * G) + d * ((E * H) * (E * H)) := by
  intro A B C D E F G H
  let u1 := z1 * z1 + d * (t1 * t1)
  let u2 := z2 * z2 + d * (t2 * t2)
  let s1 := x1 * x1 + y1 * y1
  let s2 := x2 * x2 + y2 * y2
  have hu1 : y1 * y1 - x1 * x1 ≡ₚ u1 := by
    have := congP_sub hc1 (congP_refl (x1 * x1))
    simpa [u1, show x1 * x1 + z1 * z1 + d * (t1 * t1) - x1 * x1 = u1 from by omega] using this
  have hu2 : y2 * y2 - x2 * x2 ≡ₚ u2 := by
    have := congP_sub hc2 (congP_refl (x2 * x2))
    simpa [u2, show x2 * x2 + z2 * z2 + d * (t2 * t2) - x2 * x2 = u2 from by omega] using this
  have hId1 : (G * H) * (G * H) - (E * F) * (E * F) =
      4 * A * B * (D * D + C * C) + 4 * C * D * (A * A + B * B) := by grind
  have hId2 : (F * G) * (F * G) + d * ((E * H) * (E * H)) =
      (D * D - C * C) * (D * D - C * C) + d * ((B * B - A * A) * (B * B - A * A)) := by grind
  have h4AB : 4 * A * B = 4 * ((y1 * y1 - x1 * x1) * (y2 * y2 - x2 * x2)) := by grind
  have h4ABC :
      4 * A * B ≡ₚ (D * D + C * C) + 4 * d * (z1 * z1 * (t2 * t2) + z2 * z2 * (t1 * t1)) := by
    have h4u : 4 * ((y1 * y1 - x1 * x1) * (y2 * y2 - x2 * x2)) ≡ₚ 4 * (u1 * u2) :=
      congP_mul (congP_refl 4) (congP_mul hu1 hu2)
    have h4uEq : 4 * (u1 * u2) =
        (D * D + C * C) + 4 * d * (z1 * z1 * (t2 * t2) + z2 * z2 * (t1 * t1)) := by
      dsimp only [C, D, u1, u2]; grind
    rw [h4AB]; exact h4uEq ▸ h4u
  have hA2B2 : A * A + B * B = 2 * s1 * s2 + 8 * ((x1 * y1) * (x2 * y2)) := by
    dsimp only [A, B, s1, s2]; grind
  have hB2A2 : B * B - A * A = 4 * ((x1 * y1) * s2 + (x2 * y2) * s1) := by
    dsimp only [A, B, s1, s2]; grind
  have hA2B2C : A * A + B * B ≡ₚ 2 * s1 * s2 + 8 * ((z1 * t1) * (z2 * t2)) := by
    rw [hA2B2]; exact congP_add (congP_refl _) (congP_mul (congP_refl 8) (congP_mul ht1 ht2))
  have hB2A2C : B * B - A * A ≡ₚ 4 * ((z1 * t1) * s2 + (z2 * t2) * s1) := by
    rw [hB2A2]
    exact congP_mul (congP_refl 4)
      (congP_add (congP_mul ht1 (congP_refl s2)) (congP_mul ht2 (congP_refl s1)))
  have hs1 : s1 * s1 ≡ₚ u1 * u1 + 4 * ((z1 * t1) * (z1 * t1)) := by
    have h1 :
        s1 * s1 = (y1 * y1 - x1 * x1) * (y1 * y1 - x1 * x1) + 4 * ((x1 * y1) * (x1 * y1)) := by
      dsimp only [s1]; grind
    rw [h1]; exact congP_add (congP_mul hu1 hu1) (congP_mul (congP_refl 4) (congP_mul ht1 ht1))
  have hs2 : s2 * s2 ≡ₚ u2 * u2 + 4 * ((z2 * t2) * (z2 * t2)) := by
    have h1 :
        s2 * s2 = (y2 * y2 - x2 * x2) * (y2 * y2 - x2 * x2) + 4 * ((x2 * y2) * (x2 * y2)) := by
      dsimp only [s2]; grind
    rw [h1]; exact congP_add (congP_mul hu2 hu2) (congP_mul (congP_refl 4) (congP_mul ht2 ht2))
  have hL : 4 * A * B * (D * D + C * C) - (D * D - C * C) * (D * D - C * C) ≡ₚ
      4 * C * C * D * D +
        4 * d * (D * D + C * C) * (z1 * z1 * (t2 * t2) + z2 * z2 * (t1 * t1)) := by
    have h1 := congP_sub (congP_mul h4ABC (congP_refl (D * D + C * C)))
      (congP_refl ((D * D - C * C) * (D * D - C * C)))
    have hring : ((D * D + C * C) + 4 * d * (z1 * z1 * (t2 * t2) + z2 * z2 * (t1 * t1))) *
        (D * D + C * C) - (D * D - C * C) * (D * D - C * C) =
        4 * C * C * D * D +
          4 * d * (D * D + C * C) * (z1 * z1 * (t2 * t2) + z2 * z2 * (t1 * t1)) := by
      grind
    rwa [hring] at h1
  have hR : d * ((B * B - A * A) * (B * B - A * A)) - 4 * C * D * (A * A + B * B) ≡ₚ
      16 * d * ((z1 * t1) * (z1 * t1) * (u2 * u2 + 4 * ((z2 * t2) * (z2 * t2))) +
        (z2 * t2) * (z2 * t2) * (u1 * u1 + 4 * ((z1 * t1) * (z1 * t1)))) -
        128 * d * ((z1 * t1) * (z2 * t2)) * ((z1 * t1) * (z2 * t2)) := by
    have ha := congP_mul (congP_refl d) (congP_mul hB2A2C hB2A2C)
    have hb := congP_mul (congP_refl (4 * C * D)) hA2B2C
    have hsub := congP_sub ha hb
    have hring : d * ((4 * ((z1 * t1) * s2 + (z2 * t2) * s1)) *
        (4 * ((z1 * t1) * s2 + (z2 * t2) * s1))) -
        4 * C * D * (2 * s1 * s2 + 8 * ((z1 * t1) * (z2 * t2))) =
        16 * d * ((z1 * t1) * (z1 * t1) * (s2 * s2) + (z2 * t2) * (z2 * t2) * (s1 * s1)) -
        128 * d * ((z1 * t1) * (z2 * t2)) * ((z1 * t1) * (z2 * t2)) := by
      dsimp only [C, D]; grind
    rw [hring] at hsub
    exact congP_trans hsub (congP_sub (congP_mul (congP_refl (16 * d)) (congP_add
      (congP_mul (congP_refl _) hs2) (congP_mul (congP_refl _) hs1))) (congP_refl _))
  have hBridge : 4 * C * C * D * D + 4 * d * (D * D + C * C) *
        (z1 * z1 * (t2 * t2) + z2 * z2 * (t1 * t1)) =
      16 * d * ((z1 * t1) * (z1 * t1) * (u2 * u2 + 4 * ((z2 * t2) * (z2 * t2))) +
        (z2 * t2) * (z2 * t2) * (u1 * u1 + 4 * ((z1 * t1) * (z1 * t1)))) -
        128 * d * ((z1 * t1) * (z2 * t2)) * ((z1 * t1) * (z2 * t2)) := by
    dsimp only [C, D, u1, u2]; grind
  have hDiff : 4 * A * B * (D * D + C * C) - (D * D - C * C) * (D * D - C * C) ≡ₚ
      d * ((B * B - A * A) * (B * B - A * A)) - 4 * C * D * (A * A + B * B) :=
    congP_trans hL (hBridge ▸ congP_symm hR)
  have hMain := congP_add hDiff
    (congP_refl ((D * D - C * C) * (D * D - C * C) + 4 * C * D * (A * A + B * B)))
  have hLsimp : 4 * A * B * (D * D + C * C) - (D * D - C * C) * (D * D - C * C) +
      ((D * D - C * C) * (D * D - C * C) + 4 * C * D * (A * A + B * B)) =
      (G * H) * (G * H) - (E * F) * (E * F) := by rw [hId1]; omega
  have hRsimp : d * ((B * B - A * A) * (B * B - A * A)) - 4 * C * D * (A * A + B * B) +
      ((D * D - C * C) * (D * D - C * C) + 4 * C * D * (A * A + B * B)) =
      (F * G) * (F * G) + d * ((E * H) * (E * H)) := by rw [hId2]; omega
  rw [hLsimp, hRsimp] at hMain
  have hfin := congP_add hMain (congP_refl ((E * F) * (E * F)))
  have h1 : (G * H) * (G * H) - (E * F) * (E * F) + (E * F) * (E * F) = (G * H) * (G * H) := by
    omega
  have h2 : (F * G) * (F * G) + d * ((E * H) * (E * H)) + (E * F) * (E * F) =
      (E * F) * (E * F) + (F * G) * (F * G) + d * ((E * H) * (E * H)) := by omega
  rw [h1, h2] at hfin; exact hfin

theorem edPointAdd_onCurve {P Q : ExtPoint} (hP : P.OnCurve) (hQ : Q.OnCurve) :
    (edPointAdd P Q).OnCurve := by
  rcases hP with ⟨_, _, _, _, hPc, hPt⟩
  rcases hQ with ⟨_, _, _, _, hQc, hQt⟩
  refine ⟨feMul_lt _ _, feMul_lt _ _, feMul_lt _ _, feMul_lt _ _, ?_, ?_⟩
  · dsimp only [edPointAdd]
    apply nat_mod_of_congP
    have ha := congP_trans (feMul_congP _ _)
      (congP_mul (feSub_congP P.Y P.X) (feSub_congP Q.Y Q.X))
    have hb := congP_trans (feMul_congP _ _)
      (congP_mul (feAdd_congP P.Y P.X) (feAdd_congP Q.Y Q.X))
    have hc := congP_trans (feMul_congP _ _)
      (congP_mul (congP_trans (feMul_congP ed2D P.T) (congP_mul ed2D_congP (congP_refl _)))
        (congP_refl (Q.T : Int)))
    have hc' : ((feMul (feMul ed2D P.T) Q.T : Nat) : Int) ≡ₚ
        2 * (edD : Int) * P.T * Q.T := by
      have : (2 * (edD : Int) * P.T) * Q.T = 2 * edD * P.T * Q.T := by grind
      rwa [this] at hc
    have hzz := feMul_congP P.Z Q.Z
    have hd := congP_trans (feAdd_congP _ _) (congP_add hzz hzz)
    have hd' :
        ((feAdd (feMul P.Z Q.Z) (feMul P.Z Q.Z) : Nat) : Int) ≡ₚ 2 * (P.Z : Int) * Q.Z := by
      have : (P.Z : Int) * Q.Z + P.Z * Q.Z = 2 * P.Z * Q.Z := by grind
      rwa [this] at hd
    have he := congP_trans (feSub_congP _ _) (congP_sub hb ha)
    have hf := congP_trans (feSub_congP _ _) (congP_sub hd' hc')
    have hg := congP_trans (feAdd_congP _ _) (congP_add hd' hc')
    have hh := congP_trans (feAdd_congP _ _) (congP_add hb ha)
    have hcP : (P.Y : Int) * P.Y ≡ₚ P.X * P.X + P.Z * P.Z + (edD : Int) * (P.T * P.T) := by
      have := congP_nat hPc; simpa [Int.natCast_add, Int.natCast_mul] using this
    have htP : (P.X : Int) * P.Y ≡ₚ P.Z * P.T := by
      have := congP_nat hPt; simpa [Int.natCast_mul] using this
    have hcQ : (Q.Y : Int) * Q.Y ≡ₚ Q.X * Q.X + Q.Z * Q.Z + (edD : Int) * (Q.T * Q.T) := by
      have := congP_nat hQc; simpa [Int.natCast_add, Int.natCast_mul] using this
    have htQ : (Q.X : Int) * Q.Y ≡ₚ Q.Z * Q.T := by
      have := congP_nat hQt; simpa [Int.natCast_mul] using this
    have hpoly := poly_add_curve_eq P.X P.Y P.Z P.T Q.X Q.Y Q.Z Q.T edD hcP htP hcQ htQ
    have hX := congP_trans (feMul_congP _ _) (congP_mul he hf)
    have hY := congP_trans (feMul_congP _ _) (congP_mul hg hh)
    have hZ := congP_trans (feMul_congP _ _) (congP_mul hf hg)
    have hT := congP_trans (feMul_congP _ _) (congP_mul he hh)
    have hl := congP_mul hY hY
    have hr := congP_add (congP_add (congP_mul hX hX) (congP_mul hZ hZ))
      (congP_mul (congP_refl (edD : Int)) (congP_mul hT hT))
    simp only [Int.natCast_add, Int.natCast_mul]
    exact congP_trans hl (congP_trans hpoly (congP_symm hr))
  · dsimp only [edPointAdd]
    apply nat_mod_of_congP
    simp only [Int.natCast_mul]
    refine congP_trans (congP_mul (feMul_congP _ _) (feMul_congP _ _)) ?_
    have hm2 := congP_mul (feMul_congP
      (feSub (feAdd (feMul P.Z Q.Z) (feMul P.Z Q.Z)) (feMul (feMul ed2D P.T) Q.T))
      (feAdd (feAdd (feMul P.Z Q.Z) (feMul P.Z Q.Z)) (feMul (feMul ed2D P.T) Q.T)))
      (feMul_congP
        (feSub (feMul (feAdd P.Y P.X) (feAdd Q.Y Q.X)) (feMul (feSub P.Y P.X) (feSub Q.Y Q.X)))
        (feAdd (feMul (feAdd P.Y P.X) (feAdd Q.Y Q.X)) (feMul (feSub P.Y P.X) (feSub Q.Y Q.X))))
    have heq :
        (((feSub (feMul (feAdd P.Y P.X) (feAdd Q.Y Q.X))
            (feMul (feSub P.Y P.X) (feSub Q.Y Q.X)) : Nat) : Int) *
         ((feSub (feAdd (feMul P.Z Q.Z) (feMul P.Z Q.Z))
            (feMul (feMul ed2D P.T) Q.T) : Nat) : Int)) *
        (((feAdd (feAdd (feMul P.Z Q.Z) (feMul P.Z Q.Z))
            (feMul (feMul ed2D P.T) Q.T) : Nat) : Int) *
         ((feAdd (feMul (feAdd P.Y P.X) (feAdd Q.Y Q.X))
            (feMul (feSub P.Y P.X) (feSub Q.Y Q.X)) : Nat) : Int)) =
        (((feSub (feAdd (feMul P.Z Q.Z) (feMul P.Z Q.Z))
            (feMul (feMul ed2D P.T) Q.T) : Nat) : Int) *
         ((feAdd (feAdd (feMul P.Z Q.Z) (feMul P.Z Q.Z))
            (feMul (feMul ed2D P.T) Q.T) : Nat) : Int)) *
        (((feSub (feMul (feAdd P.Y P.X) (feAdd Q.Y Q.X))
            (feMul (feSub P.Y P.X) (feSub Q.Y Q.X)) : Nat) : Int) *
         ((feAdd (feMul (feAdd P.Y P.X) (feAdd Q.Y Q.X))
            (feMul (feSub P.Y P.X) (feSub Q.Y Q.X)) : Nat) : Int)) := by grind
    exact heq ▸ congP_symm hm2

private theorem edPointAdd_comp_congP (P Q : ExtPoint) :
    let x1 : Int := P.X; let y1 : Int := P.Y; let z1 : Int := P.Z; let t1 : Int := P.T
    let x2 : Int := Q.X; let y2 : Int := Q.Y; let z2 : Int := Q.Z; let t2 : Int := Q.T
    let e := 2 * (x1 * y2 + y1 * x2)
    let h := 2 * (y1 * y2 + x1 * x2)
    let f := 2 * (z1 * z2 - (edD : Int) * t1 * t2)
    let g := 2 * (z1 * z2 + (edD : Int) * t1 * t2)
    (((edPointAdd P Q).X : Nat) : Int) ≡ₚ e * f ∧
    (((edPointAdd P Q).Y : Nat) : Int) ≡ₚ g * h ∧
    (((edPointAdd P Q).Z : Nat) : Int) ≡ₚ f * g := by
  intro x1 y1 z1 t1 x2 y2 z2 t2 e h f g
  have ha := congP_trans (feMul_congP _ _) (congP_mul (feSub_congP P.Y P.X) (feSub_congP Q.Y Q.X))
  have hb := congP_trans (feMul_congP _ _) (congP_mul (feAdd_congP P.Y P.X) (feAdd_congP Q.Y Q.X))
  have hc := congP_trans (feMul_congP _ _)
    (congP_mul (congP_trans (feMul_congP ed2D P.T) (congP_mul ed2D_congP (congP_refl _)))
      (congP_refl (Q.T : Int)))
  have hzz := feMul_congP P.Z Q.Z
  have hd := congP_trans (feAdd_congP _ _) (congP_add hzz hzz)
  have he : ((feSub (feMul (feAdd P.Y P.X) (feAdd Q.Y Q.X))
      (feMul (feSub P.Y P.X) (feSub Q.Y Q.X)) : Nat) : Int) ≡ₚ e := by
    have hsub := congP_trans (feSub_congP _ _) (congP_sub hb ha)
    have hring : (y1 + x1) * (y2 + x2) - (y1 - x1) * (y2 - x2) = e := by dsimp only [e]; grind
    rwa [hring] at hsub
  have hh : ((feAdd (feMul (feAdd P.Y P.X) (feAdd Q.Y Q.X))
      (feMul (feSub P.Y P.X) (feSub Q.Y Q.X)) : Nat) : Int) ≡ₚ h := by
    have hadd := congP_trans (feAdd_congP _ _) (congP_add hb ha)
    have hring : (y1 + x1) * (y2 + x2) + (y1 - x1) * (y2 - x2) = h := by dsimp only [h]; grind
    rwa [hring] at hadd
  have hf : ((feSub (feAdd (feMul P.Z Q.Z) (feMul P.Z Q.Z))
      (feMul (feMul ed2D P.T) Q.T) : Nat) : Int) ≡ₚ f := by
    have hsub := congP_trans (feSub_congP _ _) (congP_sub hd hc)
    have hring : z1 * z2 + z1 * z2 - 2 * (edD : Int) * t1 * t2 = f := by dsimp only [f]; grind
    rwa [hring] at hsub
  have hg : ((feAdd (feAdd (feMul P.Z Q.Z) (feMul P.Z Q.Z))
      (feMul (feMul ed2D P.T) Q.T) : Nat) : Int) ≡ₚ g := by
    have hadd := congP_trans (feAdd_congP _ _) (congP_add hd hc)
    have hring : z1 * z2 + z1 * z2 + 2 * (edD : Int) * t1 * t2 = g := by dsimp only [g]; grind
    rwa [hring] at hadd
  refine ⟨congP_trans (feMul_congP _ _) (congP_mul he hf),
    congP_trans (feMul_congP _ _) (congP_mul hg hh),
    congP_trans (feMul_congP _ _) (congP_mul hf hg)⟩

theorem edPointAdd_neutral_left (P : ExtPoint) :
    (edPointAdd edPointNeutral P).Equiv P := by
  have ⟨hX, hY, hZ⟩ := edPointAdd_comp_congP edPointNeutral P
  dsimp only [edPointNeutral] at hX hY hZ
  simp only [Int.natCast_zero, Int.natCast_one] at hX hY hZ
  have he : 2 * (0 * (P.Y : Int) + 1 * P.X) = 2 * P.X := by grind
  have hh : 2 * (1 * (P.Y : Int) + 0 * P.X) = 2 * P.Y := by grind
  have hf : 2 * (1 * (P.Z : Int) - (edD : Int) * 0 * P.T) = 2 * P.Z := by grind
  have hg : 2 * (1 * (P.Z : Int) + (edD : Int) * 0 * P.T) = 2 * P.Z := by grind
  rw [he, hf] at hX; rw [hg, hh] at hY; rw [hf, hg] at hZ
  constructor <;> apply nat_mod_of_congP <;> simp only [Int.natCast_mul]
  · exact congP_trans (congP_mul hX (congP_refl (P.Z : Int)))
      (by have : (2 * (P.X : Int)) * (2 * P.Z) * P.Z = P.X * (2 * P.Z * (2 * P.Z)) := by grind
          exact this ▸ congP_symm (congP_mul (congP_refl (P.X : Int)) hZ))
  · exact congP_trans (congP_mul hY (congP_refl (P.Z : Int)))
      (by have : (2 * (P.Z : Int)) * (2 * P.Y) * P.Z = P.Y * (2 * P.Z * (2 * P.Z)) := by grind
          exact this ▸ congP_symm (congP_mul (congP_refl (P.Y : Int)) hZ))

theorem edPointAdd_neutral_right (P : ExtPoint) :
    (edPointAdd P edPointNeutral).Equiv P := by
  have ⟨hX, hY, hZ⟩ := edPointAdd_comp_congP P edPointNeutral
  dsimp only [edPointNeutral] at hX hY hZ
  simp only [Int.natCast_zero, Int.natCast_one] at hX hY hZ
  have he : 2 * ((P.X : Int) * 1 + P.Y * 0) = 2 * P.X := by grind
  have hh : 2 * ((P.Y : Int) * 1 + P.X * 0) = 2 * P.Y := by grind
  have hf : 2 * ((P.Z : Int) * 1 - (edD : Int) * P.T * 0) = 2 * P.Z := by grind
  have hg : 2 * ((P.Z : Int) * 1 + (edD : Int) * P.T * 0) = 2 * P.Z := by grind
  rw [he, hf] at hX; rw [hg, hh] at hY; rw [hf, hg] at hZ
  constructor <;> apply nat_mod_of_congP <;> simp only [Int.natCast_mul]
  · exact congP_trans (congP_mul hX (congP_refl (P.Z : Int)))
      (by have : (2 * (P.X : Int)) * (2 * P.Z) * P.Z = P.X * (2 * P.Z * (2 * P.Z)) := by grind
          exact this ▸ congP_symm (congP_mul (congP_refl (P.X : Int)) hZ))
  · exact congP_trans (congP_mul hY (congP_refl (P.Z : Int)))
      (by have : (2 * (P.Z : Int)) * (2 * P.Y) * P.Z = P.Y * (2 * P.Z * (2 * P.Z)) := by grind
          exact this ▸ congP_symm (congP_mul (congP_refl (P.Y : Int)) hZ))

theorem edPointAdd_comm (P Q : ExtPoint) :
    (edPointAdd P Q).Equiv (edPointAdd Q P) := by
  have ⟨hX1, hY1, hZ1⟩ := edPointAdd_comp_congP P Q
  have ⟨hX2, hY2, hZ2⟩ := edPointAdd_comp_congP Q P
  have he : (2 * ((P.X : Int) * Q.Y + P.Y * Q.X)) * (2 * (P.Z * Q.Z - edD * P.T * Q.T)) =
      (2 * ((Q.X : Int) * P.Y + Q.Y * P.X)) * (2 * (Q.Z * P.Z - edD * Q.T * P.T)) := by grind
  have hy : (2 * ((P.Z : Int) * Q.Z + edD * P.T * Q.T)) * (2 * (P.Y * Q.Y + P.X * Q.X)) =
      (2 * ((Q.Z : Int) * P.Z + edD * Q.T * P.T)) * (2 * (Q.Y * P.Y + Q.X * P.X)) := by grind
  have hz : (2 * ((P.Z : Int) * Q.Z - edD * P.T * Q.T)) * (2 * (P.Z * Q.Z + edD * P.T * Q.T)) =
      (2 * ((Q.Z : Int) * P.Z - edD * Q.T * P.T)) *
        (2 * (Q.Z * P.Z + edD * Q.T * P.T)) := by grind
  constructor <;> apply nat_mod_of_congP <;> simp only [Int.natCast_mul]
  · exact congP_trans (congP_mul hX1 hZ2) (he ▸ hz ▸ congP_symm (congP_mul hX2 hZ1))
  · exact congP_trans (congP_mul hY1 hZ2) (hy ▸ hz ▸ congP_symm (congP_mul hY2 hZ1))

theorem edPointDouble_eq_add_self {P : ExtPoint} (hP : P.OnCurve) :
    (edPointDouble P).Equiv (edPointAdd P P) := by
  rcases hP with ⟨_, _, _, _, hPc, _⟩
  have ⟨hXa, hYa, hZa⟩ := edPointAdd_comp_congP P P
  have hcP : (edD : Int) * P.T * P.T ≡ₚ (P.Y : Int) * P.Y - P.X * P.X - P.Z * P.Z := by
    have h0 := congP_nat hPc
    have h1 : (P.Y : Int) * P.Y ≡ₚ P.X * P.X + P.Z * P.Z + (edD : Int) * (P.T * P.T) := by
      simpa [Int.natCast_add, Int.natCast_mul] using h0
    have h2 := congP_sub h1 (congP_refl ((P.X : Int) * P.X + P.Z * P.Z))
    have hring1 : (P.X : Int) * P.X + P.Z * P.Z + (edD : Int) * (P.T * P.T) -
        (P.X * P.X + P.Z * P.Z) = (edD : Int) * P.T * P.T := by grind
    have hring2 : (P.Y : Int) * P.Y - ((P.X : Int) * P.X + P.Z * P.Z) =
        (P.Y : Int) * P.Y - P.X * P.X - P.Z * P.Z := by grind
    rw [hring1, hring2] at h2; exact congP_symm h2
  have ha := feSqr_congP P.X
  have hb := feSqr_congP P.Y
  have hz2 := feSqr_congP P.Z
  have hc := congP_trans (feAdd_congP _ _) (congP_add hz2 hz2)
  have hh0 := congP_trans (feAdd_congP _ _) (congP_add ha hb)
  have hs := congP_trans (feSqr_congP _) (congP_mul (feAdd_congP P.X P.Y) (feAdd_congP P.X P.Y))
  have he0 : ((feSub (feSqr (feAdd P.X P.Y)) (feAdd (feSqr P.X) (feSqr P.Y)) : Nat) : Int) ≡ₚ
      2 * (P.X : Int) * P.Y := by
    have hsub := congP_trans (feSub_congP _ _) (congP_sub hs hh0)
    have hring : ((P.X : Int) + P.Y) * ((P.X : Int) + P.Y) - ((P.X : Int) * P.X + P.Y * P.Y) =
        2 * (P.X : Int) * P.Y := by grind
    rwa [hring] at hsub
  have hg := congP_trans (feSub_congP _ _) (congP_sub hb ha)
  have hf := congP_trans (feSub_congP _ _) (congP_sub hg hc)
  have hf' : ((feSub (feSub (feSqr P.Y) (feSqr P.X)) (feAdd (feSqr P.Z) (feSqr P.Z)) : Nat) : Int)
      ≡ₚ ((P.Y : Int) * P.Y - P.X * P.X - 2 * P.Z * P.Z) := by
    have hr : (P.Y : Int) * P.Y - P.X * P.X - (P.Z * P.Z + P.Z * P.Z) =
        (P.Y : Int) * P.Y - P.X * P.X - 2 * P.Z * P.Z := by grind
    rwa [hr] at hf
  have hh := congP_trans (feNeg_congP _) (congP_neg hh0)
  have hXd := congP_trans (feMul_congP _ _) (congP_mul he0 hf')
  have hYd := congP_trans (feMul_congP _ _) (congP_mul hg hh)
  have hZd := congP_trans (feMul_congP _ _) (congP_mul hf' hg)
  have hFa : 2 * ((P.Z : Int) * P.Z - edD * P.T * P.T) ≡ₚ
      -2 * ((P.Y : Int) * P.Y - P.X * P.X - 2 * P.Z * P.Z) := by
    have hs1 := congP_mul (congP_refl 2) (congP_sub (congP_refl ((P.Z : Int) * P.Z)) hcP)
    have hr : 2 * ((P.Z : Int) * P.Z - (P.Y * P.Y - P.X * P.X - P.Z * P.Z)) =
        -2 * (P.Y * P.Y - P.X * P.X - 2 * P.Z * P.Z) := by grind
    rwa [hr] at hs1
  have hGa :
      2 * ((P.Z : Int) * P.Z + edD * P.T * P.T) ≡ₚ 2 * ((P.Y : Int) * P.Y - P.X * P.X) := by
    have hs1 := congP_mul (congP_refl 2) (congP_add (congP_refl ((P.Z : Int) * P.Z)) hcP)
    have hr : 2 * ((P.Z : Int) * P.Z + (P.Y * P.Y - P.X * P.X - P.Z * P.Z)) =
        2 * (P.Y * P.Y - P.X * P.X) := by grind
    rwa [hr] at hs1
  have hEa : 2 * ((P.X : Int) * P.Y + P.Y * P.X) ≡ₚ 2 * (2 * P.X * P.Y) := by
    have h : 2 * ((P.X : Int) * P.Y + P.Y * P.X) = 2 * (2 * P.X * P.Y) := by grind
    rw [h]; exact congP_refl _
  have hHa : 2 * ((P.Y : Int) * P.Y + P.X * P.X) ≡ₚ -2 * (-(P.X * P.X + P.Y * P.Y)) := by
    have h : 2 * ((P.Y : Int) * P.Y + P.X * P.X) = -2 * (-(P.X * P.X + P.Y * P.Y)) := by grind
    rw [h]; exact congP_refl _
  have hXa' : (((edPointAdd P P).X : Nat) : Int) ≡ₚ
      -4 * ((2 * (P.X : Int) * P.Y) * (P.Y * P.Y - P.X * P.X - 2 * P.Z * P.Z)) := by
    have hm := congP_mul hEa hFa
    have hr : 2 * (2 * (P.X : Int) * P.Y) * (-2 * (P.Y * P.Y - P.X * P.X - 2 * P.Z * P.Z)) =
        -4 * ((2 * P.X * P.Y) * (P.Y * P.Y - P.X * P.X - 2 * P.Z * P.Z)) := by grind
    exact congP_trans hXa (hr ▸ hm)
  have hYa' : (((edPointAdd P P).Y : Nat) : Int) ≡ₚ
      -4 * (((P.Y : Int) * P.Y - P.X * P.X) * (-(P.X * P.X + P.Y * P.Y))) := by
    have hm := congP_mul hGa hHa
    have hr : 2 * ((P.Y : Int) * P.Y - P.X * P.X) * (-2 * (-(P.X * P.X + P.Y * P.Y))) =
        -4 * ((P.Y * P.Y - P.X * P.X) * (-(P.X * P.X + P.Y * P.Y))) := by grind
    exact congP_trans hYa (hr ▸ hm)
  have hZa' : (((edPointAdd P P).Z : Nat) : Int) ≡ₚ
      -4 * (((P.Y : Int) * P.Y - P.X * P.X - 2 * P.Z * P.Z) * (P.Y * P.Y - P.X * P.X)) := by
    have hm := congP_mul hFa hGa
    have hr :
        -2 * ((P.Y : Int) * P.Y - P.X * P.X - 2 * P.Z * P.Z) * (2 * (P.Y * P.Y - P.X * P.X)) =
        -4 * ((P.Y * P.Y - P.X * P.X - 2 * P.Z * P.Z) * (P.Y * P.Y - P.X * P.X)) := by grind
    exact congP_trans hZa (hr ▸ hm)
  dsimp only [ExtPoint.Equiv, edPointDouble]
  constructor <;> apply nat_mod_of_congP <;> simp only [Int.natCast_mul]
  · exact congP_trans (congP_mul hXd hZa')
      (by have : (2 * (P.X : Int) * P.Y * (P.Y * P.Y - P.X * P.X - 2 * P.Z * P.Z)) *
            (-4 * ((P.Y * P.Y - P.X * P.X - 2 * P.Z * P.Z) * (P.Y * P.Y - P.X * P.X))) =
            -4 * ((2 * P.X * P.Y) * (P.Y * P.Y - P.X * P.X - 2 * P.Z * P.Z)) *
            ((P.Y * P.Y - P.X * P.X - 2 * P.Z * P.Z) * (P.Y * P.Y - P.X * P.X)) := by grind
          exact this ▸ congP_symm (congP_mul hXa' hZd))
  · exact congP_trans (congP_mul hYd hZa')
      (by have : ((P.Y : Int) * P.Y - P.X * P.X) * (-(P.X * P.X + P.Y * P.Y)) *
            (-4 * ((P.Y * P.Y - P.X * P.X - 2 * P.Z * P.Z) * (P.Y * P.Y - P.X * P.X))) =
            -4 * ((P.Y * P.Y - P.X * P.X) * (-(P.X * P.X + P.Y * P.Y))) *
            ((P.Y * P.Y - P.X * P.X - 2 * P.Z * P.Z) * (P.Y * P.Y - P.X * P.X)) := by grind
          exact this ▸ congP_symm (congP_mul hYa' hZd))

/-- Extended-to-affine algebraic addition equivalence (cleared-denominator polynomial form). -/
theorem edPointAdd_affine_eq (P Q : ExtPoint) :
    ((edPointAdd P Q).X * (P.Z * Q.Z + edD * P.T * Q.T)) % p25519 =
      ((edPointAdd P Q).Z * (P.X * Q.Y + P.Y * Q.X)) % p25519 ∧
    ((edPointAdd P Q).Y * P.Z * Q.Z) % p25519 =
      ((edPointAdd P Q).Z * (P.Y * Q.Y + P.X * Q.X) +
        edD * P.T * Q.T * (edPointAdd P Q).Y) % p25519 := by
  have ⟨hX, hY, hZ⟩ := edPointAdd_comp_congP P Q
  constructor <;> apply nat_mod_of_congP <;> simp only [Int.natCast_add, Int.natCast_mul]
  · refine congP_trans (congP_mul hX (congP_refl _)) ?_
    have heq : 2 * ((P.X : Int) * Q.Y + P.Y * Q.X) * (2 * (P.Z * Q.Z - edD * P.T * Q.T)) *
        (P.Z * Q.Z + edD * P.T * Q.T) =
        2 * (P.Z * Q.Z - edD * P.T * Q.T) * (2 * (P.Z * Q.Z + edD * P.T * Q.T)) *
        (P.X * Q.Y + P.Y * Q.X) := by grind
    exact heq ▸ congP_symm (congP_mul hZ (congP_refl _))
  · have h1 := congP_mul hY (congP_refl ((P.Z : Int) * Q.Z))
    have h2 := congP_add (congP_mul hZ (congP_refl ((P.Y : Int) * Q.Y + P.X * Q.X)))
      (congP_mul (congP_refl ((edD : Int) * P.T * Q.T)) hY)
    have heq : 2 * ((P.Z : Int) * Q.Z + edD * P.T * Q.T) * (2 * (P.Y * Q.Y + P.X * Q.X)) *
        (P.Z * Q.Z) =
        2 * (P.Z * Q.Z - edD * P.T * Q.T) * (2 * (P.Z * Q.Z + edD * P.T * Q.T)) *
        (P.Y * Q.Y + P.X * Q.X) +
        edD * P.T * Q.T *
          (2 * (P.Z * Q.Z + edD * P.T * Q.T) * (2 * (P.Y * Q.Y + P.X * Q.X))) := by
      grind
    rw [Int.mul_assoc]
    exact congP_trans h1 (heq ▸ congP_symm h2)

private theorem edPointDecodeX_valid (bs : List UInt8) (y signBit u v cand : Nat) {P : ExtPoint}
    (hbs32 : bs.length = 32) (hyDef : y = leBytesToNat bs % 2 ^ 255)
    (hsbDef : signBit = leBytesToNat bs / 2 ^ 255) (hyLt : y < p25519)
    (hcandLt : cand < p25519)
    (huDef : u = feSub (feSqr y) 1) (hvDef : v = feAdd (feMul edD (feSqr y)) 1)
    (h : edPointDecodeX y signBit u v cand = some P) :
    P.Valid ∧ P.Z = 1 ∧ edPointEncode P = bs := by
  have hcurve_of : ∀ (x : Nat),
      x < p25519 →
      (v : Int) * (x * x) ≡ₚ (u : Int) →
      x % 2 = signBit →
      ExtPoint.Valid ⟨x, y, 1, feMul x y⟩ ∧
      (⟨x, y, 1, feMul x y⟩ : ExtPoint).Z = 1 ∧
      edPointEncode ⟨x, y, 1, feMul x y⟩ = bs := by
    intro x hx hsq hpar
    have hZlt : (1 : Nat) < p25519 := by decide
    have hc : (y * y) % p25519 =
        (x * x + 1 * 1 + edD * (feMul x y * feMul x y)) % p25519 := by
      apply nat_mod_of_congP
      have hv : (v : Int) ≡ₚ (edD : Int) * (y * y) + 1 := by
        rw [hvDef]
        exact congP_trans (feAdd_congP (feMul edD (feSqr y)) 1)
          (congP_add (congP_trans (feMul_congP edD (feSqr y))
            (congP_mul (congP_refl (edD : Int)) (feSqr_congP y))) (congP_refl 1))
      have hu : (u : Int) ≡ₚ (y : Int) * y - 1 := by
        rw [huDef]
        exact congP_trans (feSub_congP (feSqr y) 1) (congP_sub (feSqr_congP y) (congP_refl 1))
      have hvx := congP_trans (congP_symm (congP_mul hv (congP_refl ((x : Int) * x)))) hsq
      have heq1 := congP_trans hvx hu
      have hplus := congP_add heq1 (congP_refl (1 : Int))
      have hr1 : ((edD : Int) * (y * y) + 1) * (x * x) + 1 =
          (x * x + 1 * 1 + edD * ((x * y) * (x * y))) := by grind
      have hr2 : (y : Int) * y - 1 + 1 = y * y := by omega
      rw [hr1, hr2] at hplus
      have hT := congP_mul (feMul_congP x y) (feMul_congP x y)
      have hR := congP_add (congP_refl ((x : Int) * x + 1 * 1))
        (congP_mul (congP_refl (edD : Int)) hT)
      simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_one]
      exact congP_trans (congP_symm hplus) (congP_symm hR)
    have ht : (x * y) % p25519 = (1 * feMul x y) % p25519 := by simp [feMul]
    have henc : edPointEncode ⟨x, y, 1, feMul x y⟩ = bs := by
      dsimp only [edPointEncode]
      rw [feInv_one, feMul, feMul, Nat.mul_one, Nat.mul_one, Nat.mod_eq_of_lt hx,
        Nat.mod_eq_of_lt hyLt, hpar]
      have hrawEq : y + signBit * 2 ^ 255 = leBytesToNat bs := by
        rw [hyDef, hsbDef]
        have hdm := Nat.div_add_mod (leBytesToNat bs) (2 ^ 255)
        omega
      rw [hrawEq, ← hbs32, natToLEBytes_leBytesToNat]
    refine ⟨⟨⟨hx, hyLt, hZlt, feMul_lt _ _, hc, ht⟩, Nat.one_ne_zero⟩, rfl, henc⟩
  have hchoose : ∀ (x0 : Nat) (hx0 : x0 < p25519) (hsb : signBit < 2)
      (hnot : ¬(x0 = 0 ∧ signBit = 1)),
      let x := if x0 % 2 ≠ signBit then feNeg x0 else x0
      x < p25519 ∧ ((x : Int) * x ≡ₚ (x0 : Int) * x0) ∧ x % 2 = signBit := by
    intro x0 hx0 hsb hnot x
    dsimp only [x]
    split
    · rename_i hp
      refine ⟨feNeg_lt x0, ?_, ?_⟩
      · have hn := feNeg_congP x0
        have hm := congP_mul hn hn
        have hr : (-(x0 : Int)) * -(x0 : Int) = (x0 : Int) * x0 := by grind
        rwa [hr] at hm
      · have hx0pos : 0 < x0 := by
          rcases Nat.eq_zero_or_pos x0 with h0 | hpos
          · exfalso; apply hnot; refine ⟨h0, ?_⟩
            rw [h0] at hp; omega
          · exact hpos
        have hpOdd : p25519 % 2 = 1 := by decide
        have hsubLt : p25519 - x0 < p25519 := by omega
        have hfn : feNeg x0 = p25519 - x0 := by
          dsimp [feNeg, feSub]
          rw [Nat.mod_eq_of_lt hx0, Nat.zero_add, Nat.mod_eq_of_lt hsubLt]
        rw [hfn]; omega
    · rename_i hp
      exact ⟨hx0, congP_refl _, Classical.not_not.mp hp⟩
  have hraw : leBytesToNat bs < 2 ^ 256 := by simpa [hbs32] using leBytesToNat_lt bs
  have h256 : (2 : Nat) ^ 256 = 2 * 2 ^ 255 := by decide
  have hsbLt : signBit < 2 := by rw [hsbDef]; omega
  dsimp only [edPointDecodeX] at h
  split at h
  · contradiction
  · rename_i x0 heq
    split at h
    · contradiction
    · rename_i hnot0
      injection h with hP
      subst hP
      by_cases hc1 : feMul v (feSqr cand) = u
      · simp only [hc1, ↓reduceIte] at heq
        injection heq with hx0
        subst hx0
        have hch := hchoose cand hcandLt hsbLt hnot0
        refine hcurve_of _ hch.1 ?_ hch.2.2
        have hsq1 : ((feMul v (feSqr cand) : Nat) : Int) ≡ₚ (v : Int) * ((cand : Int) * cand) :=
          congP_trans (feMul_congP _ (feSqr cand)) (congP_mul (congP_refl _) (feSqr_congP cand))
        have hvx := congP_trans (congP_mul (congP_refl _) hch.2.1) (congP_symm hsq1)
        rw [hc1] at hvx; exact hvx
      · simp only [hc1, ↓reduceIte] at heq
        by_cases hc2 : feMul v (feSqr cand) = feNeg u
        · simp only [hc2, ↓reduceIte] at heq
          injection heq with hx0
          subst hx0
          have hch := hchoose (feMul cand edSqrtM1) (feMul_lt _ _) hsbLt hnot0
          refine hcurve_of _ hch.1 ?_ hch.2.2
          have hvm := congP_trans (feMul_congP v (feSqr cand))
            (congP_mul (congP_refl _) (feSqr_congP cand))
          have hnegU : ((feMul v (feSqr cand) : Nat) : Int) ≡ₚ -(u : Int) := by
            rw [hc2]; exact feNeg_congP _
          have hcand := congP_trans (congP_symm hvm) hnegU
          have hm1 : (edSqrtM1 : Int) * edSqrtM1 ≡ₚ (-1 : Int) := by
            have hs0 : (edSqrtM1 : Int) * edSqrtM1 + 1 ≡ₚ (0 : Int) := by
              have hz : (0 : Nat) % p25519 = 0 := Nat.zero_mod _
              have h0 := congP_nat (edSqrtM1_sq.trans hz.symm)
              simpa [Int.natCast_add, Int.natCast_mul, Int.natCast_one] using h0
            have hsub := congP_sub hs0 (congP_refl (1 : Int))
            simpa using hsub
          have hx0 := congP_mul (feMul_congP cand edSqrtM1) (feMul_congP cand edSqrtM1)
          have hprod := congP_mul (congP_refl (v : Int)) (congP_trans hch.2.1 hx0)
          have hring : (v : Int) * (((cand : Int) * edSqrtM1) * (cand * edSqrtM1)) =
              ((v : Int) * (cand * cand)) * (edSqrtM1 * edSqrtM1) := by grind
          rw [hring] at hprod
          have hfin := congP_trans hprod (congP_mul hcand hm1)
          simpa using hfin
        · simp only [hc2, ↓reduceIte] at heq
          contradiction

theorem edPointDecode_valid {bs : List UInt8} {P : ExtPoint} (h : edPointDecode bs = some P) :
    P.Valid ∧ P.Z = 1 ∧ edPointEncode P = bs := by
  dsimp only [edPointDecode] at h
  split at h
  · contradiction
  rename_i hbsLen
  split at h
  · contradiction
  rename_i hyGe
  exact edPointDecodeX_valid bs _ _ _ _ _ (Classical.not_not.mp hbsLen) rfl rfl
    (Nat.lt_of_not_le hyGe) (feMul_lt _ _) rfl rfl h

/-! ### Exact 2-Step Barrett Scalar Reduction Modulo `L` -/

private theorem edR384_lt : edR384 < 2 ^ 250 := by decide
private theorem edL_gt_pow252 : 2 ^ 252 < edL := by
  dsimp only [edL]; exact Nat.lt_add_of_pos_right (by decide)
private theorem barrett_r1_bound (lo hi : Nat)
    (hlo : lo < 2 ^ 134 * 2 ^ 250) (hhi : hi < 2 ^ 128) :
    lo + hi * edR384 < 2 ^ 135 * 2 ^ 250 := by
  have hr : edR384 < 2 ^ 250 := edR384_lt
  have h1 : hi * edR384 < 2 ^ 128 * 2 ^ 250 := by
    have ha : hi * edR384 ≤ (2 ^ 128 - 1) * 2 ^ 250 :=
      Nat.mul_le_mul (Nat.le_pred_of_lt hhi) (Nat.le_of_lt hr)
    have hb : (2 ^ 128 - 1) * 2 ^ 250 < 2 ^ 128 * 2 ^ 250 :=
      Nat.mul_lt_mul_of_pos_right (by decide) (by decide)
    exact Nat.lt_of_le_of_lt ha hb
  have hsum : lo + hi * edR384 < 2 ^ 134 * 2 ^ 250 + 2 ^ 128 * 2 ^ 250 :=
    Nat.add_lt_add hlo h1
  have hs : (2 : Nat) ^ 134 + 2 ^ 128 < 2 ^ 135 := by decide
  have h2 : 2 ^ 134 * 2 ^ 250 + 2 ^ 128 * 2 ^ 250 < 2 ^ 135 * 2 ^ 250 := by
    rw [← Nat.add_mul]
    exact Nat.mul_lt_mul_of_pos_right hs (by decide)
  exact Nat.lt_trans hsum h2

private theorem barrett_core (M L edMu remMu r1 a b q c : Nat)
    (hM : 0 < M) (hL : M < L) (hLpos : 0 < L)
    (ha : a < M) (hb : b < M) (hc : c < M) (hrem : remMu < L)
    (h504 : M * M = edMu * L + remMu) (hr1 : r1 = a * M + b) (ham : a * edMu = q * M + c) :
    q * L ≤ r1 ∧ r1 - q * L < 3 * L := by
  have hqML : q * M * L + c * L = a * (edMu * L) := by
    calc q * M * L + c * L = (q * M + c) * L := by rw [Nat.add_mul]
      _ = (a * edMu) * L := by rw [← ham]
      _ = a * (edMu * L) := Nat.mul_assoc _ _ _
  have hM2L : a * (M * M) = a * (edMu * L) + a * remMu := by
    rw [h504, Nat.mul_add]
  have hqL_le_aM : q * L * M ≤ a * M * M := by
    rw [Nat.mul_right_comm q L M, Nat.mul_assoc a M M]
    calc q * M * L ≤ q * M * L + c * L := Nat.le_add_right _ _
      _ = a * (edMu * L) := hqML
      _ ≤ a * (edMu * L) + a * remMu := Nat.le_add_right _ _
      _ = a * (M * M) := hM2L.symm
  have hqL_le : q * L ≤ r1 := by
    have h1 : q * L * M ≤ r1 * M := by
      rw [hr1, Nat.add_mul]
      exact Nat.le_trans hqL_le_aM (Nat.le_add_right _ _)
    exact Nat.le_of_mul_le_mul_right h1 hM
  have hsubEq : (r1 - q * L) * M = b * M + a * remMu + c * L := by
    have hcomb : q * M * L + (b * M + a * remMu + c * L) = a * (M * M) + b * M := by
      rw [hM2L, ← hqML]; omega
    have hr1M : r1 * M = a * (M * M) + b * M := by
      rw [hr1, Nat.add_mul, Nat.mul_assoc a M M]
    have hqLM : q * L * M = q * M * L := Nat.mul_right_comm q L M
    rw [Nat.sub_mul, hqLM]
    omega
  have hbound : (r1 - q * L) * M < 3 * L * M := by
    rw [hsubEq]
    have h1 : b * M < L * M := Nat.mul_lt_mul_of_pos_right (Nat.lt_trans hb hL) hM
    have h2 : a * remMu < L * M := by
      have hle : a * remMu ≤ M * remMu := Nat.mul_le_mul_right remMu (Nat.le_of_lt ha)
      have hlt : M * remMu < M * L := Nat.mul_lt_mul_of_pos_left hrem hM
      rw [Nat.mul_comm L M]; exact Nat.lt_of_le_of_lt hle hlt
    have h3 : c * L < L * M := by
      rw [Nat.mul_comm L M]; exact Nat.mul_lt_mul_of_pos_right hc hLpos
    have hsum : b * M + a * remMu + c * L < L * M + L * M + L * M :=
      Nat.add_lt_add (Nat.add_lt_add h1 h2) h3
    have h3eq : 3 * L * M = L * M + L * M + L * M := by
      rw [show (3 : Nat) = 1 + 1 + 1 from rfl, Nat.add_mul, Nat.add_mul, Nat.one_mul,
        Nat.add_mul, Nat.add_mul, Nat.one_mul]
    exact h3eq.symm ▸ hsum
  exact ⟨hqL_le, Nat.lt_of_mul_lt_mul_right hbound⟩

private theorem barrett_r1_lt (x : Nat) (hx : x < 2 ^ 512) :
    x % 2 ^ 384 + (x / 2 ^ 384) * edR384 < 2 ^ 135 * 2 ^ 250 := by
  have hlo : x % 2 ^ 384 < 2 ^ 134 * 2 ^ 250 := by
    have hm := Nat.mod_lt x (Nat.two_pow_pos 384)
    rwa [show (2 : Nat) ^ 384 = 2 ^ 134 * 2 ^ 250 from (Nat.pow_add 2 134 250).symm] at hm
  have h512 : (2 : Nat) ^ 384 * 2 ^ 128 = 2 ^ 512 := by rw [← Nat.pow_add]
  have hhi : x / 2 ^ 384 < 2 ^ 128 := Nat.div_lt_of_lt_mul (h512.symm ▸ hx)
  exact barrett_r1_bound _ _ hlo hhi

private theorem barrett_a_lt (r1 : Nat) (hr1 : r1 < 2 ^ 135 * 2 ^ 250) :
    r1 / 2 ^ 252 < 2 ^ 252 := by
  have h385 : (2 : Nat) ^ 252 * 2 ^ 133 = 2 ^ 135 * 2 ^ 250 := by
    calc (2 : Nat) ^ 252 * 2 ^ 133 = 2 ^ (252 + 133) := (Nat.pow_add 2 252 133).symm
      _ = 2 ^ (135 + 250) := rfl
      _ = 2 ^ 135 * 2 ^ 250 := Nat.pow_add 2 135 250
  have ha : r1 / 2 ^ 252 < 2 ^ 133 := Nat.div_lt_of_lt_mul (h385.symm ▸ hr1)
  exact Nat.lt_trans ha (by decide)

theorem barrett_reduce_L_eq (x : Nat) (hx : x < 2 ^ 512) :
    edBarrettStep x < 3 * edL ∧ edBarrettStep x < 2 ^ 256 ∧ edBarrettStep x % edL = x % edL := by
  dsimp only [edBarrettStep]
  let r1 := x % 2 ^ 384 + (x / 2 ^ 384) * edR384
  have hr1Lt : r1 < 2 ^ 135 * 2 ^ 250 := barrett_r1_lt x hx
  have ha252 : r1 / 2 ^ 252 < 2 ^ 252 := barrett_a_lt r1 hr1Lt
  have hMpos : 0 < 2 ^ 252 := Nat.two_pow_pos 252
  have h504split : (2 : Nat) ^ 252 * 2 ^ 252 = edMu504 * edL + (2 ^ 252 * 2 ^ 252) % edL :=
    (Nat.div_add_mod (2 ^ 252 * 2 ^ 252) edL).symm
  have hsplitR1 : r1 = (r1 / 2 ^ 252) * 2 ^ 252 + r1 % 2 ^ 252 := by
    rw [Nat.mul_comm _ (2 ^ 252)]; exact (Nat.div_add_mod r1 (2 ^ 252)).symm
  have hsplitAmu : (r1 / 2 ^ 252) * edMu504 =
      ((r1 / 2 ^ 252) * edMu504 / 2 ^ 252) * 2 ^ 252 +
      ((r1 / 2 ^ 252) * edMu504) % 2 ^ 252 := by
    rw [Nat.mul_comm _ (2 ^ 252)]; exact (Nat.div_add_mod _ (2 ^ 252)).symm
  have hcore := barrett_core (2 ^ 252) edL edMu504 ((2 ^ 252 * 2 ^ 252) % edL) r1
    (r1 / 2 ^ 252) (r1 % 2 ^ 252) (((r1 / 2 ^ 252) * edMu504) / 2 ^ 252)
    (((r1 / 2 ^ 252) * edMu504) % 2 ^ 252)
    hMpos edL_gt_pow252 edL_pos ha252 (Nat.mod_lt _ hMpos) (Nat.mod_lt _ hMpos)
    (Nat.mod_lt _ edL_pos) h504split hsplitR1 hsplitAmu
  have hr1Mod : r1 % edL = x % edL := by
    have h1 : (x % 2 ^ 384 + (x / 2 ^ 384) * edR384) % edL =
        (x % 2 ^ 384 + (x / 2 ^ 384) * (2 ^ 384)) % edL := by
      rw [edR384_eq]
      rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
    have h2 : x % 2 ^ 384 + (x / 2 ^ 384) * 2 ^ 384 = x := by
      have hdm := Nat.mod_add_div x (2 ^ 384)
      rw [Nat.mul_comm] at hdm; exact hdm
    exact h1.trans (by rw [h2])
  have hlt256 : r1 - (((r1 / 2 ^ 252) * edMu504) / 2 ^ 252) * edL < 2 ^ 256 :=
    Nat.lt_trans hcore.2 edL_mul3_lt
  have hmod : (r1 - (((r1 / 2 ^ 252) * edMu504) / 2 ^ 252) * edL) % edL = x % edL := by
    have hle := hcore.1
    have hm1 : r1 % edL = (r1 - (((r1 / 2 ^ 252) * edMu504) / 2 ^ 252) * edL) % edL := by
      have hrw : r1 = (r1 - (((r1 / 2 ^ 252) * edMu504) / 2 ^ 252) * edL) +
          (((r1 / 2 ^ 252) * edMu504) / 2 ^ 252) * edL := Nat.sub_add_cancel hle |>.symm
      calc r1 % edL = ((r1 - (((r1 / 2 ^ 252) * edMu504) / 2 ^ 252) * edL) +
            (((r1 / 2 ^ 252) * edMu504) / 2 ^ 252) * edL) % edL := by rw [← hrw]
        _ = (r1 - (((r1 / 2 ^ 252) * edMu504) / 2 ^ 252) * edL) % edL :=
          Nat.add_mul_mod_self_right _ _ _
    exact hm1.symm.trans hr1Mod
  exact ⟨hcore.2, hlt256, hmod⟩

private theorem condSub2_core (t0 x L : Nat) (h3 : t0 < 3 * L) (hmod : t0 % L = x % L) :
    let t1 := if t0 ≥ L then t0 - L else t0
    let t2 := if t1 ≥ L then t1 - L else t1
    t2 = x % L := by
  intro t1 t2
  dsimp only [t2, t1]
  by_cases h1 : t0 ≥ L
  · simp only [h1, ↓reduceIte]
    have hm1 : (t0 - L) % L = x % L := by
      have hrw : t0 = (t0 - L) + L := (Nat.sub_add_cancel h1).symm
      have ha : t0 % L = (t0 - L) % L := by
        calc t0 % L = ((t0 - L) + L) % L := by rw [← hrw]
          _ = (t0 - L) % L := Nat.add_mod_right _ _
      exact ha.symm.trans hmod
    by_cases h2 : t0 - L ≥ L
    · simp only [h2, ↓reduceIte]
      have hm2 : (t0 - L - L) % L = x % L := by
        have hrw : t0 - L = (t0 - L - L) + L := (Nat.sub_add_cancel h2).symm
        have ha : (t0 - L) % L = (t0 - L - L) % L := by
          calc (t0 - L) % L = ((t0 - L - L) + L) % L := by rw [← hrw]
            _ = (t0 - L - L) % L := Nat.add_mod_right _ _
        exact ha.symm.trans hm1
      have hltL : t0 - L - L < L := by omega
      rwa [Nat.mod_eq_of_lt hltL] at hm2
    · simp only [h2, ↓reduceIte]
      have hltL : t0 - L < L := by omega
      rwa [Nat.mod_eq_of_lt hltL] at hm1
  · simp only [h1, ↓reduceIte]
    have hltL : t0 < L := by omega
    rwa [Nat.mod_eq_of_lt hltL] at hmod

theorem barrett_condSub2_eq (x : Nat) (hx : x < 2 ^ 512) :
    let t0 := edBarrettStep x
    let t1 := if t0 ≥ edL then t0 - edL else t0
    let t2 := if t1 ≥ edL then t1 - edL else t1
    t2 = x % edL := by
  obtain ⟨hlt3L, _, hmod⟩ := barrett_reduce_L_eq x hx
  exact condSub2_core (edBarrettStep x) x edL hlt3L hmod

theorem edScalarReduceBytes_length (bs64 : List UInt8) :
    (edScalarReduceBytes bs64).length = 32 := natToLEBytes_length 32 _

theorem edScalarMulAddBytes_length (a b c : List UInt8) :
    (edScalarMulAddBytes a b c).length = 32 := natToLEBytes_length 32 _

/-! ### Official RFC 8032 §5.1 / §7.1 Known-Answer Proofs -/

theorem rfc8032_scalar_reduce_tv1_ok :
    edScalarReduceBytes rfc8032_tv1_r_hash = rfc8032_tv1_r_modL := Eq.refl _

theorem rfc8032_scalar_muladd_tv1_ok :
    edScalarMulAddBytes rfc8032_tv1_k_modL rfc8032_tv1_s rfc8032_tv1_r_modL =
      rfc8032_tv1_S := Eq.refl _

theorem rfc8032_scalar_reduce_tv2_ok :
    edScalarReduceBytes rfc8032_tv2_r_hash = rfc8032_tv2_r_modL := Eq.refl _

theorem rfc8032_scalar_muladd_tv2_ok :
    edScalarMulAddBytes rfc8032_tv2_k_modL rfc8032_tv2_s rfc8032_tv2_r_modL =
      rfc8032_tv2_S := Eq.refl _

theorem ed25519_dbl_B_eq_add_ok :
    (edPointDouble edPointBase).Equiv (edPointAdd edPointBase edPointBase) :=
  edPointDouble_eq_add_self edPointBase_valid.1

theorem ed25519_B2_coords_ok :
    edPointDouble edPointBase =
      ⟨0x31241ddb9a7c254aea224b87b7b0f909886ec1ddfa71625b7aba864c18300a57,
       0x3324984c6cc933db69b782fc3ac951f60a47aa662bbe321c924b2cd95e2d7fd7,
       0x6986c5796b577c574098d1fa3b426292ebd36100339299d16374a93d0278de6b,
       0x18247dc974b59c9540e4564048a87e0fa362dabfedf0bb190eb34e071b4d4999⟩ :=
  Eq.refl _

theorem ed25519_enc_B_ok :
    edPointEncode edPointBase = ed25519_enc_B1 := by
  dsimp only [edPointEncode, edPointBase]
  rw [feInv_one]
  exact Eq.refl _

end

end LeanQbe.T.Examples.Crypto.Ed25519
