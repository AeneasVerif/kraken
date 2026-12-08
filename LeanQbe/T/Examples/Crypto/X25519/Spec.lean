module

public import LeanQbe.T.Native.NatBytes
public import LeanQbe.T.Examples.Bignum
import LeanQbe.T.FlatLemmas

/-!
# Pure RFC 7748 X25519 Mathematical Specification (`LeanQbe.T.Examples.Crypto.X25519.Spec`)

Self-contained, arch-free, `<= std3` mathematical specification of RFC 7748 X25519
elliptic-curve Diffie-Hellman over $\mathbb{F}_{2^{255}-19}$:
- Field arithmetic (`feAdd`, `feSub`, `feMul`, `feSqr`, `feSqrN`, `feMulA24`, `feInv`,
  `feInvChain`) with `feInvChain_eq_feInv` proving the 254-squaring / 11-mul addition chain
  equals $z^{p-2} \bmod p$.
- RFC 7748 §5 scalar clamping (`clampScalarBytes`, `clampScalarNat`), `u`-coordinate decoding
  (`decodeUCoordinate`, `decodeUNat`), and canonical 32-byte encoding (`encodeUCoordinate`),
  with exact byte-vs-`Nat` equivalence theorems.
- RFC 7748 §5 Montgomery ladder (`cswapNat`, `ladderStep`, `ladderLoop`, `x25519Nat`,
  `x25519Spec`).
- Official RFC 7748 §5.2 & §6.1 test vectors (including 1-iter & 1,000-iter iterated test
  vectors and Alice/Bob ECDH shared secret).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Crypto.X25519

open LeanQbe.T.Native
open LeanQbe.T.Examples.Bignum (p25519)

@[expose] public section

/-! ## 1. Field Arithmetic over `Z / p25519 Z` (`p25519 = 2^255 - 19`) -/

/-- RFC 7748 Curve25519 Montgomery constant `a24 = (486662 - 2) / 4 = 121665`. -/
def a24 : Nat := 121665

/-- Field addition `(a + b) mod p25519`. -/
def feAdd (a b : Nat) : Nat := (a + b) % p25519

/-- Field subtraction `(a - b) mod p25519` for canonical operands `a, b < p25519`. -/
def feSub (a b : Nat) : Nat :=
  if b ≤ a then a - b else a + p25519 - b

/-- Field multiplication `(a * b) mod p25519`. -/
def feMul (a b : Nat) : Nat := (a * b) % p25519

/-- Field squaring `(a * a) mod p25519`. -/
def feSqr (a : Nat) : Nat := (a * a) % p25519

/-- Multiply by Montgomery constant `a24 = 121665` modulo `p25519`. -/
def feMulA24 (a : Nat) : Nat := (a * a24) % p25519

/-- Iterated field squaring: `feSqrN x n = x^(2^n) mod p25519` (when `x < p25519` or `n > 0`). -/
def feSqrN : Nat → Nat → Nat
  | x, 0 => x % p25519
  | x, n + 1 => feSqrN (feSqr x) n

/-- Binary modular exponentiation `base^exp mod p25519`. -/
def fePow (base : Nat) : Nat → Nat
  | 0 => 1
  | exp + 1 =>
    let half := fePow base ((exp + 1) / 2)
    let sq := feSqr half
    if (exp + 1) % 2 = 0 then sq else feMul sq base
termination_by e => e

/-- Mathematical Fermat inversion `z^(p25519 - 2) mod p25519` (maps `0 ↦ 0` per RFC 7748 §5). -/
def feInv (z : Nat) : Nat := (z ^ (p25519 - 2)) % p25519

/-- Fixed 254-squaring + 11-mul Curve25519 addition chain computing `z^(2^255 - 21) mod p25519`. -/
def feInvChain (z : Nat) : Nat :=
  let t0 := feSqr z                 -- z^2
  let t1 := feSqrN t0 2             -- z^8
  let t2 := feMul t1 z              -- z^9
  let t1 := feMul t0 t2             -- z^11  (saved)
  let t0 := feSqr t1                -- z^22
  let t3 := feMul t2 t0             -- z^31 = z^(2^5 - 1)
  let t0 := feSqrN t3 5             -- z^(2^10 - 2^5)
  let t2 := feMul t0 t3             -- z^(2^10 - 1) (saved)
  let t0 := feSqrN t2 10            -- z^(2^20 - 2^10)
  let t3 := feMul t0 t2             -- z^(2^20 - 1)
  let t0 := feSqrN t3 20            -- z^(2^40 - 2^20)
  let t4 := feMul t0 t3             -- z^(2^40 - 1)
  let t0 := feSqrN t4 10            -- z^(2^50 - 2^10)
  let t3 := feMul t0 t2             -- z^(2^50 - 1) (saved)
  let t0 := feSqrN t3 50            -- z^(2^100 - 2^50)
  let t2 := feMul t0 t3             -- z^(2^100 - 1)
  let t0 := feSqrN t2 100           -- z^(2^200 - 2^100)
  let t4 := feMul t0 t2             -- z^(2^200 - 1)
  let t0 := feSqrN t4 50            -- z^(2^250 - 2^50)
  let t2 := feMul t0 t3             -- z^(2^250 - 1)
  let t0 := feSqrN t2 5             -- z^(2^255 - 2^5)
  feMul t0 t1                       -- z^(2^255 - 21)

/-! ## 2. RFC 7748 §5 Scalar Clamping, Decoding, Encoding, and Montgomery Ladder -/

/-- RFC 7748 §5 scalar clamping on a 32-byte list:
clear bits 0, 1, 2 of byte 0; clear bit 7 of byte 31; set bit 6 of byte 31. -/
def clampScalarBytes (bs : List UInt8) : List UInt8 :=
  bs.mapIdx fun i b =>
    if i == 0 then b &&& 248
    else if i == 31 then (b &&& 127) ||| 64
    else b

/-- RFC 7748 §5 scalar clamping in `Nat` form (`((s % 2^254) / 8) * 8 + 2^254`). -/
def clampScalarNat (s : Nat) : Nat :=
  ((s % 2 ^ 254) / 8) * 8 + 2 ^ 254

/-- RFC 7748 §5 `u`-coordinate decoding on a 32-byte list: clear MSB of byte 31, reduce mod `p`. -/
def decodeUCoordinate (bs : List UInt8) : Nat :=
  let masked := bs.mapIdx fun i b => if i == 31 then b &&& 127 else b
  littleEndian masked % p25519

/-- RFC 7748 §5 `u`-coordinate decoding in `Nat` form: `(u % 2^255) % p25519`. -/
def decodeUNat (u : Nat) : Nat :=
  (u % 2 ^ 255) % p25519

/-- RFC 7748 §5 canonical 32-byte little-endian encoding of a field element mod `p25519`. -/
def encodeUCoordinate (x : Nat) : List UInt8 :=
  decodeBytesAux (x % p25519) 32

/-- Constant-time conditional swap of a pair of field elements (`swap = 0` or `1`). -/
def cswapNat (swap : Nat) (a b : Nat) : Nat × Nat :=
  if swap % 2 = 1 then (b, a) else (a, b)

/-- Montgomery ladder state `(x2, z2, x3, z3, swap)` with `x2, z2, x3, z3 < p25519` and
`swap ∈ {0, 1}`. -/
structure LadderState where
  x2 : Nat
  z2 : Nat
  x3 : Nat
  z3 : Nat
  swap : Nat
  deriving DecidableEq, Repr

/-- Single RFC 7748 §5 Montgomery ladder differential-add-and-double body (after cswap). -/
def ladderArith (x1 x2 z2 x3 z3 : Nat) : Nat × Nat × Nat × Nat :=
  let A  := feAdd x2 z2
  let AA := feSqr A
  let B  := feSub x2 z2
  let BB := feSqr B
  let E  := feSub AA BB
  let C  := feAdd x3 z3
  let D  := feSub x3 z3
  let DA := feMul D A
  let CB := feMul C B
  let x3' := feSqr (feAdd DA CB)
  let z3' := feMul x1 (feSqr (feSub DA CB))
  let x2' := feMul AA BB
  let z2' := feMul E (feAdd AA (feMulA24 E))
  (x2', z2', x3', z3')

/-- One bit step of the RFC 7748 §5 Montgomery ladder for scalar bit `kt ∈ {0, 1}`. -/
def ladderBitStep (x1 kt : Nat) (st : LadderState) : LadderState :=
  let swap1 := if st.swap = kt then 0 else 1
  let (x2, x3) := cswapNat swap1 st.x2 st.x3
  let (z2, z3) := cswapNat swap1 st.z2 st.z3
  let (x2', z2', x3', z3') := ladderArith x1 x2 z2 x3 z3
  ⟨x2', z2', x3', z3', kt⟩

/-- Run `n` ladder steps for bits `n - 1` down to `0` of clamped scalar `k`. -/
def ladderLoop (k x1 : Nat) : Nat → LadderState → LadderState
  | 0, st => st
  | n + 1, st =>
    let kt := (k / 2 ^ n) % 2
    ladderLoop k x1 n (ladderBitStep x1 kt st)

/-- Final conditional swap and Fermat inversion `x2 * z2^(p-2) mod p25519`. -/
def x25519Finish (st1 : LadderState) : Nat :=
  feMul (cswapNat st1.swap st1.x2 st1.x3).1
    (feInvChain (cswapNat st1.swap st1.z2 st1.z3).1)

/-- Pure `Nat`-level RFC 7748 X25519 scalar multiplication `(scalarNat, uNat) ↦ outNat < p25519`. -/
def x25519Nat (scalarNat uNat : Nat) : Nat :=
  let k := clampScalarNat scalarNat
  let x1 := decodeUNat uNat
  x25519Finish (ladderLoop k x1 255 ⟨1, 0, x1, 1, 0⟩)

/-- Pure RFC 7748 X25519 byte-level specification on 32-byte little-endian inputs. -/
def x25519Spec (scalar u : List UInt8) : List UInt8 :=
  encodeUCoordinate (x25519Nat (littleEndian scalar) (littleEndian u))

/-- Iterate RFC 7748 §5.2 test transformation `(k, u) ↦ (X25519(k, u), k)` `n` times. -/
def x25519Iter : Nat → List UInt8 → List UInt8 → List UInt8
  | 0, k, _ => k
  | n + 1, k, u => x25519Iter n (x25519Spec k u) k

/-! ## 3. Hex Utilities & Official RFC 7748 §5.2 / §6.1 Test Vectors -/

def hexNib (c : Char) : Nat :=
  if '0' ≤ c && c ≤ '9' then c.toNat - '0'.toNat
  else if 'a' ≤ c && c ≤ 'f' then c.toNat - 'a'.toNat + 10
  else if 'A' ≤ c && c ≤ 'F' then c.toNat - 'A'.toNat + 10
  else 0

def parseHexChars : List Char → List UInt8
  | a :: b :: rest => UInt8.ofNat (hexNib a * 16 + hexNib b) :: parseHexChars rest
  | _ => []

/-- Decode an even-length lowercase/uppercase hex string into a `List UInt8`. -/
def hexToBytes (s : String) : List UInt8 :=
  parseHexChars s.toList

/-- RFC 7748 §5.2 Test Vector 1 scalar. -/
def rfc7748_v1_scalar : List UInt8 :=
  hexToBytes "a546e36bf0527c9d3b16154b82465edd62144c0ac1fc5a18506a2244ba449ac4"
/-- RFC 7748 §5.2 Test Vector 1 `u`-coordinate. -/
def rfc7748_v1_u : List UInt8 :=
  hexToBytes "e6db6867583030db3594c1a424b15f7c726624ec26b3353b10a903a6d0ab1c4c"
/-- RFC 7748 §5.2 Test Vector 1 expected output. -/
def rfc7748_v1_out : List UInt8 :=
  hexToBytes "c3da55379de9c6908e94ea4df28d084f32eccf03491c71f754b4075577a28552"

/-- RFC 7748 §5.2 Test Vector 2 scalar. -/
def rfc7748_v2_scalar : List UInt8 :=
  hexToBytes "4b66e9d4d1b4673c5ad22691957d6af5c11b6421e0ea01d42ca4169e7918ba0d"
/-- RFC 7748 §5.2 Test Vector 2 `u`-coordinate. -/
def rfc7748_v2_u : List UInt8 :=
  hexToBytes "e5210f12786811d3f4b7959d0538ae2c31dbe7106fc03c3efc4cd549c715a493"
/-- RFC 7748 §5.2 Test Vector 2 expected output. -/
def rfc7748_v2_out : List UInt8 :=
  hexToBytes "95cbde9476e8907d7aade45cb4b873f88b595a68799fa152e6f8f7647aac7957"

/-- RFC 7748 standard X25519 basepoint `u = 9`. -/
def rfc7748_base9 : List UInt8 :=
  9 :: List.replicate 31 0

/-- RFC 7748 §5.2 iterated test vector expected output after 1 iteration. -/
def rfc7748_iter1_out : List UInt8 :=
  hexToBytes "422c8e7a6227d7bca1350b3e2bb7279f7897b87bb6854b783c60e80311ae3079"

/-- RFC 7748 §5.2 iterated test vector expected output after 1,000 iterations. -/
def rfc7748_iter1000_out : List UInt8 :=
  hexToBytes "684cf59ba83309552800ef566f2f4d3c1c3887c49360e3875f2eb94d99532c51"

/-- RFC 7748 §6.1 Alice private key. -/
def rfc7748_alice_priv : List UInt8 :=
  hexToBytes "77076d0a7318a57d3c16c17251b26645df4c2f87ebc0992ab177fba51db92c2a"
/-- RFC 7748 §6.1 Alice public key. -/
def rfc7748_alice_pub : List UInt8 :=
  hexToBytes "8520f0098930a754748b7ddcb43ef75a0dbf3a0d26381af4eba4a98eaa9b4e6a"
/-- RFC 7748 §6.1 Bob private key. -/
def rfc7748_bob_priv : List UInt8 :=
  hexToBytes "5dab087e624a8a4b79e17f8b83800ee66f3bb1292618b6fd1c2f8b27ff88e0eb"
/-- RFC 7748 §6.1 Bob public key. -/
def rfc7748_bob_pub : List UInt8 :=
  hexToBytes "de9edb7d7b7dc1b4d35b61c2ece435373f8343c85b78674dadfc7e146f882b4f"
/-- RFC 7748 §6.1 Alice-Bob ECDH shared secret. -/
def rfc7748_shared_secret : List UInt8 :=
  hexToBytes "4a5d9d5ba4ce2de1728e3bf480350f25e07e21c947d19e3376f09b3c1e161742"

end

/-! ## 4. Pure Mathematical Lemmas (`<= std3`) -/

public section

theorem p25519_pos : 0 < p25519 := by decide

theorem feAdd_lt (a b : Nat) : feAdd a b < p25519 :=
  Nat.mod_lt _ p25519_pos

theorem feSub_lt {a b : Nat} (ha : a < p25519) (hb : b < p25519) : feSub a b < p25519 := by
  unfold feSub; split <;> omega

theorem feMul_lt (a b : Nat) : feMul a b < p25519 :=
  Nat.mod_lt _ p25519_pos

theorem feSqr_lt (a : Nat) : feSqr a < p25519 :=
  Nat.mod_lt _ p25519_pos

theorem feMulA24_lt (a : Nat) : feMulA24 a < p25519 :=
  Nat.mod_lt _ p25519_pos

theorem feSqrN_lt (x n : Nat) : feSqrN x n < p25519 := by
  induction n generalizing x with
  | zero => exact Nat.mod_lt _ p25519_pos
  | succ n ih => exact ih _

theorem feInvChain_lt (z : Nat) : feInvChain z < p25519 := by
  unfold feInvChain
  extract_lets
  exact feMul_lt _ _

theorem x25519Finish_lt (st : LadderState) : x25519Finish st < p25519 :=
  feMul_lt _ _

theorem x25519Nat_lt (s u : Nat) : x25519Nat s u < p25519 :=
  x25519Finish_lt _

theorem encodeUCoordinate_length (x : Nat) : (encodeUCoordinate x).length = 32 :=
  decodeBytesAux_length _ 32

theorem x25519Spec_length (s u : List UInt8) : (x25519Spec s u).length = 32 :=
  encodeUCoordinate_length _

theorem littleEndian_encodeUCoordinate (x : Nat) :
    littleEndian (encodeUCoordinate x) = x % p25519 := by
  unfold encodeUCoordinate
  rw [littleEndian_decodeBytesAux_eq]
  have hlt : x % p25519 < 2 ^ (8 * 32) := by
    have h1 : x % p25519 < p25519 := Nat.mod_lt _ p25519_pos
    have h2 : p25519 < 2 ^ (8 * 32) := by decide
    omega
  exact Nat.mod_eq_of_lt hlt

private theorem pow_mod_mul_pow_mod (z a b m : Nat) :
    ((z ^ a % m) * (z ^ b % m)) % m = z ^ (a + b) % m := by
  rw [Nat.mul_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.pow_add]

private theorem sqr_pow_mod (z a m : Nat) :
    ((z ^ a % m) * (z ^ a % m)) % m = z ^ (2 * a) % m := by
  rw [pow_mod_mul_pow_mod, Nat.two_mul]

theorem feSqrN_pow_mod (z a n : Nat) :
    feSqrN (z ^ a % p25519) n = z ^ (a * 2 ^ n) % p25519 := by
  induction n generalizing a with
  | zero =>
    simp [feSqrN]
  | succ n ih =>
    simp only [feSqrN, feSqr]
    rw [sqr_pow_mod, ih]
    congr 2
    rw [Nat.pow_succ]
    ac_rfl

private theorem feMul_pow_mod (z a b : Nat) :
    feMul (z ^ a % p25519) (z ^ b % p25519) = z ^ (a + b) % p25519 :=
  pow_mod_mul_pow_mod z a b p25519

private theorem feMul_pow_right (z a : Nat) :
    feMul (z ^ a % p25519) z = z ^ (a + 1) % p25519 := by
  unfold feMul
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.pow_succ]

private theorem feSqr_eq_pow2 (z : Nat) : feSqr z = z ^ 2 % p25519 := by
  simp [feSqr, Nat.pow_two]

private theorem feSqr_pow_mod (z a : Nat) :
    feSqr (z ^ a % p25519) = z ^ (2 * a) % p25519 :=
  sqr_pow_mod z a p25519

private def powMod (z e : Nat) : Nat := z ^ e % p25519

private theorem feSqrN_powMod_eq (z a n e : Nat) (he : a * 2 ^ n = e) :
    feSqrN (powMod z a) n = powMod z e := by
  unfold powMod; rw [feSqrN_pow_mod, he]

private theorem feMul_powMod_eq (z a b e : Nat) (he : a + b = e) :
    feMul (powMod z a) (powMod z b) = powMod z e := by
  unfold powMod; rw [feMul_pow_mod, he]

private theorem feMul_powMod_right (z a : Nat) :
    feMul (powMod z a) z = powMod z (a + 1) := by
  unfold powMod; exact feMul_pow_right z a

private theorem feSqr_powMod_eq (z a e : Nat) (he : 2 * a = e) :
    feSqr (powMod z a) = powMod z e := by
  unfold powMod; rw [feSqr_pow_mod, he]

private theorem feSqr_eq_powMod2 (z : Nat) : feSqr z = powMod z 2 :=
  feSqr_eq_pow2 z

private theorem pow2_sub_mul (k m s : Nat) (hs : k + m = s) :
    (2 ^ k - 1) * 2 ^ m = 2 ^ s - 2 ^ m := by
  rw [Nat.sub_mul, Nat.one_mul, ← Nat.pow_add, hs]

private theorem pow2_sub_add (k m : Nat) (h : m ≤ k) :
    (2 ^ k - 2 ^ m) + (2 ^ m - 1) = 2 ^ k - 1 := by
  have h1 : 1 ≤ 2 ^ m := Nat.one_le_pow _ _ (by decide)
  have h2 : 2 ^ m ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) h
  omega

private theorem pow2_255_sub_32_add_11 :
    (2 ^ 255 - 2 ^ 5) + 11 = p25519 - 2 := by
  decide

/-- Exact algebraic equivalence: the 254-squaring + 11-mul Curve25519 addition chain computes
`feInv z = z^(p25519 - 2) mod p25519` for ALL `z : Nat` (including `z = 0`). -/
theorem feInvChain_eq_feInv (z : Nat) : feInvChain z = feInv z := by
  change feInvChain z = powMod z (p25519 - 2)
  unfold feInvChain
  extract_lets v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21
  have h1 : v1 = powMod z 2 := feSqr_eq_powMod2 z
  have h2 : v2 = powMod z 8 := by
    change feSqrN v1 2 = _; rw [h1]; exact feSqrN_powMod_eq z 2 2 8 (by decide)
  have h3 : v3 = powMod z 9 := by
    change feMul v2 z = _; rw [h2]; exact feMul_powMod_right z 8
  have h4 : v4 = powMod z 11 := by
    change feMul v1 v3 = _; rw [h1, h3]; exact feMul_powMod_eq z 2 9 11 (by decide)
  have h5 : v5 = powMod z 22 := by
    change feSqr v4 = _; rw [h4]; exact feSqr_powMod_eq z 11 22 (by decide)
  have h6 : v6 = powMod z (2 ^ 5 - 1) := by
    change feMul v3 v5 = _; rw [h3, h5]; exact feMul_powMod_eq z 9 22 (2 ^ 5 - 1) (by decide)
  have h7 : v7 = powMod z (2 ^ 10 - 2 ^ 5) := by
    change feSqrN v6 5 = _; rw [h6]; exact feSqrN_powMod_eq z _ 5 _ (pow2_sub_mul 5 5 10 rfl)
  have h8 : v8 = powMod z (2 ^ 10 - 1) := by
    change feMul v7 v6 = _; rw [h7, h6]
    exact feMul_powMod_eq z _ _ _ (pow2_sub_add 10 5 (by decide))
  have h9 : v9 = powMod z (2 ^ 20 - 2 ^ 10) := by
    change feSqrN v8 10 = _; rw [h8]; exact feSqrN_powMod_eq z _ 10 _ (pow2_sub_mul 10 10 20 rfl)
  have h10 : v10 = powMod z (2 ^ 20 - 1) := by
    change feMul v9 v8 = _; rw [h9, h8]
    exact feMul_powMod_eq z _ _ _ (pow2_sub_add 20 10 (by decide))
  have h11 : v11 = powMod z (2 ^ 40 - 2 ^ 20) := by
    change feSqrN v10 20 = _; rw [h10]; exact feSqrN_powMod_eq z _ 20 _ (pow2_sub_mul 20 20 40 rfl)
  have h12 : v12 = powMod z (2 ^ 40 - 1) := by
    change feMul v11 v10 = _; rw [h11, h10]
    exact feMul_powMod_eq z _ _ _ (pow2_sub_add 40 20 (by decide))
  have h13 : v13 = powMod z (2 ^ 50 - 2 ^ 10) := by
    change feSqrN v12 10 = _; rw [h12]; exact feSqrN_powMod_eq z _ 10 _ (pow2_sub_mul 40 10 50 rfl)
  have h14 : v14 = powMod z (2 ^ 50 - 1) := by
    change feMul v13 v8 = _; rw [h13, h8]
    exact feMul_powMod_eq z _ _ _ (pow2_sub_add 50 10 (by decide))
  have h15 : v15 = powMod z (2 ^ 100 - 2 ^ 50) := by
    change feSqrN v14 50 = _; rw [h14]
    exact feSqrN_powMod_eq z _ 50 _ (pow2_sub_mul 50 50 100 rfl)
  have h16 : v16 = powMod z (2 ^ 100 - 1) := by
    change feMul v15 v14 = _; rw [h15, h14]
    exact feMul_powMod_eq z _ _ _ (pow2_sub_add 100 50 (by decide))
  have h17 : v17 = powMod z (2 ^ 200 - 2 ^ 100) := by
    change feSqrN v16 100 = _; rw [h16]
    exact feSqrN_powMod_eq z _ 100 _ (pow2_sub_mul 100 100 200 rfl)
  have h18 : v18 = powMod z (2 ^ 200 - 1) := by
    change feMul v17 v16 = _; rw [h17, h16]
    exact feMul_powMod_eq z _ _ _ (pow2_sub_add 200 100 (by decide))
  have h19 : v19 = powMod z (2 ^ 250 - 2 ^ 50) := by
    change feSqrN v18 50 = _; rw [h18]
    exact feSqrN_powMod_eq z _ 50 _ (pow2_sub_mul 200 50 250 rfl)
  have h20 : v20 = powMod z (2 ^ 250 - 1) := by
    change feMul v19 v14 = _; rw [h19, h14]
    exact feMul_powMod_eq z _ _ _ (pow2_sub_add 250 50 (by decide))
  have h21 : v21 = powMod z (2 ^ 255 - 2 ^ 5) := by
    change feSqrN v20 5 = _; rw [h20]; exact feSqrN_powMod_eq z _ 5 _ (pow2_sub_mul 250 5 255 rfl)
  rw [h21, h4]
  exact feMul_powMod_eq z _ 11 _ pow2_255_sub_32_add_11

private theorem u8_and_127 (b : UInt8) : (b &&& 127).toNat = b.toNat % 128 := by
  cases b with | ofBitVec b => revert b; decide

/-- RFC 7748 §5 byte-level `u`-coordinate decoding equals `Nat`-level `decodeUNat`. -/
theorem decodeUCoordinate_eq_decodeUNat (bs : List UInt8) (hlen : bs.length = 32) :
    decodeUCoordinate bs = decodeUNat (littleEndian bs) := by
  unfold decodeUCoordinate decodeUNat
  dsimp only []
  congr 1
  have hsplit : bs = bs.take 31 ++ [bs[31]'(by omega)] := by
    have h1 := List.take_append_drop 31 bs
    have hdrop : bs.drop 31 = [bs[31]'(by omega)] := by
      have hdl : (bs.drop 31).length = 1 := by simp [hlen]
      cases hd : bs.drop 31 with
      | nil => simp [hd] at hdl
      | cons x xs =>
        cases xs with
        | nil =>
          have hget : bs[31]'(by omega) = x := by
            have h := @List.getElem_drop UInt8 bs 31 0 (by simp [hlen])
            simpa [hd] using h.symm
          rw [hget]
        | cons _ _ => simp [hd] at hdl
    rw [← hdrop, h1]
  have htake_len : (bs.take 31).length = 31 := by simp [hlen]
  have hmap : (bs.mapIdx fun i b => if i == 31 then b &&& 127 else b) =
      bs.take 31 ++ [bs[31]'(by omega) &&& 127] := by
    apply List.ext_getElem
    · simp [hlen]
    · intro i h1 h2
      simp only [List.getElem_mapIdx]
      by_cases hi : i < 31
      · have hne : (i == 31) = false := by
          simp [beq_eq_false_iff_ne]; omega
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        rw [List.getElem_append_left (by omega), List.getElem_take]
      · have hi31 : i = 31 := by simp at h1; omega
        subst hi31
        rw [List.getElem_append_right (by omega)]
        simp [htake_len]
  rw [hmap, littleEndian_append, htake_len]
  conv => rhs; rw [hsplit, littleEndian_append, htake_len]
  have hlo : littleEndian (bs.take 31) < 2 ^ 248 := by
    have := littleEndian_lt (bs.take 31)
    rwa [htake_len] at this
  generalize littleEndian (bs.take 31) = lo at hlo ⊢
  generalize bs[31]'(by omega) = b31
  simp only [littleEndian, Nat.mul_zero, Nat.add_zero]
  rw [u8_and_127 b31, show 8 * 31 = 248 from rfl]
  have h255 : (2 : Nat) ^ 255 = 2 ^ 248 * 128 := by decide
  rw [h255]
  have hb31 : b31.toNat = 128 * (b31.toNat / 128) + b31.toNat % 128 := by omega
  have hrhs : lo + 2 ^ 248 * b31.toNat =
      (lo + 2 ^ 248 * (b31.toNat % 128)) + (2 ^ 248 * 128) * (b31.toNat / 128) := by
    calc lo + 2 ^ 248 * b31.toNat
        = lo + 2 ^ 248 * (128 * (b31.toNat / 128) + b31.toNat % 128) := by rw [← hb31]
      _ = (lo + 2 ^ 248 * (b31.toNat % 128)) + (2 ^ 248 * 128) * (b31.toNat / 128) := by
          rw [Nat.mul_add, ← Nat.mul_assoc]; ac_rfl
  have hmod128 : b31.toNat % 128 < 128 := Nat.mod_lt _ (by decide)
  have hle : b31.toNat % 128 ≤ 127 := by omega
  have hmul : 2 ^ 248 * (b31.toNat % 128) ≤ 2 ^ 248 * 127 := Nat.mul_le_mul_left _ hle
  have hstep : 2 ^ 248 + 2 ^ 248 * 127 = 2 ^ 248 * 128 := by
    rw [show 128 = 1 + 127 from rfl, Nat.mul_add, Nat.mul_one]
  have hlt : lo + 2 ^ 248 * (b31.toNat % 128) < 2 ^ 248 * 128 :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_right hlo _)
      (Nat.le_trans (Nat.add_le_add_left hmul _) (Nat.le_of_eq hstep))
  rw [hrhs, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

private theorem u8_and_248 (b : UInt8) : (b &&& 248).toNat = (b.toNat / 8) * 8 := by
  cases b with | ofBitVec b => revert b; decide

private theorem u8_and_127_or_64 (b : UInt8) :
    ((b &&& 127) ||| 64).toNat = b.toNat % 64 + 64 := by
  cases b with | ofBitVec b => revert b; decide

/-- RFC 7748 §5 byte-level scalar clamping equals `Nat`-level `clampScalarNat`. -/
theorem littleEndian_clampScalarBytes (bs : List UInt8) (hlen : bs.length = 32) :
    littleEndian (clampScalarBytes bs) = clampScalarNat (littleEndian bs) := by
  unfold clampScalarBytes clampScalarNat
  have hsplit : bs = bs[0]'(by omega) :: (bs.drop 1).take 30 ++ [bs[31]'(by omega)] := by
    apply List.ext_getElem
    · simp [hlen]
    · intro i h1 h2
      cases i with
      | zero => simp
      | succ j =>
        by_cases hj : j < 30
        · simp only [List.cons_append, List.getElem_cons_succ]
          rw [List.getElem_append_left (by simp [hlen]; omega), List.getElem_take,
            List.getElem_drop]
          congr 1; omega
        · have hj30 : j = 30 := by simp [hlen] at h1; omega
          subst hj30
          simp only [List.cons_append, List.getElem_cons_succ]
          rw [List.getElem_append_right (by simp [hlen])]
          simp [hlen]
  let mid := (bs.drop 1).take 30
  have hmid_len : mid.length = 30 := by simp [mid, hlen]
  let b0 := bs[0]'(by omega)
  let b31 := bs[31]'(by omega)
  have hmap : (bs.mapIdx fun i b =>
      if i == 0 then b &&& 248 else if i == 31 then (b &&& 127) ||| 64 else b) =
      (b0 &&& 248) :: mid ++ [(b31 &&& 127) ||| 64] := by
    apply List.ext_getElem
    · simp [hlen, hmid_len]
    · intro i h1 h2
      simp only [List.getElem_mapIdx]
      cases i with
      | zero => simp [b0]
      | succ j =>
        by_cases hj : j < 30
        · have hne0 : (j + 1 == 0) = false := by simp
          have hne : (j + 1 == 31) = false := by simp [beq_eq_false_iff_ne]; omega
          simp only [hne0, hne, Bool.false_eq_true, ↓reduceIte,
            List.cons_append, List.getElem_cons_succ]
          rw [List.getElem_append_left (by omega)]
          simp [mid]
        · have hj30 : j = 30 := by simp [hlen] at h1; omega
          subst hj30
          simp only [List.cons_append, List.getElem_cons_succ]
          rw [List.getElem_append_right (by omega)]
          simp [hmid_len, b31]
  rw [hmap]
  conv => rhs; rw [hsplit]
  have hle_shape : ∀ (x y : UInt8),
      littleEndian (x :: mid ++ [y]) =
        x.toNat + 256 * littleEndian mid + 2 ^ 248 * y.toNat := by
    intro x y
    rw [List.cons_append, littleEndian, littleEndian_append, hmid_len]
    simp only [littleEndian, Nat.mul_zero, Nat.add_zero]
    rw [Nat.mul_add, ← Nat.mul_assoc]
    have hpow : 256 * 2 ^ (8 * 30) = 2 ^ 248 := by decide
    rw [hpow, Nat.add_assoc]
  rw [hle_shape, hle_shape]
  rw [u8_and_248 b0, u8_and_127_or_64 b31]
  have hb0_lt : b0.toNat < 256 := b0.toFin.isLt
  have hmid_lt : littleEndian mid < 2 ^ 240 := by
    have := littleEndian_lt mid; rwa [hmid_len] at this
  generalize littleEndian mid = M at hmid_lt ⊢
  have h254 : (2 : Nat) ^ 254 = 2 ^ 248 * 64 := by decide
  have hmod254 : (b0.toNat + 256 * M + 2 ^ 248 * b31.toNat) % 2 ^ 254 =
      b0.toNat + 256 * M + 2 ^ 248 * (b31.toNat % 64) := by
    have hlow : b0.toNat + 256 * M < 2 ^ 248 := by
      have : 256 * 2 ^ 240 = 2 ^ 248 := by decide
      omega
    have hb31_eq : b31.toNat = 64 * (b31.toNat / 64) + b31.toNat % 64 := by omega
    have hrw : b0.toNat + 256 * M + 2 ^ 248 * b31.toNat =
        (b0.toNat + 256 * M + 2 ^ 248 * (b31.toNat % 64)) +
          2 ^ 254 * (b31.toNat / 64) := by
      rw [h254]
      calc b0.toNat + 256 * M + 2 ^ 248 * b31.toNat
          = b0.toNat + 256 * M + 2 ^ 248 * (64 * (b31.toNat / 64) + b31.toNat % 64) := by
              rw [← hb31_eq]
        _ = (b0.toNat + 256 * M + 2 ^ 248 * (b31.toNat % 64)) +
              (2 ^ 248 * 64) * (b31.toNat / 64) := by
              rw [Nat.mul_add, ← Nat.mul_assoc]; ac_rfl
    rw [hrw, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt]
    have hlt64 : b31.toNat % 64 ≤ 63 := by omega
    have hmul : 2 ^ 248 * (b31.toNat % 64) ≤ 2 ^ 248 * 63 := Nat.mul_le_mul_left _ hlt64
    have hstep : 2 ^ 248 + 2 ^ 248 * 63 = 2 ^ 254 := by decide
    omega
  rw [hmod254]
  have h8 : 2 ^ 248 = 8 * 2 ^ 245 := by decide
  have hdiv : (b0.toNat + 256 * M + 2 ^ 248 * (b31.toNat % 64)) / 8 =
      b0.toNat / 8 + 32 * M + 2 ^ 245 * (b31.toNat % 64) := by
    rw [h8, show 256 * M = 8 * (32 * M) by omega,
      show 8 * 2 ^ 245 * (b31.toNat % 64) = 8 * (2 ^ 245 * (b31.toNat % 64)) by ac_rfl,
      Nat.add_assoc, ← Nat.mul_add, Nat.add_mul_div_left _ _ (by decide)]
    omega
  rw [hdiv]
  have hmul8 : (b0.toNat / 8 + 32 * M + 2 ^ 245 * (b31.toNat % 64)) * 8 =
      (b0.toNat / 8) * 8 + 256 * M + 2 ^ 248 * (b31.toNat % 64) := by
    rw [Nat.add_mul, Nat.add_mul, show 32 * M * 8 = 256 * M by omega,
      show 2 ^ 245 * (b31.toNat % 64) * 8 = (8 * 2 ^ 245) * (b31.toNat % 64) by ac_rfl, ← h8]
  rw [hmul8, Nat.mul_add, ← h254]
  ac_rfl

/-! ## 5. Kernel-Verified Official RFC 7748 §5.2 & §6.1 Test Vectors -/

section TestVectors

theorem rfc7748_spec_v1 : x25519Spec rfc7748_v1_scalar rfc7748_v1_u = rfc7748_v1_out := by
  t_kernel_rfl

theorem rfc7748_spec_v2 : x25519Spec rfc7748_v2_scalar rfc7748_v2_u = rfc7748_v2_out := by
  t_kernel_rfl

theorem rfc7748_spec_iter1 :
    x25519Iter 1 rfc7748_base9 rfc7748_base9 = rfc7748_iter1_out := by
  t_kernel_rfl

theorem rfc7748_spec_alice_pub :
    x25519Spec rfc7748_alice_priv rfc7748_base9 = rfc7748_alice_pub := by
  t_kernel_rfl

theorem rfc7748_spec_bob_pub :
    x25519Spec rfc7748_bob_priv rfc7748_base9 = rfc7748_bob_pub := by
  t_kernel_rfl

theorem rfc7748_spec_dh_alice :
    x25519Spec rfc7748_alice_priv rfc7748_bob_pub = rfc7748_shared_secret := by
  t_kernel_rfl

theorem rfc7748_spec_dh_bob :
    x25519Spec rfc7748_bob_priv rfc7748_alice_pub = rfc7748_shared_secret := by
  t_kernel_rfl

end TestVectors

end

end LeanQbe.T.Examples.Crypto.X25519
