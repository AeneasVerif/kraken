/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.FiatCrypto.P256Ecc.CurveMath
public import LeanQbe.T.Examples.BoringSsl.Ref.Base
public import LeanQbe.T.Examples.BoringSsl.Ref.Der

/-!
# Pure ECDSA-P256, Canonical DER `ECDSA_SIG`, X.509 P-256, & RFC 8446 `0x0403` Reference
(`BoringSsl.Ref.EcdsaP256`)

Layer-A pure mathematical and wire-format specification (`[P-Ref]` clean: `0` theorems/tactics,
`0` `meta import`, `0` `Kraken`/`Frontend.C0`/`T.Logic`/`Src`/`Spec`/`Proof` imports)
mirroring pinned upstream BoringSSL (`22d599422c6e4274dd252b4cfebfbe98b529cef2`):
- `crypto/fipsmodule/ecdsa/ecdsa.cc.inc` (`digest_to_scalar`, `ecdsa_verify_fixed_no_self_test`,
  `ecdsa_sign_impl`, `ecdsa_sign_fixed`)
- `crypto/fipsmodule/ec/p256-nistz.cc.inc` (`ecp_nistz256_inv0_mod_ord`,
  `ecp_nistz256_cmp_x_coordinate`)
- `crypto/fipsmodule/ec/builtin_curves.h` (`kP256Order`, `kP256OrderN0`, `kP256OrderRR`)
- `crypto/ecdsa/ecdsa_asn1.cc` & `crypto/bn/bn_asn1.cc` (strict canonical DER
  `SEQUENCE { INTEGER r, INTEGER s }`, `ECDSA_SIG_max_len(32) = 72`)
- `crypto/evp/p_ec.cc` & `crypto/x509/algorithm.cc` (RFC 5480 `id-ecPublicKey` + `prime256v1`
  SPKI and RFC 5758 `ecdsa-with-SHA256` OID `1.2.840.10045.4.3.2`)
- `ssl/tls13_both.cc` (RFC 8446 §4.4.3 `0x0403` `ecdsa_secp256r1_sha256` `CertificateVerify`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BoringSsl.Ref

@[expose] public section

open LeanQbe.T.Examples.FiatCrypto.Kit.SatLimbMath
open LeanQbe.T.Examples.FiatCrypto.P256Ecc

/-! ## 1. NIST P-256 Subgroup Order `n256` & Montgomery Constants (`builtin_curves.h:93-110`) -/

/-- Exact NIST P-256 subgroup order `n` (`CurveMath.n256`, `builtin_curves.h:99-101`). -/
abbrev ecdsaP256Order : Nat := n256

/-- Montgomery radix `R = 2^256`. -/
def n256R : Nat := 2 ^ 256

/-- Montgomery constant `-n256⁻¹ mod 2^64` (`kP256OrderN0`, `builtin_curves.h:94`). -/
def n256MontN0 : Nat := 0xccd1c8aaee00bc4f

/-- Montgomery representation of `1` modulo `n256`: `R mod n256`. -/
def n256RMod : Nat :=
  0x00000000ffffffff00000000000000004319055258e8617b0c46353d039cdaaf

/-- Montgomery conversion factor `R² mod n256` (`kP256OrderRR`, `builtin_curves.h:108-110`). -/
def n256R2 : Nat :=
  0x66e12d94f3d956202845b2392b6bec594699799c49bd6fa683244c95be79eea2

/-- Exact modular inverse `R⁻¹ mod n256 = (2^256)⁻¹ mod n256`. -/
def n256RInv : Nat :=
  0x60d066334905c1e907f8b6041e607725badef3e243566fafce1bc8f79c197c79

/-- Little-endian `4×64`-bit limbs of `n256` (`kP256Order`). -/
def n256Limbs : List Nat :=
  [0xf3b9cac2fc632551, 0xbce6faada7179e84, 0xffffffffffffffff, 0xffffffff00000000]

/-- Little-endian `4×64`-bit limbs of `R² mod n256` (`kP256OrderRR`). -/
def n256R2Limbs : List Nat :=
  [0x83244c95be79eea2, 0x4699799c49bd6fa6, 0x2845b2392b6bec59, 0x66e12d94f3d95620]

/-- Fixed-width ECDSA-P256 `(r || s)` byte length (`2 * 32 = 64`). -/
def ecdsaP256FixedLen : Nat := 64

/-- Maximum canonical DER `SEQUENCE { INTEGER r, INTEGER s }` byte length (`ECDSA_SIG_max_len`). -/
def ecdsaP256MaxDerLen : Nat := 72

/-- Maximum RFC 6979 / BoringSSL nonce retry iterations (`kMaxIterations`, `ecdsa.cc.inc:258`). -/
def ecdsaMaxSignIters : Nat := 32

/-! ## 2. Scalar Field Arithmetic Modulo `n256`, 4-Limb CIOS, & Brian Smith Addition Chain -/

/-- Valid nonzero NIST P-256 scalar predicate: `1 ≤ d < n256` (FIPS 186-4). -/
def ordScalarValid (d : Nat) : Bool :=
  decide (1 ≤ d ∧ d < n256)

/-- Canonical scalar addition `(a + b) mod n256`. -/
def ordAdd (a b : Nat) : Nat := (a + b) % n256

/-- Canonical scalar subtraction `(a - b) mod n256`. -/
def ordSub (a b : Nat) : Nat := (a % n256 + (n256 - b % n256)) % n256

/-- Canonical scalar multiplication `(a * b) mod n256`. -/
def ordMul (a b : Nat) : Nat := (a * b) % n256

/-- Canonical scalar squaring `(a * a) mod n256`. -/
def ordSqr (a : Nat) : Nat := (a * a) % n256

/-- Iterated scalar squaring `a^(2^k) mod n256`. -/
def ordSqrN : Nat → Nat → Nat
  | a, 0 => a % n256
  | a, k + 1 => ordSqrN (ordSqr a) k

/-- Fermat scalar inversion `a^(n256 - 2) mod n256` (`0 ↦ 0`). -/
def ordInv (a : Nat) : Nat := (a ^ (n256 - 2)) % n256

/-- Map standard scalar into Montgomery domain modulo `n256`: `(a * R) mod n256`. -/
def ordToMont (a : Nat) : Nat := (a * n256R) % n256

/-- Map Montgomery scalar back to standard domain modulo `n256`: `(a * R⁻¹) mod n256`. -/
def ordFromMont (a : Nat) : Nat := (a * n256RInv) % n256

/-- Canonical Montgomery multiplication modulo `n256`: `(a * b * R⁻¹) mod n256`. -/
def ordMontMul (a b : Nat) : Nat := (a * b * n256RInv) % n256

/-- Canonical Montgomery squaring modulo `n256`: `(a * a * R⁻¹) mod n256`. -/
def ordMontSqr (a : Nat) : Nat := (a * a * n256RInv) % n256

/-- Iterated Montgomery squaring modulo `n256`. -/
def ordMontSqrN : Nat → Nat → Nat
  | a, 0 => a % n256
  | a, k + 1 => ordMontSqrN (ordMontSqr a) k

/-- Branchless `5 -> 4`-limb conditional subtraction of `n256` (`ecdsa_ord_cond_sub5`). -/
def ordCondSub5 (u : List Nat) : List Nat :=
  let u0 := limb u 0; let u1 := limb u 1; let u2 := limb u 2; let u3 := limb u 3
  let u4 := limb u 4
  let (d, w3) := sub4 [u0, u1, u2, u3] n256Limbs
  let (_, w4) := subBorrow64 w3 u4 0
  select4 w4 d [u0, u1, u2, u3]

/-- Branchless single-reduction `a mod n256` for `a < 2^256` (`ecdsa_ord_reduce_once`). -/
def ordReduceOnceLimbs (a : List Nat) : List Nat :=
  ordCondSub5 [limb a 0, limb a 1, limb a 2, limb a 3, 0]

/-- Branchless `4`-limb modular addition `(a + b) mod n256` (`ecdsa_ord_add`). -/
def ordAddLimbs (a b : List Nat) : List Nat :=
  let (s, c) := add4 a b
  ordCondSub5 [limb s 0, limb s 1, limb s 2, limb s 3, c]

/-- `5 -> 6`-limb multiply-accumulate `acc + ai * b` matching inner loop 1 of
`ecdsa_ord_mul_mont`. -/
def ordAddMulLimb5 (acc : List Nat) (ai : Nat) (b : List Nat) : List Nat :=
  let row := mulRowAcc4 (limb b 0) (limb b 1) (limb b 2) (limb b 3) ai
    (limb acc 0) (limb acc 1) (limb acc 2) (limb acc 3)
  let (u4, u5) := addCarry64 0 (limb acc 4) (limb row 4)
  [limb row 0, limb row 1, limb row 2, limb row 3, u4, u5]

/-- Single `64`-bit Montgomery reduction step modulo `n256` (`6 -> 5` limbs) matching inner
loop 2 of `ecdsa_ord_mul_mont`. -/
def ordMontStep6 (u : List Nat) : List Nat :=
  let m := (limb u 0 * n256MontN0) % (2 ^ 64)
  let row := mulRowAcc4
    (limb n256Limbs 0) (limb n256Limbs 1) (limb n256Limbs 2) (limb n256Limbs 3) m
    (limb u 0) (limb u 1) (limb u 2) (limb u 3)
  let (r3, ch) := addCarry64 0 (limb u 4) (limb row 4)
  [limb row 1, limb row 2, limb row 3, r3, limb u 5 + ch]

/-- Single `64`-bit CIOS multiply-accumulate + Montgomery reduction step modulo `n256`
matching one outer `i`-iteration of `ecdsa_ord_mul_mont` (`t[0..4]` -> `t'[0..4]`). -/
def ordCiosStep (acc : List Nat) (ai : Nat) (b : List Nat) : List Nat :=
  ordMontStep6 (ordAddMulLimb5 acc ai b)

/-- `4`-step CIOS word-by-word Montgomery multiplication modulo `n256` matching
`ecdsa_ord_mul_mont` step-for-step. -/
def ordCiosMul (a b : List Nat) : List Nat :=
  let t0 := [0, 0, 0, 0, 0]
  let t1 := ordCiosStep t0 (limb a 0) b
  let t2 := ordCiosStep t1 (limb a 1) b
  let t3 := ordCiosStep t2 (limb a 2) b
  let t4 := ordCiosStep t3 (limb a 3) b
  ordCondSub5 t4

/-- Exact 27-step Brian Smith addition chain `(shift, tblIdx)` matching upstream BoringSSL
`ecp_nistz256_inv0_mod_ord` (`crypto/fipsmodule/ec/p256-nistz.cc.inc:649-657`). -/
def kOrdInvChain : List (Nat × Nat) :=
  [ (32, 13), (6, 9), (5, 4), (4, 2), (5, 6), (5, 7), (4, 3), (3, 3), (3, 3),
    (5, 4), (9, 9), (6, 6), (2, 0), (5, 0), (6, 6), (5, 4), (4, 4), (5, 4),
    (5, 3), (3, 2), (10, 9), (2, 2), (5, 2), (5, 2), (3, 0), (7, 7), (6, 6) ]

/-- Generic Brian Smith 27-step addition chain parameterized by `(mul, sqr, sqrN)`. -/
def ordChainEval (mul : Nat → Nat → Nat) (sqr : Nat → Nat) (sqrN : Nat → Nat → Nat)
    (t0 : Nat) : Nat :=
  let t1 := sqr t0
  let t2 := mul t0 t1
  let t3 := mul t2 t1
  let t4 := mul t3 t1
  let t5 := sqr t3
  let t6 := mul t5 t3
  let t7 := mul (sqr t5) t0
  let t8 := sqr t7
  let t9 := mul t8 t3
  let t10 := mul t8 t7
  let t11 := mul (sqrN t10 2) t2
  let t12 := mul (sqrN t11 8) t11
  let t13 := mul (sqrN t12 16) t12
  let tbl : Array Nat := #[t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13]
  let acc0 := mul (sqrN t13 64) t13
  kOrdInvChain.foldl (fun acc (sh, idx) => mul (sqrN acc sh) (tbl.getD idx 0)) acc0

/-- Standard-domain Brian Smith addition chain for `a^(n256 - 2) mod n256`. -/
def ordInvChain (a : Nat) : Nat :=
  ordChainEval ordMul ordSqr ordSqrN (a % n256)

/-- Montgomery-domain Brian Smith addition chain matching `ecdsa_ord_inv0_mont` step-for-step.
For normal-domain `a`, returns `a^(n256 - 2) * R² mod n256` (`0 ↦ 0`), so
`ordFromMont (ordMontInvChain a) = a⁻¹ * R mod n256` (`ecdsa.cc.inc:165-166`). -/
def ordMontInvChain (a : Nat) : Nat :=
  ordChainEval ordMontMul ordMontSqr ordMontSqrN (a % n256)

/-! ## 3. Big-Endian Byte Codecs, SEC1 P-256 Public Key Codec, & `digestToScalarP256` -/

/-- Big-endian natural number interpretation of an arbitrary byte list. -/
def ecdsaBeToNat (bs : List UInt8) : Nat :=
  bs.foldl (fun acc b => acc * 256 + b.toNat) 0

/-- Big-endian fixed `len`-byte encoding of `n mod 2^(8 * len)`. -/
def ecdsaNatToBeAux : Nat → Nat → List UInt8 → List UInt8
  | 0, _, acc => acc
  | k + 1, n, acc => ecdsaNatToBeAux k (n / 256) (UInt8.ofNat (n % 256) :: acc)

/-- Canonical 32-byte big-endian encoding of `n mod 2^256`. -/
def ecdsaNatToBe32 (n : Nat) : List UInt8 :=
  ecdsaNatToBeAux 32 n []

/-- Decidable affine NIST P-256 curve-membership predicate (`x, y < p256` and
`y² ≡ x³ - 3x + b (mod p256)`), rejecting `(0, 0)` and out-of-field coordinates. -/
def ecdsaP256OnCurveB (x y : Nat) : Bool :=
  decide (x < p256 ∧ y < p256 ∧
    fpSqr y = fpAdd (fpAdd (fpMul (fpSqr x) x) (fpMul a256 x)) b256)

/-- Strict SEC1 uncompressed P-256 public key decoder (`0x04 || BE32(x) || BE32(y)`),
rejecting wrong length, compressed tags (`0x02`/`0x03`), infinity (`0x00`), `(0, 0)`,
out-of-range coordinates `≥ p256`, and off-curve points (`oct.cc.inc:99-174`). -/
def ecdsaP256DecodePubSec1 (bs : List UInt8) : Option (Nat × Nat) :=
  if bs.length == 65 && bs[0]? == some 0x04 then
    let x := ecdsaBeToNat ((bs.drop 1).take 32)
    let y := ecdsaBeToNat (bs.drop 33)
    if ecdsaP256OnCurveB x y then some (x, y) else none
  else none

/-- Canonical 65-byte SEC1 uncompressed P-256 public key encoder `0x04 || BE32(x) || BE32(y)`. -/
def ecdsaP256EncodePubSec1 (x y : Nat) : List UInt8 :=
  0x04 :: ecdsaNatToBe32 x ++ ecdsaNatToBe32 y

/-- FIPS 186-4 §4.1.3 / BoringSSL `digest_to_scalar` (`ecdsa.cc.inc:36-60`) specialized to
NIST P-256 (`num_bits(n256) = 256`, `num_bytes = 32`): truncates `> 32`-byte digests to their
leftmost `32` bytes, interprets big-endian, and reduces modulo `n256`. -/
def digestToScalarP256 (digest : List UInt8) : Nat :=
  ecdsaBeToNat (digest.take 32) % n256

/-! ## 4. FIPS 186-4 / SEC 1 ECDSA-P256 Core Verification & Explicit-Nonce Signing -/

/-- Lift affine `(x, y)` to standard-domain Jacobian coordinates (`CurveMath.JacPt`). -/
def ecdsaJacOfAff (x y : Nat) : JacPt :=
  ⟨x % p256, y % p256, if x % p256 = 0 ∧ y % p256 = 0 then 0 else 1⟩

/-- Standard-domain 256-bit NIST P-256 Jacobian scalar multiplication `k * P` reusing
`FiatCrypto.P256Ecc.CurveMath.jacScalarMulLoop`. -/
def ecdsaJacScalarMul (k : Nat) (P : JacPt) : JacPt :=
  jacScalarMulLoop k P 256 JacPt.inf

/-- Inversion-free Montgomery-domain Jacobian x-coordinate check modulo `n256` matching
`ecp_nistz256_cmp_x_coordinate` (`p256-nistz.cc.inc:684-720`). -/
def ecdsaCmpXCoordMont (P : JacPt) (r : Nat) : Bool :=
  if P.Z % p256 == 0 then false
  else
    let z2 := montSqr P.Z
    let rz2 := montMul r z2
    let xStd := montMul P.X 1
    if rz2 == xStd then true
    else if r + n256 < p256 then montMul (r + n256) z2 == xStd
    else false

/-- Pure FIPS 186-4 §4.1.4 / BoringSSL `ecdsa_verify_fixed_no_self_test` (`ecdsa.cc.inc:62-110`):
given 65-byte SEC1 uncompressed public key `pubSec1`, 32-byte digest `digest32`, and 64-byte
big-endian signature `r || s`, checks:
1. `pubSec1` decodes to a valid on-curve P-256 point `Q = (qx, qy)`;
2. `1 ≤ r < n256` and `1 ≤ s < n256`;
3. `u1 = (digestToScalarP256 digest32) * s⁻¹ mod n256`, `u2 = r * s⁻¹ mod n256`;
4. `P = u1 * G + u2 * Q` is NOT the point at infinity (`P.Z % p256 ≠ 0`);
5. `(jacToAffPair P).1 mod n256 = r`. -/
def ecdsaP256VerifyFixed (pubSec1 digest32 sigRs64 : List UInt8) : Bool :=
  if digest32.length != 32 || sigRs64.length != 64 then false
  else match ecdsaP256DecodePubSec1 pubSec1 with
  | none => false
  | some (qx, qy) =>
    let r := ecdsaBeToNat (sigRs64.take 32)
    let s := ecdsaBeToNat (sigRs64.drop 32)
    if !ordScalarValid r || !ordScalarValid s then false
    else
      let e := digestToScalarP256 digest32
      let sInv := ordInvChain s
      let u1 := ordMul e sInv
      let u2 := ordMul r sInv
      let p1 := ecdsaJacScalarMul u1 (ecdsaJacOfAff Gx Gy)
      let p2 := ecdsaJacScalarMul u2 (ecdsaJacOfAff qx qy)
      let sum := jacAdd p1 p2
      if sum.Z % p256 == 0 then false
      else (jacToAffPair sum).1 % n256 == r

/-- Pure FIPS 186-4 §4.1.3 / BoringSSL `ecdsa_sign_impl` (`ecdsa.cc.inc:120-182`):
given 32-byte BE private key `privBe32`, 32-byte digest `digest32`, and 32-byte BE nonce
`nonceBe32`, returns `some (BE32(r) || BE32(s))` iff `1 ≤ d < n256`, `1 ≤ k < n256`,
`R = k * G ≠ O`, `r = Rx mod n256 ≠ 0`, and `s = k⁻¹ * (e + d * r) mod n256 ≠ 0`. -/
def ecdsaP256SignFixedWithNonce (privBe32 digest32 nonceBe32 : List UInt8) :
    Option (List UInt8) :=
  if privBe32.length != 32 || digest32.length != 32 || nonceBe32.length != 32 then none
  else
    let d := ecdsaBeToNat privBe32
    let k := ecdsaBeToNat nonceBe32
    if !ordScalarValid d || !ordScalarValid k then none
    else
      let rPt := ecdsaJacScalarMul k (ecdsaJacOfAff Gx Gy)
      if rPt.Z % p256 == 0 then none
      else
        let r := (jacToAffPair rPt).1 % n256
        if !ordScalarValid r then none
        else
          let e := digestToScalarP256 digest32
          let s := ordMul (ordInvChain k) (ordAdd e (ordMul d r))
          if !ordScalarValid s then none
          else some (ecdsaNatToBe32 r ++ ecdsaNatToBe32 s)

/-! ## 5. Strict Canonical ASN.1 DER `SEQUENCE { INTEGER r, INTEGER s }` Codec & RFC 6979 -/

/-- Strip leading `0x00` bytes from a non-empty big-endian magnitude byte list, preserving at
least one byte. -/
def stripLeadingZeros : List UInt8 → List UInt8
  | [] => [0]
  | [b] => [b]
  | 0 :: rest => stripLeadingZeros rest
  | bs => bs

/-- Canonical ASN.1 DER encoding of a positive 32-byte big-endian scalar as `INTEGER` (`0x02`)
matching `BN_marshal_asn1` (`bn_asn1.cc:38-57`). -/
def ecdsaDerEncodeInt32 (be32 : List UInt8) : List UInt8 :=
  let mag := stripLeadingZeros be32
  let body :=
    match mag with
    | b0 :: _ => if (b0 &&& 0x80) != 0 then 0x00 :: mag else mag
    | [] => [0x00]
  0x02 :: UInt8.ofNat body.length :: body

/-- Canonical ASN.1 DER encoder for P-256 `ECDSA_SIG` (`SEQUENCE { INTEGER r, INTEGER s }`),
requiring `1 ≤ r < n256` and `1 ≤ s < n256` and producing `8..72` bytes
(`ecdsa_asn1.cc:271-280`, `ECDSA_SIG_max_len(32) = 72`). -/
def ecdsaDerEncodeSig (rs64 : List UInt8) : Option (List UInt8) :=
  if rs64.length != 64 then none
  else
    let rBs := rs64.take 32
    let sBs := rs64.drop 32
    if !ordScalarValid (ecdsaBeToNat rBs) || !ordScalarValid (ecdsaBeToNat sBs) then none
    else
      let body := ecdsaDerEncodeInt32 rBs ++ ecdsaDerEncodeInt32 sBs
      some (0x30 :: UInt8.ofNat body.length :: body)

/-- Strict canonical ASN.1 DER parser for one positive non-zero `INTEGER` fitting in `≤ 32` bytes
(`BN_parse_asn1_unsigned`, `bn_asn1.cc:21-36`, rejecting negative values, zero, indefinite /
non-minimal lengths, and redundant leading `0x00`). Returns `(be32, remaining)`. -/
def ecdsaDerParseInt32 (bs : List UInt8) : Option (List UInt8 × List UInt8) :=
  match bs with
  | 0x02 :: len0 :: rest =>
    let ilen := len0.toNat
    if ilen == 0 || ilen ≥ 0x80 || ilen > 33 || rest.length < ilen then none
    else
      let val := rest.take ilen
      let rem := rest.drop ilen
      match val with
      | [] => none
      | [0x00] => none
      | b0 :: tl =>
        if (b0 &&& 0x80) != 0 then none
        else if b0 == 0x00 then
          match tl with
          | b1 :: _ =>
            if (b1 &&& 0x80) == 0 || tl.length > 32 then none
            else some (List.replicate (32 - tl.length) 0 ++ tl, rem)
          | [] => none
        else if val.length > 32 then none
        else some (List.replicate (32 - val.length) 0 ++ val, rem)
  | _ => none

/-- Strict canonical ASN.1 DER decoder for P-256 `SEQUENCE { INTEGER r, INTEGER s }`
(`ECDSA_SIG_from_bytes`, `ecdsa_asn1.cc:111-141,259-269`), enforcing exact byte length `8..72`,
short-form definite length `< 0x80`, zero trailing bytes, canonical integers, and
`1 ≤ r, s < n256`. Returns 64-byte `BE32(r) || BE32(s)`. -/
def ecdsaDerDecodeSig (der : List UInt8) : Option (List UInt8) :=
  if der.length < 8 || der.length > ecdsaP256MaxDerLen then none
  else match der with
  | 0x30 :: slen :: body =>
    if slen.toNat ≥ 0x80 || body.length != slen.toNat then none
    else match ecdsaDerParseInt32 body with
    | none => none
    | some (rBe32, afterR) =>
      match ecdsaDerParseInt32 afterR with
      | some (sBe32, []) =>
        if ordScalarValid (ecdsaBeToNat rBe32) && ordScalarValid (ecdsaBeToNat sBe32) then
          some (rBe32 ++ sBe32)
        else none
      | _ => none
  | _ => none

/-- Hash-parameterized ECDSA-P256 DER verification (`bssl_ecdsa_verify_p256_sha256` when
`hashFn = sha256Digest`). -/
def ecdsaP256VerifyDerWithHash (hashFn : List UInt8 → List UInt8)
    (pubSec1 msg sigDer : List UInt8) : Bool :=
  match ecdsaDerDecodeSig sigDer with
  | none => false
  | some rs64 => ecdsaP256VerifyFixed pubSec1 (hashFn msg) rs64

/-- Hash-parameterized explicit-nonce ECDSA-P256 DER signing (`bssl_ecdsa_sign_p256_sha256_nonce`
when `hashFn = sha256Digest`). -/
def ecdsaP256SignDerNonceWithHash (hashFn : List UInt8 → List UInt8)
    (privBe32 msg nonceBe32 : List UInt8) : Option (List UInt8) :=
  match ecdsaP256SignFixedWithNonce privBe32 (hashFn msg) nonceBe32 with
  | none => none
  | some rs64 => ecdsaDerEncodeSig rs64

/-- RFC 6979 §3.2(h) bounded candidate loop (`≤ 32` iterations) parameterized by `hmacFn`. -/
def rfc6979P256SignLoop (hmacFn : List UInt8 → List UInt8 → List UInt8)
    (privBe32 digest32 : List UInt8) : Nat → List UInt8 → List UInt8 → Option (List UInt8)
  | 0, _, _ => none
  | fuel + 1, k, v =>
    let v1 := hmacFn k v
    match ecdsaP256SignFixedWithNonce privBe32 digest32 v1 with
    | some rs64 => ecdsaDerEncodeSig rs64
    | none =>
      let k2 := hmacFn k (v1 ++ [0x00])
      let v2 := hmacFn k2 v1
      rfc6979P256SignLoop hmacFn privBe32 digest32 fuel k2 v2

/-- RFC 6979 §3.2 deterministic (and §3.6 optional 32-byte `entropy?` hedged) ECDSA-P256 DER
signing parameterized by `(hashFn, hmacFn)` (`bssl_ecdsa_sign_p256_sha256` when instantiated
with SHA-256 / HMAC-SHA256). -/
def ecdsaP256SignDerWithHmac (hashFn : List UInt8 → List UInt8)
    (hmacFn : List UInt8 → List UInt8 → List UInt8)
    (privBe32 msg : List UInt8) (entropy? : Option (List UInt8)) : Option (List UInt8) :=
  if privBe32.length != 32 || !ordScalarValid (ecdsaBeToNat privBe32) then none
  else
    let entTail :=
      match entropy? with
      | none => []
      | some e => if e.length == 32 then e else []
    let validEnt :=
      match entropy? with
      | none => true
      | some e => e.length == 32
    if !validEnt then none
    else
      let digest32 := hashFn msg
      let h1Be := ecdsaNatToBe32 (digestToScalarP256 digest32)
      let v0 := List.replicate 32 0x01
      let k0 := List.replicate 32 0x00
      let k1 := hmacFn k0 (v0 ++ [0x00] ++ privBe32 ++ h1Be ++ entTail)
      let v1 := hmacFn k1 v0
      let k2 := hmacFn k1 (v1 ++ [0x01] ++ privBe32 ++ h1Be ++ entTail)
      let v2 := hmacFn k2 v1
      rfc6979P256SignLoop hmacFn privBe32 digest32 ecdsaMaxSignIters k2 v2

/-! ## 6. X.509 `ecdsa-with-SHA256` & P-256 SPKI DER Specifications (RFC 5480 / RFC 5758) -/

/-- OID `1.2.840.10045.2.1` (`id-ecPublicKey`, RFC 5480 §2.1.1). -/
def kOidEcPublicKey : List UInt8 := [0x2a, 0x86, 0x48, 0xce, 0x3d, 0x02, 0x01]

/-- OID `1.2.840.10045.3.1.7` (`prime256v1` / `secp256r1`, RFC 5480 §2.1.1.1). -/
def kOidPrime256v1 : List UInt8 := [0x2a, 0x86, 0x48, 0xce, 0x3d, 0x03, 0x01, 0x07]

/-- OID `1.2.840.10045.4.3.2` (`ecdsa-with-SHA256`, RFC 5758 §3.2). -/
def kOidEcdsaWithSha256 : List UInt8 := [0x2a, 0x86, 0x48, 0xce, 0x3d, 0x04, 0x03, 0x02]

/-- Check DER AlgorithmIdentifier contents for `ecdsa-with-SHA256` (`1.2.840.10045.4.3.2`) with
absent parameters (RFC 5758 §3.2, matching `bssl_x509_is_ecdsa_sha256_alg_seq`). -/
def isEcdsaSha256AlgSeq (alg : List UInt8) : Bool :=
  match derGetTlv alg 0x06 with
  | some (oid, []) => oid == kOidEcdsaWithSha256
  | _ => false

/-- Check DER SubjectPublicKeyInfo AlgorithmIdentifier contents for `id-ecPublicKey` +
namedCurve `prime256v1` (`secp256r1`, RFC 5480 §2.1.1,
matching `bssl_x509_is_p256_spki_alg_seq`). -/
def isP256SpkiAlgSeq (alg : List UInt8) : Bool :=
  match derGetTlv alg 0x06 with
  | some (oid1, rest1) =>
    if oid1 != kOidEcPublicKey then false
    else match derGetTlv rest1 0x06 with
    | some (oid2, []) => oid2 == kOidPrime256v1
    | _ => false
  | _ => false

/-- Extracted X.509 v3 ECDSA-P256 certificate fields (`tbsOff`, `tbsLen`, `sigDer`, `pub65`). -/
structure ExtractedP256Cert where
  tbsOff : Nat
  tbsLen : Nat
  sigDer : List UInt8
  pub65 : List UInt8
  deriving DecidableEq, Repr

/-- Extract a validated 65-byte SEC1 uncompressed P-256 public key from `SubjectPublicKeyInfo`
and check X.509 v3 extensions (`BasicConstraints CA:TRUE`, critical extensions). -/
def extractSpkiP256Pub65 (tbs6 : List UInt8) (isV3 requireCa : Bool) : Option (List UInt8) :=
  match derGetTlv tbs6 0x30 with
  | none => none
  | some (spki, tbs7) =>
    match derGetTlv spki 0x30 with
    | none => none
    | some (spkiAlg, spki1) =>
      if !isP256SpkiAlgSeq spkiAlg then none
      else match derGetTlv spki1 0x03 with
      | some (pkBits, []) =>
        if pkBits.length != 66 || pkBits[0]? != some 0 then none
        else
          let pub65 := pkBits.drop 1
          if (ecdsaP256DecodePubSec1 pub65).isNone then none
          else if !checkV3Extensions tbs7 isV3 requireCa then none
          else some pub65
      | _ => none

/-- Pure X.509 v3 `ecdsa-with-SHA256` / P-256 certificate parser (mirroring `extractEd25519Cert`
in `Ref/Der.lean` with `ecdsa-with-SHA256` outer & inner signature AlgorithmIdentifier equality
and `65`-byte validated P-256 SPKI). -/
def extractP256Cert (certDer : List UInt8) (requireCa : Bool) : Option ExtractedP256Cert :=
  let certLen := certDer.length
  match derGetTlv certDer 0x30 with
  | some (certSeq, []) =>
    if certSeq.length > certLen then none
    else
      let tbsOff := certLen - certSeq.length
      match derGetTlv certSeq 0x30 with
      | none => none
      | some (tbs0, certSeq1) =>
        let tbsEnd := certLen - certSeq1.length
        if tbsEnd ≤ tbsOff then none
        else match derGetTlv certSeq1 0x30 with
        | none => none
        | some (sigAlg, certSeq2) =>
          if !isEcdsaSha256AlgSeq sigAlg then none
          else match derGetTlv certSeq2 0x03 with
          | some (sigBits, []) =>
            let sigDer := sigBits.drop 1
            if sigBits.isEmpty || sigBits[0]? != some 0 ||
                sigDer.length < 8 || sigDer.length > ecdsaP256MaxDerLen then none
            else
              let verStep : Option (Bool × List UInt8) :=
                match tbs0 with
                | 0xa0 :: _ =>
                  match derGetTlv tbs0 0xa0 with
                  | some (verWrap, tbsRest) =>
                    match derGetTlv verWrap 0x02 with
                    | some ([v], []) =>
                      if v.toNat > 2 then none else some (v == 2, tbsRest)
                    | _ => none
                  | _ => none
                | _ => some (false, tbs0)
              match verStep with
              | none => none
              | some (isV3, tbs1) =>
                match derGetTlv tbs1 0x02 with
                | none => none
                | some (_, tbs2) =>
                  match derGetTlv tbs2 0x30 with
                  | none => none
                  | some (tbsSigAlg, tbs3) =>
                    if !isEcdsaSha256AlgSeq tbsSigAlg then none
                    else match derGetTlv tbs3 0x30 with
                    | none => none
                    | some (_, tbs4) =>
                      match derGetTlv tbs4 0x30 with
                      | none => none
                      | some (validity, tbs5) =>
                        match checkDerTime validity with
                        | none => none
                        | some val1 =>
                          match checkDerTime val1 with
                          | some [] =>
                            match derGetTlv tbs5 0x30 with
                            | none => none
                            | some (_, tbs6) =>
                              match extractSpkiP256Pub65 tbs6 isV3 requireCa with
                              | none => none
                              | some pub65 => some ⟨tbsOff, tbsEnd - tbsOff, sigDer, pub65⟩
                          | _ => none
          | _ => none
  | _ => none

/-! ## 7. RFC 8446 §4.4.3 `0x0403` (`ecdsa_secp256r1_sha256`) `CertificateVerify` Spec -/

/-- Outcome of RFC 8446 §4.4.3 `0x0403` `CertificateVerify` verification: `none` on success or
`some alert` (`DECODE_ERROR`, `ILLEGAL_PARAMETER`, `DECRYPT_ERROR`). -/
def tls13VerifyCv0403WithHash (hashFn : List UInt8 → List UInt8)
    (peerPub65 sigInput cvBody : List UInt8) : Option UInt8 :=
  if cvBody.length < 4 then some sslAdDecodeError
  else match decodeU16BE (cvBody.take 2), decodeU16BE ((cvBody.drop 2).take 2) with
  | some algNat, some sigLen =>
    if 4 + sigLen != cvBody.length then some sslAdDecodeError
    else if algNat != sigAlgEcdsaSecp256r1Sha256.toNat then some sslAdIllegalParameter
    else if sigLen < 8 || sigLen > ecdsaP256MaxDerLen then some sslAdDecryptError
    else
      let sigDer := cvBody.drop 4
      if ecdsaP256VerifyDerWithHash hashFn peerPub65 sigInput sigDer then none
      else some sslAdDecryptError
  | _, _ => some sslAdDecodeError

/-- Encode a complete RFC 8446 §4.4.3 `0x0403` `CertificateVerify` handshake message
(`15 || u24(4 + sigLen) || 0x0403 || u16(sigLen) || sigDer`). -/
def tls13BuildCv0403MsgWithHmac (hashFn : List UInt8 → List UInt8)
    (hmacFn : List UInt8 → List UInt8 → List UInt8)
    (privBe32 sigInput : List UInt8) (entropy? : Option (List UInt8)) : Option (List UInt8) :=
  match ecdsaP256SignDerWithHmac hashFn hmacFn privBe32 sigInput entropy? with
  | none => none
  | some sigDer =>
    let body := encodeU16BE sigAlgEcdsaSecp256r1Sha256.toNat ++
      encodeU16BE sigDer.length ++ sigDer
    some (tls3MtCertificateVerify :: encodeU24BE body.length ++ body)

/-! ## 8. Official RFC 6979 Appendix A.2.5 (P-256 + SHA-256) KAT Data Constants -/

/-- RFC 6979 Appendix A.2.5 P-256 private scalar `x`. -/
def rfc6979P256Priv : Nat :=
  0xc9afa9d845ba75166b5c215767b1d6934e50c3db36e89b127b8a622b120f6721

/-- RFC 6979 Appendix A.2.5 P-256 public key `Ux`, `Uy`. -/
def rfc6979P256PubX : Nat :=
  0x60fed4ba255a9d31c961eb74c6356d68c049b8923b61fa6ce669622e60f29fb6
def rfc6979P256PubY : Nat :=
  0x7903fe1008b8bc99a41ae9e95628bc64f2f1b20c2d7e9f5177a3c294d4462299

/-- RFC 6979 Appendix A.2.5 SHA-256(`"sample"`) exact `k`, `r`, `s` (72-byte DER). -/
def rfc6979SampleK : Nat :=
  0xa6e3c57dd01abe90086538398355dd4c3b17aa873382b0f24d6129493d8aad60
def rfc6979SampleR : Nat :=
  0xefd48b2aacb6a8fd1140dd9cd45e81d69d2c877b56aaf991c34d0ea84eaf3716
def rfc6979SampleS : Nat :=
  0xf7cb1c942d657c41d436c7a1b6e29f65f3e900dbb9aff4064dc4ab2f843acda8

/-- RFC 6979 Appendix A.2.5 SHA-256(`"test"`) exact `k`, `r`, `s` (71-byte DER). -/
def rfc6979TestK : Nat :=
  0xd16b6ae827f17175e040871a1c7ec3500192c4c92677336ec2537acaee0008e0
def rfc6979TestR : Nat :=
  0xf1abb023518351cd71d881567b1ea663ed3efcf6c5132b354f28d3b0b7d38367
def rfc6979TestS : Nat :=
  0x019f4113742a2b14bd25926b49c649155f267e60d3814b4c0cc84250e46f0083

end

end LeanQbe.T.Examples.BoringSsl.Ref
