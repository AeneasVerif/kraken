/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Ref.Base
public import LeanQbe.T.Examples.BoringSsl.Ref.Der

/-!
# Pure RFC 8017 RSA-PSS & X.509 RSA SPKI Reference (`BoringSsl.Ref.RsaPss`)

Self-contained, pure `[P-Ref]` specification (`0` theorems/tactics, `0` `meta import`, ONLY
standard Lean + `Ref.Base` + `Ref.Der`) for:
1. **RSA-PSS & TLS 1.3 Parameters**: `2048..4096`-bit moduli, odd public exponents
   `3 ≤ e ≤ 2^32 - 1`, and TLS 1.3 schemes `0x0804` (SHA-256), `0x0805` (SHA-384),
   and `0x0806` (SHA-512).
2. **Multi-Limb `64`-Bit Montgomery Arithmetic**: branchless 32-bit-split `mul64Split`,
   5-step Newton-Hensel `montN0`, `limbsGe`, `limbsSubRaw`, `limbsDoubleMod`, `montR2ModN`,
   CIOS `montMulLimbs`, and `montModExp` (`e = 65537` fast path + general odd `e`).
3. **RFC 8017 §4 / §5.2.2 / §8.1.2 / §9.1.1–§9.1.2 / B.2.1**: `os2ip`, `i2osp`, `rsaModExp`,
   `rsaVerifyRaw`, `mgf1`, `emsaPssEncode`, `emsaPssVerify` (strict `sLen == hLen` +
   `emBits = modBits - 1` masking check), and `rsaPssVerify`.
4. **Strict ASN.1 DER `RSAPublicKey` & X.509 RSA SPKI (`1.2.840.113549.1.1.1` + `NULL`)**:
   `parseDerUintBytes`, `parseRsaPublicKeyDer`, `parseRsaSpkiDer`, and TLS 1.3
   `CertificateVerify` input helpers.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BoringSsl.Ref.RsaPss

@[expose] public section

open LeanQbe.T.Examples.BoringSsl.Ref

/-! ## 1. Constants & Public-Key Representation -/

def rsaMinBits : Nat := 2048
def rsaMaxBits : Nat := 4096
def rsaMaxLimbs : Nat := 64
def rsaMaxBytes : Nat := 512
def rsaMaxPublicExp : Nat := 0xffffffff

/-- TLS 1.3 `SignatureScheme` codepoints for RSASSA-PSS-RSAE (RFC 8446 §4.2.3). -/
def sigAlgRsaPssRsaeSha256Id : UInt16 := 0x0804
def sigAlgRsaPssRsaeSha384Id : UInt16 := 0x0805
def sigAlgRsaPssRsaeSha512Id : UInt16 := 0x0806

/-- Supported RSA-PSS hash algorithms matching `BSSL_RSA_HASH_*`. -/
inductive RsaHashAlg
  | sha256
  | sha384
  | sha512
  deriving DecidableEq, Repr

def RsaHashAlg.toId : RsaHashAlg → UInt32
  | .sha256 => 0
  | .sha384 => 1
  | .sha512 => 2

def RsaHashAlg.ofId? : UInt32 → Option RsaHashAlg
  | 0 => some .sha256
  | 1 => some .sha384
  | 2 => some .sha512
  | _ => none

def RsaHashAlg.digestLen : RsaHashAlg → Nat
  | .sha256 => 32
  | .sha384 => 48
  | .sha512 => 64

/-- Map TLS 1.3 `SignatureScheme` (`0x0804`/`0x0805`/`0x0806`) to `RsaHashAlg`. -/
def rsaPssHashAlgOfTlsScheme (sigAlg : UInt16) : Option RsaHashAlg :=
  if sigAlg == sigAlgRsaPssRsaeSha256Id then some .sha256
  else if sigAlg == sigAlgRsaPssRsaeSha384Id then some .sha384
  else if sigAlg == sigAlgRsaPssRsaeSha512Id then some .sha512
  else none

/-- RFC 8017 §9.1.2 8-byte zero prefix (`0x00^8`). -/
def kRsaPssZeroes : List UInt8 :=
  [0, 0, 0, 0, 0, 0, 0, 0]

/-- DER-encoded OID `1.2.840.113549.1.1.1` (`rsaEncryption`). -/
def kOidRsaEncryption : List UInt8 :=
  [0x2a, 0x86, 0x48, 0x86, 0xf7, 0x0d, 0x01, 0x01, 0x01]

/-- Pure RSA public key (`modulus n`, `publicExponent e`, and exact bit length `nBits`). -/
structure RsaPubKey where
  n : Nat
  e : Nat
  nBits : Nat
  deriving DecidableEq, Repr

/-- Exact bit length of a natural number (`natBitLen 0 = 0`, `natBitLen 1 = 1`, ...). -/
def natBitLenAux : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, n =>
    if n == 0 then 0 else 1 + natBitLenAux fuel (n / 2)

/-- Bit length of a byte (`0..8`). -/
def u8BitLen (b : UInt8) : Nat :=
  natBitLenAux 8 b.toNat

/-- BoringSSL `rsa_check_public_key` bounds: `2048 ≤ nBits ≤ 4096`, `2^(nBits-1) ≤ n < 2^nBits`,
`n` odd, and `e` odd with `3 ≤ e ≤ 2^32 - 1`. -/
def rsaPubKeyValid (pub : RsaPubKey) : Bool :=
  decide (rsaMinBits ≤ pub.nBits) &&
  decide (pub.nBits ≤ rsaMaxBits) &&
  decide (2 ^ (pub.nBits - 1) ≤ pub.n) &&
  decide (pub.n < 2 ^ pub.nBits) &&
  decide (pub.n % 2 = 1) &&
  decide (3 ≤ pub.e) &&
  decide (pub.e ≤ rsaMaxPublicExp) &&
  decide (pub.e % 2 = 1)

/-! ## 2. Big-Endian Octet-String & Little-Endian `64`-Bit Limb Codecs -/

/-- RFC 8017 §4.2 `OS2IP`: convert big-endian byte string to non-negative integer. -/
def os2ip (bs : List UInt8) : Nat :=
  bs.foldl (fun acc b => acc * 256 + b.toNat) 0

/-- RFC 8017 §4.1 `I2OSP`: convert non-negative integer to `len`-byte big-endian octet string
(truncating modulo `256^len`). -/
def i2osp (len x : Nat) : List UInt8 :=
  (List.range len).map fun i =>
    let rev := len - 1 - i
    UInt8.ofNat ((x / 256 ^ rev) % 256)

/-- Little-endian positional evaluation of `64`-bit `UInt64` limbs. -/
def evalLimbs : List UInt64 → Nat
  | [] => 0
  | x :: xs => x.toNat + 2 ^ 64 * evalLimbs xs

/-- Decode big-endian byte list into `k` little-endian `UInt64` limbs
matching `bssl_rsa_bytes_to_limbs`. -/
def beBytesToLimbs (k : Nat) (bs : List UInt8) : List UInt64 :=
  let n := bs.length
  (List.range k).map fun limbIdx =>
    (List.range 8).foldl (fun acc byteOff =>
      let rev := limbIdx * 8 + byteOff
      if rev < n then
        let b := bs.getD (n - 1 - rev) 0
        acc ||| (UInt64.ofNat b.toNat <<< UInt64.ofNat (byteOff * 8))
      else acc) 0

/-- Encode `k` little-endian `UInt64` limbs into `outLen` big-endian bytes
matching `bssl_rsa_limbs_to_bytes`. -/
def limbsToBeBytes (outLen : Nat) (limbs : List UInt64) : List UInt8 :=
  (List.range outLen).map fun i =>
    let rev := outLen - 1 - i
    let limbIdx := rev / 8
    let shift := (rev % 8) * 8
    let w := limbs.getD limbIdx 0
    UInt8.ofNat ((w >>> UInt64.ofNat shift).toNat % 256)

/-! ## 3. Pure Multi-Limb `64`-Bit Montgomery Arithmetic (Exact Mirror of C++0) -/

/-- Branchless 32-bit-split `64×64 → 128` unsigned multiply `(lo, hi)`
matching `bssl_rsa_mul64_128`. -/
def mul64Split (a b : UInt64) : UInt64 × UInt64 :=
  let mask : UInt64 := 0xffffffff
  let a0 := a &&& mask
  let a1 := a >>> 32
  let b0 := b &&& mask
  let b1 := b >>> 32
  let p00 := a0 * b0
  let p01 := a0 * b1
  let p10 := a1 * b0
  let p11 := a1 * b1
  let mid := (p00 >>> 32) + (p01 &&& mask) + (p10 &&& mask)
  let lo := (p00 &&& mask) ||| (mid <<< 32)
  let hi := p11 + (p01 >>> 32) + (p10 >>> 32) + (mid >>> 32)
  (lo, hi)

/-- 5-step Newton-Hensel inverse `n0 = -n0Limb⁻¹ mod 2^64` for odd `n0Limb`
matching `bssl_rsa_mont_n0`. -/
def montN0 (n0Limb : UInt64) : UInt64 :=
  let step := fun (y : UInt64) => y * (2 - n0Limb * y)
  let y1 := step n0Limb
  let y2 := step y1
  let y3 := step y2
  let y4 := step y3
  let y5 := step y4
  0 - y5

/-- Unsigned `k`-limb comparison `a ≥ b` matching `bssl_rsa_limbs_ge`. -/
def limbsGeAux : Nat → List UInt64 → List UInt64 → Bool
  | 0, _, _ => true
  | i + 1, a, b =>
    let ai := a.getD i 0
    let bi := b.getD i 0
    if ai > bi then true
    else if ai < bi then false
    else limbsGeAux i a b

def limbsGe (a b : List UInt64) : Bool :=
  limbsGeAux (max a.length b.length) a b

/-- Unsigned `k`-limb subtraction with borrow `(diff, borrow)` matching `bssl_rsa_limbs_sub_raw`. -/
def limbsSubRawAux : List UInt64 → List UInt64 → UInt64 → List UInt64 × UInt64
  | [], [], borrow => ([], borrow)
  | ai :: as, bi :: bs, borrow =>
    let d1 := ai - bi
    let b1 : UInt64 := if ai < bi then 1 else 0
    let d2 := d1 - borrow
    let b2 : UInt64 := if d1 < borrow then 1 else 0
    let (rest, bout) := limbsSubRawAux as bs (b1 ||| b2)
    (d2 :: rest, bout)
  | ai :: as, [], borrow =>
    let d2 := ai - borrow
    let b2 : UInt64 := if ai < borrow then 1 else 0
    let (rest, bout) := limbsSubRawAux as [] b2
    (d2 :: rest, bout)
  | [], bi :: bs, borrow =>
    let d1 := (0 : UInt64) - bi
    let b1 : UInt64 := if (0 : UInt64) < bi then 1 else 0
    let d2 := d1 - borrow
    let b2 : UInt64 := if d1 < borrow then 1 else 0
    let (rest, bout) := limbsSubRawAux [] bs (b1 ||| b2)
    (d2 :: rest, bout)

def limbsSubRaw (a b : List UInt64) : List UInt64 × UInt64 :=
  limbsSubRawAux a b 0

/-- Shift `r` left by 1 bit returning `(shifted, carryOut)`. -/
def limbsShl1Aux : List UInt64 → UInt64 → List UInt64 × UInt64
  | [], carry => ([], carry)
  | v :: vs, carry =>
    let nv := (v <<< 1) ||| carry
    let nc := v >>> 63
    let (rest, cout) := limbsShl1Aux vs nc
    (nv :: rest, cout)

/-- Modular doubling `(2 * r) mod n` matching `bssl_rsa_limbs_double_mod`. -/
def limbsDoubleMod (r n : List UInt64) : List UInt64 :=
  let (sh, carry) := limbsShl1Aux r 0
  if carry != 0 || limbsGe sh n then
    (limbsSubRaw sh n).1
  else
    sh

/-- Repeat `limbsDoubleMod` `steps` times. -/
def limbsDoubleModN : Nat → List UInt64 → List UInt64 → List UInt64
  | 0, r, _ => r
  | s + 1, r, n => limbsDoubleModN s (limbsDoubleMod r n) n

/-- Compute `R² mod n = 2^(128 * k) mod n` via repeated doubling matching `bssl_rsa_mont_r2`. -/
def montR2ModN (n : List UInt64) : List UInt64 :=
  let k := n.length
  if k == 0 then []
  else
    let init := (1 : UInt64) :: List.replicate (k - 1) 0
    limbsDoubleModN (128 * k) init n

/-- CIOS Step 1 inner loop: `t[0..k-1] += ai * b[0..k-1]`, returning `(newLow, carryOut)`. -/
def ciosMulAddLoop : List UInt64 → List UInt64 → UInt64 → UInt64 → List UInt64 × UInt64
  | tj :: ts, bj :: bs, ai, c =>
    let (lo, hi) := mul64Split ai bj
    let s1 := tj + lo
    let c1 : UInt64 := if s1 < tj then 1 else 0
    let s2 := s1 + c
    let c2 : UInt64 := if s2 < s1 then 1 else 0
    let (rest, cout) := ciosMulAddLoop ts bs ai (hi + c1 + c2)
    (s2 :: rest, cout)
  | _, _, _, c => ([], c)

/-- CIOS Step 1: add `ai * b` into `(k + 2)`-limb accumulator `t` matching `rsa_cios_mul_add`. -/
def ciosMulAdd (t b : List UInt64) (ai : UInt64) : List UInt64 :=
  let k := b.length
  let (low, c) := ciosMulAddLoop (t.take k) b ai 0
  let tk := t.getD k 0
  let sk := tk + c
  let ck : UInt64 := if sk < tk then 1 else 0
  let tk1 := t.getD (k + 1) 0 + ck
  low ++ [sk, tk1]

/-- CIOS Step 2 inner loop: compute shifted `(t[1..k-1] + m * n[1..k-1] + c)` returning
`(shiftedLow, carryOut)`. -/
def ciosRedLoop : List UInt64 → List UInt64 → UInt64 → UInt64 → List UInt64 × UInt64
  | tj :: ts, nj :: ns, m, c =>
    let (lo, hi) := mul64Split m nj
    let s1 := tj + lo
    let c1 : UInt64 := if s1 < tj then 1 else 0
    let s2 := s1 + c
    let c2 : UInt64 := if s2 < s1 then 1 else 0
    let (rest, cout) := ciosRedLoop ts ns m (hi + c1 + c2)
    (s2 :: rest, cout)
  | _, _, _, c => ([], c)

/-- CIOS Step 2: Montgomery word reduction `(t + (t[0] * n0 mod 2^64) * n) / 2^64`
matching `rsa_cios_reduce_step`. -/
def ciosReduceStep (t n : List UInt64) (n0 : UInt64) : List UInt64 :=
  let k := n.length
  let t0 := t.getD 0 0
  let m := t0 * n0
  let (lo0, hi0) := mul64Split m (n.getD 0 0)
  let s0 := t0 + lo0
  let c0 : UInt64 := if s0 < t0 then 1 else 0
  let cStart := hi0 + c0
  let (mid, c) := ciosRedLoop ((t.drop 1).take (k - 1)) (n.drop 1) m cStart
  let tk := t.getD k 0
  let sk := tk + c
  let ck : UInt64 := if sk < tk then 1 else 0
  let tk1 := t.getD (k + 1) 0 + ck
  mid ++ [sk, tk1, 0]

/-- Outer CIOS loop over limbs of `a`. -/
def montMulLoop (b n : List UInt64) (n0 : UInt64) :
    List UInt64 → List UInt64 → List UInt64
  | [], t => t
  | ai :: rest, t =>
    let t1 := ciosMulAdd t b ai
    let t2 := ciosReduceStep t1 n n0
    montMulLoop b n n0 rest t2

/-- Full CIOS Montgomery multiplication `a * b * R⁻¹ mod n` matching `bssl_rsa_mont_mul`. -/
def montMulLimbs (a b n : List UInt64) (n0 : UInt64) : List UInt64 :=
  let k := n.length
  let t0 := List.replicate (k + 2) (0 : UInt64)
  let tFinal := montMulLoop b n n0 a t0
  let tLow := tFinal.take k
  let tk := tFinal.getD k 0
  if tk != 0 || limbsGe tLow n then
    (limbsSubRaw tLow n).1
  else
    tLow

/-- Repeat Montgomery squaring `steps` times. -/
def montSqrN (n : List UInt64) (n0 : UInt64) : Nat → List UInt64 → List UInt64
  | 0, acc => acc
  | s + 1, acc => montSqrN n n0 s (montMulLimbs acc acc n n0)

/-- General binary square-and-multiply in Montgomery domain for bits `bit-1 .. 0` of `e`. -/
def montExpBits (baseM n : List UInt64) (n0 e : UInt64) :
    Nat → List UInt64 → List UInt64
  | 0, acc => acc
  | bit + 1, acc =>
    let sq := montMulLimbs acc acc n n0
    let acc' :=
      if ((e >>> UInt64.ofNat bit) &&& 1) != 0 then montMulLimbs sq baseM n n0 else sq
    montExpBits baseM n n0 e bit acc'

/-- Highest set bit index of a positive 32-bit exponent `e` (`0..31`). -/
def highestBit32Aux : Nat → UInt64 → Nat
  | 0, _ => 0
  | b + 1, e =>
    if ((e >>> UInt64.ofNat (b + 1)) &&& 1) != 0 then b + 1 else highestBit32Aux b e

/-- Multi-limb Montgomery modular exponentiation `base^e mod n` matching `bssl_rsa_mod_exp_pub`. -/
def montModExp (base n : List UInt64) (e : UInt64) : Option (List UInt64) :=
  let k := n.length
  if k == 0 || base.length != k then none
  else if (n.getD 0 0 &&& 1) == 0 then none
  else if e < 3 || (e &&& 1) == 0 || e > 0xffffffff then none
  else if limbsGe base n then none
  else
    let n0 := montN0 (n.getD 0 0)
    let rr := montR2ModN n
    let baseM := montMulLimbs base rr n n0
    let acc :=
      if e == 65537 then
        montMulLimbs (montSqrN n n0 16 baseM) baseM n n0
      else
        let top := highestBit32Aux 31 e
        montExpBits baseM n n0 e top baseM
    let one := (1 : UInt64) :: List.replicate (k - 1) 0
    some (montMulLimbs acc one n n0)

/-! ## 4. Textbook RFC 8017 RSA ModExp, MGF1 & EMSA-PSS -/

/-- Textbook binary modular exponentiation `base^exp % mod` (fuelled by bit count of `exp`). -/
def rsaModExpAux : Nat → Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _, acc => acc
  | fuel + 1, base, exp, mod, acc =>
    if exp == 0 then acc
    else
      let acc' := if exp % 2 == 1 then (acc * base) % mod else acc
      rsaModExpAux fuel ((base * base) % mod) (exp / 2) mod acc'

/-- RFC 8017 §5.2.2 `RSAVP1`: compute `base^exp mod n` (`mod > 1`). -/
def rsaModExp (base exp mod : Nat) : Nat :=
  if mod ≤ 1 then 0
  else rsaModExpAux (exp + 1) (base % mod) exp mod 1

/-- Raw RSA public-key transform `EM = I2OSP(OS2IP(sig)^e mod n, modBytes)`
matching `bssl_rsa_verify_raw`. -/
def rsaVerifyRaw (pub : RsaPubKey) (sig : List UInt8) : Option (List UInt8) :=
  if !rsaPubKeyValid pub then none
  else
    let modBytes := (pub.nBits + 7) / 8
    if sig.length != modBytes then none
    else
      let s := os2ip sig
      if s ≥ pub.n then none
      else some (i2osp modBytes (rsaModExp s pub.e pub.n))

/-- Big-endian 4-byte (`uint32_t`) counter encoding for RFC 8017 Appendix B.2.1 `MGF1`. -/
def encodeU32BE (n : Nat) : List UInt8 :=
  [ UInt8.ofNat ((n / 16777216) % 256)
  , UInt8.ofNat ((n / 65536) % 256)
  , UInt8.ofNat ((n / 256) % 256)
  , UInt8.ofNat (n % 256) ]

/-- RFC 8017 Appendix B.2.1 `MGF1(mgfSeed, maskLen)` parameterized by hash function `hash`
and digest length `hLen`. -/
def mgf1Aux (hash : List UInt8 → List UInt8) (seed : List UInt8) :
    Nat → Nat → List UInt8
  | 0, _ => []
  | blocks + 1, ctr =>
    hash (seed ++ encodeU32BE ctr) ++ mgf1Aux hash seed blocks (ctr + 1)

def mgf1 (hash : List UInt8 → List UInt8) (hLen : Nat) (seed : List UInt8)
    (maskLen : Nat) : List UInt8 :=
  if hLen == 0 || maskLen == 0 then []
  else
    let blocks := (maskLen + hLen - 1) / hLen
    (mgf1Aux hash seed blocks 0).take maskLen

/-- Bytewise XOR of two equal-length byte lists. -/
def xorBytes : List UInt8 → List UInt8 → List UInt8
  | a :: as, b :: bs => (a ^^^ b) :: xorBytes as bs
  | _, _ => []

/-- Clear the top `8 - msBits` bits of the leading byte when `1 ≤ msBits ≤ 7`. -/
def maskTopByte (msBits : Nat) (bs : List UInt8) : List UInt8 :=
  match bs with
  | [] => []
  | b0 :: rest =>
    if msBits == 0 then b0 :: rest
    else
      let keepMask := UInt8.ofNat (0xff / 2 ^ (8 - msBits))
      (b0 &&& keepMask) :: rest

/-- RFC 8017 §9.1.1 `EMSA-PSS-ENCODE` (for roundtrip/soundness theorems) producing a
`modBytes`-byte encoded message matching `modBits`. -/
def emsaPssEncode (hash : List UInt8 → List UInt8) (hLen : Nat)
    (mHash salt : List UInt8) (modBits : Nat) : Option (List UInt8) :=
  if modBits < rsaMinBits || modBits > rsaMaxBits || hLen == 0 then none
  else if mHash.length != hLen then none
  else
    let sLen := salt.length
    let modBytes := (modBits + 7) / 8
    let msBits := (modBits - 1) % 8
    let emLen := if msBits == 0 then modBytes - 1 else modBytes
    if emLen < hLen + sLen + 2 then none
    else
      let h := hash (kRsaPssZeroes ++ mHash ++ salt)
      if h.length != hLen then none
      else
        let maskedDbLen := emLen - hLen - 1
        let psLen := maskedDbLen - sLen - 1
        let db := List.replicate psLen (0 : UInt8) ++ [0x01] ++ salt
        let dbMask := mgf1 hash hLen h maskedDbLen
        let maskedDb := maskTopByte msBits (xorBytes db dbMask)
        let emCore := maskedDb ++ h ++ [0xbc]
        if msBits == 0 then some ((0 : UInt8) :: emCore) else some emCore

/-- RFC 8017 §9.1.2 `EMSA-PSS-VERIFY` with explicit `sLen` and `emBits = modBits - 1`
matching `bssl_rsa_verify_pkcs1_pss_mgf1` (for TLS 1.3, callers pass `sLen := hLen`). -/
def emsaPssVerify (hash : List UInt8 → List UInt8) (hLen : Nat)
    (mHash em : List UInt8) (modBits sLen : Nat) : Bool :=
  if modBits < rsaMinBits || modBits > rsaMaxBits || hLen == 0 then false
  else if mHash.length != hLen then false
  else
    let expectedEmLen := (modBits + 7) / 8
    if em.length != expectedEmLen then false
    else
      let msBits := (modBits - 1) % 8
      let topMask := UInt8.ofNat ((0xff * 2 ^ msBits) % 256)
      if (em.getD 0 0 &&& topMask) != 0 then false
      else
        let em' := if msBits == 0 then em.drop 1 else em
        let emLen := em'.length
        if emLen < hLen + sLen + 2 then false
        else if em'.getD (emLen - 1) 0 != 0xbc then false
        else
          let maskedDbLen := emLen - hLen - 1
          let maskedDb := em'.take maskedDbLen
          let h := (em'.drop maskedDbLen).take hLen
          let dbMask := mgf1 hash hLen h maskedDbLen
          let db := maskTopByte msBits (xorBytes maskedDb dbMask)
          let psLen := maskedDbLen - sLen - 1
          let ps := db.take psLen
          let sep := db.getD psLen 0
          let salt := (db.drop (psLen + 1)).take sLen
          if !(ps.all (· == 0)) || sep != 0x01 then false
          else
            let hPrime := hash (kRsaPssZeroes ++ mHash ++ salt)
            hPrime == h

/-- End-to-end RSA-PSS verification on a pre-computed message digest with strict `sLen == hLen`
(RFC 8446 §4.2.3) matching `bssl_rsa_pss_verify_hash`. -/
def rsaPssVerifyHash (hash : List UInt8 → List UInt8) (hLen : Nat)
    (pub : RsaPubKey) (mHash sig : List UInt8) : Bool :=
  match rsaVerifyRaw pub sig with
  | none => false
  | some em => emsaPssVerify hash hLen mHash em pub.nBits hLen

/-- End-to-end RSA-PSS verification on a message with strict `sLen == hLen`. -/
def rsaPssVerify (hash : List UInt8 → List UInt8) (hLen : Nat)
    (pub : RsaPubKey) (msg sig : List UInt8) : Bool :=
  rsaPssVerifyHash hash hLen pub (hash msg) sig

/-! ## 5. Strict ASN.1 DER `RSAPublicKey` & X.509 RSA SPKI Parser -/

/-- Strict DER unsigned `INTEGER` (`0x02`) parser matching `bssl_rsa_parse_der_uint_bytes`:
rejects empty, negative (`b0 ≥ 0x80`), and non-minimal leading zero (`0x00` followed by `< 0x80`),
stripping a single minimal sign-padding `0x00` when present. -/
def parseDerUintBytes (bs : List UInt8) : Option (List UInt8 × List UInt8) :=
  match derGetTlv bs 0x02 with
  | none => none
  | some (raw, rest) =>
    match raw with
    | [] => none
    | [b0] =>
      if (b0 &&& 0x80) != 0 then none else some ([b0], rest)
    | b0 :: b1 :: tail =>
      if (b0 &&& 0x80) != 0 then none
      else if b0 == 0x00 then
        if (b1 &&& 0x80) == 0 then none else some (b1 :: tail, rest)
      else some (b0 :: b1 :: tail, rest)

/-- Strict DER `RSAPublicKey ::= SEQUENCE { modulus INTEGER, publicExponent INTEGER }` parser
matching `bssl_rsa_parse_public_key_der` (`crypto/rsa/rsa_asn1.cc:60-94`). -/
def parseRsaPublicKeyDer (der : List UInt8) : Option RsaPubKey :=
  match derGetTlv der 0x30 with
  | some (seq, []) =>
    match parseDerUintBytes seq with
    | none => none
    | some (nBytes, seq1) =>
      match parseDerUintBytes seq1 with
      | some (eBytes, []) =>
        match nBytes with
        | [] => none
        | top :: _ =>
          if top == 0 || nBytes.length > rsaMaxBytes then none
          else if eBytes.isEmpty || eBytes.length > 4 then none
          else
            let nBits := (nBytes.length - 1) * 8 + u8BitLen top
            let pub : RsaPubKey := { n := os2ip nBytes, e := os2ip eBytes, nBits := nBits }
            if rsaPubKeyValid pub then some pub else none
      | _ => none
  | _ => none

/-- Strict X.509 RSA `SubjectPublicKeyInfo` parser (`1.2.840.113549.1.1.1` + DER `NULL` +
`BIT STRING (unused = 0) { RSAPublicKey }`) matching `bssl_rsa_parse_spki_der`. -/
def parseRsaSpkiDer (spkiDer : List UInt8) : Option RsaPubKey :=
  match derGetTlv spkiDer 0x30 with
  | some (spki, []) =>
    match derGetTlv spki 0x30 with
    | none => none
    | some (alg, spki1) =>
      match derGetTlv alg 0x06 with
      | none => none
      | some (oid, alg1) =>
        if oid != kOidRsaEncryption then none
        else match derGetTlv alg1 0x05 with
        | some ([], []) =>
          match derGetTlv spki1 0x03 with
          | some (bits, []) =>
            match bits with
            | 0 :: inner =>
              if inner.isEmpty then none else parseRsaPublicKeyDer inner
            | _ => none
          | _ => none
        | _ => none
  | _ => none

/-- RFC 8446 §4.4.3 TLS 1.3 `CertificateVerify` signing input:
`0x20 * 64 || "TLS 1.3, {server,client} CertificateVerify" || 0x00 || transcriptHash`. -/
def tls13CertVerifyInput (isServer : Bool) (transcriptHash : List UInt8) : List UInt8 :=
  let label : String :=
    if isServer then "TLS 1.3, server CertificateVerify"
    else "TLS 1.3, client CertificateVerify"
  List.replicate 64 (0x20 : UInt8) ++ label.toUTF8.toList ++ [0x00] ++ transcriptHash

end

end LeanQbe.T.Examples.BoringSsl.Ref.RsaPss
