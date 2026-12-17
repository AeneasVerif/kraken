/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.IL
public import LeanQbe.T.WP
public import LeanQbe.T.Rodata
public import LeanQbe.T.Logic.SpecTable
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Logic.FrameCalc.Std.BytesBase
public import LeanQbe.T.Examples.Crypto.Sha256.Spec
public import LeanQbe.T.Examples.Crypto.Sha384.Spec
public import LeanQbe.T.Examples.Crypto.Sha512.Spec
public import LeanQbe.T.Examples.BoringSsl.Ref.Base
public import LeanQbe.T.Examples.BoringSsl.Ref.Der
public import LeanQbe.T.Examples.BoringSsl.Ref.RsaPss
public import LeanQbe.T.Examples.BoringSsl.Spec.Core
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Digest.Digests
public import LeanQbe.T.Examples.BoringSsl.Src.Header

/-!
# Canonical Specifications for BoringSSL RSA-PSS & X.509 RSA SPKI

Pure `[P-Spec]` specification module (`0` theorems, `0` `meta import`, `0` `Proof.*`/`Src.Crypto.*`
imports) for all `29` DOIT-safe C++0 functions in `Src/Crypto/Fipsmodule/Rsa/RsaPss.lean`:
1. Multi-limb `64`-bit Montgomery arithmetic (`bssl_rsa_mul64_128`, `bssl_rsa_mont_n0`,
   `bssl_rsa_limbs_ge`, `bssl_rsa_limbs_sub_raw`, `bssl_rsa_limbs_double_mod`, `bssl_rsa_mont_r2`,
   `rsa_cios_mul_add`, `rsa_cios_reduce_step`, `bssl_rsa_mont_mul`, `bssl_rsa_mod_exp_pub`).
2. Big-endian byte/limb codecs, key validation, and raw RSA transform (`bssl_rsa_bytes_to_limbs`,
   `bssl_rsa_limbs_to_bytes`, `bssl_rsa_check_public_key`, `bssl_rsa_verify_raw`).
3. Streaming SHA-512 wrappers (`bssl_md_sha512_{init,update,final}`), unified digest dispatch
   (`bssl_rsa_hash_len`, `bssl_rsa_tls13_scheme_to_hash`, `rsa_hash_{init,update,final}`),
   `bssl_pkcs1_mgf1`, and `bssl_rsa_verify_pkcs1_pss_mgf1`.
4. Strict DER `RSAPublicKey` / X.509 RSA SPKI parsers and end-to-end RSA-PSS & TLS 1.3
   `CertificateVerify` verifiers (`bssl_rsa_parse_der_uint_bytes`,
   `bssl_rsa_parse_public_key_der`, `bssl_rsa_parse_spki_der`, `bssl_rsa_pss_verify_hash`,
   `bssl_rsa_pss_verify_tls13_cv`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Rsa.RsaPss

@[expose] public section

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.Crypto
open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.BoringSsl.Ref.RsaPss
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Digest.Digests
open LeanQbe.T.Examples.BoringSsl.Src

/-! ## 1. Pure Helpers, Spatial Predicates, & `.rodata` Invariants -/

/-- Exact byte size of `BSSL_RSA_PUBKEY` (`528` B: `n[64]`, `e`, `n_bits`, `n_limbs`). -/
def bsslRsaPubKeyBytes : Nat := 528

/-- Convert `List (BitVec 64)` limbs to `List UInt64`. -/
def bvLimbsToU64 (xs : List (BitVec 64)) : List UInt64 :=
  xs.map UInt64.ofBitVec

/-- Convert `List UInt64` limbs to `List (BitVec 64)`. -/
def u64LimbsToBv (xs : List UInt64) : List (BitVec 64) :=
  xs.map UInt64.toBitVec

/-- Read-only `u64` limb array readable from mutable RAM `m`. -/
def Limbs64Readable (m : Mem 64) (p : BitVec 64) (xs : List (BitVec 64)) : Prop :=
  ∃ R, (array64 p xs ⋆ R) m

/-- Read-only `u64` limb array readable from mutable frame `R`. -/
def FrameLimbs64Readable (R : Mem 64 → Prop) (p : BitVec 64) (xs : List (BitVec 64)) : Prop :=
  ∀ mr, R mr → ∃ R', (array64 p xs ⋆ R') mr

/-- Read-only byte slice readable from frame `R` (disjoint from mutated outputs) or disjoint
`.rodata` `ro.mem`. -/
def RsaFrameBytesReadable (ro : RoState) (m : Mem 64) (R : Mem 64 → Prop)
    (p : BitVec 64) (bs : List UInt8) : Prop :=
  (∀ mr, R mr → ∃ R', (Eq (bs.At p) ⋆ R') mr) ∨
  (m.inter ro.mem = ∅ ∧ ∃ R_ro, (Eq (bs.At p) ⋆ R_ro) ro.mem)

/-- Exact `528`-byte `BSSL_RSA_PUBKEY` spatial memory predicate. -/
def BsslRsaPubKeyMem (nLimbs : List (BitVec 64)) (e : BitVec 64)
    (nBits nLimbsCnt : BitVec 32) (p : BitVec 64) : Mem 64 → Prop :=
  array64 p nLimbs ⋆
  cell64 (p + 512#64) e ⋆
  cell (t := i32) (p + 520#64) nBits ⋆
  cell (t := i32) (p + 524#64) nLimbsCnt

/-- Pure validity predicate on `BSSL_RSA_PUBKEY` fields matching `bssl_rsa_check_public_key`. -/
def rsaPubKeyStructValid (nLimbs : List (BitVec 64)) (e : BitVec 64)
    (nBits nLimbsCnt : BitVec 32) : Bool :=
  let nb := nBits.toNat
  let expLimbs := (nb + 63) / 64
  if nb < rsaMinBits || nb > rsaMaxBits then false
  else if nLimbsCnt.toNat != expLimbs then false
  else if nLimbs.length != rsaMaxLimbs then false
  else if (nLimbs.getD 0 0#64 &&& 1#64) == 0#64 then false
  else if e.toNat < 3 || (e &&& 1#64) == 0#64 || e.toNat > rsaMaxPublicExp then false
  else
    let topBit := (nb - 1) % 64
    let topLimb := nLimbs.getD (expLimbs - 1) 0#64
    if ((topLimb >>> topBit) &&& 1#64) == 0#64 then false
    else if topBit < 63 && (topLimb >>> (topBit + 1)) != 0#64 then false
    else (nLimbs.drop expLimbs).all (· == 0#64)

/-- Project a valid `BSSL_RSA_PUBKEY` representation to `Ref.RsaPss.RsaPubKey`. -/
def rsaPubKeyOfStruct (nLimbs : List (BitVec 64)) (e : BitVec 64) (nBits : BitVec 32) :
    RsaPubKey :=
  let expLimbs := (nBits.toNat + 63) / 64
  { n := evalLimbs (bvLimbsToU64 (nLimbs.take expLimbs))
    e := e.toNat
    nBits := nBits.toNat }

/-- Streaming SHA-512 chaining state after compressing all full `128`-byte blocks of `acc`. -/
def sha512Chain (acc : List UInt8) : Sha512.Spec.State512 :=
  Sha512.Spec.sha512CompressBlocks (acc.length / 128) Sha512.Spec.initState512 acc 0

/-- Trailing `< 128`-byte buffered tail of `acc` for streaming SHA-512. -/
def sha512Tail (acc : List UInt8) : List UInt8 :=
  acc.drop (128 * (acc.length / 128))

/-- Exact `208`-byte live BoringSSL `SHA512_CTX` (SHA-512, `md_len = 64`) memory predicate. -/
def BsslSha512CtxMem (acc : List UInt8) (rawCtx : BitVec 64) : Mem 64 → Prop :=
  let r := acc.length % 128
  let metaW := packSha512CtxMeta r 64 (acc.length / 2 ^ 64)
  let lowW := BitVec.ofNat 64 acc.length
  array64 rawCtx (sha512Chain acc).toList ⋆
  array64 (rawCtx + 64#64) [metaW, lowW] ⋆
  Eq ((sha512Tail acc).At (rawCtx + 80#64)) ⋆
  region (rawCtx + 80#64 + BitVec.ofNat 64 r) (128 - r)

/-- Unified `208`-byte streaming digest context predicate for `RsaHashAlg`. -/
def RsaHashCtxMem (alg : RsaHashAlg) (acc : List UInt8) (ctx208 : BitVec 64) : Mem 64 → Prop :=
  match alg with
  | .sha256 => BsslSha256CtxMem acc ctx208 ⋆ region (ctx208 + 112#64) 96
  | .sha384 => BsslSha384CtxMem acc ctx208
  | .sha512 => BsslSha512CtxMem acc ctx208

/-- Maximum byte length supported by `alg`'s streaming length counter. -/
def rsaHashMaxBytes : RsaHashAlg → Nat
  | .sha256 => 2 ^ 61
  | .sha384 => 2 ^ 96
  | .sha512 => 2 ^ 96

/-- Pure FIPS 180-4 digest function corresponding to `RsaHashAlg`. -/
def rsaHashDigest : RsaHashAlg → List UInt8 → List UInt8
  | .sha256 => Sha256.sha256Digest
  | .sha384 => Sha384.Spec.sha384
  | .sha512 => Sha512.Spec.sha512

/-- `.rodata` conformance predicate for `k_rsa_pss_zeroes` and `k_oid_rsa_encryption`. -/
def RsaPssRodataOk (ro : RoState) : Prop :=
  (∃ p R, ro.addr "k_rsa_pss_zeroes" = some p ∧ (Eq (kRsaPssZeroes.At p) ⋆ R) ro.mem) ∧
  (∃ p R, ro.addr "k_oid_rsa_encryption" = some p ∧ (Eq (kOidRsaEncryption.At p) ⋆ R) ro.mem)

/-- Null-address reservation ensuring stack allocations are non-null (`p ≠ 0#64`). -/
def rsaNullReserved (ro : RoState) (m : Mem 64) : Prop :=
  (0#64 : BitVec 64) ∈ m ∨ (0#64 : BitVec 64) ∈ ro.mem

/-! ## 2. Multi-Limb `64`-Bit Montgomery Arithmetic Specifications (`10` functions) -/

/-- Spec of `bssl_rsa_mul64_128(a, b, out_hi) -> lo`: writes high 64 bits to `*out_hi` and
returns low 64 bits matching `Ref.RsaPss.mul64Split`. -/
def bsslRsaMul64128Spec : Spec [i64, i64, i64] [i64] :=
  fun (a, b, outHiPtr, ()) m Q _ =>
    let res := mul64Split (UInt64.ofBitVec a) (UInt64.ofBitVec b)
    ∃ (R : Mem 64 → Prop),
      (region outHiPtr 8 ⋆ R) m ∧
      ∀ m', (cell64 outHiPtr res.2.toBitVec ⋆ R) m' → Q (res.1.toBitVec, ()) m'

/-- Spec of `bssl_rsa_mont_n0(n0_limb) -> n0`: pure 5-step Newton-Hensel inverse matching
`Ref.RsaPss.montN0`. -/
def bsslRsaMontN0Spec : Spec [i64] [i64] :=
  fun (n0Limb, ()) m Q _ =>
    Q ((montN0 (UInt64.ofBitVec n0Limb)).toBitVec, ()) m

/-- Spec of `bssl_rsa_limbs_ge(a, b, k) -> i32`: read-only unsigned `k`-limb comparison
returning `1#32` iff `limbsGe a b`, else `0#32`. -/
def bsslRsaLimbsGeSpec : Spec [i64, i64, i64] [i32] :=
  fun (aPtr, bPtr, k, ()) m Q _ =>
    ∃ (aLimbs bLimbs : List (BitVec 64)),
      aLimbs.length = k.toNat ∧ bLimbs.length = k.toNat ∧ k.toNat ≤ rsaMaxLimbs ∧
      Limbs64Readable m aPtr aLimbs ∧ Limbs64Readable m bPtr bLimbs ∧
      Q (if limbsGe (bvLimbsToU64 aLimbs) (bvLimbsToU64 bLimbs) then 1#32 else 0#32, ()) m

/-- Spec of `bssl_rsa_limbs_sub_raw(out, a, b, k) -> borrow`: computes `limbsSubRaw a b`,
supporting both in-place (`out = a`) and disjoint (`region out (8 * k)`) outputs. -/
def bsslRsaLimbsSubRawSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (outPtr, aPtr, bPtr, k, ()) m Q _ =>
    k.toNat ≤ rsaMaxLimbs ∧
    ((outPtr = aPtr ∧
      ∃ (aLimbs bLimbs : List (BitVec 64)) (R : Mem 64 → Prop),
        aLimbs.length = k.toNat ∧ bLimbs.length = k.toNat ∧
        (array64 aPtr aLimbs ⋆ R) m ∧ FrameLimbs64Readable R bPtr bLimbs ∧
        let res := limbsSubRaw (bvLimbsToU64 aLimbs) (bvLimbsToU64 bLimbs)
        ∀ m', (array64 aPtr (u64LimbsToBv res.1) ⋆ R) m' → Q (res.2.toBitVec, ()) m') ∨
     (∃ (aLimbs bLimbs : List (BitVec 64)) (R : Mem 64 → Prop),
        aLimbs.length = k.toNat ∧ bLimbs.length = k.toNat ∧
        (region outPtr (8 * k.toNat) ⋆ R) m ∧
        FrameLimbs64Readable R aPtr aLimbs ∧ FrameLimbs64Readable R bPtr bLimbs ∧
        let res := limbsSubRaw (bvLimbsToU64 aLimbs) (bvLimbsToU64 bLimbs)
        ∀ m', (array64 outPtr (u64LimbsToBv res.1) ⋆ R) m' → Q (res.2.toBitVec, ()) m'))

/-- Spec of `bssl_rsa_limbs_double_mod(r, n, k)`: in-place modular doubling
`r := limbsDoubleMod r n`. -/
def bsslRsaLimbsDoubleModSpec : Spec [i64, i64, i64] [] :=
  fun (rPtr, nPtr, k, ()) m Q _ =>
    ∃ (rLimbs nLimbs : List (BitVec 64)) (R : Mem 64 → Prop),
      rLimbs.length = k.toNat ∧ nLimbs.length = k.toNat ∧ k.toNat ≤ rsaMaxLimbs ∧
      (array64 rPtr rLimbs ⋆ R) m ∧ FrameLimbs64Readable R nPtr nLimbs ∧
      ∀ m', (array64 rPtr (u64LimbsToBv (limbsDoubleMod (bvLimbsToU64 rLimbs)
        (bvLimbsToU64 nLimbs))) ⋆ R) m' → Q () m'

/-- Spec of `bssl_rsa_mont_r2(rr, n, k)`: computes `rr := montR2ModN n` into uninitialized
`region rr (8 * k)`. -/
def bsslRsaMontR2Spec : Spec [i64, i64, i64] [] :=
  fun (rrPtr, nPtr, k, ()) m Q _ =>
    ∃ (nLimbs : List (BitVec 64)) (R : Mem 64 → Prop),
      nLimbs.length = k.toNat ∧ k.toNat ≤ rsaMaxLimbs ∧
      (region rrPtr (8 * k.toNat) ⋆ R) m ∧ FrameLimbs64Readable R nPtr nLimbs ∧
      ∀ m', (array64 rrPtr (u64LimbsToBv (montR2ModN (bvLimbsToU64 nLimbs))) ⋆ R) m' → Q () m'

/-- Spec of `rsa_cios_mul_add(t, b, ai, k)`: CIOS Step 1 `t := ciosMulAdd t b ai` on
`(k + 2)`-limb accumulator `t`. -/
def rsaCiosMulAddSpec : Spec [i64, i64, i64, i64] [] :=
  fun (tPtr, bPtr, ai, k, ()) m Q _ =>
    ∃ (tLimbs bLimbs : List (BitVec 64)) (R : Mem 64 → Prop),
      tLimbs.length = k.toNat + 2 ∧ bLimbs.length = k.toNat ∧ k.toNat ≤ rsaMaxLimbs ∧
      (array64 tPtr tLimbs ⋆ R) m ∧ FrameLimbs64Readable R bPtr bLimbs ∧
      ∀ m', (array64 tPtr (u64LimbsToBv (ciosMulAdd (bvLimbsToU64 tLimbs)
        (bvLimbsToU64 bLimbs) (UInt64.ofBitVec ai))) ⋆ R) m' → Q () m'

/-- Spec of `rsa_cios_reduce_step(t, n, n0, k)`: CIOS Step 2 `t := ciosReduceStep t n n0` on
`(k + 2)`-limb accumulator `t` (`k ≥ 1`). -/
def rsaCiosReduceStepSpec : Spec [i64, i64, i64, i64] [] :=
  fun (tPtr, nPtr, n0, k, ()) m Q _ =>
    ∃ (tLimbs nLimbs : List (BitVec 64)) (R : Mem 64 → Prop),
      0 < k.toNat ∧ tLimbs.length = k.toNat + 2 ∧ nLimbs.length = k.toNat ∧
      k.toNat ≤ rsaMaxLimbs ∧
      (array64 tPtr tLimbs ⋆ R) m ∧ FrameLimbs64Readable R nPtr nLimbs ∧
      ∀ m', (array64 tPtr (u64LimbsToBv (ciosReduceStep (bvLimbsToU64 tLimbs)
        (bvLimbsToU64 nLimbs) (UInt64.ofBitVec n0))) ⋆ R) m' → Q () m'

/-- Spec of `bssl_rsa_mont_mul(out, a, b, n, n0, k)`: CIOS Montgomery multiplication
`out := montMulLimbs a b n n0`, supporting aliasing (`out = a = b`, `out = a`, or disjoint). -/
def bsslRsaMontMulSpec : Spec [i64, i64, i64, i64, i64, i64] [] :=
  fun (outPtr, aPtr, bPtr, nPtr, n0, k, ()) m Q _ =>
    0 < k.toNat ∧ k.toNat ≤ rsaMaxLimbs ∧
    ∃ (aLimbs bLimbs nLimbs : List (BitVec 64)) (R : Mem 64 → Prop),
      aLimbs.length = k.toNat ∧ bLimbs.length = k.toNat ∧ nLimbs.length = k.toNat ∧
      Limbs64Readable m aPtr aLimbs ∧ Limbs64Readable m bPtr bLimbs ∧
      (region outPtr (8 * k.toNat) ⋆ R) m ∧ FrameLimbs64Readable R nPtr nLimbs ∧
      ∀ m', (array64 outPtr (u64LimbsToBv (montMulLimbs (bvLimbsToU64 aLimbs)
        (bvLimbsToU64 bLimbs) (bvLimbsToU64 nLimbs) (UInt64.ofBitVec n0))) ⋆ R) m' → Q () m'

/-- Spec of `bssl_rsa_mod_exp_pub(out, base, n, e, k) -> i32`: public-exponent Montgomery
modular exponentiation matching `Ref.RsaPss.montModExp` (supports `out = base` or disjoint). -/
def bsslRsaModExpPubSpec : Spec [i64, i64, i64, i64, i64] [i32] :=
  fun (outPtr, basePtr, nPtr, e, k, ()) m Q _ =>
    if outPtr = 0#64 ∨ basePtr = 0#64 ∨ nPtr = 0#64 ∨ k.toNat < 32 ∨ k.toNat > rsaMaxLimbs then
      Q (0#32, ()) m
    else
      ∃ (baseLimbs nLimbs : List (BitVec 64)) (R : Mem 64 → Prop),
        baseLimbs.length = k.toNat ∧ nLimbs.length = k.toNat ∧
        Limbs64Readable m basePtr baseLimbs ∧
        (region outPtr (8 * k.toNat) ⋆ R) m ∧ FrameLimbs64Readable R nPtr nLimbs ∧
        match montModExp (bvLimbsToU64 baseLimbs) (bvLimbsToU64 nLimbs) (UInt64.ofBitVec e) with
        | none => Q (0#32, ()) m
        | some outLimbs =>
          ∀ m', (array64 outPtr (u64LimbsToBv outLimbs) ⋆ R) m' → Q (1#32, ()) m'

/-! ## 3. Byte/Limb Codecs, Public-Key Validation, & Raw RSA Verify (`4` functions) -/

/-- Spec of `bssl_rsa_bytes_to_limbs(out, k, in, in_len) -> i32`: decodes big-endian bytes into
`k` little-endian `u64` limbs matching `Ref.RsaPss.beBytesToLimbs`. -/
def bsslRsaBytesToLimbsSpec (ro : RoState) : Spec [i64, i64, i64, i64] [i32] :=
  fun (outPtr, k, inPtr, inLen, ()) m Q _ =>
    if outPtr = 0#64 ∨ k = 0#64 ∨ k.toNat > rsaMaxLimbs ∨ inLen.toNat > 8 * k.toNat ∨
        (inLen ≠ 0#64 ∧ inPtr = 0#64) then
      Q (0#32, ()) m
    else
      ∃ (inBs : List UInt8) (R : Mem 64 → Prop),
        inBs.length = inLen.toNat ∧ (region outPtr (8 * k.toNat) ⋆ R) m ∧
        RsaFrameBytesReadable ro m R inPtr inBs ∧
        ∀ m', (array64 outPtr (u64LimbsToBv (beBytesToLimbs k.toNat inBs)) ⋆ R) m' →
          Q (1#32, ()) m'

/-- Spec of `bssl_rsa_limbs_to_bytes(out, out_len, in, k)`: encodes `k` little-endian `u64`
limbs into `out_len` big-endian bytes matching `Ref.RsaPss.limbsToBeBytes`. -/
def bsslRsaLimbsToBytesSpec : Spec [i64, i64, i64, i64] [] :=
  fun (outPtr, outLen, inPtr, k, ()) m Q _ =>
    ∃ (inLimbs : List (BitVec 64)) (R : Mem 64 → Prop),
      inLimbs.length = k.toNat ∧ outLen.toNat ≤ rsaMaxBytes ∧ k.toNat ≤ rsaMaxLimbs ∧
      (region outPtr outLen.toNat ⋆ R) m ∧ FrameLimbs64Readable R inPtr inLimbs ∧
      ∀ m', (Eq ((limbsToBeBytes outLen.toNat (bvLimbsToU64 inLimbs)).At outPtr) ⋆ R) m' →
        Q () m'

/-- Spec of `bssl_rsa_check_public_key(pub) -> i32`: validates `BSSL_RSA_PUBKEY` against
`rsaPubKeyStructValid` without mutating memory. -/
def bsslRsaCheckPublicKeySpec : Spec [i64] [i32] :=
  fun (pubPtr, ()) m Q _ =>
    if pubPtr = 0#64 then
      Q (0#32, ()) m
    else
      ∃ (nLimbs : List (BitVec 64)) (e : BitVec 64) (nBits nLimbsCnt : BitVec 32)
        (R : Mem 64 → Prop),
        nLimbs.length = rsaMaxLimbs ∧
        (BsslRsaPubKeyMem nLimbs e nBits nLimbsCnt pubPtr ⋆ R) m ∧
        Q (if rsaPubKeyStructValid nLimbs e nBits nLimbsCnt then 1#32 else 0#32, ()) m

/-- Spec of `bssl_rsa_verify_raw(pub, out_em, em_cap, sig, sig_len) -> i32`: raw RSA public
transform `EM = I2OSP(OS2IP(sig)^e mod n, modBytes)` matching `Ref.RsaPss.rsaVerifyRaw`. -/
def bsslRsaVerifyRawSpec (ro : RoState) : Spec [i64, i64, i64, i64, i64] [i32] :=
  fun (pubPtr, outEmPtr, emCap, sigPtr, sigLen, ()) m Q _ =>
    if pubPtr = 0#64 ∨ outEmPtr = 0#64 ∨ sigPtr = 0#64 then
      Q (0#32, ()) m
    else
      ∃ (nLimbs : List (BitVec 64)) (e : BitVec 64) (nBits nLimbsCnt : BitVec 32)
        (sigBs : List UInt8) (R : Mem 64 → Prop),
        nLimbs.length = rsaMaxLimbs ∧ sigBs.length = sigLen.toNat ∧
        rsaNullReserved ro m ∧
        (region outEmPtr emCap.toNat ⋆ R) m ∧
        (∀ mr, R mr → ∃ R', (BsslRsaPubKeyMem nLimbs e nBits nLimbsCnt pubPtr ⋆ R') mr) ∧
        BytesReadable ro m sigPtr sigBs ∧
        let valid := rsaPubKeyStructValid nLimbs e nBits nLimbsCnt
        let modBytes := (nBits.toNat + 7) / 8
        let pub := rsaPubKeyOfStruct nLimbs e nBits
        if !valid || emCap.toNat < modBytes then
          Q (0#32, ()) m
        else match rsaVerifyRaw pub sigBs with
        | none => Q (0#32, ()) m
        | some em =>
          ∀ m', (Eq (em.At outEmPtr) ⋆ region (outEmPtr + BitVec.ofNat 64 em.length)
            (emCap.toNat - em.length) ⋆ R) m' → Q (1#32, ()) m'

/-! ## 4. SHA-512 Wrappers, Unified Digest Dispatch, MGF1 & EMSA-PSS (`10` functions) -/

/-- Spec of `bssl_md_sha512_init(raw_ctx)`: initializes `208`-byte `SHA512_CTX` for SHA-512. -/
def bsslMdSha512InitSpec : Spec [i64] [] :=
  fun (rawCtx, ()) m Q _ =>
    ∃ (R : Mem 64 → Prop),
      (region rawCtx bsslSha512CtxBytes ⋆ R) m ∧
      ∀ m', (BsslSha512CtxMem [] rawCtx ⋆ R) m' → Q () m'

/-- Spec of `bssl_md_sha512_update(raw_ctx, data, len)`: hashes `data[0..len)` into
`BsslSha512CtxMem` (supports `len = 0` no-op). -/
def bsslMdSha512UpdateSpec (_ro : RoState) : Spec [i64, i64, i64] [] :=
  fun (rawCtx, dataPtr, len, ()) m Q _ =>
    if len = 0#64 then
      Q () m
    else
      ∃ (acc dataBs : List UInt8) (R : Mem 64 → Prop),
        dataBs.length = len.toNat ∧
        acc.length + dataBs.length < 2 ^ 96 ∧
        (BsslSha512CtxMem acc rawCtx ⋆ R) m ∧
        DigestFrameBytesReadable R dataPtr dataBs ∧
        ∀ m', (BsslSha512CtxMem (acc ++ dataBs) rawCtx ⋆ R) m' → Q () m'

/-- Spec of `bssl_md_sha512_final(out64, raw_ctx)`: finalizes `BsslSha512CtxMem` into `out64`
(`Sha512.Spec.sha512 acc`) and zeroes `rawCtx`. -/
def bsslMdSha512FinalSpec : Spec [i64, i64] [] :=
  fun (out64, rawCtx, ()) m Q _ =>
    ∃ (acc : List UInt8) (R : Mem 64 → Prop),
      acc.length < 2 ^ 96 ∧
      (region out64 64 ⋆ BsslSha512CtxMem acc rawCtx ⋆ R) m ∧
      ∀ m',
        (Eq ((Sha512.Spec.sha512 acc).At out64) ⋆
          Eq ((List.replicate bsslSha512CtxBytes (0 : UInt8)).At rawCtx) ⋆ R) m' →
        Q () m'

/-- Spec of `bssl_rsa_hash_len(hash_id) -> size_t`: returns `32`/`48`/`64` or `0`. -/
def bsslRsaHashLenSpec : Spec [i32] [i64] :=
  fun (hashId, ()) m Q _ =>
    let len := match RsaHashAlg.ofId? (UInt32.ofBitVec hashId) with
      | some alg => alg.digestLen
      | none => 0
    Q (BitVec.ofNat 64 len, ()) m

/-- Spec of `bssl_rsa_tls13_scheme_to_hash(sig_alg, out_hash_id) -> i32`: maps `0x0804`/`0x0805`/
`0x0806` to `0`/`1`/`2`. -/
def bsslRsaTls13SchemeToHashSpec : Spec [i16, i64] [i32] :=
  fun (sigAlg, outPtr, ()) m Q _ =>
    if outPtr = 0#64 then
      Q (0#32, ()) m
    else
      match rsaPssHashAlgOfTlsScheme (UInt16.ofBitVec sigAlg) with
      | none => Q (0#32, ()) m
      | some alg =>
        ∃ (R : Mem 64 → Prop),
          (region outPtr 4 ⋆ R) m ∧
          ∀ m', (cell (t := i32) outPtr alg.toId.toBitVec ⋆ R) m' → Q (1#32, ()) m'

/-- Spec of `rsa_hash_init(hash_id, ctx208) -> i32`. -/
def rsaHashInitSpec : Spec [i32, i64] [i32] :=
  fun (hashId, ctx208, ()) m Q _ =>
    match RsaHashAlg.ofId? (UInt32.ofBitVec hashId) with
    | none => Q (0#32, ()) m
    | some alg =>
      ∃ (R : Mem 64 → Prop),
        (region ctx208 208 ⋆ R) m ∧
        ∀ m', (RsaHashCtxMem alg [] ctx208 ⋆ R) m' → Q (1#32, ()) m'

/-- Spec of `rsa_hash_update(hash_id, ctx208, data, len) -> i32`. -/
def rsaHashUpdateSpec (_ro : RoState) : Spec [i32, i64, i64, i64] [i32] :=
  fun (hashId, ctx208, dataPtr, len, ()) m Q _ =>
    match RsaHashAlg.ofId? (UInt32.ofBitVec hashId) with
    | none => Q (0#32, ()) m
    | some alg =>
      if len = 0#64 then
        Q (1#32, ()) m
      else
        ∃ (acc dataBs : List UInt8) (R : Mem 64 → Prop),
          dataBs.length = len.toNat ∧
          acc.length + dataBs.length < rsaHashMaxBytes alg ∧
          (RsaHashCtxMem alg acc ctx208 ⋆ R) m ∧
          DigestFrameBytesReadable R dataPtr dataBs ∧
          ∀ m', (RsaHashCtxMem alg (acc ++ dataBs) ctx208 ⋆ R) m' → Q (1#32, ()) m'

/-- Spec of `rsa_hash_final(hash_id, out, ctx208) -> i32`. -/
def rsaHashFinalSpec : Spec [i32, i64, i64] [i32] :=
  fun (hashId, outPtr, ctx208, ()) m Q _ =>
    match RsaHashAlg.ofId? (UInt32.ofBitVec hashId) with
    | none => Q (0#32, ()) m
    | some alg =>
      ∃ (acc : List UInt8) (R : Mem 64 → Prop),
        acc.length < rsaHashMaxBytes alg ∧
        (region outPtr alg.digestLen ⋆ RsaHashCtxMem alg acc ctx208 ⋆ R) m ∧
        ∀ m', (Eq ((rsaHashDigest alg acc).At outPtr) ⋆ region ctx208 208 ⋆ R) m' →
          Q (1#32, ()) m'

/-- Spec of `bssl_pkcs1_mgf1(out, out_len, seed, seed_len, hash_id) -> i32`: RFC 8017 B.2.1
`MGF1` matching `Ref.RsaPss.mgf1`. -/
def bsslPkcs1Mgf1Spec (ro : RoState) : Spec [i64, i64, i64, i64, i32] [i32] :=
  fun (outPtr, outLen, seedPtr, seedLen, hashId, ()) m Q _ =>
    match RsaHashAlg.ofId? (UInt32.ofBitVec hashId) with
    | none => Q (0#32, ()) m
    | some alg =>
      if (outLen ≠ 0#64 ∧ outPtr = 0#64) ∨ (seedLen ≠ 0#64 ∧ seedPtr = 0#64) then
        Q (0#32, ()) m
      else
        ∃ (seedBs : List UInt8) (R : Mem 64 → Prop),
          seedBs.length = seedLen.toNat ∧
          outLen.toNat ≤ rsaMaxBytes ∧
          seedLen.toNat + 4 < rsaHashMaxBytes alg ∧
          (region outPtr outLen.toNat ⋆ R) m ∧
          (seedLen = 0#64 ∨ DigestFrameBytesReadable R seedPtr seedBs) ∧
          (m.inter ro.mem = ∅ → True) ∧
          ∀ m', (Eq ((mgf1 (rsaHashDigest alg) alg.digestLen seedBs outLen.toNat).At outPtr) ⋆
            R) m' → Q (1#32, ()) m'

/-- Spec of `bssl_rsa_verify_pkcs1_pss_mgf1(mod_bits, hash_id, mhash, mhash_len, em, em_len)
-> i32`: RFC 8017 §9.1.2 `EMSA-PSS-VERIFY` with strict `sLen == hLen`. -/
def bsslRsaVerifyPkcs1PssMgf1Spec (ro : RoState) :
    Spec [i32, i32, i64, i64, i64, i64] [i32] :=
  fun (modBits, hashId, mHashPtr, mHashLen, emPtr, emLen, ()) m Q _ =>
    RsaPssRodataOk ro ∧ m.inter ro.mem = ∅ ∧ rsaNullReserved ro m ∧
    match RsaHashAlg.ofId? (UInt32.ofBitVec hashId) with
    | none => Q (0#32, ()) m
    | some alg =>
      if modBits.toNat < rsaMinBits ∨ modBits.toNat > rsaMaxBits ∨
          mHashPtr = 0#64 ∨ emPtr = 0#64 ∨ mHashLen.toNat ≠ alg.digestLen ∨
          emLen.toNat ≠ (modBits.toNat + 7) / 8 then
        Q (0#32, ()) m
      else
        ∃ (mHashBs emBs : List UInt8) (R : Mem 64 → Prop),
          mHashBs.length = mHashLen.toNat ∧ emBs.length = emLen.toNat ∧
          R m ∧
          DigestFrameBytesReadable R mHashPtr mHashBs ∧
          DigestFrameBytesReadable R emPtr emBs ∧
          Q (if emsaPssVerify (rsaHashDigest alg) alg.digestLen mHashBs emBs
               modBits.toNat alg.digestLen then 1#32 else 0#32, ()) m

/-! ## 5. Strict DER `RSAPublicKey`, X.509 RSA SPKI & TLS 1.3 CV Specs (`5` functions) -/

/-- Spec of `bssl_rsa_parse_der_uint_bytes(cbs, out_val) -> i32`: strict DER unsigned `INTEGER`
matching `Ref.RsaPss.parseDerUintBytes`. -/
def bsslRsaParseDerUintBytesSpec (ro : RoState) : Spec [i64, i64] [i32] :=
  fun (cbsPtr, outPtr, ()) m Q _ =>
    if cbsPtr = 0#64 ∨ outPtr = 0#64 then
      Q (0#32, ()) m
    else
      ∃ (cbs : CBS) (bs : List UInt8) (R : Mem 64 → Prop),
        CbsMemWf cbs bs ∧ cbs.data ≠ 0#64 ∧ rsaNullReserved ro m ∧
        (Eq (cbs.At cbsPtr) ⋆ region outPtr 16 ⋆ R) m ∧
        RsaFrameBytesReadable ro m R cbs.data bs ∧
        match parseDerUintBytes bs with
        | none =>
          ∀ m', (region cbsPtr 16 ⋆ region outPtr 16 ⋆ R) m' → Q (0#32, ()) m'
        | some (valBs, restBs) =>
          let hdrLen := bs.length - restBs.length - valBs.length
          let outCbs : CBS := ⟨cbs.data + BitVec.ofNat 64 hdrLen, BitVec.ofNat 64 valBs.length⟩
          let cbs' : CBS := ⟨cbs.data + BitVec.ofNat 64 (bs.length - restBs.length),
                             BitVec.ofNat 64 restBs.length⟩
          ∀ m', (Eq (cbs'.At cbsPtr) ⋆ Eq (outCbs.At outPtr) ⋆ R) m' → Q (1#32, ()) m'

/-- Spec of `bssl_rsa_parse_public_key_der(der, der_len, out_pub) -> i32`: parses strict DER
`RSAPublicKey` matching `Ref.RsaPss.parseRsaPublicKeyDer`. -/
def bsslRsaParsePublicKeyDerSpec (ro : RoState) : Spec [i64, i64, i64] [i32] :=
  fun (derPtr, derLen, outPubPtr, ()) m Q _ =>
    if derPtr = 0#64 ∨ outPubPtr = 0#64 then
      Q (0#32, ()) m
    else
      ∃ (derBs : List UInt8) (R : Mem 64 → Prop),
        derBs.length = derLen.toNat ∧ derPtr.toNat + derBs.length < 2 ^ 64 ∧
        rsaNullReserved ro m ∧
        (region outPubPtr bsslRsaPubKeyBytes ⋆ R) m ∧
        RsaFrameBytesReadable ro m R derPtr derBs ∧
        match parseRsaPublicKeyDer derBs with
        | none =>
          ∀ m', (region outPubPtr bsslRsaPubKeyBytes ⋆ R) m' → Q (0#32, ()) m'
        | some pub =>
          ∀ m' (nLimbs : List (BitVec 64)) (e : BitVec 64) (nBits nLimbsCnt : BitVec 32),
            nLimbs.length = rsaMaxLimbs →
            rsaPubKeyStructValid nLimbs e nBits nLimbsCnt = true →
            rsaPubKeyOfStruct nLimbs e nBits = pub →
            (BsslRsaPubKeyMem nLimbs e nBits nLimbsCnt outPubPtr ⋆ R) m' →
            Q (1#32, ()) m'

/-- Spec of `bssl_rsa_parse_spki_der(spki_der, spki_len, out_pub) -> i32`: parses strict X.509
RSA SPKI (`1.2.840.113549.1.1.1` + `NULL`) matching `Ref.RsaPss.parseRsaSpkiDer`. -/
def bsslRsaParseSpkiDerSpec (ro : RoState) : Spec [i64, i64, i64] [i32] :=
  fun (spkiPtr, spkiLen, outPubPtr, ()) m Q _ =>
    RsaPssRodataOk ro ∧ m.inter ro.mem = ∅ ∧
    if spkiPtr = 0#64 ∨ outPubPtr = 0#64 then
      Q (0#32, ()) m
    else
      ∃ (spkiBs : List UInt8) (R : Mem 64 → Prop),
        spkiBs.length = spkiLen.toNat ∧ spkiPtr.toNat + spkiBs.length < 2 ^ 64 ∧
        rsaNullReserved ro m ∧
        (region outPubPtr bsslRsaPubKeyBytes ⋆ R) m ∧
        RsaFrameBytesReadable ro m R spkiPtr spkiBs ∧
        match parseRsaSpkiDer spkiBs with
        | none =>
          ∀ m', (region outPubPtr bsslRsaPubKeyBytes ⋆ R) m' → Q (0#32, ()) m'
        | some pub =>
          ∀ m' (nLimbs : List (BitVec 64)) (e : BitVec 64) (nBits nLimbsCnt : BitVec 32),
            nLimbs.length = rsaMaxLimbs →
            rsaPubKeyStructValid nLimbs e nBits nLimbsCnt = true →
            rsaPubKeyOfStruct nLimbs e nBits = pub →
            (BsslRsaPubKeyMem nLimbs e nBits nLimbsCnt outPubPtr ⋆ R) m' →
            Q (1#32, ()) m'

/-- Spec of `bssl_rsa_pss_verify_hash(pub, hash_id, mhash, mhash_len, sig, sig_len) -> i32`:
end-to-end RSA-PSS verification on a pre-computed digest matching `Ref.RsaPss.rsaPssVerifyHash`. -/
def bsslRsaPssVerifyHashSpec (ro : RoState) : Spec [i64, i32, i64, i64, i64, i64] [i32] :=
  fun (pubPtr, hashId, mHashPtr, mHashLen, sigPtr, sigLen, ()) m Q _ =>
    RsaPssRodataOk ro ∧ m.inter ro.mem = ∅ ∧ rsaNullReserved ro m ∧
    if pubPtr = 0#64 ∨ mHashPtr = 0#64 ∨ sigPtr = 0#64 then
      Q (0#32, ()) m
    else
      ∃ (nLimbs : List (BitVec 64)) (e : BitVec 64) (nBits nLimbsCnt : BitVec 32)
        (mHashBs sigBs : List UInt8) (R : Mem 64 → Prop),
        nLimbs.length = rsaMaxLimbs ∧
        mHashBs.length = mHashLen.toNat ∧ sigBs.length = sigLen.toNat ∧
        (BsslRsaPubKeyMem nLimbs e nBits nLimbsCnt pubPtr ⋆ R) m ∧
        DigestFrameBytesReadable R mHashPtr mHashBs ∧
        BytesReadable ro m sigPtr sigBs ∧
        match RsaHashAlg.ofId? (UInt32.ofBitVec hashId) with
        | none => Q (0#32, ()) m
        | some alg =>
          let ok := rsaPubKeyStructValid nLimbs e nBits nLimbsCnt &&
            rsaPssVerifyHash (rsaHashDigest alg) alg.digestLen
              (rsaPubKeyOfStruct nLimbs e nBits) mHashBs sigBs
          Q (if ok then 1#32 else 0#32, ()) m

/-- Spec of `bssl_rsa_pss_verify_tls13_cv(pub, sig_alg, cv_input, cv_input_len, sig, sig_len)
-> i32`: TLS 1.3 `CertificateVerify` RSA-PSS verifier for `0x0804`/`0x0805`/`0x0806`. -/
def bsslRsaPssVerifyTls13CvSpec (ro : RoState) : Spec [i64, i16, i64, i64, i64, i64] [i32] :=
  fun (pubPtr, sigAlg, cvPtr, cvLen, sigPtr, sigLen, ()) m Q _ =>
    RsaPssRodataOk ro ∧ m.inter ro.mem = ∅ ∧ rsaNullReserved ro m ∧
    if pubPtr = 0#64 ∨ sigPtr = 0#64 ∨ (cvLen ≠ 0#64 ∧ cvPtr = 0#64) then
      Q (0#32, ()) m
    else
      match rsaPssHashAlgOfTlsScheme (UInt16.ofBitVec sigAlg) with
      | none => Q (0#32, ()) m
      | some alg =>
        ∃ (nLimbs : List (BitVec 64)) (e : BitVec 64) (nBits nLimbsCnt : BitVec 32)
          (cvBs sigBs : List UInt8) (R : Mem 64 → Prop),
          nLimbs.length = rsaMaxLimbs ∧
          cvBs.length = cvLen.toNat ∧ cvLen.toNat < rsaHashMaxBytes alg ∧
          sigBs.length = sigLen.toNat ∧
          (BsslRsaPubKeyMem nLimbs e nBits nLimbsCnt pubPtr ⋆ R) m ∧
          (cvLen = 0#64 ∨ DigestFrameBytesReadable R cvPtr cvBs) ∧
          BytesReadable ro m sigPtr sigBs ∧
          let ok := rsaPubKeyStructValid nLimbs e nBits nLimbsCnt &&
            rsaPssVerify (rsaHashDigest alg) alg.digestLen
              (rsaPubKeyOfStruct nLimbs e nBits) cvBs sigBs
          Q (if ok then 1#32 else 0#32, ()) m

/-! ## 6. Canonical `SpecEntry` Table (`Src/Crypto/Fipsmodule/Rsa/RsaPss.lean` 1-to-1) -/

/-- Canonical `SpecEntry` table matching all `29` functions in `Src.Crypto.Fipsmodule.Rsa.RsaPss`
1-to-1 in exact topological order. -/
def specs (ro : RoState) : List SpecEntry :=
  [ ⟨"bssl_rsa_mul64_128", [i64, i64, i64], [i64], bsslRsaMul64128Spec, true⟩
  , ⟨"bssl_rsa_mont_n0", [i64], [i64], bsslRsaMontN0Spec, true⟩
  , ⟨"bssl_rsa_limbs_ge", [i64, i64, i64], [i32], bsslRsaLimbsGeSpec, true⟩
  , ⟨"bssl_rsa_limbs_sub_raw", [i64, i64, i64, i64], [i64], bsslRsaLimbsSubRawSpec, true⟩
  , ⟨"bssl_rsa_limbs_double_mod", [i64, i64, i64], [], bsslRsaLimbsDoubleModSpec, true⟩
  , ⟨"bssl_rsa_mont_r2", [i64, i64, i64], [], bsslRsaMontR2Spec, true⟩
  , ⟨"rsa_cios_mul_add", [i64, i64, i64, i64], [], rsaCiosMulAddSpec, true⟩
  , ⟨"rsa_cios_reduce_step", [i64, i64, i64, i64], [], rsaCiosReduceStepSpec, true⟩
  , ⟨"bssl_rsa_mont_mul", [i64, i64, i64, i64, i64, i64], [], bsslRsaMontMulSpec, true⟩
  , ⟨"bssl_rsa_mod_exp_pub", [i64, i64, i64, i64, i64], [i32], bsslRsaModExpPubSpec, true⟩
  , ⟨"bssl_rsa_bytes_to_limbs", [i64, i64, i64, i64], [i32], bsslRsaBytesToLimbsSpec ro, true⟩
  , ⟨"bssl_rsa_limbs_to_bytes", [i64, i64, i64, i64], [], bsslRsaLimbsToBytesSpec, true⟩
  , ⟨"bssl_rsa_check_public_key", [i64], [i32], bsslRsaCheckPublicKeySpec, true⟩
  , ⟨"bssl_rsa_verify_raw", [i64, i64, i64, i64, i64], [i32], bsslRsaVerifyRawSpec ro, true⟩
  , ⟨"bssl_md_sha512_init", [i64], [], bsslMdSha512InitSpec, true⟩
  , ⟨"bssl_md_sha512_update", [i64, i64, i64], [], bsslMdSha512UpdateSpec ro, true⟩
  , ⟨"bssl_md_sha512_final", [i64, i64], [], bsslMdSha512FinalSpec, true⟩
  , ⟨"bssl_rsa_hash_len", [i32], [i64], bsslRsaHashLenSpec, true⟩
  , ⟨"bssl_rsa_tls13_scheme_to_hash", [i16, i64], [i32], bsslRsaTls13SchemeToHashSpec, true⟩
  , ⟨"rsa_hash_init", [i32, i64], [i32], rsaHashInitSpec, true⟩
  , ⟨"rsa_hash_update", [i32, i64, i64, i64], [i32], rsaHashUpdateSpec ro, true⟩
  , ⟨"rsa_hash_final", [i32, i64, i64], [i32], rsaHashFinalSpec, true⟩
  , ⟨"bssl_pkcs1_mgf1", [i64, i64, i64, i64, i32], [i32], bsslPkcs1Mgf1Spec ro, true⟩
  , ⟨"bssl_rsa_verify_pkcs1_pss_mgf1", [i32, i32, i64, i64, i64, i64], [i32],
     bsslRsaVerifyPkcs1PssMgf1Spec ro, true⟩
  , ⟨"bssl_rsa_parse_der_uint_bytes", [i64, i64], [i32], bsslRsaParseDerUintBytesSpec ro, true⟩
  , ⟨"bssl_rsa_parse_public_key_der", [i64, i64, i64], [i32],
     bsslRsaParsePublicKeyDerSpec ro, true⟩
  , ⟨"bssl_rsa_parse_spki_der", [i64, i64, i64], [i32], bsslRsaParseSpkiDerSpec ro, true⟩
  , ⟨"bssl_rsa_pss_verify_hash", [i64, i32, i64, i64, i64, i64], [i32],
     bsslRsaPssVerifyHashSpec ro, true⟩
  , ⟨"bssl_rsa_pss_verify_tls13_cv", [i64, i16, i64, i64, i64, i64], [i32],
     bsslRsaPssVerifyTls13CvSpec ro, true⟩ ]

end

end LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Rsa.RsaPss
