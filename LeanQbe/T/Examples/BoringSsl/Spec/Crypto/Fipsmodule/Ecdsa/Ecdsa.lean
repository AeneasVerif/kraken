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
public import LeanQbe.T.Native.NatBytes
public import LeanQbe.T.Examples.Bignum
public import LeanQbe.T.Examples.FiatCrypto.Kit.SatLimbMath
public import LeanQbe.T.Examples.FiatCrypto.P256.P256AddSubMath
public import LeanQbe.T.Examples.FiatCrypto.P256Ecc.CurveMath
public import LeanQbe.T.Examples.Crypto.Sha256.Spec
public import LeanQbe.T.Examples.Crypto.HmacHkdf.Spec
public import LeanQbe.T.Examples.BoringSsl.Ref.Base
public import LeanQbe.T.Examples.BoringSsl.Ref.Der
public import LeanQbe.T.Examples.BoringSsl.Ref.EcdsaP256
public import LeanQbe.T.Examples.BoringSsl.Spec.Ref.EcdsaP256
public import LeanQbe.T.Examples.BoringSsl.Spec.Core
public import LeanQbe.T.Examples.BoringSsl.Src.Header

/-!
# Canonical Specifications for BoringSSL ECDSA-P256 (`Spec.Crypto.Fipsmodule.Ecdsa.Ecdsa`)

Pure `[P-Spec]` specification module (`0` theorems, `0` `meta import`, `0` `Proof.*`/`Src.Crypto.*`
imports) for all `30` C++0 functions in `Src/Crypto/Fipsmodule/Ecdsa/Ecdsa.lean` (pinned upstream
BoringSSL `22d599422c6e`):
- 1–12: constant-time limb I/O & branchless scalar arithmetic mod `n256` (`ecdsa_load_u64_le` ..
  `ecdsa_ord_inv0_mont`)
- 13–14: one-shot SHA-256 & 32-byte-key HMAC-SHA256 (`ecdsa_sha256_one_shot`,
  `ecdsa_hmac_sha256_k32`)
- 15–19: SEC1 pubkey validation & strict canonical DER `ECDSA_SIG` codec
  (`bssl_ecdsa_p256_pubkey_valid` .. `bssl_ecdsa_sig_der_encode`)
- 20–23: ECDSA-P256 verification (`ecdsa_aff_to_jac_mont` .. `bssl_ecdsa_verify_p256_sha256`)
- 24–26: constant-time explicit-nonce & RFC 6979 / hedged signing
  (`bssl_ecdsa_sign_p256_fixed_nonce` .. `bssl_ecdsa_sign_p256_sha256`)
- 27–30: X.509 OID matchers & RFC 8446 §4.4.3 `0x0403` `CertificateVerify` hooks.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Ecdsa.Ecdsa

@[expose] public section

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Native
open LeanQbe.T.Examples.Bignum
open LeanQbe.T.Examples.FiatCrypto.Kit.SatLimbMath
open LeanQbe.T.Examples.FiatCrypto.P256.P256AddSubMath
open LeanQbe.T.Examples.FiatCrypto.P256Ecc
open LeanQbe.T.Examples.Crypto
open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Src

/-! ## 1. Shared `.rodata`, Readability, & Limb Memory Predicates -/

/-- Read-only byte slice readable from mutable RAM `m` (permits arbitrary aliasing). -/
def EcdsaRamReadable (m : Mem 64) (p : BitVec 64) (bs : List UInt8) : Prop :=
  ∃ R, (Eq (bs.At p) ⋆ R) m

/-- Read-only byte slice readable from frame `R` (disjoint from mutated output) or disjoint
`.rodata` `ro.mem`. -/
def EcdsaFrameReadable (ro : RoState) (m : Mem 64) (R : Mem 64 → Prop)
    (p : BitVec 64) (bs : List UInt8) : Prop :=
  (∀ mr, R mr → ∃ R', (Eq (bs.At p) ⋆ R') mr) ∨
  (m.inter ro.mem = ∅ ∧ ∃ R_ro, (Eq (bs.At p) ⋆ R_ro) ro.mem)

/-- Pure null-address reservation guaranteeing non-empty `.stackalloc` allocations return a
non-null pointer (`p ≠ 0#64`). -/
def ecdsaNullReserved (ro : RoState) (m : Mem 64) : Prop :=
  (0#64 : BitVec 64) ∈ m ∨ (0#64 : BitVec 64) ∈ ro.mem

/-- `.rodata` symbol presence with non-null address and exact bytes `bs`. -/
def EcdsaRoHasBytes (ro : RoState) (nm : Sym) (bs : List UInt8) : Prop :=
  ∃ p R_ro, ro.addr nm = some p ∧ p ≠ 0#64 ∧ (Eq (bs.At p) ⋆ R_ro) ro.mem

/-- `.rodata` bundle for all `11` constant tables in `Src.Crypto.Fipsmodule.Ecdsa.Ecdsa`. -/
structure EcdsaRoOk (ro : RoState) : Prop where
  field : EcdsaRoHasBytes ro "k_p256_field" (bytes64 (limbs64ToBv p256Limbs))
  order : EcdsaRoHasBytes ro "k_p256_order" (bytes64 (limbs64ToBv n256Limbs))
  order_rr : EcdsaRoHasBytes ro "k_p256_order_rr" (bytes64 (limbs64ToBv n256R2Limbs))
  field_r : EcdsaRoHasBytes ro "k_p256_field_r" (bytes64 (limbs64ToBv p256MontOneLimbs))
  field_rr : EcdsaRoHasBytes ro "k_p256_field_rr" (bytes64 (limbs64ToBv p256R2Limbs))
  gen_le : EcdsaRoHasBytes ro "k_p256_gen_le" (decodeBytesAux Gx 32 ++ decodeBytesAux Gy 32)
  inv_p : EcdsaRoHasBytes ro "k_ord_inv_p" (kOrdInvChain.map fun p => UInt8.ofNat p.1)
  inv_i : EcdsaRoHasBytes ro "k_ord_inv_i" (kOrdInvChain.map fun p => UInt8.ofNat p.2)
  oid_ec : EcdsaRoHasBytes ro "k_oid_ec_public_key" kOidEcPublicKey
  oid_p256 : EcdsaRoHasBytes ro "k_oid_prime256v1" kOidPrime256v1
  oid_sig : EcdsaRoHasBytes ro "k_oid_ecdsa_sha256" kOidEcdsaWithSha256

/-- Canonical 4-limb (32-byte) field element at `p` with value `v < p256`. -/
def EcdsaFeMem (p : BitVec 64) (v : Nat) : Mem 64 → Prop :=
  fun m => ∃ xs : List (BitVec 64), xs.length = 4 ∧ limbsVal xs = v ∧ v < p256 ∧ array64 p xs m

/-- Canonical 96-byte Jacobian point `(P.X, P.Y, P.Z)` at `p, p+32, p+64`. -/
def EcdsaJacMem (p : BitVec 64) (P : JacPt) : Mem 64 → Prop :=
  EcdsaFeMem p P.X ⋆ EcdsaFeMem (p + 32#64) P.Y ⋆ EcdsaFeMem (p + 64#64) P.Z

/-- Canonical 64-byte affine point `(x, y)` at `p, p+32`. -/
def EcdsaAffMem (p : BitVec 64) (x y : Nat) : Mem 64 → Prop :=
  EcdsaFeMem p x ⋆ EcdsaFeMem (p + 32#64) y

/-- Encode an `Option UInt8` RFC 8446 alert outcome as signed `i32` (`1` on `none`, `-alert` on
`some alert`). -/
def tls13CvAlertI32 : Option UInt8 → BitVec 32
  | none => 1#32
  | some a => 0#32 - BitVec.setWidth 32 a.toBitVec

/-! ## 2. Limb Load/Store & Scalar Mod `n256` Arithmetic Specs (`1`..`12`) -/

/-- `1. ecdsa_load_u64_le(p) -> u64`: reads `8` bytes from RAM or `.rodata` without mutating `m`. -/
def ecdsaLoadU64LeSpec (ro : RoState) : Spec [i64] [i64] :=
  fun (p, ()) m Q _ =>
    ∃ (bs : List UInt8),
      bs.length = 8 ∧ BytesReadable ro m p bs ∧
      Q (BitVec.ofNat 64 (littleEndian bs), ()) m

/-- `2. ecdsa_store_u64_le(p, v)`: writes little-endian `8` bytes of `v` into `region p 8`. -/
def ecdsaStoreU64LeSpec : Spec [i64, i64] [] :=
  fun (p, v, ()) m Q _ =>
    ∃ (R : Mem 64 → Prop),
      (region p 8 ⋆ R) m ∧
      ∀ m', (Eq ((Int.toBytes 8 v.toInt).At p) ⋆ R) m' → Q () m'

/-- `3. ecdsa_u8_to_u64x4(out4, in32)`: decodes `32` LE bytes (RAM or `.rodata`) into `array64`
(supports arbitrary aliasing when `out4` is disjoint from `in32` or `in32` is in frame `R` /
`.rodata`). -/
def ecdsaU8ToU64x4Spec (ro : RoState) : Spec [i64, i64] [] :=
  fun (out4, in32, ()) m Q _ =>
    ∃ (bs : List UInt8) (R : Mem 64 → Prop),
      bs.length = 32 ∧ (region out4 32 ⋆ R) m ∧
      EcdsaFrameReadable ro m R in32 bs ∧
      ∀ (xs : List (BitVec 64)) m',
        xs.length = 4 → bytes64 xs = bs → limbsVal xs = littleEndian bs →
        (array64 out4 xs ⋆ R) m' → Q () m'

/-- `4. ecdsa_u64x4_to_u8(out32, in4)`: encodes `4` LE `u64` limbs (from frame `R` or `.rodata`)
into `32` bytes at `out32`. -/
def ecdsaU64x4ToU8Spec (ro : RoState) : Spec [i64, i64] [] :=
  fun (out32, in4, ()) m Q _ =>
    ∃ (xs : List (BitVec 64)) (R : Mem 64 → Prop),
      xs.length = 4 ∧ (region out32 32 ⋆ R) m ∧
      EcdsaFrameReadable ro m R in4 (bytes64 xs) ∧
      ∀ m', (Eq ((bytes64 xs).At out32) ⋆ R) m' → Q () m'

/-- `5. ecdsa_mul64_128(a, b, out_lo, out_hi)`: branchless widening `64×64 -> 128` multiply. -/
def ecdsaMul64128Spec : Spec [i64, i64, i64, i64] [] :=
  fun (a, b, outLo, outHi, ()) m Q _ =>
    ∃ (R : Mem 64 → Prop),
      (region outLo 8 ⋆ region outHi 8 ⋆ R) m ∧
      let (lo, hi) := mulSplit64 a.toNat b.toNat
      ∀ m',
        (cell64 outLo (BitVec.ofNat 64 lo) ⋆ cell64 outHi (BitVec.ofNat 64 hi) ⋆ R) m' →
        Q () m'

/-- `6. ecdsa_fe_lt_p256(a4) -> u64`: branchless `limbsVal as < p256` check (`1#64` iff `< p256`,
else `0#64`), without mutating `m`. -/
def ecdsaFeLtP256Spec (ro : RoState) : Spec [i64] [i64] :=
  fun (a4, ()) m Q _ =>
    EcdsaRoOk ro ∧ m.inter ro.mem = ∅ ∧
    ∃ (as : List (BitVec 64)),
      as.length = 4 ∧ BytesReadable ro m a4 (bytes64 as) ∧
      Q (if limbsVal as < p256 then 1#64 else 0#64, ()) m

/-- `7. ecdsa_ord_cond_sub5(out4, in5)`: branchless `5 -> 4`-limb conditional subtract of `n256`
(reads `in5` from frame `R` or `.rodata`, scrubs local `d[4]`). -/
def ecdsaOrdCondSub5Spec (ro : RoState) : Spec [i64, i64] [] :=
  fun (out4, in5, ()) m Q _ =>
    EcdsaRoOk ro ∧ m.inter ro.mem = ∅ ∧
    ∃ (us : List (BitVec 64)) (R : Mem 64 → Prop),
      us.length = 5 ∧ (region out4 32 ⋆ R) m ∧
      EcdsaFrameReadable ro m R in5 (bytes64 us) ∧
      ∀ (rs : List (BitVec 64)) m',
        rs.length = 4 →
        bvToLimbs64 rs = ordCondSub5 (bvToLimbs64 us) →
        (limbsVal us < 2 * n256 → limbsVal rs = limbsVal us % n256 ∧ limbsVal rs < n256) →
        (array64 out4 rs ⋆ R) m' → Q () m'

/-- `8. ecdsa_ord_reduce_once(out4, in4)`: branchless `a mod n256` for any `a < 2^256` (supports
`out4 = in4` aliasing and `.rodata` `in4`, scrubs `tmp5[5]`). -/
def ecdsaOrdReduceOnceSpec (ro : RoState) : Spec [i64, i64] [] :=
  fun (out4, in4, ()) m Q _ =>
    EcdsaRoOk ro ∧ m.inter ro.mem = ∅ ∧
    ∃ (as : List (BitVec 64)) (R : Mem 64 → Prop),
      as.length = 4 ∧ (region out4 32 ⋆ R) m ∧
      BytesReadable ro m in4 (bytes64 as) ∧
      ∀ (rs : List (BitVec 64)) m',
        rs.length = 4 →
        bvToLimbs64 rs = ordReduceOnceLimbs (bvToLimbs64 as) →
        limbsVal rs = limbsVal as % n256 → limbsVal rs < n256 →
        (array64 out4 rs ⋆ R) m' → Q () m'

/-- `9. ecdsa_ord_add(out4, a4, b4)`: branchless `(a + b) mod n256` (supports arbitrary aliasing
and `.rodata` inputs, scrubs `sum5[5]`). -/
def ecdsaOrdAddSpec (ro : RoState) : Spec [i64, i64, i64] [] :=
  fun (out4, a4, b4, ()) m Q _ =>
    EcdsaRoOk ro ∧ m.inter ro.mem = ∅ ∧
    ∃ (as bs : List (BitVec 64)) (R : Mem 64 → Prop),
      as.length = 4 ∧ bs.length = 4 ∧ (region out4 32 ⋆ R) m ∧
      BytesReadable ro m a4 (bytes64 as) ∧ BytesReadable ro m b4 (bytes64 bs) ∧
      ∀ (rs : List (BitVec 64)) m',
        rs.length = 4 →
        bvToLimbs64 rs = ordAddLimbs (bvToLimbs64 as) (bvToLimbs64 bs) →
        (limbsVal as < n256 → limbsVal bs < n256 →
          limbsVal rs = ordAdd (limbsVal as) (limbsVal bs) ∧ limbsVal rs < n256) →
        (array64 out4 rs ⋆ R) m' → Q () m'

/-- `10. ecdsa_ord_mul_mont(out4, a4, b4)`: branchless 4-step CIOS Montgomery multiply mod `n256`
(unified across all 5 aliasing layouts + `.rodata` inputs, overflow-free for all `< 2^256`, exact
`ordMontMul < n256` whenever `b < n256`, scrubs `t[6]`). -/
def ecdsaOrdMulMontSpec (ro : RoState) : Spec [i64, i64, i64] [] :=
  fun (out4, a4, b4, ()) m Q _ =>
    EcdsaRoOk ro ∧ m.inter ro.mem = ∅ ∧
    ∃ (as bs : List (BitVec 64)) (R : Mem 64 → Prop),
      as.length = 4 ∧ bs.length = 4 ∧ (region out4 32 ⋆ R) m ∧
      BytesReadable ro m a4 (bytes64 as) ∧ BytesReadable ro m b4 (bytes64 bs) ∧
      ∀ (rs : List (BitVec 64)) m',
        rs.length = 4 →
        bvToLimbs64 rs = ordCiosMul (bvToLimbs64 as) (bvToLimbs64 bs) →
        (limbsVal bs < n256 →
          limbsVal rs = ordMontMul (limbsVal as) (limbsVal bs) ∧ limbsVal rs < n256) →
        (array64 out4 rs ⋆ R) m' → Q () m'

/-- `11. ecdsa_ord_sqr_n_mont(out4, a4, rep)`: `rep`-fold Montgomery squaring mod `n256` (supports
`out4 = a4` aliasing; exact `ordMontSqrN < n256` whenever `a < n256` and `rep ≥ 1`). -/
def ecdsaOrdSqrNMontSpec (ro : RoState) : Spec [i64, i64, i64] [] :=
  fun (out4, a4, rep, ()) m Q _ =>
    EcdsaRoOk ro ∧ m.inter ro.mem = ∅ ∧
    ∃ (as : List (BitVec 64)) (R : Mem 64 → Prop),
      as.length = 4 ∧
      ((out4 = a4 ∧ (array64 out4 as ⋆ R) m) ∨
       ((region out4 32 ⋆ R) m ∧ EcdsaFrameReadable ro m R a4 (bytes64 as))) ∧
      ∀ (rs : List (BitVec 64)) m',
        rs.length = 4 →
        (limbsVal as < n256 →
          limbsVal rs = ordMontSqrN (limbsVal as) rep.toNat ∧ limbsVal rs < n256) →
        (array64 out4 rs ⋆ R) m' → Q () m'

/-- `12. ecdsa_ord_inv0_mont(out4, in4)`: exact 27-step Brian Smith Fermat addition chain
`ordMontInvChain` modulo `n256` (supports `out4 = in4` aliasing, unrestricted CT `< 2^256` inputs,
scrubs `tbl[56]`). -/
def ecdsaOrdInv0MontSpec (ro : RoState) : Spec [i64, i64] [] :=
  fun (out4, in4, ()) m Q _ =>
    EcdsaRoOk ro ∧ m.inter ro.mem = ∅ ∧
    ∃ (as : List (BitVec 64)) (R : Mem 64 → Prop),
      as.length = 4 ∧ (region out4 32 ⋆ R) m ∧
      BytesReadable ro m in4 (bytes64 as) ∧
      ∀ (rs : List (BitVec 64)) m',
        rs.length = 4 →
        (limbsVal as < n256 →
          limbsVal rs = ordMontInvChain (limbsVal as) ∧ limbsVal rs < n256) →
        (array64 out4 rs ⋆ R) m' → Q () m'

/-! ## 3. SHA-256 & 32-Byte-Key HMAC-SHA256 Specs (`13`..`14`) -/

/-- `13. ecdsa_sha256_one_shot(out32, msg, msg_len)`: hashes `msg[0..msg_len)` (allows `msg_len = 0`
with arbitrary/null `msg`, and `out32` aliasing `msg`) into `region out32 32`, matching
`Sha256.sha256Digest msgBs`. -/
def ecdsaSha256OneShotSpec : Spec [i64, i64, i64] [] :=
  fun (out32, msgPtr, msgLen, ()) m Q _ =>
    ∃ (msgBs : List UInt8) (R : Mem 64 → Prop),
      msgBs.length = msgLen.toNat ∧ msgBs.length * 8 < 2 ^ 64 ∧
      (region out32 32 ⋆ R) m ∧
      (msgLen ≠ 0#64 → EcdsaRamReadable m msgPtr msgBs) ∧
      ∀ m', (Eq ((Sha256.sha256Digest msgBs).At out32) ⋆ R) m' → Q () m'

/-- `14. ecdsa_hmac_sha256_k32(out32, key32, msg, msg_len)`: branchless 32-byte-key RFC 2104
HMAC-SHA256 (supports arbitrary `out32`/`key32`/`msg` aliasing since `out32` is written only in
finalization, scrubs `ipad`/`opad`/`inner`). -/
def ecdsaHmacSha256K32Spec : Spec [i64, i64, i64, i64] [] :=
  fun (out32, keyPtr, msgPtr, msgLen, ()) m Q _ =>
    ∃ (keyBs msgBs : List UInt8) (R : Mem 64 → Prop),
      keyBs.length = 32 ∧ msgBs.length = msgLen.toNat ∧ (64 + msgBs.length) * 8 < 2 ^ 64 ∧
      (region out32 32 ⋆ R) m ∧
      EcdsaRamReadable m keyPtr keyBs ∧
      (msgLen ≠ 0#64 → EcdsaRamReadable m msgPtr msgBs) ∧
      ∀ m', (Eq ((HmacHkdf.hmacSha256 keyBs msgBs).At out32) ⋆ R) m' → Q () m'

/-! ## 4. SEC1 Public Key Validation & Canonical DER `ECDSA_SIG` Codec Specs (`15`..`19`) -/

/-- `15. bssl_ecdsa_p256_pubkey_valid(pub_sec1_65) -> i32`: rejects null with `0#32`, otherwise
returns `1#32` iff `ecdsaP256DecodePubSec1 pubBs` is `some _`, leaving `m` untouched. -/
def bsslEcdsaP256PubkeyValidSpec (ro : RoState) : Spec [i64] [i32] :=
  fun (pubPtr, ()) m Q _ =>
    if pubPtr = 0#64 then Q (0#32, ()) m
    else
      EcdsaRoOk ro ∧ m.inter ro.mem = ∅ ∧
      ∃ (pubBs : List UInt8),
        pubBs.length = 65 ∧ EcdsaRamReadable m pubPtr pubBs ∧
        Q (if (ecdsaP256DecodePubSec1 pubBs).isSome then 1#32 else 0#32, ()) m

/-- `16. ecdsa_der_parse_int32(seq, out_be32) -> i32`: parses one strict canonical positive DER
`INTEGER` (`≤ 32` B magnitude) from `CBS`, refining `Ref.ecdsaDerParseInt32`. -/
def ecdsaDerParseInt32Spec (ro : RoState) : Spec [i64, i64] [i32] :=
  fun (seqPtr, outPtr, ()) m Q _ =>
    ∃ (cbs : CBS) (bs : List UInt8) (R : Mem 64 → Prop),
      bs.length = cbs.len.toNat ∧
      (Eq (cbs.At seqPtr) ⋆ region outPtr 32 ⋆ R) m ∧
      EcdsaFrameReadable ro m R cbs.data bs ∧
      match ecdsaDerParseInt32 bs with
      | none => Q (0#32, ()) m
      | some (be32, rem) =>
        let adv := BitVec.ofNat 64 (bs.length - rem.length)
        let cbs' : CBS := { data := cbs.data + adv, len := cbs.len - adv }
        ∀ m', (Eq (cbs'.At seqPtr) ⋆ Eq (be32.At outPtr) ⋆ R) m' → Q (1#32, ()) m'

/-- `17. bssl_ecdsa_sig_der_decode(der, der_len, out_rs64) -> i32`: strict canonical DER
`SEQUENCE { INTEGER r, INTEGER s }` decoder (`8..72` B, `1 ≤ r, s < n256`), refining
`Ref.ecdsaDerDecodeSig`. Leaves `m` unchanged on failure. -/
def bsslEcdsaSigDerDecodeSpec (ro : RoState) : Spec [i64, i64, i64] [i32] :=
  fun (derPtr, derLen, outRsPtr, ()) m Q _ =>
    if derPtr = 0#64 ∨ outRsPtr = 0#64 then Q (0#32, ()) m
    else
      ∃ (derBs : List UInt8) (R : Mem 64 → Prop),
        derBs.length = derLen.toNat ∧
        (region outRsPtr 64 ⋆ R) m ∧
        EcdsaFrameReadable ro m R derPtr derBs ∧
        match ecdsaDerDecodeSig derBs with
        | none => Q (0#32, ()) m
        | some rs64 => ∀ m', (Eq (rs64.At outRsPtr) ⋆ R) m' → Q (1#32, ()) m'

/-- `18. ecdsa_der_write_int32(out, be32) -> size_t`: writes canonical positive DER `INTEGER`
(`3..35` B) into prefix of `region out 35`, refining `Ref.ecdsaDerEncodeInt32`. -/
def ecdsaDerWriteInt32Spec (ro : RoState) : Spec [i64, i64] [i64] :=
  fun (outPtr, bePtr, ()) m Q _ =>
    ∃ (beBs : List UInt8) (R : Mem 64 → Prop),
      beBs.length = 32 ∧ (region outPtr 35 ⋆ R) m ∧
      EcdsaFrameReadable ro m R bePtr beBs ∧
      let enc := ecdsaDerEncodeInt32 beBs
      ∀ m',
        (Eq (enc.At outPtr) ⋆
          region (outPtr + BitVec.ofNat 64 enc.length) (35 - enc.length) ⋆ R) m' →
        Q (BitVec.ofNat 64 enc.length, ()) m'

/-- `19. bssl_ecdsa_sig_der_encode(rs64, out_der, out_cap, out_len) -> i32`: canonical DER
`ECDSA_SIG` encoder refining `Ref.ecdsaDerEncodeSig`, zeroing `*out_len` on failure. -/
def bsslEcdsaSigDerEncodeSpec : Spec [i64, i64, i64, i64] [i32] :=
  fun (rsPtr, outDerPtr, outCap, outLenPtr, ()) m Q _ =>
    if outLenPtr = 0#64 then Q (0#32, ()) m
    else if rsPtr = 0#64 ∨ outDerPtr = 0#64 then
      ∃ (R : Mem 64 → Prop), (region outLenPtr 8 ⋆ R) m ∧
        ∀ m', (cell64 outLenPtr 0#64 ⋆ R) m' → Q (0#32, ()) m'
    else
      ∃ (rsBs : List UInt8) (R : Mem 64 → Prop),
        rsBs.length = 64 ∧
        (region outDerPtr outCap.toNat ⋆ region outLenPtr 8 ⋆ R) m ∧
        (∀ mr, R mr → EcdsaRamReadable mr rsPtr rsBs) ∧
        match ecdsaDerEncodeSig rsBs with
        | none =>
          ∀ m', (region outDerPtr outCap.toNat ⋆ cell64 outLenPtr 0#64 ⋆ R) m' → Q (0#32, ()) m'
        | some derBs =>
          if derBs.length ≤ outCap.toNat then
            ∀ m',
              (Eq (derBs.At outDerPtr) ⋆
                region (outDerPtr + BitVec.ofNat 64 derBs.length)
                  (outCap.toNat - derBs.length) ⋆
                cell64 outLenPtr (BitVec.ofNat 64 derBs.length) ⋆ R) m' →
              Q (1#32, ()) m'
          else
            ∀ m', (region outDerPtr outCap.toNat ⋆ cell64 outLenPtr 0#64 ⋆ R) m' → Q (0#32, ()) m'

/-! ## 5. ECDSA-P256 Verification Specs (`20`..`23`) -/

/-- `20. ecdsa_aff_to_jac_mont(jac96, aff64, nz)`: branchless lift of affine `(x, y)` + `nz` into
Montgomery Jacobian `jacToMont ⟨x, y, 1⟩` (if `nz ≠ 0`) or `JacPt.inf` (if `nz = 0`). -/
def ecdsaAffToJacMontSpec (ro : RoState) : Spec [i64, i64, i64] [] :=
  fun (jacPtr, affPtr, nz, ()) m Q _ =>
    EcdsaRoOk ro ∧ m.inter ro.mem = ∅ ∧
    ∃ (x y : Nat) (R : Mem 64 → Prop),
      (region jacPtr 96 ⋆ EcdsaAffMem affPtr x y ⋆ R) m ∧
      let P : JacPt := if nz = 0#64 then JacPt.inf else jacToMont ⟨x, y, 1⟩
      ∀ m', (EcdsaJacMem jacPtr P ⋆ EcdsaAffMem affPtr x y ⋆ R) m' → Q () m'

/-- `21. ecdsa_p256_cmp_x_coordinate(jac96, r_le32) -> i32`: inversion-free `X / Z² ≡ r (mod n256)`
check refining `Ref.ecdsaCmpXCoordMont P r`, leaving `m` untouched. -/
def ecdsaP256CmpXCoordinateSpec (ro : RoState) : Spec [i64, i64] [i32] :=
  fun (jacPtr, rPtr, ()) m Q _ =>
    EcdsaRoOk ro ∧ m.inter ro.mem = ∅ ∧
    ∃ (P : JacPt) (rs : List (BitVec 64)) (R : Mem 64 → Prop),
      rs.length = 4 ∧ 1 ≤ limbsVal rs ∧ limbsVal rs < n256 ∧
      (EcdsaJacMem jacPtr P ⋆ array64 rPtr rs ⋆ R) m ∧
      Q (if ecdsaCmpXCoordMont P (limbsVal rs) then 1#32 else 0#32, ()) m

/-- `22. bssl_ecdsa_verify_p256_fixed(pub_sec1_65, digest32, sig_rs64) -> i32`: raw 64-byte
`(r || s)` ECDSA-P256 verification refining `Ref.ecdsaP256VerifyFixed`, leaving `m` untouched. -/
def bsslEcdsaVerifyP256FixedSpec (ro : RoState) : Spec [i64, i64, i64] [i32] :=
  fun (pubPtr, digPtr, sigPtr, ()) m Q _ =>
    if pubPtr = 0#64 ∨ digPtr = 0#64 ∨ sigPtr = 0#64 then Q (0#32, ()) m
    else
      EcdsaRoOk ro ∧ m.inter ro.mem = ∅ ∧
      ∃ (pubBs digBs sigBs : List UInt8),
        pubBs.length = 65 ∧ digBs.length = 32 ∧ sigBs.length = 64 ∧
        EcdsaRamReadable m pubPtr pubBs ∧
        EcdsaRamReadable m digPtr digBs ∧
        EcdsaRamReadable m sigPtr sigBs ∧
        Q (if ecdsaP256VerifyFixed pubBs digBs sigBs then 1#32 else 0#32, ()) m

/-- `23. bssl_ecdsa_verify_p256_sha256(pub65, msg, msg_len, sig_der, sig_der_len) -> i32`:
full SHA-256 + canonical DER ECDSA-P256 verification refining `Spec.ecdsaP256VerifySha256`. -/
def bsslEcdsaVerifyP256Sha256Spec (ro : RoState) : Spec [i64, i64, i64, i64, i64] [i32] :=
  fun (pubPtr, msgPtr, msgLen, derPtr, derLen, ()) m Q _ =>
    if pubPtr = 0#64 ∨ derPtr = 0#64 ∨ (msgLen ≠ 0#64 ∧ msgPtr = 0#64) then Q (0#32, ()) m
    else
      EcdsaRoOk ro ∧ m.inter ro.mem = ∅ ∧ ecdsaNullReserved ro m ∧
      ∃ (pubBs msgBs derBs : List UInt8),
        pubBs.length = 65 ∧ msgBs.length = msgLen.toNat ∧ derBs.length = derLen.toNat ∧
        msgBs.length * 8 < 2 ^ 64 ∧
        EcdsaRamReadable m pubPtr pubBs ∧
        (msgLen ≠ 0#64 → EcdsaRamReadable m msgPtr msgBs) ∧
        BytesReadable ro m derPtr derBs ∧
        Q (if ecdsaP256VerifySha256 pubBs msgBs derBs then 1#32 else 0#32, ()) m

/-! ## 6. Constant-Time Explicit-Nonce & RFC 6979 / Hedged Signing Specs (`24`..`26`) -/

/-- `24. bssl_ecdsa_sign_p256_fixed_nonce(priv_d_be32, digest32, nonce_k_be32, out_rs64) -> i32`:
constant-time FIPS 186-4 signing refining `Ref.ecdsaP256SignFixedWithNonce`. Writes `rs64` on
success (`1#32`) or `0^64` on failure (`0#32`) into `region outRsPtr 64`, scrubbing all stack
secrets. -/
def bsslEcdsaSignP256FixedNonceSpec (ro : RoState) : Spec [i64, i64, i64, i64] [i32] :=
  fun (privPtr, digPtr, noncePtr, outRsPtr, ()) m Q _ =>
    if privPtr = 0#64 ∨ digPtr = 0#64 ∨ noncePtr = 0#64 ∨ outRsPtr = 0#64 then Q (0#32, ()) m
    else
      EcdsaRoOk ro ∧ m.inter ro.mem = ∅ ∧
      ∃ (privBs digBs nonceBs : List UInt8) (R : Mem 64 → Prop),
        privBs.length = 32 ∧ digBs.length = 32 ∧ nonceBs.length = 32 ∧
        (region outRsPtr 64 ⋆ R) m ∧
        EcdsaRamReadable m privPtr privBs ∧
        EcdsaRamReadable m digPtr digBs ∧
        EcdsaRamReadable m noncePtr nonceBs ∧
        match ecdsaP256SignFixedWithNonce privBs digBs nonceBs with
        | some rs64 => ∀ m', (Eq (rs64.At outRsPtr) ⋆ R) m' → Q (1#32, ()) m'
        | none => ∀ m', (Eq ((List.replicate 64 (0 : UInt8)).At outRsPtr) ⋆ R) m' → Q (0#32, ()) m'

/-- `25. bssl_ecdsa_sign_p256_sha256_nonce(priv, msg, msg_len, nonce, out_der, out_len) -> i32`:
explicit-nonce SHA-256 + canonical DER signing refining `Spec.ecdsaP256SignSha256Nonce`. -/
def bsslEcdsaSignP256Sha256NonceSpec (ro : RoState) :
    Spec [i64, i64, i64, i64, i64, i64] [i32] :=
  fun (privPtr, msgPtr, msgLen, noncePtr, outDerPtr, outLenPtr, ()) m Q _ =>
    if outLenPtr = 0#64 then Q (0#32, ()) m
    else if privPtr = 0#64 ∨ noncePtr = 0#64 ∨ outDerPtr = 0#64 ∨
        (msgLen ≠ 0#64 ∧ msgPtr = 0#64) then
      ∃ (R : Mem 64 → Prop), (region outLenPtr 8 ⋆ R) m ∧
        ∀ m', (cell64 outLenPtr 0#64 ⋆ R) m' → Q (0#32, ()) m'
    else
      EcdsaRoOk ro ∧ m.inter ro.mem = ∅ ∧ ecdsaNullReserved ro m ∧
      ∃ (privBs msgBs nonceBs : List UInt8) (R : Mem 64 → Prop),
        privBs.length = 32 ∧ msgBs.length = msgLen.toNat ∧ nonceBs.length = 32 ∧
        msgBs.length * 8 < 2 ^ 64 ∧
        (region outDerPtr 72 ⋆ region outLenPtr 8 ⋆ R) m ∧
        (∀ mr, R mr → EcdsaRamReadable mr privPtr privBs) ∧
        (msgLen ≠ 0#64 → ∀ mr, R mr → EcdsaRamReadable mr msgPtr msgBs) ∧
        (∀ mr, R mr → EcdsaRamReadable mr noncePtr nonceBs) ∧
        match ecdsaP256SignSha256Nonce privBs msgBs nonceBs with
        | some derBs =>
          ∀ m',
            (Eq (derBs.At outDerPtr) ⋆
              region (outDerPtr + BitVec.ofNat 64 derBs.length) (72 - derBs.length) ⋆
              cell64 outLenPtr (BitVec.ofNat 64 derBs.length) ⋆ R) m' →
            Q (1#32, ()) m'
        | none =>
          ∀ m', (region outDerPtr 72 ⋆ cell64 outLenPtr 0#64 ⋆ R) m' → Q (0#32, ()) m'

/-- `26. bssl_ecdsa_sign_p256_sha256(priv, msg, msg_len, entropy32, out_der, out_len) -> i32`:
RFC 6979 §3.2 deterministic (`entropy32 = 0`) / §3.6 hedged (`entropy32 ≠ 0`) SHA-256 + canonical
DER signing refining `Spec.ecdsaP256SignSha256`. -/
def bsslEcdsaSignP256Sha256Spec (ro : RoState) :
    Spec [i64, i64, i64, i64, i64, i64] [i32] :=
  fun (privPtr, msgPtr, msgLen, entPtr, outDerPtr, outLenPtr, ()) m Q _ =>
    if outLenPtr = 0#64 then Q (0#32, ()) m
    else if privPtr = 0#64 ∨ outDerPtr = 0#64 ∨ (msgLen ≠ 0#64 ∧ msgPtr = 0#64) then
      ∃ (R : Mem 64 → Prop), (region outLenPtr 8 ⋆ R) m ∧
        ∀ m', (cell64 outLenPtr 0#64 ⋆ R) m' → Q (0#32, ()) m'
    else
      EcdsaRoOk ro ∧ m.inter ro.mem = ∅ ∧ ecdsaNullReserved ro m ∧
      ∃ (privBs msgBs : List UInt8) (ent? : Option (List UInt8)) (R : Mem 64 → Prop),
        privBs.length = 32 ∧ msgBs.length = msgLen.toNat ∧ msgBs.length * 8 < 2 ^ 64 ∧
        (entPtr = 0#64 ↔ ent? = none) ∧
        (match ent? with
          | none => True
          | some entBs => entBs.length = 32 ∧ ∀ mr, R mr → EcdsaRamReadable mr entPtr entBs) ∧
        (region outDerPtr 72 ⋆ region outLenPtr 8 ⋆ R) m ∧
        (∀ mr, R mr → EcdsaRamReadable mr privPtr privBs) ∧
        (msgLen ≠ 0#64 → ∀ mr, R mr → EcdsaRamReadable mr msgPtr msgBs) ∧
        match ecdsaP256SignSha256 privBs msgBs ent? with
        | some derBs =>
          ∀ m',
            (Eq (derBs.At outDerPtr) ⋆
              region (outDerPtr + BitVec.ofNat 64 derBs.length) (72 - derBs.length) ⋆
              cell64 outLenPtr (BitVec.ofNat 64 derBs.length) ⋆ R) m' →
            Q (1#32, ()) m'
        | none =>
          ∀ m', (region outDerPtr 72 ⋆ cell64 outLenPtr 0#64 ⋆ R) m' → Q (0#32, ()) m'

/-! ## 7. X.509 OID Matchers & RFC 8446 `0x0403` `CertificateVerify` Specs (`27`..`30`) -/

/-- `27. bssl_x509_is_ecdsa_sha256_alg_seq(alg_ptr, alg_len) -> i32`: checks RFC 5758 §3.2
`ecdsa-with-SHA256` OID with absent parameters, refining `Ref.isEcdsaSha256AlgSeq`. -/
def bsslX509IsEcdsaSha256AlgSeqSpec (ro : RoState) : Spec [i64, i64] [i32] :=
  fun (algPtr, algLen, ()) m Q _ =>
    if algPtr = 0#64 ∨ algLen ≠ 10#64 then Q (0#32, ()) m
    else
      EcdsaRoOk ro ∧ m.inter ro.mem = ∅ ∧
      ∃ (algBs : List UInt8),
        algBs.length = 10 ∧ BytesReadable ro m algPtr algBs ∧
        Q (if isEcdsaSha256AlgSeq algBs then 1#32 else 0#32, ()) m

/-- `28. bssl_x509_is_p256_spki_alg_seq(alg_ptr, alg_len) -> i32`: checks RFC 5480 §2.1.1
`id-ecPublicKey` + `prime256v1`, refining `Ref.isP256SpkiAlgSeq`. -/
def bsslX509IsP256SpkiAlgSeqSpec (ro : RoState) : Spec [i64, i64] [i32] :=
  fun (algPtr, algLen, ()) m Q _ =>
    if algPtr = 0#64 ∨ algLen ≠ 19#64 then Q (0#32, ()) m
    else
      EcdsaRoOk ro ∧ m.inter ro.mem = ∅ ∧
      ∃ (algBs : List UInt8),
        algBs.length = 19 ∧ BytesReadable ro m algPtr algBs ∧
        Q (if isP256SpkiAlgSeq algBs then 1#32 else 0#32, ()) m

/-- `29. bssl_ecdsa_tls13_verify_cv_body(peer_pub65, sig_in, sig_in_len, cv_body, cv_len) -> i32`:
RFC 8446 §4.4.3 `0x0403` `CertificateVerify` verification refining `Spec.tls13VerifyCv0403`. -/
def bsslEcdsaTls13VerifyCvBodySpec (ro : RoState) : Spec [i64, i64, i64, i64, i64] [i32] :=
  fun (pubPtr, sigInPtr, sigInLen, cvPtr, cvLen, ()) m Q _ =>
    if pubPtr = 0#64 ∨ sigInPtr = 0#64 ∨ cvPtr = 0#64 then
      Q (tls13CvAlertI32 (some sslAdInternalError), ()) m
    else
      EcdsaRoOk ro ∧ m.inter ro.mem = ∅ ∧ ecdsaNullReserved ro m ∧
      cvPtr + 4#64 ≠ 0#64 ∧
      ∃ (pubBs sigInBs cvBs : List UInt8),
        pubBs.length = 65 ∧ sigInBs.length = sigInLen.toNat ∧ cvBs.length = cvLen.toNat ∧
        sigInBs.length * 8 < 2 ^ 64 ∧
        EcdsaRamReadable m pubPtr pubBs ∧
        (sigInLen ≠ 0#64 → EcdsaRamReadable m sigInPtr sigInBs) ∧
        BytesReadable ro m cvPtr cvBs ∧
        Q (tls13CvAlertI32 (tls13VerifyCv0403 pubBs sigInBs cvBs), ()) m

/-- `30. bssl_ecdsa_tls13_build_cv_msg(priv, ent, sig_in, sig_in_len, out_msg80, out_len) -> i32`:
RFC 8446 §4.4.3 `0x0403` `CertificateVerify` handshake message builder refining
`Spec.tls13BuildCv0403Msg`. -/
def bsslEcdsaTls13BuildCvMsgSpec (ro : RoState) :
    Spec [i64, i64, i64, i64, i64, i64] [i32] :=
  fun (privPtr, entPtr, sigInPtr, sigInLen, outMsgPtr, outLenPtr, ()) m Q _ =>
    if outLenPtr = 0#64 then Q (0#32, ()) m
    else if privPtr = 0#64 ∨ sigInPtr = 0#64 ∨ outMsgPtr = 0#64 then
      ∃ (R : Mem 64 → Prop), (region outLenPtr 8 ⋆ R) m ∧
        ∀ m', (cell64 outLenPtr 0#64 ⋆ R) m' → Q (0#32, ()) m'
    else
      EcdsaRoOk ro ∧ m.inter ro.mem = ∅ ∧ ecdsaNullReserved ro m ∧
      outMsgPtr + 8#64 ≠ 0#64 ∧
      ∃ (privBs sigInBs : List UInt8) (ent? : Option (List UInt8)) (R : Mem 64 → Prop),
        privBs.length = 32 ∧ sigInBs.length = sigInLen.toNat ∧ sigInBs.length * 8 < 2 ^ 64 ∧
        (entPtr = 0#64 ↔ ent? = none) ∧
        (match ent? with
          | none => True
          | some entBs => entBs.length = 32 ∧ ∀ mr, R mr → EcdsaRamReadable mr entPtr entBs) ∧
        (region outMsgPtr 80 ⋆ region outLenPtr 8 ⋆ R) m ∧
        (∀ mr, R mr → EcdsaRamReadable mr privPtr privBs) ∧
        (sigInLen ≠ 0#64 → ∀ mr, R mr → EcdsaRamReadable mr sigInPtr sigInBs) ∧
        match tls13BuildCv0403Msg privBs sigInBs ent? with
        | some msgBs =>
          ∀ m',
            (Eq (msgBs.At outMsgPtr) ⋆
              region (outMsgPtr + BitVec.ofNat 64 msgBs.length) (80 - msgBs.length) ⋆
              cell64 outLenPtr (BitVec.ofNat 64 msgBs.length) ⋆ R) m' →
            Q (1#32, ()) m'
        | none =>
          ∀ m',
            (Eq ((List.replicate 80 (0 : UInt8)).At outMsgPtr) ⋆
              cell64 outLenPtr 0#64 ⋆ R) m' →
            Q (0#32, ()) m'

/-! ## 8. Canonical `SpecEntry` Table (`Src/Crypto/Fipsmodule/Ecdsa/Ecdsa.lean` 1-to-1) -/

/-- Canonical `SpecEntry` table matching all `30` functions in
`Src.Crypto.Fipsmodule.Ecdsa.Ecdsa` 1-to-1. -/
def specs (ro : RoState) : List SpecEntry :=
  [ ⟨"ecdsa_load_u64_le", [i64], [i64], ecdsaLoadU64LeSpec ro, true⟩
  , ⟨"ecdsa_store_u64_le", [i64, i64], [], ecdsaStoreU64LeSpec, true⟩
  , ⟨"ecdsa_u8_to_u64x4", [i64, i64], [], ecdsaU8ToU64x4Spec ro, true⟩
  , ⟨"ecdsa_u64x4_to_u8", [i64, i64], [], ecdsaU64x4ToU8Spec ro, true⟩
  , ⟨"ecdsa_mul64_128", [i64, i64, i64, i64], [], ecdsaMul64128Spec, true⟩
  , ⟨"ecdsa_fe_lt_p256", [i64], [i64], ecdsaFeLtP256Spec ro, true⟩
  , ⟨"ecdsa_ord_cond_sub5", [i64, i64], [], ecdsaOrdCondSub5Spec ro, true⟩
  , ⟨"ecdsa_ord_reduce_once", [i64, i64], [], ecdsaOrdReduceOnceSpec ro, true⟩
  , ⟨"ecdsa_ord_add", [i64, i64, i64], [], ecdsaOrdAddSpec ro, true⟩
  , ⟨"ecdsa_ord_mul_mont", [i64, i64, i64], [], ecdsaOrdMulMontSpec ro, true⟩
  , ⟨"ecdsa_ord_sqr_n_mont", [i64, i64, i64], [], ecdsaOrdSqrNMontSpec ro, true⟩
  , ⟨"ecdsa_ord_inv0_mont", [i64, i64], [], ecdsaOrdInv0MontSpec ro, true⟩
  , ⟨"ecdsa_sha256_one_shot", [i64, i64, i64], [], ecdsaSha256OneShotSpec, true⟩
  , ⟨"ecdsa_hmac_sha256_k32", [i64, i64, i64, i64], [], ecdsaHmacSha256K32Spec, true⟩
  , ⟨"bssl_ecdsa_p256_pubkey_valid", [i64], [i32], bsslEcdsaP256PubkeyValidSpec ro, true⟩
  , ⟨"ecdsa_der_parse_int32", [i64, i64], [i32], ecdsaDerParseInt32Spec ro, true⟩
  , ⟨"bssl_ecdsa_sig_der_decode", [i64, i64, i64], [i32], bsslEcdsaSigDerDecodeSpec ro, true⟩
  , ⟨"ecdsa_der_write_int32", [i64, i64], [i64], ecdsaDerWriteInt32Spec ro, true⟩
  , ⟨"bssl_ecdsa_sig_der_encode", [i64, i64, i64, i64], [i32], bsslEcdsaSigDerEncodeSpec, true⟩
  , ⟨"ecdsa_aff_to_jac_mont", [i64, i64, i64], [], ecdsaAffToJacMontSpec ro, true⟩
  , ⟨"ecdsa_p256_cmp_x_coordinate", [i64, i64], [i32], ecdsaP256CmpXCoordinateSpec ro, true⟩
  , ⟨"bssl_ecdsa_verify_p256_fixed", [i64, i64, i64], [i32],
      bsslEcdsaVerifyP256FixedSpec ro, true⟩
  , ⟨"bssl_ecdsa_verify_p256_sha256", [i64, i64, i64, i64, i64], [i32],
      bsslEcdsaVerifyP256Sha256Spec ro, true⟩
  , ⟨"bssl_ecdsa_sign_p256_fixed_nonce", [i64, i64, i64, i64], [i32],
      bsslEcdsaSignP256FixedNonceSpec ro, true⟩
  , ⟨"bssl_ecdsa_sign_p256_sha256_nonce", [i64, i64, i64, i64, i64, i64], [i32],
      bsslEcdsaSignP256Sha256NonceSpec ro, true⟩
  , ⟨"bssl_ecdsa_sign_p256_sha256", [i64, i64, i64, i64, i64, i64], [i32],
      bsslEcdsaSignP256Sha256Spec ro, true⟩
  , ⟨"bssl_x509_is_ecdsa_sha256_alg_seq", [i64, i64], [i32],
      bsslX509IsEcdsaSha256AlgSeqSpec ro, true⟩
  , ⟨"bssl_x509_is_p256_spki_alg_seq", [i64, i64], [i32],
      bsslX509IsP256SpkiAlgSeqSpec ro, true⟩
  , ⟨"bssl_ecdsa_tls13_verify_cv_body", [i64, i64, i64, i64, i64], [i32],
      bsslEcdsaTls13VerifyCvBodySpec ro, true⟩
  , ⟨"bssl_ecdsa_tls13_build_cv_msg", [i64, i64, i64, i64, i64, i64], [i32],
      bsslEcdsaTls13BuildCvMsgSpec ro, true⟩ ]

end

end LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Ecdsa.Ecdsa
