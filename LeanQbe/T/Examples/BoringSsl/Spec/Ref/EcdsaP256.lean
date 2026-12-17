/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Crypto.Sha256.Spec
public import LeanQbe.T.Examples.Crypto.HmacHkdf.Spec
public import LeanQbe.T.Examples.BoringSsl.Ref.EcdsaP256

/-!
# BoringSSL ECDSA-P256 (`0x0403`) Concrete SHA-256 / HMAC-SHA256 Reference (`Spec.Ref.EcdsaP256`)

Pure `[P-Spec]` instantiation (`0` theorems, `0` `meta import`, `0` `Src`/`Proof` imports) binding
`BoringSsl.Ref.EcdsaP256` to FIPS 180-4 `Sha256.sha256Digest` and RFC 2104 `HmacHkdf.hmacSha256`:
- `ecdsaP256VerifySha256` (`bssl_ecdsa_verify_p256_sha256`)
- `ecdsaP256SignSha256Nonce` (`bssl_ecdsa_sign_p256_sha256_nonce`)
- `ecdsaP256SignSha256` (`bssl_ecdsa_sign_p256_sha256`)
- `verifyP256CertDer` (X.509 v3 `ecdsa-with-SHA256` / P-256)
- `tls13VerifyCv0403` (`bssl_ecdsa_tls13_verify_cv_body`)
- `tls13BuildCv0403Msg` (`bssl_ecdsa_tls13_build_cv_msg`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BoringSsl.Spec

@[expose] public section

open LeanQbe.T.Examples.Crypto
open LeanQbe.T.Examples.BoringSsl.Ref

/-- Concrete SHA-256 + canonical DER ECDSA-P256 verification (`bssl_ecdsa_verify_p256_sha256`). -/
def ecdsaP256VerifySha256 (pubSec1 msg sigDer : List UInt8) : Bool :=
  ecdsaP256VerifyDerWithHash Sha256.sha256Digest pubSec1 msg sigDer

/-- Concrete explicit-nonce SHA-256 + DER ECDSA-P256 signing
(`bssl_ecdsa_sign_p256_sha256_nonce`). -/
def ecdsaP256SignSha256Nonce (privBe32 msg nonceBe32 : List UInt8) : Option (List UInt8) :=
  ecdsaP256SignDerNonceWithHash Sha256.sha256Digest privBe32 msg nonceBe32

/-- Concrete RFC 6979 §3.2 / §3.6 hedged SHA-256 + DER ECDSA-P256 signing
(`bssl_ecdsa_sign_p256_sha256`). -/
def ecdsaP256SignSha256 (privBe32 msg : List UInt8)
    (entropy? : Option (List UInt8)) : Option (List UInt8) :=
  ecdsaP256SignDerWithHmac Sha256.sha256Digest HmacHkdf.hmacSha256 privBe32 msg entropy?

/-- Verify a single DER-encoded X.509 v3 ECDSA-P256 certificate under `trustedCaPk65`, returning
its validated 65-byte SEC1 uncompressed subject public key. -/
def verifyP256CertDer (certDer trustedCaPk65 : List UInt8) (requireCa : Bool) :
    Option (List UInt8) :=
  match extractP256Cert certDer requireCa with
  | none => none
  | some ext =>
    let tbsBytes := (certDer.drop ext.tbsOff).take ext.tbsLen
    if ecdsaP256VerifySha256 trustedCaPk65 tbsBytes ext.sigDer then some ext.pub65 else none

/-- Concrete RFC 8446 §4.4.3 `0x0403` `CertificateVerify` verification
(`bssl_ecdsa_tls13_verify_cv_body`). -/
def tls13VerifyCv0403 (peerPub65 sigInput cvBody : List UInt8) : Option UInt8 :=
  tls13VerifyCv0403WithHash Sha256.sha256Digest peerPub65 sigInput cvBody

/-- Concrete RFC 8446 §4.4.3 `0x0403` `CertificateVerify` message builder
(`bssl_ecdsa_tls13_build_cv_msg`). -/
def tls13BuildCv0403Msg (privBe32 sigInput : List UInt8)
    (entropy? : Option (List UInt8)) : Option (List UInt8) :=
  tls13BuildCv0403MsgWithHmac Sha256.sha256Digest HmacHkdf.hmacSha256
    privBe32 sigInput entropy?

end

end LeanQbe.T.Examples.BoringSsl.Spec
