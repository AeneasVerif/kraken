/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.SemExt.CT
public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.Rsa.RsaPss
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Rsa.RsaPss
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ref.RsaPss
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Rsa.Basic
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Rsa.Sha512Bridge
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Rsa.bssl_rsa_mul64_128
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Rsa.bssl_rsa_mont_n0
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Rsa.bssl_rsa_limbs_ge
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Rsa.bssl_rsa_limbs_sub_raw
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Rsa.bssl_rsa_limbs_double_mod
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Rsa.bssl_rsa_mont_r2
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Rsa.rsa_cios_mul_add
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Rsa.rsa_cios_reduce_step
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Rsa.bssl_rsa_mont_mul
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Rsa.bssl_rsa_mod_exp_pub
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Rsa.bssl_rsa_bytes_to_limbs
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Rsa.bssl_rsa_limbs_to_bytes
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Rsa.bssl_rsa_check_public_key
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Rsa.bssl_rsa_verify_raw
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Rsa.bssl_md_sha512_init
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Rsa.bssl_md_sha512_update
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Rsa.bssl_md_sha512_final
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Rsa.bssl_rsa_hash_len
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Rsa.bssl_rsa_tls13_scheme_to_hash
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Rsa.rsa_hash_init
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Rsa.rsa_hash_update
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Rsa.rsa_hash_final
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Rsa.bssl_pkcs1_mgf1
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Rsa.bssl_rsa_verify_pkcs1_pss_mgf1
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Rsa.bssl_rsa_pss_verify_hash
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Rsa.bssl_rsa_pss_verify_tls13_cv
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Rsa.bssl_rsa_parse_der_uint_bytes
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Rsa.bssl_rsa_parse_public_key_der
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Rsa.bssl_rsa_parse_spki_der
import LeanQbe.T.WPGenLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Hub Module for BoringSSL RSA-PSS & X.509 RSA SPKI Proofs (`Proofs.Crypto.Fipsmodule.Rsa.RsaPss`)

Certifies (`<= std3`, zero `public section`, `framecalc.check true`):
1. 1-to-1 signature lockstep (`specs_sigs`), duplicate-free spec table (`specs_nodup`), and
   `noExit` (`specs_noExit`) for all `29` functions in `Src.Crypto.Fipsmodule.Rsa.RsaPss`.
2. Whole-module DOIT hardware constant-time safety (`bssl_rsa_pss_doit` — all `29/29` functions
   satisfy `fnIsDoitSafe = true`).
3. Re-exports `Proofs.Ref.RsaPss` (`21` `#assert_std3` math & KAT theorems), `Rsa.Basic`,
   `Rsa.Sha512Bridge`, and all `29/29` per-function FrameCalc V2.9 WP proofs: the complete
   Montgomery CIOS & modular exponentiation core, byte/limb conversions, SHA-512 streaming
   wrappers, MGF1, EMSA-PSS verification, public-key validation, raw RSA transform, end-to-end
   RSA-PSS / TLS 1.3 `CertificateVerify` (`0x0804`/`0x0805`/`0x0806`), and ASN.1 DER
   `RSAPublicKey` / `SubjectPublicKeyInfo` parsers.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Rsa

open LeanQbe.T LeanQbe.T.SemExt LeanQbe.T.Native
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.Rsa.RsaPss
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Rsa.RsaPss

/-- 1-to-1 signature lockstep between `Spec.Crypto.Fipsmodule.Rsa.RsaPss.specs` and
`bssl_rsa_pss_fns` (`29` functions). -/
public theorem specs_sigs (ro : RoState) :
    (specs ro).map SpecEntry.sig = bssl_rsa_pss_fns.map Fn.sig := rfl

/-- Duplicate-free symbol names in `Spec.Crypto.Fipsmodule.Rsa.RsaPss.specs`. -/
public theorem specs_nodup (ro : RoState) :
    ((specs ro).map SpecEntry.name).Nodup := by
  dsimp only [specs, List.map, SpecEntry.name]; decide

/-- Every entry in `Spec.Crypto.Fipsmodule.Rsa.RsaPss.specs` is `noExit = true`. -/
public theorem specs_noExit (ro : RoState) :
    (specs ro).all SpecEntry.noExit = true := rfl

/-- Whole-module DOIT hardware safety certificate for all `29/29` functions in
`Src.Crypto.Fipsmodule.Rsa.RsaPss`. -/
public theorem bssl_rsa_pss_doit :
    bssl_rsa_pss_fns.all fnIsDoitSafe = true := by t_kernel_rfl

/-- Pointwise DOIT safety for every `fn ∈ bssl_rsa_pss_fns`. -/
public theorem bssl_rsa_pss_fns_doit :
    ∀ fn ∈ bssl_rsa_pss_fns, fnIsDoitSafe fn = true :=
  List.all_eq_true.mp bssl_rsa_pss_doit

#assert_std3 specs_sigs
#assert_std3 specs_nodup
#assert_std3 specs_noExit
#assert_std3 bssl_rsa_pss_doit
#assert_std3 bssl_rsa_pss_fns_doit

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Rsa
