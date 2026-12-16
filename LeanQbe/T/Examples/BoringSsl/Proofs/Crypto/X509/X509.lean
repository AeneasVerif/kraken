/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.X509.Basic
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.X509.bssl_der_get_tlv
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.X509.asym_is_ed25519_alg_seq
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.X509.asym_oid_eq3
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.X509.asym_is_valid_bitstring
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.X509.asym_is_valid_der_integer
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.X509.asym_parse_der_uint64_sat
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.X509.asym_check_der_name
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.X509.asym_check_der_time
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.X509.asym_time14_le
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.X509.asym_check_v3_extensions
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.X509.asym_extract_ed25519_cert_impl
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.X509.asym_extract_tbs_names
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.X509.bssl_x509_extract_ed25519_cert
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.X509.bssl_x509_verify_ed25519_der
public import
  LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.X509.bssl_x509_verify_ed25519_ca_depth_der
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.X509.bssl_x509_verify_ed25519_ca_der
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.X509.bssl_x509_subject_matches_issuer
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Hub Module for BoringSSL X.509 v3 & ASN.1 DER Proofs (`Proofs.Crypto.X509.X509`)

Re-exports all `17` per-function FrameCalc V2.9 WP proofs for `Src.Crypto.X509.X509` against the
canonical `Spec.Crypto.X509.X509` contracts (`<= std3`, zero `public section`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.X509

open LeanQbe.T
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.X509.X509
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.X509.X509

/-- Signature-list lockstep between `Spec.Crypto.X509.X509.specs` and `bssl_x509_fns`. -/
public theorem specs_sigs (ro : RoState) :
    (specs ro).map SpecEntry.sig = bssl_x509_fns.map Fn.sig := rfl

#assert_std3 specs_sigs

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.X509
