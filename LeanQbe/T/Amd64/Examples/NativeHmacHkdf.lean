/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.Native.Realize
public import LeanQbe.T.Amd64.Native.CtCheck
public import LeanQbe.T.Amd64.AsmV2.ImageCheck
public import LeanQbe.T.Examples.Crypto.HmacHkdf.Cert
public import LeanQbe.T.Native.ExecConfig
public import LeanQbe.T.MainCertSegApi
import LeanQbe.T.Amd64.Native.RealizeElab
import LeanQbe.T.FlatLemmas
meta import Lean
meta import LeanQbe.T.Amd64.Native.RealizeElab
meta import LeanQbe.T.Examples.Crypto.HmacHkdf.Cert
meta import LeanQbe.T.Native.Std3Guard

/-!
# Closed x86-64 Realization of SHA-256 / HMAC-SHA256 / HKDF-SHA256
(`LeanQbe.T.Amd64.Examples.NativeHmacHkdf`)

Zero `hbuild` hypotheses, `0` Arm64 imports, `<= std3`:
- `hmacHkdfCert`: verified SysV x86-64 compiler certificate for all `20` functions of
  `hmacHkdfUnit.mod`.
- `hmacHkdfImg`: kernel-validated `Nat`-literal image exporting all `5` entry points
  (`sha256_hash`, `hmac_sha256`, `hmac_sha256_verify`, `hkdf_extract_sha256`,
  `hkdf_expand_sha256`).
- `hmacHkdfReal` (`hmacHkdfRealX64`): closed host-free `@[native_realization]` serving
  `sha256HashProc`, `hmacSha256Proc`, `hmacSha256VerifyProc`, `hkdfExtractProc`, and
  `hkdfExpandProc` directly via `LeanQbe.Attest.runExec`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeHmacHkdf

open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Examples.Crypto.HmacHkdf
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.ImageCheck
open LeanQbe.T.Amd64.Native

qbe_realize hmacHkdfUnit
  exports ["sha256_hash", "hmac_sha256", "hmac_sha256_verify",
           "hkdf_extract_sha256", "hkdf_expand_sha256"]
  (name := hmacHkdf) (chunkSize := 5) (imageShards := 4)

/-- Alias for `hmacHkdfReal` matching the `*RealX64` naming convention. -/
public noncomputable abbrev hmacHkdfRealX64 :
    Realization byteSem hmacHkdfUnit :=
  hmacHkdfReal

/-- Closed host-free x86-64 `CodeImage.Spec` for `sha256_hash`. -/
public theorem sha256Hash_x64_spec :
    hmacHkdfImg.Spec byteSem sha256HashDom "sha256_hash" sha256HashAbi sha256HashPost :=
  hmacHkdfReal.lift (by decide) sha256Hash_callSpec

/-- Closed host-free x86-64 `CodeImage.Spec` for `hmac_sha256`. -/
public theorem hmacSha256_x64_spec :
    hmacHkdfImg.Spec byteSem hmacSha256Dom "hmac_sha256" hmacSha256Abi hmacSha256Post :=
  hmacHkdfReal.lift (by decide) hmacSha256_callSpec

/-- Closed host-free x86-64 `CodeImage.Spec` for `hmac_sha256_verify`. -/
public theorem hmacSha256Verify_x64_spec :
    hmacHkdfImg.Spec byteSem hmacSha256VerifyDom "hmac_sha256_verify"
      hmacSha256VerifyAbi hmacSha256VerifyPost :=
  hmacHkdfReal.lift (by decide) hmacSha256Verify_callSpec

/-- Closed host-free x86-64 `CodeImage.Spec` for `hkdf_extract_sha256`. -/
public theorem hkdfExtract_x64_spec :
    hmacHkdfImg.Spec byteSem hmacSha256Dom "hkdf_extract_sha256" hmacSha256Abi hkdfExtractPost :=
  hmacHkdfReal.lift (by decide) hkdfExtract_callSpec

/-- Closed host-free x86-64 `CodeImage.Spec` for `hkdf_expand_sha256`. -/
public theorem hkdfExpand_x64_spec (okmLen : Nat) :
    hmacHkdfImg.Spec byteSem (hkdfExpandDom okmLen) "hkdf_expand_sha256"
      (hkdfExpandAbi okmLen) (hkdfExpandPost okmLen) :=
  hmacHkdfReal.lift (by decide) (hkdfExpand_callSpec okmLen)

/-- Totality on x86-64: every admitted message `msg` has a `byteSem` run satisfying
`sha256HashPost` (`obs.outs[0]! = sha256Digest msg`). -/
public theorem sha256Hash_x64_exists_returns {ins : NativeInputs}
    (hdom : sha256HashDom ins = true) :
    ∃ obs, hmacHkdfImg.Returns byteSem "sha256_hash" sha256HashAbi ins obs ∧
      sha256HashProc.Returns ins obs ∧ sha256HashPost ins obs :=
  hmacHkdfReal.exists_returns (P := sha256HashProc) (by decide) hdom

/-- Whole-program x86-64 constant-time opcode cleanliness (`ctOpCleanProg`) for all `20` compiled
functions of `hmacHkdfCert.code`: zero variable-latency `div`/`idiv`, zero indirect jumps/calls,
and zero FP/AVX operations. -/
public theorem hmacHkdf_x64_ctOpClean : ctOpCleanProg hmacHkdfCert.code = true := by
  t_kernel_rfl

#assert_std3 hmacHkdf_x64_ctOpClean

end LeanQbe.T.Amd64.Examples.NativeHmacHkdf
