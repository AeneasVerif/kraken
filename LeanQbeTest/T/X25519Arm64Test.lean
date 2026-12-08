module

import LeanQbe.T.Arm64.Native.Realize
import LeanQbe.T.Arm64.AsmV2.ImageCheck
import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
import LeanQbe.T.Arm64.SemExt
import LeanQbe.T.Examples.Crypto.X25519.Cert
import LeanQbe.T.Native.ExecConfig
import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.MainCertSegApi
import LeanQbe.T.MainCertSegElab
import LeanQbe.T.FlatLemmas
meta import Lean
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Examples.Crypto.X25519.Cert
meta import LeanQbe.T.Native.ExecConfig
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.MainHints

/-!
# Closed AArch64 `byteSem` Realization & `FEAT_DIT` Audit for RFC 7748 X25519 (`X25519Arm64Test`)

Zero `hbuild` hypotheses, `0` x86-64 imports, `<= std3`:
- `x25519Arm64Cert`: verified AArch64 compiler certificate for all 11 functions of `x25519Unit.mod`.
- `x25519Arm64Img`: kernel-validated `Nat`-literal machine-code image exporting
  `["x25519_scalarmult", "x25519_bytes"]`.
- `x25519Arm64_isDoit`: machine-instruction verification (`armProgIsDoit = true`) that all emitted
  AArch64 instructions satisfy Armv8.4-A `FEAT_DIT` constant-time rules (`0` `UDIV`/`SDIV`).
- `x25519Arm64Real : Realization byteSem x25519Unit`: closed host-free AArch64 `byteSem`
  realization lifting `x25519_callSpec` to AArch64 machine code (`x25519_arm64_spec`,
  `x25519_arm64_consistent`, `x25519_arm64_returns_eq_spec`, `x25519_arm64_exists_returns`,
  and `x25519_arm64_rfc7748_dh_shared_secret`), all `#assert_std3`-guarded.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.X25519Arm64Test

open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Examples.Crypto.X25519
open LeanQbe.T.Arm64 LeanQbe.T.Arm64.AsmV2 LeanQbe.T.Arm64.AsmV2.ImageCheck
open LeanQbe.T.Arm64.Native

/-! ## 1. Closed AArch64 Compiler Certificate, Image Check, & `FEAT_DIT` Audit -/

open scoped LeanQbe.T in
linked_seg_cert! x25519Arm64Cert
  armTarget armLayout armLegalTarget armLabelClean x25519Unit.mod
  (hints := live) (chunkSize := 1)

open LeanQbe.T.Arm64.AsmV2.ImageCheck in
arm64_image_check x25519Arm64Img := x25519Arm64Cert.code
  exports ["x25519_scalarmult", "x25519_bytes"]

theorem x25519Arm64_abiClean : abiClean x25519Arm64Cert.code = true := by
  t_kernel_rfl

/-- Machine-level Armv8.4-A `FEAT_DIT` constant-time audit: every emitted AArch64 directive in
`x25519Arm64Cert.code` is free of variable-latency `UDIV`/`SDIV` and raw data words. -/
theorem x25519Arm64_isDoit : armProgIsDoit x25519Arm64Cert.code = true := by
  t_kernel_rfl

theorem x25519Arm64_noLitAddr :
    ∀ base : Int64, base.toUInt64.toNat + x25519Arm64Img.image.text.size < 2 ^ 64 →
      noLitAddrProg (imageHostOf x25519Arm64Img.core base).prog = true := by
  intro base _
  rw [imageHostOf_prog]
  t_kernel_rfl

/-! ## 2. Closed Host-Free AArch64 `Realization byteSem x25519Unit` -/

private noncomputable def x25519Arm64RealRaw : Realization byteSem x25519Unit :=
  realizeLinked x25519Unit x25519Arm64Cert (by decide)
    x25519Arm64Img.image ["x25519_scalarmult", "x25519_bytes"]
    (ImageOk.of_checkValidNat (checkImageCore_validNat x25519Arm64Img.core))
    (imageHostOf x25519Arm64Img.core) x25519Arm64Img.hosts
    x25519Arm64_abiClean x25519Arm64_noLitAddr

theorem x25519Arm64Real_lift :
    ∀ {fn abi dom post}, fn ∈ (["x25519_scalarmult", "x25519_bytes"] : List Sym) →
      QbeCallSpec x25519Unit fn abi dom post →
      x25519Arm64Img.image.Spec byteSem dom fn abi post :=
  x25519Arm64RealRaw.lift

/-- Closed host-free AArch64 `byteSem` realization of `x25519Unit` (`0` build hypotheses,
`<= std3`). -/
@[native_realization] def x25519Arm64Real : Realization byteSem x25519Unit :=
  Realization.mk x25519Arm64Img.image ["x25519_scalarmult", "x25519_bytes"] x25519Arm64Real_lift

/-- Closed host-free AArch64 `CodeImage.Spec` (`byteSem`) for `x25519_bytes`. -/
theorem x25519_arm64_spec :
    x25519Arm64Img.image.Spec byteSem x25519Dom "x25519_bytes" x25519Abi x25519Post :=
  x25519_spec_of_realization x25519Arm64Real (by decide)

/-- Non-vacuity / consistency on AArch64 `byteSem`. -/
theorem x25519_arm64_consistent :
    ¬ QbeCallSpec x25519Unit "x25519_bytes" x25519Abi x25519Dom (fun _ _ => False) :=
  x25519_consistent_of_realization x25519Arm64Real (by decide)
    (s := rfc7748_alice_priv) (u := rfc7748_bob_pub) (by decide) (by decide)

/-- Exact RFC 7748 determinism for every AArch64 `byteSem` return on 32-byte inputs. -/
theorem x25519_arm64_returns_eq_spec {s u : List UInt8} {obs : NativeObs}
    (hs : s.length = 32) (hu : u.length = 32)
    (hr : x25519Arm64Img.image.Returns byteSem "x25519_bytes" x25519Abi #[s, u] obs) :
    obs.rc = 1#64 ∧ obs.outs = #[x25519Spec s u] :=
  x25519_returns_eq_spec x25519Arm64Real (by decide) hs hu hr

/-- Totality on AArch64 `byteSem`: every pair of 32-byte inputs `(s, u)` has a terminating
AArch64 machine execution returning `obs.rc = 1#64` and `obs.outs = #[x25519Spec s u]`. -/
theorem x25519_arm64_exists_returns (s u : List UInt8)
    (hs : s.length = 32) (hu : u.length = 32) :
    ∃ obs, x25519Arm64Img.image.Returns byteSem "x25519_bytes" x25519Abi #[s, u] obs ∧
      x25519Proc.Returns #[s, u] obs ∧
      obs.rc = 1#64 ∧ obs.outs = #[x25519Spec s u] :=
  x25519_exists_returns_of_realization x25519Arm64Real (by decide) s u hs hu

/-- End-to-end AArch64 `byteSem` RFC 7748 §6.1 Diffie-Hellman shared-secret agreement theorem:
both Alice (`alice_priv × bob_pub`) and Bob (`bob_priv × alice_pub`) execute to completion on
AArch64 `byteSem` and output the exact RFC 7748 §6.1 32-byte shared secret. -/
theorem x25519_arm64_rfc7748_dh_shared_secret :
    (∃ obsA,
      x25519Arm64Img.image.Returns byteSem "x25519_bytes" x25519Abi
        #[rfc7748_alice_priv, rfc7748_bob_pub] obsA ∧
      obsA.rc = 1#64 ∧ obsA.outs = #[rfc7748_shared_secret]) ∧
    (∃ obsB,
      x25519Arm64Img.image.Returns byteSem "x25519_bytes" x25519Abi
        #[rfc7748_bob_priv, rfc7748_alice_pub] obsB ∧
      obsB.rc = 1#64 ∧ obsB.outs = #[rfc7748_shared_secret]) := by
  obtain ⟨obsA, hrA, _, hrcA, houtA⟩ :=
    x25519_arm64_exists_returns rfc7748_alice_priv rfc7748_bob_pub (by decide) (by decide)
  obtain ⟨obsB, hrB, _, hrcB, houtB⟩ :=
    x25519_arm64_exists_returns rfc7748_bob_priv rfc7748_alice_pub (by decide) (by decide)
  rw [rfc7748_spec_dh_alice] at houtA
  rw [rfc7748_spec_dh_bob] at houtB
  exact ⟨⟨obsA, hrA, hrcA, houtA⟩, ⟨obsB, hrB, hrcB, houtB⟩⟩

/-! ## 3. Strict `std3` Axiom & Environment Guards -/

#assert_std3 x25519Arm64_abiClean
#assert_std3 x25519Arm64_isDoit
#assert_std3 x25519Arm64_noLitAddr
#assert_std3 x25519Arm64Real
#assert_std3 x25519_arm64_spec
#assert_std3 x25519_arm64_consistent
#assert_std3 x25519_arm64_returns_eq_spec
#assert_std3 x25519_arm64_exists_returns
#assert_std3 x25519_arm64_rfc7748_dh_shared_secret

end LeanQbeTest.T.X25519Arm64Test
