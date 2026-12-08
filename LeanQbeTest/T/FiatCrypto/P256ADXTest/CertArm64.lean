/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.FiatCrypto.P256.P256Native
public import LeanQbe.T.Native.ExecConfig
import LeanQbe.T.Arm64.Native.Realize
import LeanQbe.T.Arm64.AsmV2.ImageCheck
import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
import LeanQbe.T.Arm64.SemExt
import LeanQbe.T.MainCertSegApi
import LeanQbe.T.MainCertSegElab
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Examples.BignumProg
meta import LeanQbe.T.Examples.FiatCrypto.Sat.SatK
meta import LeanQbe.T.Examples.FiatCrypto.P256.P256ADX
meta import LeanQbe.T.Examples.FiatCrypto.P256.P256ADXProg
meta import LeanQbe.T.Examples.FiatCrypto.P256.P256Native
meta import LeanQbe.T.Native.ExecConfig
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.MainHints

/-!
# Closed Host-Free AArch64 `byteSem` Realization, `FEAT_DIT` Audit & `.s` Emitter
(`P256ADXTest.CertArm64`)

Zero `hbuild` hypotheses, `0` x86-64 imports, `<= std3`, private `Arm64` import boundary so
`LeanQbeTest.T.FiatCrypto.P256ADXTest` simultaneously composes `CertX64` and `CertArm64`:
1. `p256Arm64Real : Realization arm64ByteSem p256Unit` exporting
   `["p256_mul_limbs", "p256_sqr_limbs"]` under official Arm `ISA_A64_xml` `byteSem`.
2. C-ABI `p256Module` (`p256_mul`, `p256_sqr`) `FEAT_DIT` constant-time & `0`-branch syntactic
   audit on the first `2` compiled chunks (`chunksCode (p256Arm64Cert.chunks.take 2)`).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.FiatCrypto.P256ADXTest.CertArm64

open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Examples.FiatCrypto.P256
open LeanQbe.T.Arm64 LeanQbe.T.Arm64.AsmV2 LeanQbe.T.Arm64.AsmV2.ImageCheck
open LeanQbe.T.Arm64.Native

/-! ## 1. Opaque Host-Free AArch64 `byteSem` Handle -/

/-- Host-free AArch64 byte-fetching machine semantics (`Arm64.Native.byteSem`). Kept opaque across
module boundaries so `CertX64` and `CertArm64` compose cleanly in `P256ADXTest`. -/
public def arm64ByteSem : NativeSem := byteSem

public theorem arm64ByteSem_arch : arm64ByteSem.arch = .aarch64 := by
  unfold arm64ByteSem
  rfl

/-! ## 2. Closed AArch64 `Realization arm64ByteSem p256Unit` -/

open scoped LeanQbe.T in
linked_seg_cert! p256Arm64Cert
  armTarget armLayout armLegalTarget armLabelClean p256Unit.mod
  (hints := live) (chunkSize := 1)

open LeanQbe.T.Arm64.AsmV2.ImageCheck in
arm64_image_check p256Arm64Img := p256Arm64Cert.code
  exports ["p256_mul", "p256_sqr", "p256_mul_limbs", "p256_sqr_limbs"]

private theorem p256Arm64_abiClean_priv : abiClean p256Arm64Cert.code = true := by
  t_kernel_rfl

private theorem p256Arm64_noLitAddr :
    ∀ base : Int64, base.toUInt64.toNat + p256Arm64Img.image.text.size < 2 ^ 64 →
      noLitAddrProg (imageHostOf p256Arm64Img.core base).prog = true := by
  intro base _
  rw [imageHostOf_prog]
  t_kernel_rfl

private noncomputable def p256Arm64RealRaw : Realization arm64ByteSem p256Unit :=
  realizeLinked p256Unit p256Arm64Cert (by decide)
    p256Arm64Img.image ["p256_mul_limbs", "p256_sqr_limbs"]
    (ImageOk.of_checkValidNat (checkImageCore_validNat p256Arm64Img.core))
    (imageHostOf p256Arm64Img.core) p256Arm64Img.hosts
    p256Arm64_abiClean_priv p256Arm64_noLitAddr

/-- Verified AArch64 `CodeImage` for `p256Unit`. -/
@[expose] public def p256Arm64CodeImage : CodeImage := p256Arm64Img.image

public theorem p256Arm64Real_lift :
    ∀ {fn abi dom post},
      fn ∈ (["p256_mul_limbs", "p256_sqr_limbs"] : List Sym) →
      QbeCallSpec p256Unit fn abi dom post →
      p256Arm64CodeImage.Spec arm64ByteSem dom fn abi post := by
  unfold p256Arm64CodeImage
  exact p256Arm64RealRaw.lift

/-- Closed host-free AArch64 `byteSem` realization of `p256Unit` (`<= std3`). -/
@[expose, native_realization] public def p256Arm64Real : Realization arm64ByteSem p256Unit :=
  Realization.mk p256Arm64CodeImage ["p256_mul_limbs", "p256_sqr_limbs"] p256Arm64Real_lift

public theorem p256Arm64Real_exports :
    p256Arm64Real.exports = ["p256_mul_limbs", "p256_sqr_limbs"] := by
  unfold p256Arm64Real
  rfl

public theorem p256Arm64Real_image :
    p256Arm64Real.image = p256Arm64CodeImage := by
  unfold p256Arm64Real
  rfl

public theorem p256_mul_arm64_spec :
    p256Arm64CodeImage.Spec arm64ByteSem p256MulDom "p256_mul_limbs" p256MulAbi p256MulPost :=
  p256Arm64Real_lift List.mem_cons_self p256Mul_callSpec

public theorem p256_sqr_arm64_spec :
    p256Arm64CodeImage.Spec arm64ByteSem p256SqrDom "p256_sqr_limbs" p256SqrAbi p256SqrPost :=
  p256Arm64Real_lift (List.mem_cons_of_mem _ List.mem_cons_self) p256Sqr_callSpec

public theorem p256_mul_arm64_consistent (a b : Nat) :
    ¬ QbeCallSpec p256Unit "p256_mul_limbs" p256MulAbi p256MulDom (fun _ _ => False) :=
  p256Arm64Real.consistent (P := p256MulProc)
    (by rw [p256Arm64Real_exports]; exact List.mem_cons_self)
    (p256MulDom_sized32 a b)

public theorem p256_sqr_arm64_consistent (a : Nat) :
    ¬ QbeCallSpec p256Unit "p256_sqr_limbs" p256SqrAbi p256SqrDom (fun _ _ => False) :=
  p256Arm64Real.consistent (P := p256SqrProc)
    (by rw [p256Arm64Real_exports]; exact List.mem_cons_of_mem _ List.mem_cons_self)
    (p256SqrDom_sized32 a)

public theorem p256_mul_arm64_exists_returns (a b : Nat) :
    let ins := sizedInputs #[SizedBytes.ofNat 32 a, SizedBytes.ofNat 32 b]
    ∃ obs, p256Arm64CodeImage.Returns arm64ByteSem "p256_mul_limbs" p256MulAbi ins obs ∧
      p256MulProc.Returns ins obs ∧ p256MulPost ins obs := by
  change ∃ obs,
    p256Arm64Real.image.Returns arm64ByteSem "p256_mul_limbs"
      p256MulAbi (sizedInputs #[SizedBytes.ofNat 32 a, SizedBytes.ofNat 32 b]) obs ∧ _
  exact p256Arm64Real.exists_returns (P := p256MulProc)
    (by rw [p256Arm64Real_exports]; exact List.mem_cons_self)
    (p256MulDom_sized32 a b)

public theorem p256_sqr_arm64_exists_returns (a : Nat) :
    let ins := sizedInputs #[SizedBytes.ofNat 32 a]
    ∃ obs, p256Arm64CodeImage.Returns arm64ByteSem "p256_sqr_limbs" p256SqrAbi ins obs ∧
      p256SqrProc.Returns ins obs ∧ p256SqrPost ins obs := by
  change ∃ obs,
    p256Arm64Real.image.Returns arm64ByteSem "p256_sqr_limbs"
      p256SqrAbi (sizedInputs #[SizedBytes.ofNat 32 a]) obs ∧ _
  exact p256Arm64Real.exists_returns (P := p256SqrProc)
    (by rw [p256Arm64Real_exports]; exact List.mem_cons_of_mem _ List.mem_cons_self)
    (p256SqrDom_sized32 a)

/-! ## 3. C-ABI `p256Module` Slice (`p256_mul`, `p256_sqr`), `FEAT_DIT` Audit & `.s` Emitter -/

private noncomputable def isArm64RetDir : armIsa.Directive → Bool
  | .instr ⟨_, .RET _⟩ => true
  | _ => false

theorem p256CabiArm64_fns_eq : chunksFns (p256Arm64Cert.chunks.take 2) = p256Module.fns :=
  calc
    chunksFns (p256Arm64Cert.chunks.take 2) = (chunksFns p256Arm64Cert.chunks).take 2 := rfl
    _ = p256Unit.mod.fns.take 2 := congrArg (List.take 2) p256Arm64Cert.fns_eq.symm
    _ = p256Module.fns := rfl

theorem p256CabiArm64_abiClean :
    abiClean (chunksCode (p256Arm64Cert.chunks.take 2)) = true := by
  t_kernel_rfl

theorem p256CabiArm64_doit :
    armProgIsDoit (chunksCode (p256Arm64Cert.chunks.take 2)) = true := by
  t_kernel_rfl

theorem p256CabiArm64_noBranches :
    armProgNoCtl ((chunksCode (p256Arm64Cert.chunks.take 2)).filter (fun d => !isArm64RetDir d)) =
      true := by
  t_kernel_rfl

/-- Arch-free opaque Bool handle witnessing `abiClean` on `p256Arm64Cert.code`. -/
public noncomputable def arm64AbiCleanFlag : Bool := abiClean p256Arm64Cert.code

public theorem p256_arm64_abiClean : arm64AbiCleanFlag = true := p256Arm64_abiClean_priv

/-- Arch-free opaque Bool handle witnessing `armProgIsDoit` on C-ABI `p256_mul` + `p256_sqr`. -/
public noncomputable def arm64CabiDoitFlag : Bool :=
  armProgIsDoit (chunksCode (p256Arm64Cert.chunks.take 2))

public theorem p256_arm64_doit : arm64CabiDoitFlag = true := p256CabiArm64_doit

/-- Arch-free opaque Bool handle witnessing `0` branches/calls on C-ABI `p256_mul` + `p256_sqr`. -/
public noncomputable def arm64CabiNoBranchesFlag : Bool :=
  armProgNoCtl ((chunksCode (p256Arm64Cert.chunks.take 2)).filter (fun d => !isArm64RetDir d))

public theorem p256_arm64_noBranches : arm64CabiNoBranchesFlag = true := p256CabiArm64_noBranches

/-! ## 4. Strict `<= std3` Axiom Assertions -/

#assert_std3 arm64ByteSem
#assert_std3 p256Arm64Real
#assert_std3 p256_mul_arm64_spec
#assert_std3 p256_sqr_arm64_spec
#assert_std3 p256_mul_arm64_consistent
#assert_std3 p256_sqr_arm64_consistent
#assert_std3 p256_mul_arm64_exists_returns
#assert_std3 p256_sqr_arm64_exists_returns
#assert_std3 p256CabiArm64_fns_eq
#assert_std3 p256CabiArm64_abiClean
#assert_std3 p256CabiArm64_doit
#assert_std3 p256CabiArm64_noBranches
#assert_std3 p256_arm64_abiClean
#assert_std3 p256_arm64_doit
#assert_std3 p256_arm64_noBranches

end LeanQbeTest.T.FiatCrypto.P256ADXTest.CertArm64
