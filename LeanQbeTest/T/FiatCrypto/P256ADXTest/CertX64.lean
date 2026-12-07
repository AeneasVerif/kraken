/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.FiatCrypto.P256.P256Native
public import LeanQbe.T.Native.ExecConfig
import LeanQbe.T.Amd64.Native.Realize
import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
import LeanQbe.T.Amd64.SemExt
import LeanQbe.T.MainCertSeg
import LeanQbe.T.MainCertSegElab
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Amd64.Targ
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Examples.BignumProg
meta import LeanQbe.T.Examples.FiatCrypto.Sat.SatK
meta import LeanQbe.T.Examples.FiatCrypto.P256.P256ADX
meta import LeanQbe.T.Examples.FiatCrypto.P256.P256ADXProg
meta import LeanQbe.T.Examples.FiatCrypto.P256.P256Native
meta import LeanQbe.T.Native.ExecConfig
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.MainHints

/-!
# Closed Host-Free x86-64 `byteSem` Realization, DOIT Audit & `.s` Emitter (`P256ADXTest.CertX64`)

Zero `hbuild` hypotheses, `0` Arm64 imports, `<= std3`, private `Amd64` import boundary so
`LeanQbeTest.T.FiatCrypto.P256ADXTest` simultaneously composes `CertX64` and `CertArm64`:
1. `p256X64Real : Realization x64ByteSem p256Unit` exporting `["p256_mul_limbs", "p256_sqr_limbs"]`
   (with `p256X64CodeImage` also exporting `"p256_mul"` and `"p256_sqr"`).
2. C-ABI `p256Module` (`p256_mul`, `p256_sqr`) DOIT constant-time & `0`-branch syntactic audit on
   the first `2` compiled chunks (`chunksCode (p256X64Cert.chunks.take 2)`).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.FiatCrypto.P256ADXTest.CertX64

open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Examples.FiatCrypto.P256
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.ImageCheck
open LeanQbe.T.Amd64.Native

/-! ## 1. Opaque Host-Free x86-64 `byteSem` Handle -/

/-- Host-free x86-64 byte-fetching machine semantics (`Amd64.Native.byteSem`). Kept opaque across
module boundaries so `CertX64` and `CertArm64` compose cleanly in `P256ADXTest`. -/
public def x64ByteSem : NativeSem := byteSem

public theorem x64ByteSem_arch : x64ByteSem.arch = .x86_64 := by
  unfold x64ByteSem
  rfl

/-! ## 2. Closed x86-64 `Realization x64ByteSem p256Unit` -/

open scoped LeanQbe.T in
linked_seg_cert! p256X64Cert
  x64Target x64Layout x64LegalTarget x64LabelClean p256Unit.mod
  (hints := live) (chunkSize := 1)

open LeanQbe.T.Amd64.AsmV2.ImageCheck in
x64_native_image p256X64Img := p256X64Cert.code
  exports ["p256_mul", "p256_sqr", "p256_mul_limbs", "p256_sqr_limbs"]

private theorem p256X64_abiClean_priv : abiClean p256X64Cert.code = true := by
  t_kernel_rfl

private theorem p256X64_noBareRelLabel :
    ∀ base : Int64, base.toUInt64.toNat + p256X64Img.text.size < 2 ^ 64 →
      noBareRelLabelProg (p256X64Img.hostOf base).prog = true := by
  intro base hfit
  change noBareRelLabelProg (x64V2HostOfCheck p256X64Img.check base).prog = true
  rw [(checkImage_loaded p256X64Img.check base hfit).1]
  t_kernel_rfl

private noncomputable def p256X64RealRaw : Realization x64ByteSem p256Unit :=
  realizeLinked p256Unit p256X64Cert (by decide)
    p256X64Img ["p256_mul_limbs", "p256_sqr_limbs"]
    (ImageOk.of_checkValidNat p256X64Img.valid)
    p256X64Img.hostOf p256X64Img.loaded
    p256X64_abiClean_priv p256X64_noBareRelLabel

/-- Verified x86-64 `CodeImage` for `p256Unit`. -/
@[expose] public def p256X64CodeImage : CodeImage := p256X64Img

public theorem p256X64Real_lift :
    ∀ {fn abi dom post},
      fn ∈ (["p256_mul_limbs", "p256_sqr_limbs"] : List Sym) →
      QbeCallSpec p256Unit fn abi dom post →
      p256X64CodeImage.Spec x64ByteSem dom fn abi post :=
  p256X64RealRaw.lift

/-- Closed host-free x86-64 `byteSem` realization of `p256Unit` (`<= std3`). -/
@[expose, native_realization] public def p256X64Real : Realization x64ByteSem p256Unit :=
  Realization.mk p256X64CodeImage ["p256_mul_limbs", "p256_sqr_limbs"] p256X64Real_lift

public theorem p256_mul_x64_spec :
    p256X64CodeImage.Spec x64ByteSem p256MulDom "p256_mul_limbs" p256MulAbi p256MulPost :=
  p256X64Real.lift List.mem_cons_self p256Mul_callSpec

public theorem p256_sqr_x64_spec :
    p256X64CodeImage.Spec x64ByteSem p256SqrDom "p256_sqr_limbs" p256SqrAbi p256SqrPost :=
  p256X64Real.lift (List.mem_cons_of_mem _ List.mem_cons_self) p256Sqr_callSpec

public theorem p256_mul_x64_consistent (a b : Nat) :
    ¬ QbeCallSpec p256Unit "p256_mul_limbs" p256MulAbi p256MulDom (fun _ _ => False) :=
  p256X64Real.consistent (P := p256MulProc) List.mem_cons_self (p256MulDom_sized32 a b)

public theorem p256_sqr_x64_consistent (a : Nat) :
    ¬ QbeCallSpec p256Unit "p256_sqr_limbs" p256SqrAbi p256SqrDom (fun _ _ => False) :=
  p256X64Real.consistent (P := p256SqrProc)
    (List.mem_cons_of_mem _ List.mem_cons_self) (p256SqrDom_sized32 a)

public theorem p256_mul_x64_exists_returns (a b : Nat) :
    let ins := sizedInputs #[SizedBytes.ofNat 32 a, SizedBytes.ofNat 32 b]
    ∃ obs, p256X64CodeImage.Returns x64ByteSem "p256_mul_limbs" p256MulAbi ins obs ∧
      p256MulProc.Returns ins obs ∧ p256MulPost ins obs :=
  p256X64Real.exists_returns (P := p256MulProc) List.mem_cons_self (p256MulDom_sized32 a b)

public theorem p256_sqr_x64_exists_returns (a : Nat) :
    let ins := sizedInputs #[SizedBytes.ofNat 32 a]
    ∃ obs, p256X64CodeImage.Returns x64ByteSem "p256_sqr_limbs" p256SqrAbi ins obs ∧
      p256SqrProc.Returns ins obs ∧ p256SqrPost ins obs :=
  p256X64Real.exists_returns (P := p256SqrProc)
    (List.mem_cons_of_mem _ List.mem_cons_self) (p256SqrDom_sized32 a)

/-! ## 3. C-ABI `p256Module` Slice (`p256_mul`, `p256_sqr`), DOIT Audit & `.s` Emitter -/

private noncomputable def isX64RetDir : x64Target.toIsa.Directive → Bool
  | .instr (.regular _ _ .ret) => true
  | _ => false

theorem p256CabiX64_fns_eq : chunksFns (p256X64Cert.chunks.take 2) = p256Module.fns :=
  calc
    chunksFns (p256X64Cert.chunks.take 2) = (chunksFns p256X64Cert.chunks).take 2 := rfl
    _ = p256Unit.mod.fns.take 2 := congrArg (List.take 2) p256X64Cert.fns_eq.symm
    _ = p256Module.fns := rfl

theorem p256CabiX64_abiClean : abiClean (chunksCode (p256X64Cert.chunks.take 2)) = true := by
  t_kernel_rfl

theorem p256CabiX64_doit : x64ProgIsDoit (chunksCode (p256X64Cert.chunks.take 2)) = true := by
  t_kernel_rfl

theorem p256CabiX64_noBranches :
    x64ProgNoCtl ((chunksCode (p256X64Cert.chunks.take 2)).filter (fun d => !isX64RetDir d)) =
      true := by
  t_kernel_rfl

/-- Arch-free opaque Bool handle witnessing `abiClean` on `p256X64Cert.code`. -/
public noncomputable def x64AbiCleanFlag : Bool := abiClean p256X64Cert.code

public theorem p256_x64_abiClean : x64AbiCleanFlag = true := p256X64_abiClean_priv

/-- Arch-free opaque Bool handle witnessing `x64ProgIsDoit` on C-ABI `p256_mul` + `p256_sqr`. -/
public noncomputable def x64CabiDoitFlag : Bool :=
  x64ProgIsDoit (chunksCode (p256X64Cert.chunks.take 2))

public theorem p256_x64_doit : x64CabiDoitFlag = true := p256CabiX64_doit

/-- Arch-free opaque Bool handle witnessing `0` branches/calls on C-ABI `p256_mul` + `p256_sqr`. -/
public noncomputable def x64CabiNoBranchesFlag : Bool :=
  x64ProgNoCtl ((chunksCode (p256X64Cert.chunks.take 2)).filter (fun d => !isX64RetDir d))

public theorem p256_x64_noBranches : x64CabiNoBranchesFlag = true := p256CabiX64_noBranches

/-! ## 4. Strict `<= std3` Axiom Assertions -/

#assert_std3 x64ByteSem
#assert_std3 p256X64Real
#assert_std3 p256_mul_x64_spec
#assert_std3 p256_sqr_x64_spec
#assert_std3 p256_mul_x64_consistent
#assert_std3 p256_sqr_x64_consistent
#assert_std3 p256_mul_x64_exists_returns
#assert_std3 p256_sqr_x64_exists_returns
#assert_std3 p256CabiX64_fns_eq
#assert_std3 p256CabiX64_abiClean
#assert_std3 p256CabiX64_doit
#assert_std3 p256CabiX64_noBranches
#assert_std3 p256_x64_abiClean
#assert_std3 p256_x64_doit
#assert_std3 p256_x64_noBranches

end LeanQbeTest.T.FiatCrypto.P256ADXTest.CertX64
