/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Arm64.Native.Realize
import LeanQbe.T.Arm64.AsmV2.ImageCheck
import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
import LeanQbe.T.Arm64.SemExt
import LeanQbe.T.Examples.FiatCrypto.BarrettByInvCert
import LeanQbe.T.Native.ExecConfig
import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.MainCertSegApi
import LeanQbe.T.FlatLemmas
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Examples.FiatCrypto.BarrettByInvCert
meta import LeanQbe.T.Native.ExecConfig
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.MainHints

/-!
# Closed AArch64 `byteSem` Realizations for RidiculousFish Barrett & BYInv `divstep`

Zero x86-64 imports, `<= std3`:
1. `ctArm64Cert` / `ctArm64Img` / `ctArm64Real : Realization byteSem ctBarrettByInvUnit`:
   single closed host-free AArch64 realization exporting all 4 division-free, branch-free
   `FEAT_DIT` kernels (`barrett_reduce32`, `barrett_reduce64`, `divstep64`, `divstep4`), with
   `abiClean ctArm64Cert.code = true` and `armProgIsDoit ctArm64Cert.code = true`.
2. `modU16Arm64Cert` / `modU16Arm64Img` / `modU16Arm64Real : Realization byteSem modU16Unit`:
   closed host-free AArch64 realization of BoringSSL's `mod_u16` (`abiClean = true`).
3. End-to-end `CodeImage.Spec`, consistency, totality (`exists_returns`), and `#assert_std3`
   for all 5 kernels.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.FiatCryptoBarrettByInvArm64Cert

open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Examples.FiatCrypto.Barrett
open LeanQbe.T.Examples.FiatCrypto.ByInv
open LeanQbe.T.Examples.FiatCrypto.BarrettByInvCert
open LeanQbe.T.Arm64 LeanQbe.T.Arm64.AsmV2 LeanQbe.T.Arm64.AsmV2.ImageCheck
open LeanQbe.T.Arm64.Native

/-! ## 1. CT Division-Free / Branch-Free AArch64 Certificate & `byteSem` Realization -/

open scoped LeanQbe.T in
linked_seg_cert! ctArm64Cert
  armTarget armLayout armLegalTarget armLabelClean ctBarrettByInvUnit.mod
  (hints := live) (chunkSize := 1)

open LeanQbe.T.Arm64.AsmV2.ImageCheck in
arm64_image_check ctArm64Img := ctArm64Cert.code
  exports ["barrett_reduce32", "barrett_reduce64", "divstep64", "divstep4"]

theorem ctArm64_abiClean : abiClean ctArm64Cert.code = true := by
  t_kernel_rfl

/-- Syntactic Armv8.4-A `FEAT_DIT` constant-time gate: `0` `UDIV`/`SDIV` instructions across
`barrett_reduce32`, `barrett_reduce64`, `divstep64`, and `divstep4`. -/
theorem ctArm64_isDoit : armProgIsDoit ctArm64Cert.code = true := by
  t_kernel_rfl

theorem ctArm64_noLitAddr :
    ∀ base : Int64, base.toUInt64.toNat + ctArm64Img.image.text.size < 2 ^ 64 →
      noLitAddrProg (imageHostOf ctArm64Img.core base).prog = true := by
  intro base _
  rw [imageHostOf_prog]
  t_kernel_rfl

noncomputable def ctArm64Real : Realization byteSem ctBarrettByInvUnit :=
  realizeLinked ctBarrettByInvUnit ctArm64Cert (by decide)
    ctArm64Img.image ["barrett_reduce32", "barrett_reduce64", "divstep64", "divstep4"]
    (ImageOk.of_checkValidNat (checkImageCore_validNat ctArm64Img.core))
    (imageHostOf ctArm64Img.core) ctArm64Img.hosts ctArm64_abiClean ctArm64_noLitAddr

theorem barrettReduce32_arm64_spec (n d : UInt64)
    (hn : n.toNat < 2 ^ 32) (hd : 1 < d.toNat) (hd32 : d.toNat < 2 ^ 32) :
    ctArm64Img.image.Spec byteSem (nativeArenaDom (barrett32Abi n d))
      "barrett_reduce32" (barrett32Abi n d) (modPost n d) :=
  ctArm64Real.lift (by decide) (barrettReduce32_callSpec n d hn hd hd32)

theorem barrettReduce64_arm64_spec (n d : UInt64) (hd : 1 < d.toNat) :
    ctArm64Img.image.Spec byteSem (nativeArenaDom (barrett64Abi n d))
      "barrett_reduce64" (barrett64Abi n d) (modPost n d) :=
  ctArm64Real.lift (by decide) (barrettReduce64_callSpec n d hd)

theorem divstep64_arm64_spec (d f g : UInt64)
    (hf_odd : f.toBitVec.toInt % 2 = 1)
    (hd_lo : -(2 ^ 63 : Int) + 1 < d.toBitVec.toInt)
    (hd_hi : d.toBitVec.toInt < (2 ^ 63 : Int) - 1)
    (hf_lo : -(2 ^ 62 : Int) < f.toBitVec.toInt)
    (hf_hi : f.toBitVec.toInt < (2 ^ 62 : Int))
    (hg_lo : -(2 ^ 62 : Int) < g.toBitVec.toInt)
    (hg_hi : g.toBitVec.toInt < (2 ^ 62 : Int)) :
    ctArm64Img.image.Spec byteSem (nativeArenaDom (divstep64Abi d f g))
      "divstep64" (divstep64Abi d f g) (divstep64Post d f g) :=
  ctArm64Real.lift (by decide)
    (divstep64_callSpec d f g hf_odd hd_lo hd_hi hf_lo hf_hi hg_lo hg_hi)

theorem divstep4_arm64_spec (d : UInt64)
    (hd_lo : -(2 ^ 63 : Int) + 1 < d.toBitVec.toInt)
    (hd_hi : d.toBitVec.toInt < (2 ^ 63 : Int) - 1) :
    ctArm64Img.image.Spec byteSem (divstep4Dom d) "divstep4" (divstep4Abi d) (divstep4Post d) :=
  ctArm64Real.lift (by decide) (divstep4_callSpec d hd_lo hd_hi)

theorem barrettReduce64_arm64_exists_returns (n d : UInt64) (hd : 1 < d.toNat) :
    ∃ obs, ctArm64Img.image.Returns byteSem "barrett_reduce64" (barrett64Abi n d) #[] obs ∧
      (barrettReduce64Proc n d hd).Returns #[] obs ∧ modPost n d #[] obs :=
  ctArm64Real.exists_returns (P := barrettReduce64Proc n d hd)
    (by
      change "barrett_reduce64" ∈ ["barrett_reduce32", "barrett_reduce64", "divstep64", "divstep4"]
      decide)
    (by rfl)

theorem divstep64_arm64_exists_returns (d f g : UInt64)
    (hf_odd : f.toBitVec.toInt % 2 = 1)
    (hd_lo : -(2 ^ 63 : Int) + 1 < d.toBitVec.toInt)
    (hd_hi : d.toBitVec.toInt < (2 ^ 63 : Int) - 1)
    (hf_lo : -(2 ^ 62 : Int) < f.toBitVec.toInt)
    (hf_hi : f.toBitVec.toInt < (2 ^ 62 : Int))
    (hg_lo : -(2 ^ 62 : Int) < g.toBitVec.toInt)
    (hg_hi : g.toBitVec.toInt < (2 ^ 62 : Int)) :
    ∃ obs, ctArm64Img.image.Returns byteSem "divstep64" (divstep64Abi d f g) #[] obs ∧
      (divstep64Proc d f g hf_odd hd_lo hd_hi hf_lo hf_hi hg_lo hg_hi).Returns #[] obs ∧
      divstep64Post d f g #[] obs :=
  ctArm64Real.exists_returns
    (P := divstep64Proc d f g hf_odd hd_lo hd_hi hf_lo hf_hi hg_lo hg_hi)
    (by
      change "divstep64" ∈ ["barrett_reduce32", "barrett_reduce64", "divstep64", "divstep4"]
      decide)
    (by rfl)

/-! ## 2. BoringSSL `mod_u16` AArch64 Certificate & `byteSem` Realization -/

open scoped LeanQbe.T in
linked_seg_cert! modU16Arm64Cert
  armTarget armLayout armLegalTarget armLabelClean modU16Unit.mod
  (hints := live) (chunkSize := 1)

open LeanQbe.T.Arm64.AsmV2.ImageCheck in
arm64_image_check modU16Arm64Img := modU16Arm64Cert.code exports ["mod_u16"]

theorem modU16Arm64_abiClean : abiClean modU16Arm64Cert.code = true := by
  t_kernel_rfl

theorem modU16Arm64_noLitAddr :
    ∀ base : Int64, base.toUInt64.toNat + modU16Arm64Img.image.text.size < 2 ^ 64 →
      noLitAddrProg (imageHostOf modU16Arm64Img.core base).prog = true := by
  intro base _
  rw [imageHostOf_prog]
  t_kernel_rfl

noncomputable def modU16Arm64Real : Realization byteSem modU16Unit :=
  realizeLinked modU16Unit modU16Arm64Cert (by decide)
    modU16Arm64Img.image ["mod_u16"]
    (ImageOk.of_checkValidNat (checkImageCore_validNat modU16Arm64Img.core))
    (imageHostOf modU16Arm64Img.core) modU16Arm64Img.hosts
    modU16Arm64_abiClean modU16Arm64_noLitAddr

theorem modU16_arm64_spec (n d : UInt64)
    (hn : n.toNat < 2 ^ 32) (hd : 1 < d.toNat) (hd16 : d.toNat < 2 ^ 16) :
    modU16Arm64Img.image.Spec byteSem (nativeArenaDom (modU16Abi n d))
      "mod_u16" (modU16Abi n d) (modPost n d) :=
  modU16Arm64Real.lift (by decide) (modU16_callSpec n d hn hd hd16)

theorem modU16_arm64_exists_returns (n d : UInt64)
    (hn : n.toNat < 2 ^ 32) (hd : 1 < d.toNat) (hd16 : d.toNat < 2 ^ 16) :
    ∃ obs, modU16Arm64Img.image.Returns byteSem "mod_u16" (modU16Abi n d) #[] obs ∧
      (modU16Proc n d hn hd hd16).Returns #[] obs ∧ modPost n d #[] obs :=
  modU16Arm64Real.exists_returns (P := modU16Proc n d hn hd hd16)
    (by change "mod_u16" ∈ ["mod_u16"]; decide) (by rfl)

/-! ## 3. Strict `<= std3` Axiom Assertions -/

#assert_std3 ctArm64_abiClean
#assert_std3 ctArm64_isDoit
#assert_std3 ctArm64Real
#assert_std3 barrettReduce32_arm64_spec
#assert_std3 barrettReduce64_arm64_spec
#assert_std3 divstep64_arm64_spec
#assert_std3 divstep4_arm64_spec
#assert_std3 barrettReduce64_arm64_exists_returns
#assert_std3 divstep64_arm64_exists_returns
#assert_std3 modU16Arm64_abiClean
#assert_std3 modU16Arm64Real
#assert_std3 modU16_arm64_spec
#assert_std3 modU16_arm64_exists_returns

end LeanQbeTest.T.FiatCryptoBarrettByInvArm64Cert
