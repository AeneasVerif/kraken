/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Amd64.Native.Realize
import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
import LeanQbe.T.Amd64.SemExt
import LeanQbe.T.Examples.FiatCrypto.BarrettByInvCert
import LeanQbe.T.Native.ExecConfig
import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.MainCertSegApi
import LeanQbe.T.FlatLemmas
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Examples.FiatCrypto.BarrettByInvCert
meta import LeanQbe.T.Native.ExecConfig
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.MainHints

/-!
# Closed x86-64 `byteSem` Realizations for RidiculousFish Barrett & BYInv `divstep`

Zero AArch64 imports, `<= std3`:
1. `ctX64Cert` / `ctX64Img` / `ctX64Real : Realization byteSem ctBarrettByInvUnit`:
   single closed host-free x86-64 realization exporting all 4 division-free, branch-free DOIT
   kernels (`barrett_reduce32`, `barrett_reduce64`, `divstep64`, `divstep4`), with
   `abiClean ctX64Cert.code = true` and `x64ProgIsDoit ctX64Cert.code = true`.
2. `modU16X64Cert` / `modU16X64Img` / `modU16X64Real : Realization byteSem modU16Unit`:
   closed host-free x86-64 realization of BoringSSL's `mod_u16` (`abiClean = true`).
3. End-to-end `CodeImage.Spec`, consistency, totality (`exists_returns`), and `#assert_std3`
   for all 5 kernels.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.FiatCryptoBarrettByInvX64Cert

open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Examples.FiatCrypto.Barrett
open LeanQbe.T.Examples.FiatCrypto.ByInv
open LeanQbe.T.Examples.FiatCrypto.BarrettByInvCert
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.ImageCheck
open LeanQbe.T.Amd64.Native

/-! ## 1. CT Division-Free / Branch-Free x86-64 Certificate & `byteSem` Realization -/

open scoped LeanQbe.T in
linked_seg_cert! ctX64Cert
  x64Target x64Layout x64LegalTarget x64LabelClean ctBarrettByInvUnit.mod
  (hints := live) (chunkSize := 1)

open LeanQbe.T.Amd64.AsmV2.ImageCheck in
x64_native_image ctX64Img := ctX64Cert.code
  exports ["barrett_reduce32", "barrett_reduce64", "divstep64", "divstep4"]

theorem ctX64_abiClean : abiClean ctX64Cert.code = true := by
  t_kernel_rfl

/-- Syntactic Intel DOIT / AMD constant-time gate: `0` `.div`/`.idiv`/FP instructions across
`barrett_reduce32`, `barrett_reduce64`, `divstep64`, and `divstep4`. -/
theorem ctX64_isDoit : x64ProgIsDoit ctX64Cert.code = true := by
  t_kernel_rfl

theorem ctX64_noBareRelLabel :
    ∀ base : Int64, base.toUInt64.toNat + ctX64Img.text.size < 2 ^ 64 →
      noBareRelLabelProg (ctX64Img.hostOf base).prog = true := by
  intro base hfit
  change noBareRelLabelProg (x64V2HostOfCheck ctX64Img.check base).prog = true
  rw [(checkImage_loaded ctX64Img.check base hfit).1]
  t_kernel_rfl

noncomputable def ctX64Real : Realization byteSem ctBarrettByInvUnit :=
  realizeLinked ctBarrettByInvUnit ctX64Cert (by decide)
    ctX64Img ["barrett_reduce32", "barrett_reduce64", "divstep64", "divstep4"]
    (ImageOk.of_checkValidNat ctX64Img.valid)
    ctX64Img.hostOf ctX64Img.loaded ctX64_abiClean ctX64_noBareRelLabel

theorem barrettReduce32_x64_spec (n d : UInt64)
    (hn : n.toNat < 2 ^ 32) (hd : 1 < d.toNat) (hd32 : d.toNat < 2 ^ 32) :
    ctX64Img.Spec byteSem (nativeArenaDom (barrett32Abi n d))
      "barrett_reduce32" (barrett32Abi n d) (modPost n d) :=
  ctX64Real.lift (by decide) (barrettReduce32_callSpec n d hn hd hd32)

theorem barrettReduce64_x64_spec (n d : UInt64) (hd : 1 < d.toNat) :
    ctX64Img.Spec byteSem (nativeArenaDom (barrett64Abi n d))
      "barrett_reduce64" (barrett64Abi n d) (modPost n d) :=
  ctX64Real.lift (by decide) (barrettReduce64_callSpec n d hd)

theorem divstep64_x64_spec (d f g : UInt64)
    (hf_odd : f.toBitVec.toInt % 2 = 1)
    (hd_lo : -(2 ^ 63 : Int) + 1 < d.toBitVec.toInt)
    (hd_hi : d.toBitVec.toInt < (2 ^ 63 : Int) - 1)
    (hf_lo : -(2 ^ 62 : Int) < f.toBitVec.toInt)
    (hf_hi : f.toBitVec.toInt < (2 ^ 62 : Int))
    (hg_lo : -(2 ^ 62 : Int) < g.toBitVec.toInt)
    (hg_hi : g.toBitVec.toInt < (2 ^ 62 : Int)) :
    ctX64Img.Spec byteSem (nativeArenaDom (divstep64Abi d f g))
      "divstep64" (divstep64Abi d f g) (divstep64Post d f g) :=
  ctX64Real.lift (by decide)
    (divstep64_callSpec d f g hf_odd hd_lo hd_hi hf_lo hf_hi hg_lo hg_hi)

theorem divstep4_x64_spec (d : UInt64)
    (hd_lo : -(2 ^ 63 : Int) + 1 < d.toBitVec.toInt)
    (hd_hi : d.toBitVec.toInt < (2 ^ 63 : Int) - 1) :
    ctX64Img.Spec byteSem (divstep4Dom d) "divstep4" (divstep4Abi d) (divstep4Post d) :=
  ctX64Real.lift (by decide) (divstep4_callSpec d hd_lo hd_hi)

theorem barrettReduce64_x64_exists_returns (n d : UInt64) (hd : 1 < d.toNat) :
    ∃ obs, ctX64Img.Returns byteSem "barrett_reduce64" (barrett64Abi n d) #[] obs ∧
      (barrettReduce64Proc n d hd).Returns #[] obs ∧ modPost n d #[] obs :=
  ctX64Real.exists_returns (P := barrettReduce64Proc n d hd)
    (by
      change "barrett_reduce64" ∈ ["barrett_reduce32", "barrett_reduce64", "divstep64", "divstep4"]
      decide)
    (by rfl)

theorem divstep64_x64_exists_returns (d f g : UInt64)
    (hf_odd : f.toBitVec.toInt % 2 = 1)
    (hd_lo : -(2 ^ 63 : Int) + 1 < d.toBitVec.toInt)
    (hd_hi : d.toBitVec.toInt < (2 ^ 63 : Int) - 1)
    (hf_lo : -(2 ^ 62 : Int) < f.toBitVec.toInt)
    (hf_hi : f.toBitVec.toInt < (2 ^ 62 : Int))
    (hg_lo : -(2 ^ 62 : Int) < g.toBitVec.toInt)
    (hg_hi : g.toBitVec.toInt < (2 ^ 62 : Int)) :
    ∃ obs, ctX64Img.Returns byteSem "divstep64" (divstep64Abi d f g) #[] obs ∧
      (divstep64Proc d f g hf_odd hd_lo hd_hi hf_lo hf_hi hg_lo hg_hi).Returns #[] obs ∧
      divstep64Post d f g #[] obs :=
  ctX64Real.exists_returns
    (P := divstep64Proc d f g hf_odd hd_lo hd_hi hf_lo hf_hi hg_lo hg_hi)
    (by
      change "divstep64" ∈ ["barrett_reduce32", "barrett_reduce64", "divstep64", "divstep4"]
      decide)
    (by rfl)

/-! ## 2. BoringSSL `mod_u16` x86-64 Certificate & `byteSem` Realization -/

open scoped LeanQbe.T in
linked_seg_cert! modU16X64Cert
  x64Target x64Layout x64LegalTarget x64LabelClean modU16Unit.mod
  (hints := live) (chunkSize := 1)

open LeanQbe.T.Amd64.AsmV2.ImageCheck in
x64_native_image modU16X64Img := modU16X64Cert.code exports ["mod_u16"]

theorem modU16X64_abiClean : abiClean modU16X64Cert.code = true := by
  t_kernel_rfl

theorem modU16X64_noBareRelLabel :
    ∀ base : Int64, base.toUInt64.toNat + modU16X64Img.text.size < 2 ^ 64 →
      noBareRelLabelProg (modU16X64Img.hostOf base).prog = true := by
  intro base hfit
  change noBareRelLabelProg (x64V2HostOfCheck modU16X64Img.check base).prog = true
  rw [(checkImage_loaded modU16X64Img.check base hfit).1]
  t_kernel_rfl

noncomputable def modU16X64Real : Realization byteSem modU16Unit :=
  realizeLinked modU16Unit modU16X64Cert (by decide)
    modU16X64Img ["mod_u16"]
    (ImageOk.of_checkValidNat modU16X64Img.valid)
    modU16X64Img.hostOf modU16X64Img.loaded modU16X64_abiClean modU16X64_noBareRelLabel

theorem modU16_x64_spec (n d : UInt64)
    (hn : n.toNat < 2 ^ 32) (hd : 1 < d.toNat) (hd16 : d.toNat < 2 ^ 16) :
    modU16X64Img.Spec byteSem (nativeArenaDom (modU16Abi n d))
      "mod_u16" (modU16Abi n d) (modPost n d) :=
  modU16X64Real.lift (by decide) (modU16_callSpec n d hn hd hd16)

theorem modU16_x64_exists_returns (n d : UInt64)
    (hn : n.toNat < 2 ^ 32) (hd : 1 < d.toNat) (hd16 : d.toNat < 2 ^ 16) :
    ∃ obs, modU16X64Img.Returns byteSem "mod_u16" (modU16Abi n d) #[] obs ∧
      (modU16Proc n d hn hd hd16).Returns #[] obs ∧ modPost n d #[] obs :=
  modU16X64Real.exists_returns (P := modU16Proc n d hn hd hd16)
    (by change "mod_u16" ∈ ["mod_u16"]; decide) (by rfl)

/-! ## 3. Strict `<= std3` Axiom Assertions -/

#assert_std3 ctX64_abiClean
#assert_std3 ctX64_isDoit
#assert_std3 ctX64Real
#assert_std3 barrettReduce32_x64_spec
#assert_std3 barrettReduce64_x64_spec
#assert_std3 divstep64_x64_spec
#assert_std3 divstep4_x64_spec
#assert_std3 barrettReduce64_x64_exists_returns
#assert_std3 divstep64_x64_exists_returns
#assert_std3 modU16X64_abiClean
#assert_std3 modU16X64Real
#assert_std3 modU16_x64_spec
#assert_std3 modU16_x64_exists_returns

end LeanQbeTest.T.FiatCryptoBarrettByInvX64Cert
