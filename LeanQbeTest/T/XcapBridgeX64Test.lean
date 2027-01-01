/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbeTest.T.XcapBridgeDualCommon
import LeanQbe.T.Amd64.TargLemmas
import LeanQbe.T.MainSplice
import LeanQbe.T.MainLinkSplice
import LeanQbe.T.MainCertSegElab
import LeanQbe.T.FlatLemmas
meta import Lean
meta import LeanQbeTest.T.Common.AxiomAudit
meta import LeanQbe.T.MainHints
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbeTest.T.XcapBridgeTest

/-!
# Concrete SysV x86-64 Dual-Direction `Xcap.Bridge` Test (`XcapBridgeX64Test`)

Strictly x86-64 arch-isolated leaf test (`0` Arm64 / `Kraken.AArch64` imports, all private imports
per M6, `<= std3`) instantiating `XcapBridgeDualCommon` onto `x64Target`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.XcapBridgeX64Test

open Kraken.X64
open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Xcap
open LeanQbeTest.T.XcapBridgeTest LeanQbeTest.T.XcapBridgeDualCommon

meta section
open Lean LeanQbeTest.T.Common.AxiomAudit in
#eval show CoreM Unit from checkEnvNoArmOrVll "XcapBridgeX64Test"
end

/-! ## 1. `AddrCodec x64Target` & Direction 1 (`LinkedCert` → `Xcap.cptr`) -/

def x64AddrCodec : AddrCodec x64Target := int64AddrCodec x64Target rfl

theorem x64AddrCodec_to_of (bv : BitVec 64) :
    x64AddrCodec.toBits (x64AddrCodec.ofBits bv) = bv :=
  int64AddrCodec_to_of x64Target rfl bv

theorem x64AddrCodec_ofNat_roundtrip (n : Nat) :
    x64AddrCodec.toBits (x64AddrCodec.ofBits (BitVec.ofNat 64 n)) = BitVec.ofNat 64 n :=
  int64AddrCodec_ofNat_roundtrip x64Target rfl n

linked_seg_cert! x64SelfCert
  x64Target x64Layout x64LegalTarget x64LabelClean selfMod (hints := live) (chunkSize := 2)

theorem x64Self_doubleAddTen_cptr : SelfDoubleAddTenCptrProp x64AddrCodec x64SelfCert :=
  self_doubleAddTen_cptr_of x64AddrCodec x64SelfCert

theorem x64Self_doubleAddTen_run_via_cptr : SelfDoubleAddTenRunProp x64Init x64SelfCert :=
  self_doubleAddTen_run_via_cptr_of x64AddrCodec x64Init x64SelfCert

/-! ## 2. Direction 2: Opaque x64 XCAP Block → `cptr_to_Γ` → Compiled Caller → `Xcap.cptr` -/

def x64OpaqueIncBody : List Directive := [ins (.lea (q .rax) (atDisp .rdi 1))]

splice_module_hints x64CallerHints x64Isa x64LegalTarget callerFns

splice_chunk_literals x64CallerCode x64CallerBounds x64CallerSigs
  x64Isa x64LegalTarget x64Frame.raBytes opaqueExtCallees [] 0 callerFns x64CallerHints

private theorem x64Caller_cm :
    compileModule x64Target.toIsa x64LegalTarget x64Target.frame.raBytes
      (extCalleesOfTable x64LegalTarget opaqueExtRows) [] 0 callerFns x64CallerHints =
      .ok (x64CallerCode, x64CallerBounds) := by t_kernel_rfl

private theorem x64Caller_meta :
    checkCompileLit x64Target.frame.label x64Layout.progSmall
      x64CallerCode x64CallerBounds (callerFns.map Fn.name) [] 2048 = true := by t_kernel_rfl

private def x64CallerCompiled :=
  mkCallerCompiled x64Target x64Layout x64LegalTarget x64LabelClean
    x64CallerHints x64CallerCode x64CallerBounds x64Caller_cm x64Caller_meta

private theorem x64CallerCert_linkCheck :
    checkLinkList x64Layout (extCalleesOfTable x64LegalTarget opaqueExtRows)
      [mkCallerChunk x64CallerCompiled] = true := by t_kernel_rfl

private theorem x64CombinedProg_small :
    x64Layout.progSmall (combinedProg x64Target x64OpaqueIncBody x64CallerCode) = true := by
  t_kernel_rfl

private theorem x64CombinedProg_nodup :
    x64Layout.labelsNodup (combinedProg x64Target x64OpaqueIncBody x64CallerCode) = true := by
  t_kernel_rfl

private abbrev x64Host :=
  combinedHost x64Target x64Layout x64OpaqueIncBody x64CallerCode x64CombinedProg_small

private abbrev x64Cert :=
  mkCallerCert x64LabelClean x64CallerCompiled x64CallerCert_linkCheck

theorem x64OpaqueInc_cptr : OpaqueIncCptrProp x64AddrCodec x64Host :=
  opaqueInc_cptr_of x64Layout x64AddrCodec (arg0 := .rdi) (ret0 := .rax) (vh := .disp 1)
    (clob := maskNone) x64OpaqueIncBody x64CallerCode x64CombinedProg_small x64CombinedProg_nodup
    rfl rfl (by simp [x64Scratch]) (by simp [x64Scratch]) (by decide) (by simp) (by simp)
    (by decide) rfl

theorem x64Caller_fnSpec_via_xcap : CallerFnSpecProp x64CallerCompiled x64Host :=
  caller_fnSpec_via_xcap_of x64Layout x64LabelClean x64AddrCodec x64OpaqueIncBody x64CallerCode
    x64Caller_cm x64Caller_meta x64CombinedProg_small x64CombinedProg_nodup x64OpaqueInc_cptr

theorem x64CallerCert_cptr_roundtrip : CallerCertCptrProp x64AddrCodec x64Cert x64Host :=
  callerCert_cptr_roundtrip_of x64Layout x64LabelClean x64AddrCodec x64OpaqueIncBody x64CallerCode
    x64Caller_cm x64Caller_meta x64CombinedProg_small x64CombinedProg_nodup x64OpaqueInc_cptr
    x64CallerCert_linkCheck

theorem x64Caller_run_via_cptr : CallerRunProp x64Init x64Cert x64Host :=
  caller_run_via_cptr_of x64Layout x64LabelClean x64AddrCodec x64OpaqueIncBody x64CallerCode
    x64Caller_cm x64Caller_meta x64CombinedProg_small x64CombinedProg_nodup x64OpaqueInc_cptr
    x64CallerCert_linkCheck x64Init

#eval LeanQbeTest.T.Common.AxiomAudit.checkAllowedAxioms [
  ``LeanQbeTest.T.XcapBridgeX64Test.x64AddrCodec_to_of,
  ``LeanQbeTest.T.XcapBridgeX64Test.x64AddrCodec_ofNat_roundtrip,
  ``LeanQbeTest.T.XcapBridgeX64Test.x64Self_doubleAddTen_cptr,
  ``LeanQbeTest.T.XcapBridgeX64Test.x64Self_doubleAddTen_run_via_cptr,
  ``LeanQbeTest.T.XcapBridgeX64Test.x64OpaqueInc_cptr,
  ``LeanQbeTest.T.XcapBridgeX64Test.x64Caller_fnSpec_via_xcap,
  ``LeanQbeTest.T.XcapBridgeX64Test.x64CallerCert_cptr_roundtrip,
  ``LeanQbeTest.T.XcapBridgeX64Test.x64Caller_run_via_cptr
]

end LeanQbeTest.T.XcapBridgeX64Test
