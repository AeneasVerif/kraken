/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbeTest.T.XcapBridgeDualCommon
import LeanQbe.T.Arm64.TargLemmas
import LeanQbe.T.MainSplice
import LeanQbe.T.MainLinkSplice
import LeanQbe.T.MainCertSegElab
import LeanQbe.T.FlatLemmas
meta import Lean
meta import LeanQbeTest.T.Common.AxiomAudit
meta import LeanQbe.T.MainHints
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbeTest.T.XcapBridgeTest

/-!
# Concrete AAPCS64 Arm64 Dual-Direction `Xcap.Bridge` Test (`XcapBridgeArm64Test`)

Strictly Arm64 arch-isolated leaf test (`0` x86-64 / `Kraken.X64` imports, all private imports
per M6, `<= std3`) instantiating `XcapBridgeDualCommon` onto `armTarget`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.XcapBridgeArm64Test

open Kraken.AArch64
open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Xcap
open LeanQbeTest.T.XcapBridgeTest LeanQbeTest.T.XcapBridgeDualCommon

meta section
open Lean LeanQbeTest.T.Common.AxiomAudit in
#eval show CoreM Unit from checkEnvNoX64OrVll "XcapBridgeArm64Test"
end

/-! ## 1. `AddrCodec armTarget` & Direction 1 (`LinkedCert` → `Xcap.cptr`) -/

def armAddrCodec : AddrCodec armTarget := int64AddrCodec armTarget rfl

theorem armAddrCodec_to_of (bv : BitVec 64) :
    armAddrCodec.toBits (armAddrCodec.ofBits bv) = bv :=
  int64AddrCodec_to_of armTarget rfl bv

theorem armAddrCodec_ofNat_roundtrip (n : Nat) :
    armAddrCodec.toBits (armAddrCodec.ofBits (BitVec.ofNat 64 n)) = BitVec.ofNat 64 n :=
  int64AddrCodec_ofNat_roundtrip armTarget rfl n

linked_seg_cert! armSelfCert
  armTarget armLayout armLegalTarget armLabelClean selfMod (hints := live) (chunkSize := 2)

theorem armSelf_doubleAddTen_cptr : SelfDoubleAddTenCptrProp armAddrCodec armSelfCert :=
  self_doubleAddTen_cptr_of armAddrCodec armSelfCert

theorem armSelf_doubleAddTen_run_via_cptr : SelfDoubleAddTenRunProp armInit armSelfCert :=
  self_doubleAddTen_run_via_cptr_of armAddrCodec armInit armSelfCert

/-! ## 2. Direction 2: Opaque Arm64 XCAP Block → `cptr_to_Γ` → Compiled Caller → `Xcap.cptr` -/

def armOpaqueIncBody : List Directive :=
  (armTarget.gpr.op (.add i64) (.gpr (.reg .X0), .imm 1#64, ()) (.gpr (.reg .X0), ()) .default
    |>.map Prod.fst).getD []

splice_module_hints armCallerHints armIsa armLegalTarget callerFns

splice_chunk_literals armCallerCode armCallerBounds armCallerSigs
  armIsa armLegalTarget armFrame.raBytes opaqueExtCallees [] 0 callerFns armCallerHints

private theorem armCaller_cm :
    compileModule armTarget.toIsa armLegalTarget armTarget.frame.raBytes
      (extCalleesOfTable armLegalTarget opaqueExtRows) [] 0 callerFns armCallerHints =
      .ok (armCallerCode, armCallerBounds) := by t_kernel_rfl

private theorem armCaller_meta :
    checkCompileLit armTarget.frame.label armLayout.progSmall
      armCallerCode armCallerBounds (callerFns.map Fn.name) [] 2048 = true := by t_kernel_rfl

private def armCallerCompiled :=
  mkCallerCompiled armTarget armLayout armLegalTarget armLabelClean
    armCallerHints armCallerCode armCallerBounds armCaller_cm armCaller_meta

private theorem armCallerCert_linkCheck :
    checkLinkList armLayout (extCalleesOfTable armLegalTarget opaqueExtRows)
      [mkCallerChunk armCallerCompiled] = true := by t_kernel_rfl

private theorem armCombinedProg_small :
    armLayout.progSmall (combinedProg armTarget armOpaqueIncBody armCallerCode) = true := by
  t_kernel_rfl

private theorem armCombinedProg_nodup :
    armLayout.labelsNodup (combinedProg armTarget armOpaqueIncBody armCallerCode) = true := by
  t_kernel_rfl

private abbrev armHost :=
  combinedHost armTarget armLayout armOpaqueIncBody armCallerCode armCombinedProg_small

private abbrev armCert :=
  mkCallerCert armLabelClean armCallerCompiled armCallerCert_linkCheck

theorem armOpaqueInc_cptr : OpaqueIncCptrProp armAddrCodec armHost :=
  opaqueInc_cptr_of armLayout armAddrCodec (arg0 := .reg .X0) (ret0 := .reg .X0) (vh := .default)
    (clob := maskNZCV) armOpaqueIncBody armCallerCode armCombinedProg_small armCombinedProg_nodup
    rfl rfl (by simp [armScratch]) (by simp [armScratch]) (by decide) (by simp) (by simp)
    (by decide) rfl

theorem armCaller_fnSpec_via_xcap : CallerFnSpecProp armCallerCompiled armHost :=
  caller_fnSpec_via_xcap_of armLayout armLabelClean armAddrCodec armOpaqueIncBody armCallerCode
    armCaller_cm armCaller_meta armCombinedProg_small armCombinedProg_nodup armOpaqueInc_cptr

theorem armCallerCert_cptr_roundtrip : CallerCertCptrProp armAddrCodec armCert armHost :=
  callerCert_cptr_roundtrip_of armLayout armLabelClean armAddrCodec armOpaqueIncBody armCallerCode
    armCaller_cm armCaller_meta armCombinedProg_small armCombinedProg_nodup armOpaqueInc_cptr
    armCallerCert_linkCheck

theorem armCaller_run_via_cptr : CallerRunProp armInit armCert armHost :=
  caller_run_via_cptr_of armLayout armLabelClean armAddrCodec armOpaqueIncBody armCallerCode
    armCaller_cm armCaller_meta armCombinedProg_small armCombinedProg_nodup armOpaqueInc_cptr
    armCallerCert_linkCheck armInit

#eval LeanQbeTest.T.Common.AxiomAudit.checkAllowedAxioms [
  ``LeanQbeTest.T.XcapBridgeArm64Test.armAddrCodec_to_of,
  ``LeanQbeTest.T.XcapBridgeArm64Test.armAddrCodec_ofNat_roundtrip,
  ``LeanQbeTest.T.XcapBridgeArm64Test.armSelf_doubleAddTen_cptr,
  ``LeanQbeTest.T.XcapBridgeArm64Test.armSelf_doubleAddTen_run_via_cptr,
  ``LeanQbeTest.T.XcapBridgeArm64Test.armOpaqueInc_cptr,
  ``LeanQbeTest.T.XcapBridgeArm64Test.armCaller_fnSpec_via_xcap,
  ``LeanQbeTest.T.XcapBridgeArm64Test.armCallerCert_cptr_roundtrip,
  ``LeanQbeTest.T.XcapBridgeArm64Test.armCaller_run_via_cptr
]

end LeanQbeTest.T.XcapBridgeArm64Test
