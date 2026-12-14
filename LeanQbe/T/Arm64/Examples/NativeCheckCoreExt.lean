/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Arm64.Native.Realize
public import LeanQbe.T.Arm64.AsmV2.ImageCheck
public import LeanQbe.T.Arm64.BenchAbi
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.SundanceProcBridge
public import LeanQbe.T.Arm64.Examples.NativeCheckCoreExt.SCert
public import LeanQbe.T.Arm64.Examples.NativeCheckCoreExt.SLit
import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
import LeanQbe.T.Arm64.Examples.NativeCheckCoreExt.SSk0
import LeanQbe.T.Arm64.Examples.NativeCheckCoreExt.SSk1
import LeanQbe.T.Arm64.Examples.NativeCheckCoreExt.SSk2
import LeanQbe.T.Arm64.Examples.NativeCheckCoreExt.SSk3
import LeanQbe.T.Arm64.Examples.NativeCheckCoreExt.SSk4
import LeanQbe.T.Arm64.Examples.NativeCheckCoreExt.SSk5
import LeanQbe.T.Arm64.Examples.NativeCheckCoreExt.SMeta
import LeanQbe.T.Arm64.Examples.NativeCheckCoreExt.SChk0
import LeanQbe.T.Arm64.Examples.NativeCheckCoreExt.SChk1
import LeanQbe.T.Arm64.Examples.NativeCheckCoreExt.SChk2
import LeanQbe.T.Arm64.Examples.NativeCheckCoreExt.SChk3
import LeanQbe.T.Arm64.Examples.NativeCheckCoreExt.SChk4
import LeanQbe.T.Arm64.Examples.NativeCheckCoreExt.SChk5
import LeanQbe.T.Arm64.Examples.NativeCheckCoreExt.SChk6
import LeanQbe.T.Arm64.Examples.NativeCheckCoreExt.SChk7
import LeanQbe.T.Arm64.Examples.NativeCheckCoreExt.SChk8
import LeanQbe.T.Arm64.Examples.NativeCheckCoreExt.SChk9
import LeanQbe.T.Arm64.Examples.NativeCheckCoreExt.SChk10
import LeanQbe.T.Arm64.Examples.NativeCheckCoreExt.SChk11
import LeanQbe.T.Native.ExampleKit
meta import Lean
meta import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Arm64.Examples.NativeCheckCoreExt.SCert
meta import LeanQbe.T.Arm64.Examples.NativeCheckCoreExt.SMeta
meta import LeanQbe.T.Arm64.Examples.NativeCheckCoreExt.SLit
meta import LeanQbe.T.Arm64.Examples.NativeCheckCoreExt.SChk0
meta import LeanQbe.T.Arm64.Examples.NativeCheckCoreExt.SChk1
meta import LeanQbe.T.Arm64.Examples.NativeCheckCoreExt.SChk2
meta import LeanQbe.T.Arm64.Examples.NativeCheckCoreExt.SChk3
meta import LeanQbe.T.Arm64.Examples.NativeCheckCoreExt.SChk4
meta import LeanQbe.T.Arm64.Examples.NativeCheckCoreExt.SChk5
meta import LeanQbe.T.Arm64.Examples.NativeCheckCoreExt.SChk6
meta import LeanQbe.T.Arm64.Examples.NativeCheckCoreExt.SChk7
meta import LeanQbe.T.Arm64.Examples.NativeCheckCoreExt.SChk8
meta import LeanQbe.T.Arm64.Examples.NativeCheckCoreExt.SChk9
meta import LeanQbe.T.Arm64.Examples.NativeCheckCoreExt.SChk10
meta import LeanQbe.T.Arm64.Examples.NativeCheckCoreExt.SChk11

/-!
# Closed Host-Free AArch64 `byteSem` Realization of the `CheckCoreExt` Checker
(`LeanQbe.T.Arm64.Examples.NativeCheckCoreExt`)

Zero `hbuild` hypotheses, `0` x86-64 imports, `<= std3`:
- `cceImg`: kernel-validated `ImageLit` AArch64 machine-code image of `cceArm64Cert.code`
  (`401` functions, assembled from `23` sharded `ImageCheck` slices).
- `checkCoreExtRealArm64 : Realization byteSem checkCoreExtUnit`: closed host-free realization
  for `cpc_check_sundance_core_bytes` and `cpc_check_phase1_core_bytes`, checked for `abiClean`.
- `checkCoreExtArm64_sundance_spec`: closed host-free `CodeImage.Spec` (`byteSem`) for
  `cpc_check_sundance_core_bytes`.
Kernel-checked only: this realization cannot be executed on an x86-64 host.
-/

set_option autoImplicit false

namespace LeanQbe.T.Arm64.Examples.NativeCheckCoreExt

open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Native.ExampleKit
open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Cpc.CheckCore.Src.SubAcCrpLia
open LeanQbe.T.Examples.Cpc.CheckCore.Proofs
open LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub
open LeanQbe.T.Arm64 LeanQbe.T.Arm64.AsmV2 LeanQbe.T.Arm64.AsmV2.NativeBridge
open LeanQbe.T.Arm64.AsmV2.ImageCheck LeanQbe.T.Arm64.Native

open LeanQbe.T.Arm64.AsmV2.ImageCheck in
arm64_chain_image cceImg := cceArm64Cert.code
  from [ds0, ds1, ds2, ds3, ds4, ds5, ds6, ds7, ds8, ds9, ds10, ds11, ds12, ds13, ds14, ds15, ds16,
    ds17, ds18, ds19, ds20, ds21, ds22]
  with [wk0, wk1, wk2, wk3, wk4, wk5, wk6, wk7, wk8, wk9, wk10, wk11, wk12, wk13, wk14, wk15, wk16,
    wk17, wk18, wk19, wk20, wk21, wk22]
  unique cceCode_unique
  proof cceCode_eq_flatten

public theorem cce_abiClean : abiClean cceArm64Cert.code = true := by
  rw [cceCode_eq_flatten]
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil, abiClean_append,
    abiClean_ds0, abiClean_ds1, abiClean_ds2, abiClean_ds3, abiClean_ds4, abiClean_ds5,
    abiClean_ds6, abiClean_ds7, abiClean_ds8, abiClean_ds9, abiClean_ds10, abiClean_ds11,
    abiClean_ds12, abiClean_ds13, abiClean_ds14, abiClean_ds15, abiClean_ds16, abiClean_ds17,
    abiClean_ds18, abiClean_ds19, abiClean_ds20, abiClean_ds21, abiClean_ds22, Bool.and_self]

public theorem cce_noLitAddr :
    ∀ base : Int64, base.toUInt64.toNat + cceImg.image.text.size < 2 ^ 64 →
      noLitAddrProg (imageHostOf cceImg.core base).prog = true := by
  intro base _
  rw [imageHostOf_prog, noLitAddrProg_append, cceCode_eq_flatten]
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil, noLitAddrProg_append,
    noLitAddr_ds0, noLitAddr_ds1, noLitAddr_ds2, noLitAddr_ds3, noLitAddr_ds4, noLitAddr_ds5,
    noLitAddr_ds6, noLitAddr_ds7, noLitAddr_ds8, noLitAddr_ds9, noLitAddr_ds10, noLitAddr_ds11,
    noLitAddr_ds12, noLitAddr_ds13, noLitAddr_ds14, noLitAddr_ds15, noLitAddr_ds16, noLitAddr_ds17,
    noLitAddr_ds18, noLitAddr_ds19, noLitAddr_ds20, noLitAddr_ds21, noLitAddr_ds22,
    noLitAddrProg_poolTail cceImg, Bool.and_self]

public theorem cceImg_ok :
    ImageOk cceImg.image ["cpc_check_sundance_core_bytes", "cpc_check_phase1_core_bytes"] :=
  ImageOk.of_checkValidNat (checkImageCore_validNat cceImg.core)

/-- Closed host-free AArch64 `byteSem` realization of `checkCoreExtUnit` (`0` `hbuild`,
`abiClean`, `<= std3`, `@[expose]` for `runExec` discovery). -/
@[expose, native_realization] public noncomputable def checkCoreExtRealArm64 :
    Realization byteSem checkCoreExtUnit :=
  realizeLinked checkCoreExtUnit cceArm64Cert (by decide)
    cceImg.image ["cpc_check_sundance_core_bytes", "cpc_check_phase1_core_bytes"] cceImg_ok
    (imageHostOf cceImg.core) cceImg.hosts cce_abiClean cce_noLitAddr

/-- Closed host-free AArch64 `CodeImage.Spec` (`byteSem`) for `cpc_check_sundance_core_bytes`. -/
public theorem checkCoreExtArm64_sundance_spec (workLen : Nat := 65536) :
    cceImg.image.Spec byteSem (checkCoreExtSundanceDom workLen) "cpc_check_sundance_core_bytes"
      (checkCoreExtSundanceAbi workLen) checkCoreExtSundancePost :=
  checkCoreExtRealArm64.lift List.mem_cons_self (checkCoreExtSundance_callSpec workLen)

/-- End-to-end host-free AArch64 `byteSem` `Prob.UnsatDt` soundness (`<= std3`) for
`cpc_check_sundance_core_bytes`. -/
public theorem checkCoreExtArm64_sundance_unsatDt_sound {workLen : Nat}
    {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {obs : NativeObs}
    (hdom : checkCoreExtSundanceDom workLen #[in0, cert] = true)
    (hret : cceImg.image.Returns byteSem "cpc_check_sundance_core_bytes"
      (checkCoreExtSundanceAbi workLen) #[in0, cert] obs)
    (hrc : obs.rc = 1#64) (hsp : splitIn0 in0 = some (p, rom)) :
    LeanQbe.T.Examples.Cpc.Wire.DtDeclsWf p ∧ p.UnsatDt :=
  checkCoreExt_sundance_unsatDt_sound
    (checkCoreExtRealArm64.returns (P := checkCoreExtSundanceProc workLen)
      (ins := #[in0, cert]) List.mem_cons_self hdom hret)
    hrc (by simp) hsp

/-- Consistency: no contract of `cpc_check_sundance_core_bytes` is vacuous on admitted inputs. -/
public theorem checkCoreExtArm64_sundance_consistent (workLen : Nat := 65536) {ins : NativeInputs}
    (hdom : checkCoreExtSundanceDom workLen ins = true) :
    ¬ QbeCallSpec checkCoreExtUnit "cpc_check_sundance_core_bytes"
        (checkCoreExtSundanceAbi workLen) (checkCoreExtSundanceDom workLen)
        (fun _ _ => False) :=
  checkCoreExtRealArm64.consistent (P := checkCoreExtSundanceProc workLen) List.mem_cons_self hdom

/-- Totality: every admitted input has a host-free AArch64 `byteSem` run satisfying
`checkCoreExtSundancePost`. -/
public theorem checkCoreExtArm64_sundance_exists_returns (workLen : Nat := 65536)
    {ins : NativeInputs} (hdom : checkCoreExtSundanceDom workLen ins = true) :
    ∃ obs, cceImg.image.Returns byteSem "cpc_check_sundance_core_bytes"
        (checkCoreExtSundanceAbi workLen) ins obs ∧
      (checkCoreExtSundanceProc workLen).Returns ins obs ∧ checkCoreExtSundancePost ins obs :=
  checkCoreExtRealArm64.exists_returns (P := checkCoreExtSundanceProc workLen)
    List.mem_cons_self hdom

private noncomputable abbrev arm64BenchOps : ArchBenchOps where
  mach := arm64Machine
  initOps := arm64LowInitOps
  CodeLoaded := Arm64V2CodeLoaded ArmXmlKrakenDecodeRel
  byteSem := byteSem
  ProgClean h := noLitAddrProg h.prog = true

private theorem arm64BenchOk : ArchBenchOk arm64BenchOps where
  hLoaded := arm64LoadedOk ArmXmlKrakenDecodeRel
  hInit := arm64LowInitOk
  loAddr_ge := by unfold arm64BenchOps arm64LowInitOps maxNativeStack; decide
  returns_byteSem hspec hsz hdom hclean hfit0 hload off hent hoff inBufs scrBufs s R hconf hev :=
    returns_byteSem_of_eventually hspec hsz hdom hclean 0x400000 (by decide) hfit0 off hent hoff
      inBufs scrBufs s 0x1234 R hload hconf hev

/-- Closed host-free AArch64 operational `byteSem` `Returns` witness for accepting UNSAT
certificate (`nvAcceptProbBytes` / `nvAcceptCertBytes`, `X0 = 1#64`, `<= std3`). -/
public theorem checkCoreExtArm64_returns_accept :
    cceImg.image.Returns byteSem "cpc_check_sundance_core_bytes"
      (checkCoreExtSundanceAbi nvWorkLen) #[nvAcceptProbBytes, nvAcceptCertBytes]
      { rc := 1#64 } :=
  arm64BenchOk.returns_linkedCert_slab2In1Scr (U := checkCoreExtUnit) cceArm64Cert (by decide)
    cceImg_ok cceImg.hosts cce_noLitAddr List.mem_cons_self
    (checkCoreExtSundance_callSpec nvWorkLen) rfl nvAcceptDom
    nvAcceptSlabBytes nvWorkPtr nvProbPtr nvAcceptCertPtr 104#64 88#64 nvWorkCap 1#64
    rfl rfl (by rw [nvAcceptProbBytes_length]; rfl)
    (by rw [nvAcceptProbBytes_length, nvAcceptCertBytes_length]; decide)
    (by rw [nvAcceptProbBytes_length]) (by rw [nvAcceptCertBytes_length]) rfl
    fun h hc hu s ra Plo h0 h1 h2 h3 h4 h5 hsp hmem =>
      checkCoreExt_sundance_nv_accept_of_host arm64BenchAbi cceArm64Cert h 0 hc hu s ra Plo
        h0 h1 h2 h3 h4 h5 hsp hmem

/-- Closed host-free AArch64 operational `byteSem` `Returns` witness for rejecting malformed
header (`nvRejectProbBytes = [0, 0, 0, 0]`, `X0 = 0#64`, `<= std3`). -/
public theorem checkCoreExtArm64_returns_reject :
    cceImg.image.Returns byteSem "cpc_check_sundance_core_bytes"
      (checkCoreExtSundanceAbi nvWorkLen) #[nvRejectProbBytes, nvRejectCertBytes]
      { rc := 0#64 } :=
  arm64BenchOk.returns_linkedCert_slab2In1Scr (U := checkCoreExtUnit) cceArm64Cert (by decide)
    cceImg_ok cceImg.hosts cce_noLitAddr List.mem_cons_self
    (checkCoreExtSundance_callSpec nvWorkLen) rfl nvRejectDom
    nvRejectSlabBytes nvWorkPtr nvProbPtr nvRejectCertPtr 4#64 0#64 nvWorkCap 0#64
    (by dsimp only [nvRejectCertBytes]; rw [List.append_nil]; rfl) rfl
    (by rw [nvRejectProbBytes_length]; rfl)
    (by rw [nvRejectProbBytes_length]; decide) rfl rfl rfl
    fun h hc hu s ra Plo h0 h1 h2 h3 h4 h5 hsp hmem =>
      checkCoreExt_sundance_nv_reject_of_host arm64BenchAbi cceArm64Cert h 0 hc hu s ra Plo
        h0 h1 h2 h3 h4 h5 hsp hmem

end LeanQbe.T.Arm64.Examples.NativeCheckCoreExt
