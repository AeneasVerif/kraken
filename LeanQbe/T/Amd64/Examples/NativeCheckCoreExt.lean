/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.Native.Realize
public import LeanQbe.T.Amd64.AsmV2.ImageCheck
public import LeanQbe.T.Amd64.BenchAbi
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.SundanceProcBridge
public import LeanQbe.T.Amd64.Examples.NativeCheckCoreExt.SCert
public import LeanQbe.T.Amd64.Examples.NativeCheckCoreExt.SMeta
public import LeanQbe.T.Amd64.Examples.NativeCheckCoreExt.SLit
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
import LeanQbe.T.Amd64.Examples.NativeCheckCoreExt.SSk0
import LeanQbe.T.Amd64.Examples.NativeCheckCoreExt.SSk1
import LeanQbe.T.Amd64.Examples.NativeCheckCoreExt.SSk2
import LeanQbe.T.Amd64.Examples.NativeCheckCoreExt.SSk3
import LeanQbe.T.Amd64.Examples.NativeCheckCoreExt.SSk4
import LeanQbe.T.Amd64.Examples.NativeCheckCoreExt.SSk5
import LeanQbe.T.Amd64.Examples.NativeCheckCoreExt.SChk0
import LeanQbe.T.Amd64.Examples.NativeCheckCoreExt.SChk1
import LeanQbe.T.Amd64.Examples.NativeCheckCoreExt.SChk2
import LeanQbe.T.Amd64.Examples.NativeCheckCoreExt.SChk3
import LeanQbe.T.Amd64.Examples.NativeCheckCoreExt.SChk4
import LeanQbe.T.Amd64.Examples.NativeCheckCoreExt.SChk5
import LeanQbe.T.Amd64.Examples.NativeCheckCoreExt.SChk6
import LeanQbe.T.Amd64.Examples.NativeCheckCoreExt.SChk7
import LeanQbe.T.Amd64.Examples.NativeCheckCoreExt.SChk8
import LeanQbe.T.Amd64.Examples.NativeCheckCoreExt.SChk9
import LeanQbe.T.Amd64.Examples.NativeCheckCoreExt.SChk10
import LeanQbe.T.Amd64.Examples.NativeCheckCoreExt.SChk11
import LeanQbe.T.Native.ExampleKit
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Amd64.Examples.NativeCheckCoreExt.SCert
meta import LeanQbe.T.Amd64.Examples.NativeCheckCoreExt.SMeta
meta import LeanQbe.T.Amd64.Examples.NativeCheckCoreExt.SLit
meta import LeanQbe.T.Amd64.Examples.NativeCheckCoreExt.SChk0
meta import LeanQbe.T.Amd64.Examples.NativeCheckCoreExt.SChk1
meta import LeanQbe.T.Amd64.Examples.NativeCheckCoreExt.SChk2
meta import LeanQbe.T.Amd64.Examples.NativeCheckCoreExt.SChk3
meta import LeanQbe.T.Amd64.Examples.NativeCheckCoreExt.SChk4
meta import LeanQbe.T.Amd64.Examples.NativeCheckCoreExt.SChk5
meta import LeanQbe.T.Amd64.Examples.NativeCheckCoreExt.SChk6
meta import LeanQbe.T.Amd64.Examples.NativeCheckCoreExt.SChk7
meta import LeanQbe.T.Amd64.Examples.NativeCheckCoreExt.SChk8
meta import LeanQbe.T.Amd64.Examples.NativeCheckCoreExt.SChk9
meta import LeanQbe.T.Amd64.Examples.NativeCheckCoreExt.SChk10
meta import LeanQbe.T.Amd64.Examples.NativeCheckCoreExt.SChk11

/-!
# Closed Host-Free x86-64 `byteSem` Realization of the `CheckCoreExt` Checker
(`LeanQbe.T.Amd64.Examples.NativeCheckCoreExt`)

Zero `hbuild` hypotheses, `0` Arm64 imports, `<= std3`:
- `cceImg`: kernel-validated `Nat`-literal x86-64 machine-code image of `cceX64Cert.code`
  (`401` functions, assembled from `23` sharded `ImageCheck` slices).
- `checkCoreExtRealX64 : Realization byteSem checkCoreExtUnit`: closed host-free realization for
  `cpc_check_sundance_core_bytes` and `cpc_check_phase1_core_bytes`, checked for `abiClean`.
- `checkCoreExtX64_sundance_spec`: closed host-free `CodeImage.Spec` (`byteSem`) for
  `cpc_check_sundance_core_bytes`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeCheckCoreExt

open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Native.ExampleKit
open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Cpc.CheckCore.Src.SubAcCrpLia
open LeanQbe.T.Examples.Cpc.CheckCore.Proofs
open LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.NativeBridge
open LeanQbe.T.Amd64.AsmV2.ImageCheck LeanQbe.T.Amd64.Native

open LeanQbe.T.Amd64.AsmV2.ImageCheck in
x64_chain_image cceImg := cceX64Cert.code
  from [ds0, ds1, ds2, ds3, ds4, ds5, ds6, ds7, ds8, ds9, ds10, ds11, ds12, ds13, ds14, ds15, ds16,
    ds17, ds18, ds19, ds20, ds21, ds22]
  with [chk0, chk1, chk2, chk3, chk4, chk5, chk6, chk7, chk8, chk9, chk10, chk11, chk12, chk13,
    chk14, chk15, chk16, chk17, chk18, chk19, chk20, chk21, chk22]
  using cceMeta
  proof cceCode_eq_flatten

public theorem cce_abiClean : abiClean cceX64Cert.code = true := by
  rw [cceCode_eq_flatten]
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil, abiClean_append,
    abiClean_ds0, abiClean_ds1, abiClean_ds2, abiClean_ds3, abiClean_ds4, abiClean_ds5,
    abiClean_ds6, abiClean_ds7, abiClean_ds8, abiClean_ds9, abiClean_ds10, abiClean_ds11,
    abiClean_ds12, abiClean_ds13, abiClean_ds14, abiClean_ds15, abiClean_ds16, abiClean_ds17,
    abiClean_ds18, abiClean_ds19, abiClean_ds20, abiClean_ds21, abiClean_ds22, Bool.and_self]

public theorem cce_noBareRelLabel :
    ∀ base : Int64, base.toUInt64.toNat + cceImg.text.size < 2 ^ 64 →
      noBareRelLabelProg (cceImg.hostOf base).prog = true := by
  intro base _
  change noBareRelLabelProg cceX64Cert.code = true
  rw [cceCode_eq_flatten]
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil, noBareRelLabelProg_append,
    noBareRel_ds0, noBareRel_ds1, noBareRel_ds2, noBareRel_ds3, noBareRel_ds4, noBareRel_ds5,
    noBareRel_ds6, noBareRel_ds7, noBareRel_ds8, noBareRel_ds9, noBareRel_ds10, noBareRel_ds11,
    noBareRel_ds12, noBareRel_ds13, noBareRel_ds14, noBareRel_ds15, noBareRel_ds16, noBareRel_ds17,
    noBareRel_ds18, noBareRel_ds19, noBareRel_ds20, noBareRel_ds21, noBareRel_ds22, Bool.and_self]

public theorem cceImg_ok :
    ImageOk cceImg ["cpc_check_sundance_core_bytes", "cpc_check_phase1_core_bytes"] :=
  ImageOk.of_checkValidNat cceImg.valid

/-- Closed host-free x86-64 `byteSem` realization of `checkCoreExtUnit` (`0` `hbuild`,
`abiClean`, `<= std3`, `@[expose]` for `runExec` discovery). -/
@[expose, native_realization] public noncomputable def checkCoreExtRealX64 :
    Realization byteSem checkCoreExtUnit :=
  realizeLinked checkCoreExtUnit cceX64Cert (by decide)
    cceImg ["cpc_check_sundance_core_bytes", "cpc_check_phase1_core_bytes"] cceImg_ok
    cceImg.hostOf cceImg.loaded cce_abiClean cce_noBareRelLabel

/-- Closed host-free x86-64 `CodeImage.Spec` (`byteSem`) for `cpc_check_sundance_core_bytes`. -/
public theorem checkCoreExtX64_sundance_spec (workLen : Nat := 65536) :
    cceImg.Spec byteSem (checkCoreExtSundanceDom workLen) "cpc_check_sundance_core_bytes"
      (checkCoreExtSundanceAbi workLen) checkCoreExtSundancePost :=
  checkCoreExtRealX64.lift List.mem_cons_self (checkCoreExtSundance_callSpec workLen)

/-- End-to-end host-free x86-64 `byteSem` `Prob.UnsatDt` soundness (`<= std3`) for
`cpc_check_sundance_core_bytes`. -/
public theorem checkCoreExtX64_sundance_unsatDt_sound {workLen : Nat}
    {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {obs : NativeObs}
    (hdom : checkCoreExtSundanceDom workLen #[in0, cert] = true)
    (hret : cceImg.Returns byteSem "cpc_check_sundance_core_bytes"
      (checkCoreExtSundanceAbi workLen) #[in0, cert] obs)
    (hrc : obs.rc = 1#64) (hsp : splitIn0 in0 = some (p, rom)) :
    LeanQbe.T.Examples.Cpc.Wire.DtDeclsWf p ∧ p.UnsatDt :=
  checkCoreExt_sundance_unsatDt_sound
    (checkCoreExtRealX64.returns (P := checkCoreExtSundanceProc workLen)
      (ins := #[in0, cert]) List.mem_cons_self hdom hret)
    hrc (by simp) hsp

/-- Consistency: no contract of `cpc_check_sundance_core_bytes` is vacuous on admitted inputs. -/
public theorem checkCoreExtX64_sundance_consistent (workLen : Nat := 65536) {ins : NativeInputs}
    (hdom : checkCoreExtSundanceDom workLen ins = true) :
    ¬ QbeCallSpec checkCoreExtUnit "cpc_check_sundance_core_bytes"
        (checkCoreExtSundanceAbi workLen) (checkCoreExtSundanceDom workLen)
        (fun _ _ => False) :=
  checkCoreExtRealX64.consistent (P := checkCoreExtSundanceProc workLen) List.mem_cons_self hdom

/-- Totality: every admitted input has a host-free x86-64 `byteSem` run satisfying
`checkCoreExtSundancePost`. -/
public theorem checkCoreExtX64_sundance_exists_returns (workLen : Nat := 65536)
    {ins : NativeInputs} (hdom : checkCoreExtSundanceDom workLen ins = true) :
    ∃ obs, cceImg.Returns byteSem "cpc_check_sundance_core_bytes"
        (checkCoreExtSundanceAbi workLen) ins obs ∧
      (checkCoreExtSundanceProc workLen).Returns ins obs ∧ checkCoreExtSundancePost ins obs :=
  checkCoreExtRealX64.exists_returns (P := checkCoreExtSundanceProc workLen) List.mem_cons_self hdom

private noncomputable abbrev x64BenchOps : ArchBenchOps where
  mach := x64Machine
  initOps := x64LowInitOps
  CodeLoaded := X64V2CodeLoaded XedKrakenDecodeRel
  byteSem := byteSem
  ProgClean h := noBareRelLabelProg h.prog = true

private theorem x64BenchOk : ArchBenchOk x64BenchOps where
  hLoaded := x64LoadedOk XedKrakenDecodeRel
  hInit := x64LowInitOk
  loAddr_ge := by unfold x64BenchOps x64LowInitOps maxNativeStack; decide
  returns_byteSem hspec hsz hdom hclean hfit0 hload off hent hoff inBufs scrBufs s R hconf hev :=
    returns_byteSem_of_pinned hspec hsz hdom hclean
      (x64V2_returns_of_eventually 0x400000 hfit0 hload off hent hoff inBufs scrBufs s 0x1234 R
        hconf hev)

/-- Closed host-free x86-64 operational `byteSem` `Returns` witness for accepting UNSAT
certificate (`nvAcceptProbBytes` / `nvAcceptCertBytes`, `rax = 1#64`, `<= std3`). -/
public theorem checkCoreExtX64_returns_accept :
    cceImg.Returns byteSem "cpc_check_sundance_core_bytes"
      (checkCoreExtSundanceAbi nvWorkLen) #[nvAcceptProbBytes, nvAcceptCertBytes]
      { rc := 1#64 } :=
  x64BenchOk.returns_linkedCert_slab2In1Scr (U := checkCoreExtUnit) cceX64Cert (by decide)
    cceImg_ok cceImg.loaded cce_noBareRelLabel List.mem_cons_self
    (checkCoreExtSundance_callSpec nvWorkLen) rfl nvAcceptDom
    nvAcceptSlabBytes nvWorkPtr nvProbPtr nvAcceptCertPtr 104#64 88#64 nvWorkCap 1#64
    rfl rfl (by rw [nvAcceptProbBytes_length]; rfl)
    (by rw [nvAcceptProbBytes_length, nvAcceptCertBytes_length]; decide)
    (by rw [nvAcceptProbBytes_length]) (by rw [nvAcceptCertBytes_length]) rfl
    fun h hc hu s ra Plo h0 h1 h2 h3 h4 h5 hsp hmem =>
      checkCoreExt_sundance_nv_accept_of_host x64BenchAbi cceX64Cert h 0 hc hu s ra Plo
        h0 h1 h2 h3 h4 h5 hsp hmem

/-- Closed host-free x86-64 operational `byteSem` `Returns` witness for rejecting malformed
header (`nvRejectProbBytes = [0, 0, 0, 0]`, `rax = 0#64`, `<= std3`). -/
public theorem checkCoreExtX64_returns_reject :
    cceImg.Returns byteSem "cpc_check_sundance_core_bytes"
      (checkCoreExtSundanceAbi nvWorkLen) #[nvRejectProbBytes, nvRejectCertBytes]
      { rc := 0#64 } :=
  x64BenchOk.returns_linkedCert_slab2In1Scr (U := checkCoreExtUnit) cceX64Cert (by decide)
    cceImg_ok cceImg.loaded cce_noBareRelLabel List.mem_cons_self
    (checkCoreExtSundance_callSpec nvWorkLen) rfl nvRejectDom
    nvRejectSlabBytes nvWorkPtr nvProbPtr nvRejectCertPtr 4#64 0#64 nvWorkCap 0#64
    (by dsimp only [nvRejectCertBytes]; rw [List.append_nil]; rfl) rfl
    (by rw [nvRejectProbBytes_length]; rfl)
    (by rw [nvRejectProbBytes_length]; decide) rfl rfl rfl
    fun h hc hu s ra Plo h0 h1 h2 h3 h4 h5 hsp hmem =>
      checkCoreExt_sundance_nv_reject_of_host x64BenchAbi cceX64Cert h 0 hc hu s ra Plo
        h0 h1 h2 h3 h4 h5 hsp hmem

end LeanQbe.T.Amd64.Examples.NativeCheckCoreExt
