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
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
import LeanQbe.T.Native.RealizeCommonElab
import LeanQbe.T.Native.ExampleKit
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Native.RealizeCommonElab
meta import LeanQbe.T.Amd64.Examples.NativeCheckCoreExt.SCert

/-!
# Closed Host-Free x86-64 `byteSem` Realization of the `CheckCoreExt` Checker
(`LeanQbe.T.Amd64.Examples.NativeCheckCoreExt`)

Zero `hbuild` hypotheses, `0` Arm64 imports, `<= std3`:
- `cceImg`: kernel-validated `Nat`-literal x86-64 machine-code image of `cceX64Cert.code`
  (`401` functions, single-file sharded `ImageCheck` over `23` slices).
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
open LeanQbe.T.Amd64.Native

section LocalImgCheck

public section

meta section

open Lean Elab Command Meta
open LeanQbe.T.Amd64.AsmV2.ImageCheck
open LeanQbe.T.Native.RealizeCommonElab LeanQbe.T.AsmV2.ImageCheckElabCore

run_cmd do
  let ns ← getCurrNamespace
  let imgNm := ns ++ `cceImg
  let shardNs := imgNm ++ `shards
  let rcE := mkConst ``LeanQbe.T.Asm.RelaxChoices.allRel32
  let dirTy := mkConst ``Kraken.X64.Directive
  let progTy := mkConst ``Kraken.X64.Program
  let (progE, exportsE) ← liftTermElabM do
    let progE ← elabChecked (← `(LeanQbe.T.LinkedCert.code cceX64Cert)) progTy
    let exportsE ← elabChecked
      (← `(["cpc_check_sundance_core_bytes", "cpc_check_phase1_core_bytes"]))
      (mkListTy (mkConst ``String))
    return (progE, exportsE)
  let numShards := 23
  let mut dsNames : Array Name := Array.mkEmpty numShards
  let mut dsConsts : Array Lean.Expr := Array.mkEmpty numShards
  for j in [:numShards] do
    let dNm := ns ++ Name.mkSimple s!"ds{j}"
    dsNames := dsNames.push dNm
    dsConsts := dsConsts.push (mkConst dNm)
  let chunksListE := mkListExpr progTy dsConsts.toList
  let allShards : EmittedShards :=
    { dsNames, dsConsts, chunksListE, codeEqFlatNm := ``cceCode_eq_flatten }
  let mut shardItems : Array (Array X64SketchItem) := Array.mkEmpty numShards
  let mut sketches : Array (Nat × Nat × Array (String × Nat)) := Array.mkEmpty numShards
  for j in [:numShards] do
    let (items, byteLen, brEnd) ← liftTermElabM <|
      withCurrHeartbeats <| sketchProgram rcE dsConsts[j]!
    let lbls := items.filterMap fun it => if it.kind == 0 then some (it.name, it.pc) else none
    shardItems := shardItems.push items
    sketches := sketches.push (byteLen, brEnd, lbls)
  let metaNm := shardNs ++ `meta
  let (labels, idxOf, starts) ← liftTermElabM <| withCurrHeartbeats <|
    emitX64ImgMetaFromSketches metaNm sketches exportsE (sortSlices := 1) (emitSorted := false)
      (exposeMeta := false) (emitStarts := false)
  let sortedNm := shardNs ++ `sorted
  let nSort := 23
  let mut sortConsts : Array Lean.Expr := Array.mkEmpty nSort
  for j in [:nSort] do
    let sNm := shardNs ++ Name.mkSimple s!"sort{j}"
    liftTermElabM <| withCurrHeartbeats <| emitX64SortedShard sNm metaNm j nSort
    sortConsts := sortConsts.push (mkConst sNm)
  liftTermElabM <| withCurrHeartbeats <| emitX64ChainSorted sortedNm metaNm sortConsts
  let totalLen := starts[numShards]!.1
  let mut acc := 1 <<< (8 * totalLen)
  let mut encNms : Array Name := Array.mkEmpty numShards
  for j in [:numShards] do
    let encNm := shardNs ++ Name.mkSimple s!"enc{j}"
    let range := (starts[j]!, starts[j + 1]!)
    let rawVal ← liftTermElabM <| withCurrHeartbeats <|
      emitX64EncodeShardFromItems encNm rcE shardItems[j]! labels idxOf range j
    acc := acc + (rawVal <<< (8 * range.1.1))
    encNms := encNms.push encNm
  liftTermElabM <| withCurrHeartbeats <| emitX64ImgLitFromAcc imgNm metaNm acc totalLen exportsE
  let mut chkConsts : Array Lean.Expr := Array.mkEmpty numShards
  for j in [:numShards] do
    let chkNm := shardNs ++ Name.mkSimple s!"chk{j}"
    liftTermElabM <| withCurrHeartbeats <|
      emitX64CheckShardWithRange chkNm rcE dsConsts[j]! encNms[j]! imgNm metaNm
        (starts[j]!, starts[j + 1]!)
    chkConsts := chkConsts.push (mkConst chkNm)
  liftTermElabM <| withCurrHeartbeats <|
    emitX64ChainImageWithStarts imgNm metaNm rcE progE chunksListE chkConsts
      (mkConst ``cceCode_eq_flatten) starts (sortedPf? := some (mkConst sortedNm))
  discard <| liftTermElabM <| emitShardedBoolPred shardNs "abiClean" dirTy progTy progE
    ``LeanQbe.T.Amd64.Native.abiClean ``LeanQbe.T.Amd64.Native.abiClean_flatten allShards
  discard <| liftTermElabM <| emitShardedBoolPred shardNs "noBareRel" dirTy progTy progE
    ``LeanQbe.T.Amd64.Native.noBareRelLabelProg
    ``LeanQbe.T.Amd64.Native.noBareRelLabelProg_flatten allShards

end

end

end LocalImgCheck

public theorem cce_abiClean : abiClean cceX64Cert.code = true :=
  cceImg.shards.abiClean_prog

public theorem cce_noBareRelLabel :
    ∀ base : Int64, base.toUInt64.toNat + cceImg.text.size < 2 ^ 64 →
      noBareRelLabelProg (cceImg.hostOf base).prog = true := by
  intro base _
  exact cceImg.shards.noBareRel_prog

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
